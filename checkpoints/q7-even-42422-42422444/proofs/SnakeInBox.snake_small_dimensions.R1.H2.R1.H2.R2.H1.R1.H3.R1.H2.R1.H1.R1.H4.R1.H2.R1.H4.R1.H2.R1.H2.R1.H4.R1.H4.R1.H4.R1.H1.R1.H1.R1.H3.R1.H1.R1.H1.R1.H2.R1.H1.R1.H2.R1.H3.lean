import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s16210 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16845832266) (lf 548869) (lf 548869)) (node (lf 12886466742) (lf 7969885260326791331908) (lf 12886466742) (lf 12886466742)) (lf 974947) (lf 9150620974244193681436)) (node (node (lf 972878685320413320) (lf 891813890416492552) (lf 972878685320413320) (lf 972878685320413320)) (lf 58829979607107) (lf 3211529) (lf 8634031089679745056822)) (node (node (lf 12416589961) (lf 855765297221812244) (lf 12416589961) (lf 12416589961)) (lf 16711950553) (lf 131951865233436) (lf 9150639012831959007304)) (node (node (lf 9002857885867424759956) (lf 7231979450987862016036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 61029942616103) (lf 1572928) (lf 9150666053121420951658))) (node (node (node (lf 24740957921293) (lf 74768535617544) (lf 24740957921293) (lf 24740957921293)) (lf 9445602264933595545760) (lf 2040053) (lf 8265123224305089069100)) (node (node (lf 120957017759892) (lf 8781541966586139164680) (lf 120957017759892) (lf 120957017759892)) (lf 15101173961) (lf 3244315) (lf 7822320309438543102010)) (node (node (lf 26391299309604) (lf 720658405899059222) (lf 26391299309604) (lf 26391299309604)) (lf 14832853197) (lf 1409068) (lf 126457528238156)) (node (node (lf 106115288719541) (lf 1071947978161864742) (lf 106115288719541) (lf 106115288719541)) (lf 62129454243913) (lf 131955086458956) (lf 16845832204))) (node (node (node (lf 1812127763) (lf 6493929528659879837704) (lf 1812127763) (lf 1812127763)) (lf 125358554284229) (lf 8121139288) (lf 8043681235024925491252)) (node (node (lf 53330676293661) (lf 107756703137804) (lf 53330676293661) (lf 53330676293661)) (lf 48384216547396) (lf 3162439) (lf 9150666026733141884986)) (node (node (lf 4228243499) (lf 747685501624123418) (lf 4228243499) (lf 4228243499)) (lf 1843297) (lf 112162400469046) (lf 9150639019429028773972)) (node (node (lf 16711688377) (lf 107759119401002) (lf 16711688377) (lf 16711688377)) (lf 137454927315179) (lf 131956025983066) (lf 16845176858))) (node (node (node (lf 14563942551) (lf 8191093033839028895752) (lf 14563942551) (lf 14563942551)) (lf 57729259986953) (lf 2105533) (lf 123157382692916)) (node (node (lf 125356406571173) (lf 96761989693452) (lf 125356406571173) (lf 125356406571173)) (lf 8120901717) (lf 3219847) (lf 8265096218100487585864)) (node (node (lf 1466419) (lf 12348882970) (lf 1466419) (lf 1466419)) (lf 15772459235) (lf 125356808634426) (lf 9150621011627589025888)) (node (node (lf 12953559221) (lf 122058139566174) (lf 12953559221) (lf 12953559221)) (lf 110620845065368920025317422) (lf 1884262) (lf 1130525563401519142)))) (node (node (node (node (lf 2483101701) (lf 1130525565012131902) (lf 2483101701) (lf 2483101701)) (node (lf 4362584112) (lf 1071964470836527172) (lf 4362584112) (lf 4362584112)) (lf 811059) (lf 100067101294636)) (node (node (lf 10404224882845128286226) (lf 855758700957646856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 42336231399437) (lf 3195149) (lf 8634085132875273601078)) (node (node (lf 101166882259080) (lf 1071938082556821524) (lf 101166882259080) (lf 101166882259080)) (lf 52232909905995) (lf 100067101294636) (lf 8486457149184428113996)) (node (node (lf 34638307680295) (lf 855785095410728998) (lf 34638307680295) (lf 34638307680295)) (lf 61029808136231) (lf 123158724870216) (lf 137997836189704))) (node (node (node (lf 9887797112474236461060) (lf 101164196659208) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 5033746499) (lf 8121147495) (lf 9150611975841031946284)) (node (node (lf 990895282853224596) (lf 81366679191564) (lf 990895282853224596) (lf 990895282853224596)) (lf 131956429390024) (lf 3162407) (lf 7822338323837052616762)) (node (node (lf 130304007577765) (lf 720658410730946582) (lf 130304007577765) (lf 130304007577765)) (lf 15101304989) (lf 112162266251316) (lf 9150566961834990714964)) (node (node (lf 12953526455) (lf 101166881308714) (lf 12953526455) (lf 12953526455)) (lf 66527500738633) (lf 123159530176596) (lf 137998776221718))) (node (node (node (lf 46732801187861) (lf 7969669054559328321544) (lf 46732801187861) (lf 46732801187861)) (lf 98531217785703672605851654) (lf 9445854497302812229816) (lf 9150503893848021368884)) (node (node (lf 123708011454621) (lf 101165807435788) (lf 123708011454621) (lf 123708011454621)) (lf 119311307415701) (lf 3342663) (lf 116561118134336)) (node (node (lf 7449600047) (lf 882793492458504218) (lf 7449600047) (lf 7449600047)) (lf 6510280736) (lf 125356540198966) (lf 136353669906516)) (node (node (lf 32439015923739) (lf 891817192172601406) (lf 32439015923739) (lf 32439015923739)) (lf 15906726117) (lf 126458870415456) (lf 1130507970812559392))) (node (node (node (lf 14563942549) (lf 7305658325498614562824) (lf 14563942549) (lf 14563942549)) (lf 57730333745161) (lf 9445858999802391134396) (lf 136351522422836)) (node (node (lf 10847144912193109417990) (lf 118759604551692) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 53332287332425) (lf 98966515908636) (lf 116561655005256)) (node (node (lf 3557187603) (lf 999903577189629978) (lf 3557187603) (lf 3557187603)) (lf 57181383442500) (lf 136351925076026) (lf 9150621013826612281444)) (node (node (lf 12685058205) (lf 7969876249829001691198) (lf 12685058205) (lf 12685058205)) (lf 131957436268774) (lf 1917034) (lf 16845832234)))) (node (node (node (node (lf 319495) (lf 1130525565549002822) (lf 319495) (lf 319495)) (node (lf 106115691421873) (lf 1071965570347909190) (lf 106115691421873) (lf 106115691421873)) (lf 2023651) (lf 7822320301741961707564)) (node (node (lf 1286173) (lf 7305793433487435923464) (lf 1286173) (lf 1286173)) (lf 5167939596) (lf 3260687) (lf 9150611981338590085174)) (node (node (lf 58827831861283) (lf 7231844334202947633172) (lf 58827831861283) (lf 58827831861283)) (lf 51683154083914) (lf 109962706092076) (lf 116561923440716)) (node (node (lf 105015777091751) (lf 1071957877524906022) (lf 105015777091751) (lf 105015777091751)) (lf 1108016365720846502) (lf 131954818023496) (lf 1130507969201946632))) (node (node (node (lf 9961593105864873607174) (lf 666607513386516488) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 55531042054213) (lf 7986798647) (lf 128654404042796)) (node (node (lf 6375612447) (lf 81368826675212) (lf 6375612447) (lf 6375612447)) (lf 16107962568) (lf 3326247) (lf 116560715481146)) (node (node (lf 129754989985965) (lf 101165136691222) (lf 129754989985965) (lf 129754989985965)) (lf 8265136760400524181660) (lf 125356405981236) (lf 8486529211176512684116)) (node (node (lf 16711622839) (lf 104465953177642) (lf 16711622839) (lf 16711622839)) (lf 61030076801067) (lf 131955623329876) (lf 137999849668634))) (node (node (node (lf 14295670933) (lf 747672307484540936) (lf 14295670933) (lf 14295670933)) (lf 15436677319) (lf 2056411) (lf 8634031088580233429044)) (node (node (lf 1351717) (lf 87965896540172) (lf 1351717) (lf 1351717)) (lf 9003002018649834291348) (lf 3293515) (lf 126456722931776)) (node (node (lf 11215908654132681342992) (lf 90164919828506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101272225) (lf 136351656640566) (lf 8634112174264247173210)) (node (node (lf 1126004373065261234) (lf 108863999787078) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16175177933) (lf 1835104) (lf 137999715483684))) (node (node (node (lf 14563942537) (lf 8781397851398063046664) (lf 14563942537) (lf 14563942537)) (lf 14564270279) (lf 17248952545) (lf 8265042165009354391606)) (node (node (lf 11879637157) (lf 104460584468492) (lf 11879637157) (lf 11879637157)) (lf 123709622493385) (lf 109961632350236) (lf 8486529204579442917448)) (node (node (lf 12550856883) (lf 101165808025632) (lf 12550856883) (lf 12550856883)) (lf 125909316706469) (lf 116561118134336) (lf 128658162139236)) (node (node (lf 35738356244535) (lf 891817186803892286) (lf 35738356244535) (lf 35738356244535)) (lf 1974385) (lf 8043618171436002656284) (lf 138004682096682)))) (node (node (node (node (lf 9740205138888510980100) (lf 138003608305758) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106115691323553) (lf 8781650087062056714310) (lf 106115691323553) (lf 106115691323553)) (lf 2056371) (lf 8412670155297269645356)) (node (node (lf 18143888187405) (lf 891787497976676360) (lf 18143888187405) (lf 18143888187405)) (lf 6375989323) (lf 3227927) (lf 131953610063926)) (node (node (lf 26941055131685) (lf 792714901499232276) (lf 26941055131685) (lf 26941055131685)) (lf 137453719216338) (lf 126455380754476) (lf 9150611993433217990732)) (node (node (lf 105015642742935) (lf 855775195645329446) (lf 105015642742935) (lf 105015642742935)) (lf 62129454243941) (lf 119860458373196) (lf 137999446966284))) (node (node (node (lf 2214731785) (lf 675614712641273864) (lf 2214731785) (lf 2214731785)) (lf 125908377247941) (lf 16577781943) (lf 8264961099116549947444)) (node (node (lf 4228112407) (lf 91262015455244) (lf 4228112407) (lf 4228112407)) (lf 745555) (lf 3309867) (lf 9150611983537613340730)) (node (node (lf 3288719399) (lf 8191210135125922136086) (lf 3288719399) (lf 3288719399)) (lf 15034212570) (lf 136351522422836) (lf 125358553464916)) (node (node (lf 16711622837) (lf 104458571202602) (lf 16711622837) (lf 16711622837)) (lf 60480320978986) (lf 125358956118106) (lf 138001460477978))) (node (node (node (lf 10805764245) (lf 891787497707880456) (lf 10805764245) (lf 10805764245)) (lf 57729259987013) (lf 2056413) (lf 9150566944242804670516)) (node (node (lf 12148121765) (lf 12348375052) (lf 12148121765) (lf 12148121765)) (lf 6375923735) (lf 3244399) (lf 8633995070778330677320)) (node (node (lf 16174686381) (lf 12348375066) (lf 16174686381) (lf 16174686381)) (lf 6913040483) (lf 112162668904506) (lf 131956025983066)) (node (node (lf 12953559227) (lf 1071965575314260038) (lf 12953559227) (lf 12953559227)) (lf 15906480301) (lf 1867876) (lf 137999849701414))) (node (node (node (lf 972865490509791368) (lf 74771757088776) (lf 972865490509791368) (lf 972865490509791368)) (lf 972888033719779464) (lf 3195139) (lf 9150503894947532996662)) (node (node (lf 12416508041) (lf 675621309711040532) (lf 12416508041) (lf 12416508041)) (lf 14564368585) (lf 123155772080156) (lf 125357748158536)) (node (node (lf 29140413874196) (lf 101166075953188) (lf 29140413874196) (lf 29140413874196)) (lf 9003074083391570215076) (lf 126456722931776) (lf 9150639029324633423974)) (node (node (lf 106115691405495) (lf 972881980096708670) (lf 106115691405495) (lf 106115691405495)) (lf 7584202800) (lf 116558702215196) (lf 1130525564072607792))))) (node (node (node (node (node (lf 286739) (lf 138003608961118) (lf 286739) (lf 286739)) (node (lf 12819316918) (lf 891820485338775620) (lf 12819316918) (lf 12819316918)) (lf 974931) (lf 9150666010240467468316)) (node (node (lf 50031738724379) (lf 101164197167112) (lf 50031738724379) (lf 50031738724379)) (lf 12175256455500821782594) (lf 3227913) (lf 9150539923744552026166)) (node (node (lf 101166882275492) (lf 882786895388688404) (lf 101166882275492) (lf 101166882275492)) (lf 16711885001) (lf 136349911810076) (lf 128656283091016)) (node (node (lf 9002839869819446395028) (lf 7305766427282834440228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 57731273252903) (lf 112163608428616) (lf 131957099724906))) (node (node (node (lf 42334217707533) (lf 720650709317550088) (lf 42334217707533) (lf 42334217707533)) (lf 9445602264933595480224) (lf 2007269) (lf 119858310889516)) (node (node (lf 990895282853224596) (lf 999873890375778312) (lf 990895282853224596) (lf 990895282853224596)) (lf 16174915785) (lf 3277083) (lf 8265042167208377647162)) (node (node (lf 26391299309580) (lf 101165136298006) (lf 26391299309580) (lf 26391299309580)) (lf 14832853149) (lf 102266661453876) (lf 9150666036628746534988)) (node (node (lf 12416639157) (lf 8191327237512327004198) (lf 12416639157) (lf 12416639157)) (lf 66527500755017) (lf 136353133035596) (lf 16844931084))) (node (node (node (lf 1220629) (lf 7010438362724686807048) (lf 1220629) (lf 1220629)) (lf 125358554316997) (lf 8121024600) (lf 8265042163909842763828)) (node (node (lf 10625612834976808796176) (lf 108856348983308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 48384216547348) (lf 3211591) (lf 136351925076026)) (node (node (lf 7449468971) (lf 87963749056538) (lf 7449468971) (lf 7449468971)) (lf 6510329944) (lf 116560447045686) (lf 128657088397396)) (node (node (lf 2039993) (lf 1071965570347876394) (lf 2039993) (lf 2039993)) (lf 137454793089250) (lf 136354072559706) (lf 138004682096666))) (node (node (node (lf 14563860617) (lf 747672307753074696) (lf 14563860617) (lf 14563860617)) (lf 57730333745221) (lf 1941725) (lf 125356405981236)) (node (node (lf 1368103) (lf 972874282441244684) (lf 1368103) (lf 1368103)) (lf 6510288969) (lf 10469212167) (lf 8634031099575349706824)) (node (node (lf 3691421747) (lf 882809985133166618) (lf 3691421747) (lf 3691421747)) (lf 15772475619) (lf 126456320278586) (lf 126458870415456)) (node (node (lf 12953559213) (lf 1071978769453793374) (lf 12953559213) (lf 12953559213)) (lf 13503516619794991923246) (lf 1080992560946429959) (lf 137999850209318)))) (node (node (node (node (lf 4630683653) (lf 138001460822078) (lf 4630683653) (lf 4630683653)) (node (lf 4362584096) (lf 972886377069363270) (lf 4362584096) (lf 4362584096)) (lf 679987) (lf 7084387488397454164012)) (node (node (lf 10404368998033204142098) (lf 8191210127429340741640) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 5167988804) (lf 3162383) (lf 9150593966940080570422)) (node (node (lf 58827831877675) (lf 720657307058569236) (lf 58827831877675) (lf 58827831877675)) (lf 52232909905947) (lf 837764092583575559) (lf 8634031101774372962380)) (node (node (lf 34638307581975) (lf 891813892429758502) (lf 34638307581975) (lf 34638307581975)) (lf 4353927054535982596166) (lf 125357748158536) (lf 137997836304392))) (node (node (node (lf 9887797121271134814221) (lf 855758700151930888) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1613893) (lf 991351) (lf 125355869110316)) (node (node (lf 2214846491) (lf 101165002031116) (lf 2214846491) (lf 2214846491)) (lf 15034056904) (lf 3211559) (lf 8265096210403906191418)) (node (node (lf 103365905588388) (lf 747680008495218710) (lf 103365905588388) (lf 103365905588388)) (lf 14832804045) (lf 116560312827956) (lf 119860995244116)) (node (node (lf 136902151184567) (lf 855780690384781354) (lf 136902151184567) (lf 136902151184567)) (lf 66528037642313) (lf 125358553464916) (lf 1130525562327777302))) (node (node (node (lf 46732801122309) (lf 8191029983444245594120) (lf 46732801122309) (lf 46732801122309)) (lf 1638599) (lf 1121531563521802424) (lf 112162266251316)) (node (node (lf 15101075617) (lf 855771894291628044) (lf 15101075617) (lf 15101075617)) (lf 9003002018649834406084) (lf 3195211) (lf 119859653066816)) (node (node (lf 1450033) (lf 891800691847462938) (lf 1450033) (lf 1450033)) (lf 15101321433) (lf 126456051843126) (lf 123159932829786)) (node (node (lf 34088820293674) (lf 104465953275966) (lf 34088820293674) (lf 34088820293674)) (lf 15906726093) (lf 128657893703776) (lf 137999447310368))) (node (node (node (lf 14563844233) (lf 747672309900558344) (lf 14563844233) (lf 14563844233)) (lf 468422744657674308) (lf 17249018097) (lf 8633913996089433210934)) (node (node (lf 88859811120685952352403462) (lf 12348882956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526963769429) (lf 100066027552796) (lf 119860189937736)) (node (node (lf 3959873587) (lf 107759119400986) (lf 3959873587) (lf 3959873587)) (lf 57181383442468) (lf 1523770) (lf 126459138850916)) (node (node (lf 12684992669) (lf 882809987549134910) (lf 12684992669) (lf 12684992669)) (lf 16108085482) (lf 136355548954736) (lf 138001460477994)))) (node (node (node (node (lf 581639) (lf 138003608223818) (lf 581639) (lf 581639)) (node (lf 106115691421857) (lf 8191327255104513048646) (lf 106115691421857) (lf 106115691421857)) (lf 2023635) (lf 109962706092076)) (node (node (lf 18143888236565) (lf 7969876220142187741192) (lf 18143888236565) (lf 18143888236565)) (lf 14832738501) (lf 3293455) (lf 125356540198966)) (node (node (lf 10994520702001000833058) (lf 7305631310497920057364) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 51683154083866) (lf 116559775957036) (lf 119860458373196)) (node (node (lf 105015777091735) (lf 7231979452087373643814) (lf 105015777091735) (lf 105015777091735)) (lf 1071983720075411622) (lf 136352864600136) (lf 137997836697608))) (node (node (node (lf 1140957193) (lf 5903624711100845686792) (lf 1140957193) (lf 1140957193)) (lf 55531042086981) (lf 974903) (lf 9150666019036560490540)) (node (node (lf 2080595991) (lf 81370839941132) (lf 2080595991) (lf 2080595991)) (lf 1728595) (lf 3162411) (lf 119859250413626)) (node (node (lf 129754989961380) (lf 101165136936982) (lf 129754989961380) (lf 129754989961380)) (lf 1826911) (lf 126455917625396) (lf 8634103163766457532500)) (node (node (lf 12953526453) (lf 118759604551722) (lf 12953526453) (lf 12953526453)) (lf 61030076604459) (lf 136353669906516) (lf 16844668954))) (node (node (node (lf 116560313417877) (lf 74769609474056) (lf 116560313417877) (lf 116560313417877)) (lf 1884359) (lf 2056379) (lf 9150539922645040398388)) (node (node (lf 55528894275619) (lf 90164919828492) (lf 55528894275619) (lf 55528894275619)) (lf 6376071239) (lf 3342667) (lf 128655746220096)) (node (node (lf 11216124826914795126800) (lf 101166210138138) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 17248821409) (lf 1490998) (lf 126458467762266)) (node (node (lf 137451705696443) (lf 972886383511928902) (lf 137451705696443) (lf 137451705696443)) (lf 16175177901) (lf 126459138850916) (lf 138001058660388))) (node (node (node (lf 14564139169) (lf 101164196904968) (lf 14564139169) (lf 14564139169)) (lf 13490512009) (lf 17248952513) (lf 9150485880549023481910)) (node (node (lf 12416508069) (lf 107759119400972) (lf 12416508069) (lf 12416508069)) (lf 136904298930389) (lf 112160655638556) (lf 8634103157169387765832)) (node (node (lf 1482805) (lf 882793494874718240) (lf 1482805) (lf 1482805)) (lf 1099008066820260036) (lf 119859653066816) (lf 9150666049822886068324)) (node (node (lf 35738356244527) (lf 8781541996272953114686) (lf 35738356244527) (lf 35738356244527)) (lf 62129856913457) (lf 8043645193033766928412) (lf 138001058758704)))) (node (node (node (node (lf 9740205138888510980100) (lf 1130534363252768862) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 141300197744801) (lf 130849266532426) (lf 141300197744801) (lf 141300197744801)) (lf 1859795) (lf 8634031084182186917932)) (node (node (lf 17594132365324) (lf 7969885227341442498568) (lf 17594132365324) (lf 17594132365324)) (lf 7449731147) (lf 3277079) (lf 136351656640566)) (node (node (lf 26941055131661) (lf 792714903244111892) (lf 26941055131661) (lf 26941055131661)) (lf 137453853434066) (lf 128654404042796) (lf 125358016593996)) (node (node (lf 9076653869361651925158) (lf 891803990651093030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66527500755045) (lf 123158993305676) (lf 137999715434508))) (node (node (node (lf 3288473609) (lf 5903633718300100444168) (lf 3288473609) (lf 3288473609)) (lf 1026937276964864197) (lf 2039929) (lf 8633895980591412068404)) (node (node (lf 6375596055) (lf 2818785292) (lf 6375596055) (lf 6375596055)) (lf 14698586323) (lf 3178801) (lf 125356808634426)) (node (node (lf 4228259887) (lf 855766399552307222) (lf 4228259887) (lf 4228259887)) (lf 15034212570) (lf 1474612) (lf 8634112170965712289876)) (node (node (lf 16711622837) (lf 999903577189629994) (lf 16711622837) (lf 16711622837)) (lf 60480320782378) (lf 126458467762266) (lf 138001997414426))) (node (node (node (lf 14563860629) (lf 999873890375385096) (lf 14563860629) (lf 14563860629)) (lf 40136939708425) (lf 2056381) (lf 119858847760436)) (node (node (lf 15369347237) (lf 104457765732364) (lf 15369347237) (lf 15369347237)) (lf 1777753) (lf 3285391) (lf 8855355999663247949896)) (node (node (lf 132504104607917) (lf 101166881308698) (lf 132504104607917) (lf 132504104607917)) (lf 7181475939) (lf 116560715481146) (lf 136354072559706)) (node (node (lf 12685107381) (lf 118759604551754) (lf 12685107381) (lf 12685107381)) (lf 8855504637150434525356) (lf 128658296356966) (lf 1130500274633703462))) (node (node (node (lf 972878685320429716) (lf 999873890375516168) (lf 972878685320429716) (lf 972878685320429716)) (lf 58829174317131) (lf 3252619) (lf 112162400469046)) (node (node (lf 12416589989) (lf 747678904554307604) (lf 12416589989) (lf 12416589989)) (lf 16711885013) (lf 125354795368476) (lf 8855473093253559795784)) (node (node (lf 3557064724) (lf 972867685371428900) (lf 3557064724) (lf 3557064724)) (lf 1099008066820014244) (lf 128655746220096) (lf 9150666050922397696102)) (node (node (lf 105565935583414) (lf 999903577860980798) (lf 105565935583414) (lf 105565935583414)) (lf 7584153648) (lf 119857237147676) (lf 138000521297968))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138004682702958) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1581121) (lf 107759119450180) (lf 1581121) (lf 1581121)) (lf 974899) (lf 136349911810076)) (node (node (lf 50031738740763) (lf 999900281473581064) (lf 50031738740763) (lf 50031738740763)) (lf 12175328519692063694914) (lf 3326217) (lf 116560447045686)) (node (node (lf 101166211170440) (lf 891794094777647124) (lf 101166211170440) (lf 101166211170440)) (lf 1117015867454554312) (lf 1277980) (lf 9150666034429723279432)) (node (node (lf 9002857885867424645268) (lf 891803990382428198) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 61029808365607) (lf 116561655005256) (lf 136355146301546))) (node (node (node (lf 42333143932933) (lf 747672307484426248) (lf 42333143932933) (lf 42333143932933)) (lf 9445602264933327044768) (lf 2007253) (lf 8634085127377715462188)) (node (node (lf 120958896832669) (lf 8191327221019652587528) (lf 120958896832669) (lf 120958896832669)) (lf 16175079629) (lf 3178785) (lf 9150485882748046737466)) (node (node (lf 24741830492172) (lf 855766396733440022) (lf 24741830492172) (lf 24741830492172)) (lf 15101305045) (lf 105565196386356) (lf 136353133035596)) (node (node (lf 12416639157) (lf 999890383721447462) (lf 12416639157) (lf 12416639157)) (lf 66528037642341) (lf 1671244) (lf 138003608223756))) (node (node (node (lf 46732801122323) (lf 7231799291609604079624) (lf 46732801122323) (lf 46732801122323)) (lf 1630279) (lf 1153058410315284696) (lf 9150485879449511854132)) (node (node (lf 12953329821) (lf 4966268940) (lf 12953329821) (lf 12953329821)) (lf 46734747664404) (lf 3227975) (lf 7822338327135587500096)) (node (node (lf 4228243495) (lf 101165807435802) (lf 4228243495) (lf 4228243495)) (lf 53332622901280) (lf 119858981978166) (lf 9150666041026793046100)) (node (node (lf 1531963) (lf 999917870841004074) (lf 1531963) (lf 1531963)) (lf 137454927306978) (lf 1785946) (lf 137999447048224))) (node (node (node (lf 10805747849) (lf 7010510420318724866056) (lf 10805747849) (lf 10805747849)) (lf 48933166948361) (lf 1941693) (lf 9150639001836842729524)) (node (node (lf 10846928735012479320070) (lf 104465953177612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8120967257) (lf 16643981319) (lf 8855392028460266979400)) (node (node (lf 3959857203) (lf 891817184522125338) (lf 3959857203) (lf 3959857203)) (lf 1876069) (lf 128655343566906) (lf 136354475212896)) (node (node (lf 12953559197) (lf 130854232637544) (lf 12953559197) (lf 12953559197)) (lf 132507192090855) (lf 131957099724906) (lf 1130534359494672422)))) (node (node (node (node (lf 73735) (lf 1130534361105285182) (lf 73735) (lf 73735)) (node (lf 35738289045536) (lf 999907975236239430) (lf 35738289045536) (lf 35738289045536)) (lf 64877763379250) (lf 8043618180232095678508)) (node (node (lf 10404369013426501156891) (lf 855758702970912776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 5167988748) (lf 3211535) (lf 123157516910646)) (node (node (lf 32438747488291) (lf 828750302298767380) (lf 32438747488291) (lf 32438747488291)) (lf 52232909840411) (lf 102266124582956) (lf 8855392030659290234956)) (node (node (lf 65425170161703) (lf 101166210433062) (lf 65425170161703) (lf 65425170161703)) (lf 131407143297191) (lf 126457259802696) (lf 137997836435464))) (node (node (node (lf 253969) (lf 999873890375270408) (lf 253969) (lf 253969)) (lf 46734412161093) (lf 8121147447) (lf 9150620983040286703660)) (node (node (lf 2214846487) (lf 855765297221763084) (lf 2214846487) (lf 2214846487)) (lf 16107798728) (lf 3227943) (lf 8412670162993851039802)) (node (node (lf 1062952877965025444) (lf 792716001010860054) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14832803997) (lf 119858847760436) (lf 9150593983432754987092)) (node (node (lf 1515703) (lf 96761989693482) (lf 1515703) (lf 1515703)) (lf 13282196226605860028488) (lf 126458065109076) (lf 1130534358420930582))) (node (node (node (lf 12147990677) (lf 8781325793804024987656) (lf 12147990677) (lf 12147990677)) (lf 15436677319) (lf 1153058410180837560) (lf 8043735278220454035508)) (node (node (lf 123158188531868) (lf 882793492458504204) (lf 123158188531868) (lf 123158188531868)) (lf 9003002018649834406036) (lf 3244363) (lf 123158187999296)) (node (node (lf 62126769446957) (lf 87965896540186) (lf 62126769446957) (lf 62126769446957)) (lf 15101321377) (lf 128655075131446) (lf 8855464095949909688410)) (node (node (lf 34088820293658) (lf 972881985465417790) (lf 34088820293658) (lf 34088820293658)) (lf 15906726061) (lf 131956428636256) (lf 1130525562998865952))) (node (node (node (lf 14564139157) (lf 7969741112153366380552) (lf 14564139157) (lf 14564139157)) (lf 13490512069) (lf 17249018081) (lf 105565330604086)) (node (node (lf 15503646887) (lf 882809985133166604) (lf 15503646887) (lf 15503646887)) (lf 66526426865737) (lf 102265050841116) (lf 9150593976835685220424)) (node (node (lf 12282405043) (lf 999917870841004058) (lf 12282405043) (lf 12282405043)) (lf 55531914428452) (lf 109964048269376) (lf 8855491123045232099428)) (node (node (lf 7084401006900703232156) (lf 7969885257028256448574) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16108085478) (lf 1966192) (lf 16844931114)))) (node (node (node (node (lf 1122313) (lf 16845176906) (lf 1122313) (lf 1122313)) (node (lf 106115691389105) (lf 972886378143219782) (lf 106115691389105) (lf 106115691389105)) (lf 2023603) (lf 112161729380396)) (node (node (lf 18143888236557) (lf 8191237149027105013768) (lf 18143888236557) (lf 18143888236557)) (lf 129757137707204) (lf 3326223) (lf 126456051843126)) (node (node (lf 10994736874783114616866) (lf 720657309206052884) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1126021967399051474) (lf 119858310889516) (lf 8486529206778466173004)) (node (node (lf 105015642841255) (lf 7305766428382346068006) (lf 105015642841255) (lf 105015642841255)) (lf 1108012517094375590) (lf 1638472) (lf 1130525561388253192))) (node (node (node (lf 2214731789) (lf 6124985639985762959368) (lf 2214731789) (lf 2214731789)) (lf 125907840344261) (lf 16712130791) (lf 136350985551916)) (node (node (lf 4228112411) (lf 1071938082556772364) (lf 4228112411) (lf 4228112411)) (lf 696403) (lf 3195179) (lf 9150593969139103825978)) (node (node (lf 1062952877965025444) (lf 7305766419586253045782) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 6510338139) (lf 128654940913716) (lf 8855464092651374805076)) (node (node (lf 12953526453) (lf 882809985133166634) (lf 12953526453) (lf 12953526453)) (lf 58830516477995) (lf 1736788) (lf 138000520839194))) (node (node (node (lf 10256632915856606773254) (lf 855758700152045576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1646665) (lf 2105595) (lf 116560312827956)) (node (node (lf 29140078338053) (lf 972867685371379724) (lf 29140078338053) (lf 29140078338053)) (lf 6376071191) (lf 3318163) (lf 136352327729216)) (node (node (lf 11216124835161333678096) (lf 855775192826560538) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 9445746397716005191840) (lf 105565599039546) (lf 8855491117547673960538)) (node (node (lf 137451571470514) (lf 999907981276201030) (lf 137451571470514) (lf 137451571470514)) (lf 15906676941) (lf 136354743648356) (lf 1130507971080994852))) (node (node (node (lf 14564139145) (lf 855758700152176648) (lf 14564139145) (lf 14564139145)) (lf 14564270277) (lf 17248821441) (lf 7822338321638029361206)) (node (node (lf 11208532105) (lf 6979928076) (lf 11208532105) (lf 11208532105)) (lf 15101272277) (lf 116558702215196) (lf 8855464086054305038408)) (node (node (lf 3557179428) (lf 828753601907441700) (lf 3557179428) (lf 3557179428)) (lf 1099008066820260004) (lf 123158187999296) (lf 131956697071716)) (node (node (lf 35738356211759) (lf 104460584566846) (lf 35738356211759) (lf 35738356211759)) (lf 7584202856) (lf 9150485866255372320796) (lf 1130507971886301232)))) (node (node (node (node (lf 1188989884648439812) (lf 666607512983797768) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7121298999747529801888) (lf 999917871512141912) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1859763) (lf 9150539918246993887276)) (node (node (lf 121506840682645) (lf 8191246156226359771144) (lf 121506840682645) (lf 121506840682645)) (lf 6375989319) (lf 3162395) (lf 8043645209526441345082)) (node (node (lf 24741897609229) (lf 8781442893991406600212) (lf 24741897609229) (lf 24741897609229)) (lf 15101305051) (lf 131952938975276) (lf 8855473095452583051340)) (node (node (lf 9076653869361651925142) (lf 8191246172719034187814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 57731273498697) (lf 126457528238156) (lf 16844668940))) (node (node (node (lf 3288604689) (lf 6124994647185017716744) (lf 3288604689) (lf 3288604689)) (lf 116561924391109) (lf 66528373178456) (lf 100067638165556)) (node (node (lf 6375858207) (lf 12348243980) (lf 6375858207) (lf 6375858207)) (lf 48933972369477) (lf 3277119) (lf 126456320278586)) (node (node (lf 7449485359) (lf 891795194558070806) (lf 7449485359) (lf 7449485359)) (lf 1835231) (lf 105565330604086) (lf 9150621005030519259220)) (node (node (lf 1581241) (lf 104460584468522) (lf 1581241) (lf 1581241)) (lf 58830449360938) (lf 1053962166686400519) (lf 16844931098))) (node (node (node (lf 10805764233) (lf 720650709988802568) (lf 10805764233) (lf 10805764233)) (lf 57730333745223) (lf 2105581) (lf 8634085131775761973300)) (node (node (lf 15369412773) (lf 4966400012) (lf 15369412773) (lf 15369412773)) (lf 6510288981) (lf 3252619) (lf 9150503904843137646664)) (node (node (lf 16174817457) (lf 118759604551706) (lf 16174817457) (lf 16174817457)) (lf 7181492323) (lf 119859250413626) (lf 9150612004428334268512)) (node (node (lf 12685107373) (lf 999917876880851032) (lf 12685107373) (lf 12685107373)) (lf 1957999) (lf 131956831289446) (lf 1130507971215212582))) (node (node (node (lf 972878684649324680) (lf 828759097586614280) (lf 972878684649324680) (lf 972878684649324680)) (lf 58829979623499) (lf 3318163) (lf 8265096208204882935862)) (node (node (lf 11879620745) (lf 81366679240724) (lf 11879620745) (lf 11879620745)) (lf 136904298930377) (lf 126454307012636) (lf 9150620998433449492552)) (node (node (lf 103915996881045) (lf 7969786163542802956324) (lf 103915996881045) (lf 103915996881045)) (lf 1892455) (lf 131954281152576) (lf 131956831289446)) (node (node (lf 105565935583414) (lf 8781650082664010203198) (lf 105565935583414) (lf 105565935583414)) (lf 16175194289) (lf 9150593952646429409308) (lf 1130534360165761072))))) (node (node (node (node (node (lf 872488965) (lf 138001460576318) (lf 872488965) (lf 872488965)) (node (lf 35738356162593) (lf 972885278631592004) (lf 35738356162593) (lf 35738356162593)) (lf 811091) (lf 8264961094718503436332)) (node (node (lf 50031738707987) (lf 7305766411889671651336) (lf 50031738707987) (lf 50031738707987)) (lf 1679437) (lf 3178765) (lf 119858981978166)) (node (node (lf 101166882275464) (lf 81368826724372) (lf 101166882275464) (lf 101166882275464)) (lf 1794139) (lf 98967589650476) (lf 136352864600136)) (node (node (lf 1499191) (lf 1071947978161602598) (lf 1499191) (lf 1499191)) (lf 65428391780391) (lf 119860189937736) (lf 136355548954736))) (node (node (node (lf 42334217805837) (lf 74769609359368) (lf 42334217805837) (lf 42334217805837)) (lf 9445602263833815416992) (lf 2007221) (lf 123156845821996)) (node (node (lf 120958896808084) (lf 972852293282758664) (lf 120958896808084) (lf 120958896808084)) (lf 16175079625) (lf 3244321) (lf 109963645616186)) (node (node (lf 26391299260428) (lf 999881586956779542) (lf 26391299260428) (lf 26391299260428)) (lf 15101305037) (lf 109963242962996) (lf 8265123246295321624660)) (node (node (lf 12953526455) (lf 8781650069469870669862) (lf 12953526455) (lf 12953526455)) (lf 62129454227529) (lf 119860995244116) (lf 138004682096652))) (node (node (node (lf 29139004465157) (lf 675614715862499336) (lf 29139004465157) (lf 29139004465157)) (lf 6912811079) (lf 1153058410315284664) (lf 109963242962996)) (node (node (lf 15100813469) (lf 87963749056524) (lf 15100813469) (lf 15100813469)) (lf 48384216432660) (lf 3293511) (lf 8412670166292385923136)) (node (node (lf 7449468967) (lf 855771894291628058) (lf 7449468967) (lf 7449468967)) (lf 6510329888) (lf 123157516910646) (lf 131955623329876)) (node (node (lf 34638576050203) (lf 855780693203468336) (lf 34638576050203) (lf 34638576050203)) (lf 16175177963) (lf 125359358771296) (lf 1130500274231050272))) (node (node (node (lf 12416458901) (lf 7231871349203642138632) (lf 12416458901) (lf 12416458901)) (lf 57729259970569) (lf 1810621) (lf 128654940913716)) (node (node (lf 10847144907794593103878) (lf 12348637196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8120901705) (lf 94568469331996) (lf 9150539933640156676168)) (node (node (lf 3557187619) (lf 104458571202586) (lf 3557187619) (lf 3557187619)) (lf 57731139018789) (lf 131953878499386) (lf 8855473108646722584676)) (node (node (lf 12685058221) (lf 7305793463174249873470) (lf 12685058221) (lf 12685058221)) (lf 131957436268774) (lf 136355146301546) (lf 138000520839210)))) (node (node (node (node (lf 188423) (lf 138001997447238) (lf 188423) (lf 188423)) (node (lf 4362469408) (lf 108858631077958) (lf 4362469408) (lf 4362469408)) (lf 2056439) (lf 8633913990591875072044)) (node (node (lf 10404369013426501148690) (lf 8781505937789120135176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 42336164282380) (lf 3244303) (lf 8486529194683838267446)) (node (node (lf 58827831894059) (lf 7010483405318030360596) (lf 58827831894059) (lf 58827831894059)) (lf 50033349713947) (lf 105564659515436) (lf 9150539935839179931724)) (node (node (lf 531458844581576742) (lf 101166210678822) (lf 531458844581576742) (lf 531458844581576742)) (lf 1108016365720846534) (lf 128656283091016) (lf 1130500272620437512))) (node (node (node (lf 385055) (lf 5534689829625983565832) (lf 385055) (lf 385055)) (lf 55530505183301) (lf 974951) (lf 9150638997438796218412)) (node (node (lf 4228128799) (lf 891794094777597964) (lf 4228128799) (lf 4228128799)) (lf 16107962572) (lf 3309863) (lf 9150539925943575281722)) (node (node (lf 129754184655012) (lf 855785094336987158) (lf 129754184655012) (lf 129754184655012)) (lf 14832738461) (lf 123157382692916) (lf 123159530176596)) (node (node (lf 16711622839) (lf 972874282441244714) (lf 16711622839) (lf 16711622839)) (lf 1925227) (lf 128657088397396) (lf 137999446966298))) (node (node (node (lf 14295474325) (lf 720650709317664776) (lf 14295474325) (lf 14295474325)) (lf 15436677319) (lf 2056427) (lf 8265096207105371308084)) (node (node (lf 2886000675) (lf 891800691847462924) (lf 2886000675) (lf 2886000675)) (lf 9003002017000365523092) (lf 3260747) (lf 125357211287616)) (node (node (lf 62125695672337) (lf 101166075904026) (lf 62125695672337) (lf 62125695672337)) (lf 15101304993) (lf 131953610063926) (lf 125358956118106)) (node (node (lf 32438948806682) (lf 1071961177267748926) (lf 32438948806682) (lf 32438948806682)) (lf 16175177957) (lf 136354475212896) (lf 1130534359092019232))) (node (node (node (lf 12416458889) (lf 8191102041038283653128) (lf 12416458889) (lf 12416458889)) (lf 119310502125765) (lf 17249018049) (lf 7822320307239519846454)) (node (node (lf 15436529831) (lf 999903577189629964) (lf 15436529831) (lf 15436529831)) (lf 66526963769417) (lf 105563585773596) (lf 123158724870216)) (node (node (lf 12550840499) (lf 972878685319921696) (lf 12550840499) (lf 12550840499)) (lf 57181383196708) (lf 112163071557696) (lf 9150639028225121796196)) (node (node (lf 1564735) (lf 8191246185913173721150) (lf 1564735) (lf 1564735)) (lf 16040935654) (lf 2031736) (lf 138003608223786)))) (node (node (node (node (lf 1188959098322862084) (lf 138004682096714) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 106115691389089) (lf 999907975907491910) (lf 106115691389089) (lf 106115691389089)) (lf 2056419) (lf 8265096202707324796972)) (node (node (lf 15944730714125) (lf 882780300735184904) (lf 15944730714125) (lf 15944730714125)) (lf 5302214727) (lf 3162391) (lf 128655075131446)) (node (node (lf 10994736881380318601250) (lf 8781370836397368541204) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 137453853442267) (lf 123156845821996) (lf 8855464088253328293964)) (node (node (lf 105015642841239) (lf 8191210143922015158310) (lf 105015642841239) (lf 105015642841239)) (lf 1108016365720617126) (lf 116561923440716) (lf 1130534357481406472))) (node (node (node (lf 3288473613) (lf 8191020976244990836744) (lf 3288473613) (lf 3288473613)) (lf 125908377215173) (lf 16712130743) (lf 7822239241346715402292)) (node (node (lf 6375596059) (lf 82465117093900) (lf 6375596059) (lf 6375596059)) (lf 6107603027) (lf 3244331) (lf 123157785346106)) (node (node (lf 3288719403) (lf 7969849206241004863510) (lf 3288719403) (lf 3288719403)) (lf 15034212570) (lf 131953475846196) (lf 9150611997831264501844)) (node (node (lf 1515701) (lf 891817184522125354) (lf 1515701) (lf 1515701)) (lf 60480320979018) (lf 123159932829786) (lf 16845832218))) (node (node (node (lf 1491095) (lf 882780298318921736) (lf 1491095) (lf 1491095)) (lf 48933166964805) (lf 2056429) (lf 8265123228703135580212)) (node (node (lf 55528894341157) (lf 96760244813836) (lf 55528894341157) (lf 55528894341157)) (lf 5973270551) (lf 3342697) (lf 8486421118188385828936)) (node (node (lf 12953460909) (lf 96760244813850) (lf 12953460909) (lf 12953460909)) (lf 1859683) (lf 109963645616186) (lf 128657491050586)) (node (node (lf 137451705688242) (lf 108864000032838) (lf 137451705688242) (lf 137451705688242)) (lf 15906676909) (lf 15301640199) (lf 1130534359360454692))) (node (node (node (lf 828750302433935496) (lf 891787497708011528) (lf 828750302433935496) (lf 828750302433935496)) (lf 14564270217) (lf 3187075) (lf 8486421108292781178934)) (node (node (lf 11879637129) (lf 999917870841004044) (lf 11879637129) (lf 11879637129)) (lf 136903762026697) (lf 119857237147676) (lf 9150611991234194735176)) (node (node (lf 3557179412) (lf 7010510435711887654948) (lf 3557179412) (lf 3557179412)) (lf 1099004218327990436) (lf 125357211287616) (lf 136354743648356)) (node (node (lf 11732412989545260630046) (lf 8191327250706466537534) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 62129789796400) (lf 9150539909450900865052) (lf 138000521052208)))) (node (node (node (node (lf 1646729) (lf 675614712372756488) (lf 1646729) (lf 1646729)) (node (lf 9445602264933595545776) (lf 1071978764487688286) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1728691) (lf 116559775957036)) (node (node (lf 103364831715476) (lf 891787499989942280) (lf 103364831715476) (lf 103364831715476)) (lf 7449862223) (lf 3195163) (lf 105565599039546)) (node (node (lf 26941055082509) (lf 7231979442191768993812) (lf 26941055082509) (lf 26941055082509)) (lf 14832853205) (lf 136350985551916) (lf 9150621000632472748108)) (node (node (lf 9076626847213796245654) (lf 91266445033510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66528037642343) (lf 128656551526476) (lf 138000520839180))) (node (node (node (lf 1812111379) (lf 675614713715015688) (lf 1812111379) (lf 1812111379)) (lf 125358017413317) (lf 8121139304) (lf 7822320306140008218676)) (node (node (lf 1318945) (lf 104457765601292) (lf 1318945) (lf 1318945)) (lf 48933972254741) (lf 3350935) (lf 128655343566906)) (node (node (lf 3154468903) (lf 8191327228716233981974) (lf 3154468903) (lf 3154468903)) (lf 1827034) (lf 109963377180726) (lf 126458065109076)) (node (node (lf 16711688377) (lf 1071961172301299754) (lf 16711688377) (lf 16711688377)) (lf 1126030764565946594) (lf 128657491050586) (lf 138003608223770))) (node (node (node (lf 12416458903) (lf 8191075019440519381000) (lf 12416458903) (lf 12416458903)) (lf 48933166964745) (lf 2105565) (lf 9150593965840568942644)) (node (node (lf 125906229502117) (lf 118753161723916) (lf 125906229502117) (lf 125906229502117)) (lf 5973385289) (lf 3187075) (lf 112163608428616)) (node (node (lf 131954281685164) (lf 122058139484186) (lf 131954281685164) (lf 131954281685164)) (lf 15504023779) (lf 123157785346106) (lf 125359358771296)) (node (node (lf 12685107357) (lf 118759604682840) (lf 12685107357) (lf 12685107357)) (lf 62129856929895) (lf 136354877866086) (lf 137999849963558))) (node (node (node (lf 972878685320429704) (lf 7010555456314998652936) (lf 972878685320429704) (lf 972878685320429704)) (lf 58829979639883) (lf 3178761) (lf 8412670160794827784246)) (node (node (lf 12416491657) (lf 101165002080276) (lf 12416491657) (lf 12416491657)) (lf 15101272265) (lf 128653330300956) (lf 8855491107652069310536)) (node (node (lf 9002857885867424759972) (lf 101166076215332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 61029942616135) (lf 136352327729216) (lf 136354877866086)) (node (node (lf 12886466746) (lf 1071961172301643838) (lf 12886466746) (lf 12886466746)) (lf 1153054011731837104) (lf 9150611967044938924060) (lf 138001461477438))))))
set_option maxRecDepth 524288 in
private def p16210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ea2074c2190fed02b6186808514c6113c1f583fd0fee116c22b84530f4604c408d850c810f046c25d40858106021c07480850f56114c5348809040607fc0c38205015a1f3410b8802810b113c1f7837d07d60ff43e1830d01d2021c041808508a61ea440387f7102a080c0ff803b030e081405687cb027a1f443f6880f026e0a7400040e981d229a44048483100529a60e387ee81d300342278453061a1f0c3eb820303fe061c0cc820507d60fbc1f883fd06fa1f7c3fb803b027203a23e1c1c70f85299e1be87e294c70c343f64a6188a2114c0e386b2892b125401846bf838e113c22986be8f531eac18687a894bf206c18688168faf202418688068f871fb418687ee8967131425987c28fab0ecc14246bf87661afa3e8c44f0fad0006130800d0001182e0e3869e8977081c0e3860a891700c40a8848b09be12ec3e887eb02321f5252ec2990f7928ce018820714c205520c6c18d031210323f1ca6701cd03a63f180e88fe30ecc3f547e3948205523d6c45108a61eb40f886b28fb3114436547d7871a0fba3e8c20702a90a7e14f8a5c8f5b114434347a7808202cc0e3818b011201543f884a089ab001401887a708f1124e24981130973135425c44c9897e13223d0c48d00611e6e0e380310f5a02221c2c3850185015602080548f2b071c08944a785720cd418940ad801a00e405680c300aa1fc4253475584321ed23a8c0310fae006231dc3fd07d516f60b2817689b308543db44c59466131426c844f0d2e06b43db44d9889e07c436981bd0f6d13160e6816b02ca114c3dc81ff089e1edc0d381b30c7507260e4822689671ecc1d987bc89130adc20644878f2a1e2a02ec45304060724243814b08b61064207845508a6067c0ff822700ba041a243c14b0f41120e2298193040511ee0b28174870f137c259429b870e0a6c3ce43e389ba12b21c3c11f02361f421c2c4a7028f137424140e581ca1e840a381c988a606f40e44147827a051a14dc1190f3507260d681fc827b114c20c840f042e067c10140e58f4204f407287de82a71384244415194c6054a072c00901ca04f41c08814829f061c532413d81ca1e84004813d0f620e043e0413d801204f43d081510766053c3e787e082a3002409e83b301ca0e1c1c28151061e10340e48a3282a311442278756829f1144227830d0ead04f63d987cf0fda1fbc186811588a21712072c00901ca04f43d087cf022a1f643f787b3053e1f3c3f780b70022053c01880370f39053e0088453091e11ec25680e9030e080a08ac7cf0012039409e87a1029e05441d981150f620a6c3f041158022033c3fe811509560f8627084b4853700243d080e5029e05441d98451089e105c207830d07221d420a8c7cf0f7a1f7c40980b7019e0a7c0a8803d00761f2c02e8792829f1f3c09e811b07c20fcc0a7829b0f7a1f7c40980b700221ff414f8a668537114422783b30f4a0a6c00884870b790a6e14d83b307c611ec25687fd0fc511de064822687c713641f143e18f9e04f423b829b07660f8426c847b095a13143f085e380221ff2262c45708aa0ffc228844f0bc61d543fe8487861a1ec223bc11b0f4500a60558095006200a424584df090d006e2478030800300c4245848f08ee11ec23f84c50002006a402c4dd09891ff606780e6828f116c22a84530832103c0cf822703f9039622982030f4200243ed87e7019e051c008818701ca12b423d848f0f3e297c20c840f0ffa00c401a87c7100a29a252fc29b0fed20163cf8451145e1fe414f8031006601743c747fd88a21ed405b80ab0ff228bc3e347cf88a20cfa3d0c8050f9e1ff410b87f30f42046c29047fd88b6115422987fd044e07fa3fec4530ff9201622987e90ffb0644101449b893600c23f8c4dd0931126e248849b00a91f9605980b70f55000600082488faf297c23f44a389b6128a0a8c1390022114c0188151091e081423d81fd095a061c07244af81660152254c4df0951002600487cf08a612bc0ff449f89c2127a3e7c45b08ae04c2260c4df09811eb624f87a789c2123210cc453043207fa004c8050fe2114c10b87cf0f4e1ff410a81fd030e064c0c887ad0fca003c067813f01f6040407287d70f2e12a4004803908ee11fc00b421788a6085c0ff47a78fe2148408d87a6892f125c26f847e94d306b40cf44af842a201223ec47d095d0ede1ad83b694cf12bc018847d0925299606780e482a30544531c03114c312ec52fc4df0915297614c881694b70fbc1ff4a59875610f2222c42105ee1112528c42714a1295e0a5820894ab0b942204a53856a0b0a528c16d0301293e210846b088d2936210846b0889292e21081b1089529260ef804d084205bc0dd8180948f10842224a4588460dcc23182ca94870b7c38ec2b505811c5e38b871d07320e9438f471d8e460e6c38e47178e321c5c1cf8714889b11b42264a418952137c25d41d588a607740ea4a3f88a6075224dc4db093528f60ed816f02fd28ee237844c947310d42254a3785fa113251ac421089928ce22784530d7d0d4e1a9834f08d11e563c9830d0f2928c621380dd06f528be1a6833a84e709cc1254a2d865e11a2515c27d06210eee13e83ba9453107c20981ad01da067a513c42d08812896220840502e9288e0a683fa93fb05ac0f881ca932f27f44f78389132d288619a82b90621) (ReplayFast.packedGroup 6 0x100c220448b83ba11a2243c42b0881120e16d804f044911e60a6812288b30b84220445781ba04e222ac165039d0bde17b8a4c843f055c10f445186b60ef2226c32f03ca0292225c321042d02f605e80b3089502f605e8925017625a205ec0b9016a02f4493444b816e02d449c44498452098412484830031111e1b183ea88330a6c16580cc882f06b402b43c587920c3a185c3ed06160faa1e1c1410f3500ee01d89ca878309dc15843bf882204b21d8c16d02710e161e5822286f7077c1b9437987fa057a1bbc34d01990dd6100837382e228fa18dc1eb06330f4c099431787da0fac18ac3630445005e0038095002d0c3e1b0822286170d8c1ca42cd878e088a097c16b039904ae0978465025507de0fb849705990c260b1817485a311ac51a4029806a00a2167c421146d0076006801c8033003400c424980260922075c01101d500e625f84d6800b138423c8004802f00e40068016859b010400784ae85971084226429f884228e214dc42114750a6621183748307109c0c14225884a0b32111c44f078508762288316842f114418c421588a20c520ebc42306e5074e211837a83a3108c1bb419188460de20c6c42505a1062621282ca830b10941674181889e0f020bfc44f0789055622783be829f109c0c04145884e061209cc42702fd04b62108446822b108422540f98842112207bc45303ad039622981d2815f114c0e840a188a20c6a04fc4351499021e2138a3c800300043c84017870a005a042c0a108ce027a037c06f012a024c458406f91a2025c48a403d844a118410e403b931a062c4984031897e134a016c4df093900260008009005a1e2c07c87b6805f0594206402d80120004018802f0012116c2288457005a00f401d80f901ea04b44008a2f038e114422987f310060c3430681190fa500ee0178451145e00ea01ec00900021e3407c87e8805f00bc004800100631e4407c87fe805f115422d802f0446114c04387f70f961fb4103860a805f00240008031001200040178145001203dc00087970d7e1e32018c0f70f2100be07b8792801300bc00480010f1601bc3db402f80121ef401687b9010a1ed422d845504461ebc25987b90f621314017827f042d00be08a803d015e0044519400981ca00243ff800100de1e42004c0e5005a201c01880090fea1f7420b840f08aa115c1ff8391005e202a018c7ff0fba1f3c0184115889e0852018c7c90156202414c80010f221fd401e8011027200c424784dd095a1fac08a80ff0915045609c8011089e0fc41f3837d0ff903a6187840c805f0fcc01740e78022039a072c02d01ca03a4000879300de2002074c7ed038e1fdc22d845504461f2c10384530d3d03960168451010e28bc08a80e5038e00b404280b508b6114422b844f08a604c40a780e9023600dc306850b0c1e0c3413f87e10062033c249414f80021144229848706161e22072c451145e00043c780e50ff104562288a2f000204543c6408788a20cfc043413b892200c2043c45508b600b4111845b08b2115c2298131014a04ec0e3814f02aa0c343e680870f49055622884530d3a1834103811b0f31053e22884530f8e1e7c3fc8095061a17c209dc4510fce1e743e287ef012a081c18685f2822b1fbc072c30d00de0392074c45b08ae04c422884530f3e1e94186860d053603fc072c45b0832103c22a819b043e0a7a02ac0110f4d00ee000848714c21e32017c3810ef900b6016814509661f3c01788070fae0454004402f896600bc35f818c805f071c3e7845108a6297c2ae402d80021e3408087e880030004072849900aa1ec43da8055007600b40178001089e114c24687b303fe080c1028187042a055201dc001007603962298203032201543db403b81ca00ec01c800100aa1d543d740e581ca114c00081ff00aa1ec409c84d90f69039624c800100aa1ef43d880e5053203a43df40e580aa000400684530062123c3d984dd095a053c101400180aa1ee42468055000203943e887ba81cb1264042805508a21ef43d8833f00aa1ecc06784c5076a1ed401d800d08a2113c22983b10f7e29743f1803101ca123c1f384dd07e212b40a88a65021610c40c486b306121032000c49900aa114422787b50f7a04ec1f7837d0f82000405783b1145e1eba24cc145091b01542594483898211fa1d8c0bd0f7d055600681548617046c306429f8f5a1f6210bc2070fb108561f883ea83ef003400b41c984521f5208ac451089e1fc42df405580aa04520a2c44f0c7504f626184e1099503a622981ff08a2116c22a8a2f039103960068a6680ab1f3c02a4085827605143ed405580aa204c0748809010a01540728453027a07fa074c08500aa206c35f87ee815b10cc20640098012203202ac085061a205c185829f016e003422987ed028606344038203030e03a4018848d091e124427084dd09b612d424c84ad097a015405640e9807200ec07487ca831b1fb42298117838e15aa056c14308a61f7c08b88070406061c05641178fbe033c0a180b7038e045c0fb83b1031902b60068a64810b02b44098085002a113c22983eb07fa1fe440c87ef042a02d43f288090906080c0cc8106842b04dc01d844f07de0df4006800110221f443f080cf0ffa1f8c256827f09ba12dc08b400180760a5c000415582aa2904532413d842a200a02ac19900aa)) (q (ReplayFast.packedGroup 6 0x564098448b88a6122a493c43714951c061d283a70e01249617d822492470bd41aa4921846a1fba48ec359095523f61af88fc92370d641cc83689233012448ac2b70589243e0ab88ca91fb10d41c7409b8092026a260c2b511f9108621084c0921b0ad424c407f80ae01fa485c42b14a924061188a428f6301243d848ff85c2121a47ec049093123ee02487b891f3101c16048e981a205ea468c04902ed233e118869c9197036c09a47ed80920b1a205c40b02ed18f6513863c8f7f0ba41758644878702d41e14795845e1fb2132c41d01ed0016008800484bf097c132408f816e023a359c39b0d651bee0a0879483930a5c0e44189864a062226bc1e909ad0c9e19387be8383070437d44d983d21362461c39909b90b3e23682ce892f0f2424b47e583ce1f92305c04d0c151ece22987b2917f070c51a48b9882603e245bc1c3025922b621a87d681d70d841e48298819f033c07548ab84661a72454c325044910be217842b0efd229e1d383a107561da237ec73d04661c7a378c399074e0e9437e469f8dee1a7c378489f8406080444dc1d9147d224e23581bb837604b2255c1630819039e25580e6912305341074005819e0012427c4cb030920ce1e787ee9063042c4fe42698752110a133c0c10691098e12e8263112109961328a0104d2280a132c26504cd097e12d826104be281a411c0d702f5178e09f85e283ef001c0fb4821913e095c44b481d9136224c12c88a684cf099c50a481b880a05da1cbc35f05310e4e1cb84110725206640c894b012e233a40cc0990126230a40bc35706d104f609e8282902b0adc160481380a601da408c80f1066207404a8830901f203c4118097109d203e04c8093104112062408018901b0f3c0eb41ab886e06ac3e04447872a111c1cb480b901626944ce837f134d202e4058a1707022862405c3830712287a054c1eb015120260b182b50159201e1af8394815f0774057480386c605fa400c03f012e022a3ffc1df1459023e186808e81d704fc07541f983b207e23fec02701351fe612982788fef08c43fac35b06d1100e20182c28c17069430547f3845e0ea41b447f188ca118c05247ef86be075a3f6c39d0fd70d641b447e9836e007c03e47e7886a1f023f1c7e301551f961eb80df02651f8e0ab80d902551f8606c81448df711bc17d80f8839b031404240ab8ad602ac0e68521019214140de84750df6020c18080f90fba25643efc10b0bd11bee0de86fa8fbb104421a87ca8df711d42e2831d0df51f6e218835d081902ae05581cd839a17ba3c9c11f11b10cde191821c81571e4c19b40178156005a3c9c1e5037a11bc10187928fa710d40964337837a1f4c19b87d912be171404185048fb3171419a85d08faf06f43e047d388de06f43c6812c8f8311bc096478d88261e2619e80a08df7085c2098459860203e20e6c5530f821e3402b81bd0f1214140b584590106073c45e8923023604740e6895b129e062c078895288b31e3422c87890a0a1eac2db80cb0f5606f402b82f50df60b9c3e985868fab032c113445988b216d23e9c01f00fd1f4606582208f7f0f141e587be88b310b422c47c784660da23c4c0c90a8e1f3c3c447af84660b023c6c7c70f1a1f3c3e385048f2309f4510478d8f221e341a087888f1b1e443c684f48f1305ac0f280c5014a02141918043009a05dc3c44791868213ac0f287cf0f22150c06280a5010a0c8c02187ae8f9f079419680c501491f1e3e387cd0a861eac2a284a78106129a3e6c2e5144d1f2e111817f078e0fb23e4c0270296048a3e3c2eb090d1f1606e82988f87243447f809511551f0628481bd00ae10b422082db05ca145c065807f05ce007c28847bf852a0a8412047a98f461afc0e387a883130bc40c447bd885a10fa3ddc0db0255056e0f1815b0f4d1ee60b181768193079406447b781ae11ea3d4c7a90d7d1ed61ad836a8f471e8c3da8095012e242a3dac7a31152024c46347b384060022064c329019202923d8c2eb091d1e26297852b0f1214b23d7c2c3056e15123d5c31f0f551eb61ad810b04fa0ef23d5c2bb042d1ea63d4818b11f2248404c88b68deb079c37a47a9928223ec04c88b88f4f0f4c09847a58216073a3d1c8bb1286026447e479f8aa607c42c0479d83e21502224c29708911bd606c81328d7f1bd435f890f012e232a37ac6f5128d1e6e07e8226884b109c21280528f330bac16147978b4e0bac2db4793818a08823c8c54305d6151a3c7c329018e02923c6c2eb144d1e2e02d806101091e261758755856e0b0a37dc95d11d202544b746f59202026445f46bf8126025445641cb8216072a359c3a9074a1bea34fc39f07460e6c37a469d86b60db231dc14d0411183e48d891d076624621c6c38d01dd022605980410111183619180a689030014240460b82da07a40a74291804e0a420fcc1f902e202ba054c32f015117ce1aa85f185fe0ab2285c3010595138615a82dd0585137e1ac840c89bb0d641b544db8372053a0dfc1bf053513660dd84d7809a053a269c22b0581132e20d81d6898b0f1c23444c188d611a225fca4708220a6225ec31f0576089225dc16f147d12de239815d07fd12d606e8108896708dc0c644af88e211a2256c41b047a075a24ec16d0305126617082c2892f0d840aa449386460852248c47302ba089a247c2c3091b) (ReplayFast.packedGroup 6 0x28e11886dc805300a41bd84790ebd00a61a1868b02de00a432e862502e21a22014c68b083e00a41968483076900a624483b500520d0c345817108ae028c30b86070c4210b415b8a1681470ae4051448980520d6c1a1868b02e205bc0b086390c9e10b422b84890cad0ed601483430d1605c453943438d16107c1a1832d09060ed21a1c3430d1605c40b78029076a0bac328868112b2186a1dac68b02e200a41a183b4888b08ac1454343891a0d0c196802906b61a2c0b88161083e28b4222448d80521a2c0b8816f05ca18f21a1c34300521a2c0b8816112b611161728444868700a4345817102de0b941a18636876f09f41db4479921600a2228c2a30c9511165138608868718f451383430c110ed65138696805300a41bd83b50eed10ce0de8490876b00a431a80290c8e1a2c0b8866912b21a6a0e0c47303810d0e06b882312a62892188c2eb144a20541b38442857f10041b542b981ae1a7415f817a83830f443ff40ad846608c436d4029815a00a41bd875e815b00a452481df06e6189c34689590cc1028e4ac867c80530dec01481f9014629241da874f0ee2198c34982b9066a058c3ed876b086a0d0c0e087388147028c01483b5015a0cb418840ad83f202b43ab8743066a0d0a056c35b088a10cc1a180ad0d0911161ad833508671a1c404872a814700a40ef8a490cce115c32d8a61057228ac325832f018a1c9c05143b58052199420987d686230704209848c81ab0b743d7402988ae0dec01480d50e9e1c6c3c8877081ab00a406a8a4908660c441da87910cce1e0c06b846b0612257c34b431183be192c18886148867292406a802908ae1d643ab86230cb61c4c23580d7061222ac34e86870e5608bc21b84450dd50c4e13e845081ab00a452480d5062618541dac7910c610c4e0ef83130f22199c06b830906e61a5a189c64b0623035c18483730cf5035622b8a4901aa188a13fc1b90229035632d80d706120352106c1c3022903563ab8687140610dc0d883a7022a0c0c3754029841a115c1bd8a4908a6077c19786ed050e1b3c33187750ee218ac2eb874f066a0ae4189831104fe00a41b986928053053421984ab061218ec10783b501aa07d40148478841b29240ef832f08ae1cbc10681ef01c912360278924841b114c0ef832f0dda0dcc246820d02c61964105420d8d3218240a686530419123633686cb091a1b4a397c1df014e1c9e021804f09c21952376c3d10841199619182168cbf0d6c1dc464d85ba1c72320c39d09b912361ad80ad82c60ae4056437b86f6115e0ef848c86f7115c21d837a88af115c3c2864d0cbe199a22bc4570eb6197c326865a88af115c3b2865f0c9a198222bc64108ae08d41ea81df1475115e2f7865f14be077c33284570ca9199632f82b70c9a192c5308a2a8c9b077c22bc16f0372115a324c0dd03a10dee1bd864783be12ea320c1df0c8212ec1bd464183be114c320832f14820ac2320c6410cbe292432546418cbe297c52486610c82191c50a86548c83193432486408cbf077c4c68a3f02c205dc0ba804301a20a6423180a687ef05341fb46378f9a18da32cca3702ed194e05f80a486870b741a14649845a290a246c323147e101620f821686f70dec202865914be23fc326440594be0dec20286530dda192432f82b70cca0cd4515440586f6297c202865505d61a2c0b8863c880b297c47f864e86f71bb41bd875b0f0a1d943c8872486f70dec393872f05d6123417582c10456110420284290ea60d7c51e472f94be1caa393ca5f11fe1c9a1bdc6ed0e5e29d4175837b144e29dc3c8869694ef0bac513867a94eb0dec1708a73944e1a32538c3cf072d29be1e781d294db06f4040472f94da1cbc52f87910e8529b652f87108e5f297c39747bf8eb61c9450a87068d17077c51f42e98d160ba4339464382c610b40c7463f8c7e191432f82e90ca518fe32187bf05de18fa321c64305da193a533c67d05da19c2376ca69089b031422646e18dc20b741728a668dc31b8417086ec8dc31cb417386e094d7092c1c94a6986f6077c10080e48ddb0b7c3764a6785c61b9a532c42d08521a52531c32d009e029a530c3350cb5297e027832d03be029a52ec45d0531295e079812c94ab0cb402782f90319293621c80ed06be0e42525c27d0515269e21589a694830f3c2104a3d9212074251dc98d03ad28e6125839492430f544904a37808602fc0514a3386060a7a1fcc14d07f11db606886ff86be0742379c6ff074a0eac37946ff8eda0ea437f443f885610fa517c3d503ad1a264ac8688923b0ae4219891c945b035c516484f809e213a516c179145a0db240dc81b08811c862148720945b08ac0218184944310541ca4a1f82e203da50cc22f06d1285e1ad84ab0c0d1b6611982310db11ffe22987fe942b08b41748814940f035c5124a0381ae1ed21bac37501c928061818a34837f0c0c0df49a785ce11024d2c1ef14ad2676060820e931b107451f496f8872067a4b4c46b12bf10dc4af426785d6099a4afc1af0259256e06b817492b3035c1844953857e1a72228c23308a20a3c08e88aa929f03441cb428d804e0a324a5c0270249251e0b18908922f10a422048cb82b2232a205c049081524260688174916b242448b80951169102e20582c4928708cc16349418092123a3d7c2b50f5d0ede1ee83b69263))) (q (q (ReplayFast.packedGroup 6 0x61c0cc80cf10cd00c6114829706fa015c01884b10992092412c8857061a2252010c67d04520a5c001837d0042022412a8067049102261838003011208fa033c4c708fa019a044c0570872064c0cc839306160a943ec888480cf015c018c1870332033c428830d10dd008611482970506133440283e30492095412e80570482061c0cc87ab019e21b417d85c280370df433e8839103e212c423830d053a02dc1148021028604dc426884100360a0c26684cf100a128c124880105a6095412c882f1092211416482408037212c4238839061a0ff400d86ed0b850086423822910720a74186881f00420a1414182870512006c3978844804302dc14e8013099e00c42518495100200d4169882f107601a4424401b886a211c40f82870512211411f824302e20bdc15740038cfa004c2f7877100ae1e843c980bd003620e440f883f1096211c186829d0452000c0e48285050621341d7828705121b744228275047d000e0a0830d038e134426780310972128c24a808f011a008400186fa80371dc43c880570f4202e41be801305b2228c416885b10f60a5c0e381410122130c402849f0036022401a809710be019c41b4091914608a414b824905ae095412c8091112a0bec12047a18f26210c16c888a8f2710d419e846d0696291a3c8c435025a1f0422e846108d60c5418b80e507261e0c07881310f2221d4447887f07e61c9a3c8c8730ad61604310c6210a411e0e084813302bd1dc621a81af0ebd1b4e3a186d2843f1d0c05581e302ae087c22e8130843f078c10f475f81da0e5420e819a8ea30774072474383b2039225dc1db09751c9e28e85e50216159a376c21d063a0c84157467d8dda19f42f7471b838e221a33ec85910ee226421a81c3025a117422f846d08d60c5418b833d114219f410e87268ddb1bb42f781c30e351cbe2d1824304fa1eac2e1471b90b221dc44c871b025a117422f846d08d60c5c19e821d1142060433e8727876616fa38dc7dd086e0fbc07788a1070221a2376c5df0386220236ec3eb013e0fba36dc0d909191b4e0ad80aa8d57032c21946a3818a29b2344c0db07ae0a62226c3d708990f961b183e48d071a8c34186888d4f0f540e943b183460ec2351c0990d111a864e48383131112262098488803300cc00c41a7834e03b408146998d2e267c507838914351a5e34b899b06fe268234bc38307022842049c697012e024c4664697918202644a4468b8d1622ba23cc4790a3d1a2e489809512091a26464809311791a0e04b89448d03175428f80d70a7119f644e830d113119ee3d5833e896f12dc1c1898306ce279a25bc97706ce264a073c3cf096d001600280e68ce306e406e866f0272119423083bf053119be20a841d14ba04b2336c0dd06be04e42328298857f0e9415f43e183c20f82334c1e101ba0f8201ec1a9018a00f20d0c1a114a10f860d083b082a70e241c089d6805708a414b8013016612543d0803107c2054c1418113010600aa332c00d0ea109b61658a3508d60ac210dc26d0495084e10d821308d1198613b834b055507de01981f6897b0be425e418f82d607c40c7465983c6243a1f2c3c707c912360f4848c868707841a1416f83b605ba22cc43708da06c422c449b801e126a229c4530051186e104811b11c9113606d839686770bd445442e986be1f1202ac3cf00aa07a406e81b70c11015617482a500a9070612f881c81232874509826111490156174832f079e015411c884e80ab0ba430d841b0896186c1af82e90382113404881ff06760c143708055035a276c4ae89dd061a171202ac33b00ae03bc3ec80548c370ba40e083cf089a0cbc14c864f01a2186c32c465d82f618f6163852a8c37034430d833b03fe18f40d68305139a26cc4ee89db12ba071c186855c8c7b289c2a9461b8c7e11ec30d41c185d2108c0e08a6885d30f3c17481eb119518c61af843901da28e216fc2df0e9112be11e81d285d30ba425782aa895715e41d1856c80fb015c03e407380e601c408242e9879e18c411e883305d20aac2388a5a85d30f3c11e81d301f603c40ae81d70822107418785d7079e08f40e980fb01fa034425682e90652031c10b84ab05b601fa174c2e909560cf424944ab8956289431e462788720e52174c63f06120ba2187c423079e114c187802885d3189c17446598d8611ec33446378c6e1b52257c04f018e0212229c45303be12ba1f2c3e502a9195e1e782988ca726a43c989788ca319444d788e3023a25f2328c6510232047c46f465191aa046c4bd464f867a0872255c4ab0e9220543ad405593ee24fc4d1896d00aa27120b7c16f029d048608581208c97042c22a461b8c361a8c17686aa8c370bac30d46478e921efc3b244ab89561c92313ca6705de189a31cc41b042d184630886348c6f1b0c0f8869a8c630d841e782228c57042c09246278cde19c417586728c4b0b1c3a4462183e2042c34b461b85de1a8230bc10b0d4d18463c2810b0d85182614c841d0271181e53284408baf07fc0cd44af865212ba255c707045a1d22246c04d0289122620f819a85d30ba43414483814a01a40534457854e115a17ec029018e0bf4014447985c20b9c308445785c20b9c37143b5885a1a621bdc39d0ef50d0e0d98490857f0afc21e40a38466028a0b8c43502e10bf60ef8329014905c623682fd148d) (ReplayFast.packedGroup 6 0xe7c2988527124214ca093c0030b820e942dc4117864a0bc42594111800615841d28566821f19a400d410d80060ea41cd858c8113000c01dc5ed074a176201cc00309fa0e6c27d403381822532012c15901c1005632780a108c6106c11140038bde000c1298003002a092a010c0d902bd005621a83030419004e2958529128614c2006c0491161001e18e8217083e227c0104003801a000c2f780b702da068c21b895f124e02240ce846100b62942001c00d097615ac006801b0026000c00a80070afe00942bc401b89761f8a003c01301de003425d8003002a08140fd8007004a15440b581f1025206dc2a88431001a12ec10281fb002603bc02b8003002a0414083803b01a2037406c814b0baa147c1ac80e90b861034159812706da112c00d4025897607ec07781b9020a041c3cf80d90252057c235812d0fba019c19f83ef0d3200944cb830d00ea1452003c00d097608140fd801301de000c00a85df0a9606e40f88105020e001c06c851902be042c23585db0fba04b2009c00d0976000c00a837d0bde02dc0dc8435002604b4076845d08c211ac18a878301b217a42b582010f3e001c0858520800f236c0038033137211244db4019800e0eb400c803909090036001800d0bdd02f60f181d9015500a60de80c903ca031424887f1014a117c1138157015600a418b8180801b070c05b8581017a02dc02b8015001a10d4087400d816e02f4100810d001a00540778107020a0344088811702b203841e283ef004a04a4310856a825325941c18954822f02f405b810d002a03bc083810501a2044400683ed02be04a40c081170ace11ec29b4111822214ca05ec00d016e005421b895f035e25a404480bd0ebe117423083170f0606042f685e1022f0e6429d856b0bd217640b280db0f4a1482006c0b7001a1602088c3090a95043e08a812d06020bec22f846109060334409400d816e070c006810d817a080407b80e5082a033e230812c817b022450f400d838602dc0ff800d086e25a4493875f0bda0c0c2f080b987421652006c56b001a015c2a981f11396272449789b111ca098414b82290166010401980070902043433240b783561f5c0108415113d022621b812d03fe11841b94013886a293c22340038026000c2f7895f12d2117422f846d01120aba046c7df0ad502261588235052901d62ae810b0b7d0096012838106fe2612012c9c30706261a009c003002602e42f7401380060094009807507ae196434480db02021074208813303aa1184096808c80eb03f4080807502be0f3c14c841d08220224527808d83f603bc2a8857f0ad2177c0f886a08113080407b4075843e08440558a3f0cde17ba012c0250402227c20a87d70bdd00c640c868a805700c42a8402580060f14044808d017a13942a885e70afe033c03a80570ad202dc0f8885510ea20ac444887f1086043c0858111006e0a5c11480b3008200ac09d84d504fa128c012808a80eb03943a8807508ca147c1cb80f310e620a408d887c819f000c2bf85510bbe03bc0678569097603dc0728539083a11944a38298819f02dc0f8838310c902f6001808d002602e61e288fd07d60f3c2358090816f21dc38d885881230d7c21a839514ae0e5a046c5ef011a02442a980b70f76148205bc3c5106217a2048c56b01ee039420a841d08ca118409680ff053102362c080898e8602ac1eb81e3026100c61848538804306f410f40038006008401885ee80eb03dc1328a20806300c423581c3003e04b451a8071082a10d43ee830100c601ac17d889f01ee03bc1f782410da601d404480fd011a17841ce84b7011f14fc2ab81f10ad90236042854909f61ea42b0408982060ffc07083d9055501d623581c3146a01ac096841509b6060c23280fd07fd019e209878d007f0c7410b4031807e10d4018403f807e04b423683c1041900fe03a820c804317bc4b48437004200c62f085ed07321762010c0ed088d006e14485a28007000c2f0801b0bb20e642f789690bd9006e00180138cfa006c01880ef10c6214400983ef0f96107444f886501ee045a009c0ef10d60a5c412885110c6004c010887106fe177c2ed818102fe11741e683cb083a291c28c859d113e00fc01380230786219201fc851007e010441a805b1079006e2088415113e006c3e585e88037015c07783af07de006c010803187061782010c863076621c200dc0ef1112211c43586970316152a001c0030036105421c889e8037000c033844700360e3c20e80208037019c2238031067e006c001867d062e0fac1e68021032a0804044820280cf000c033841d113e25a42f7406780620cfc00d80030cfa0e5403381950402080c0ad8089897622b434080e105b22182033c3950042000a018c00300ce00c4050406780060cf418e82170063104c20d841f072a0086076889e80370df433e801b0042207c423833f060e1eac19e831d042e104c20d838f006221141208243054e0c9c1f5403184520a5c12c8289027a0922010c00300ae0cf419f8199063a18e4313401b8006006c4298879107e21ec18680308037006c001802100ae064c4414021800600c4010827d00ae10e40c981990726189c1858363149e179a018c0570872064c0cc83930c4e0c2c20d80a1149e170a010c67d04520a5c001837d004200c414184cd100a0f8c124825900ae)) (q (ReplayFast.packedGroup 6 0x144c06985168083057401ac013000e12ec0018089078a1f9401a815f016a07ec02b80c3075602cc087813d00460104288413d808215b2011c10b029a008c3ce89aa821f12ec020855681670f142c78041803e06dc25a4023821626b44ab892d11ae26ac13d80b30082008c0f981f10935030e2be85670a9e1794418851c816b1f940af83c509760694305809d0b421404393851d004e236204ec1a502da000c1cf809d016a030c0a6810f021626a2087c4bb0cda158a061c7e50cda146205ac3c50cda176a04ec66d0af100d608780888027004c01a808b800e049c1ea80dd0291004e0618013016a16e201ac44b0642106c32783850279004e1e880c3000e000c151858707460ba42dd4007800e010c01a809d00a61fc40a38323014a085c0ef841b0026022a09ec2170836104c00182a104960fac1c7859507460eac2ee408b8006022c09e85bd05c2156a09ec2e10a55022e001813d0a6e18f41d2822b03ae14c2009c053066e004c12582a7067900b604580028027014c19187f1042e106c1118003018602940f5816503ae05c4070804303be004c209838f0c9e0d0401681790a0e16f4286417987fa19420b8c0a503d6000c21d811308ae0a9c23c817107520bb42d541718a4e162c15c858482cb014c191821708361fc4021822b048608f414c80d10cba058e15381128027030c00181d7021a0a9c08980130b7a242c2af410d800604342c583a30ba5051e00380430a5a23a42968007008605ec003809d00a600d43f881470293000c09385c1072e0e7c2dd4147813a14b401a800700a61fc4021831b0a2a035c2dc8423078a114c0a3409d800e010c00187ab0a5a02742dc83a90736161c2dd801f02ee058c0bd854501a206b40768104813b1eac00380430a5a0274474801d879e1eac0018a7103a616ec11b801c813b1eac00181270b820eac1cf85870b760be411b835f148a075c37f841f08ca034451f817902ca157201ac0070086000c0348059006a027402987ab0a5a049c2e083ab073e161c2dd823706be29143dc8a290a89027600380430006031c04e804f0292085c1598003121612642d44035800e010c0018035018e0274027864f02931e5c24785a6806b001c0218053084a1eac04d852d006a056c1e980cd08e20c9424581478b7a157201ac4f70b3202fc3fe8514800f001c01a80030f56039409dc48702270b8417285a881cb0c741a6821c81a70bac1a440c386420a9432740b580060ea415185868137000c0a082a30b720ea42c34035800e02fc01a85b7013616dc3ec834481370b940014035800e14b401a80030856110417382a70b0d012e0688a24806b02fc00181270b820eac1cf85870b7624841af85990d12145401285a7006a13dc06385b70f2e0d2201ac0270135009608b82ae800f001c2e2401d8746161a003c007003a14ec0428003004a00d427e8045122d011e0ac87ba808b1eac17084f4806b000c1e287ab006a16bc2d6817f0746245c341858505b606b400f805700f100d62608002804b000c1e2808514e2034401280030f5613fc2d787b11282026417682a70b1d009604287ab008a05fc0248683035a0c242a1401d810a1eac00180350f56001c00187a3004a14ec02480470b560ea41cd85850b5a007c025880f0ae2007423f8683070e12a40d685e30a8610b418489590c8607d40c780d30225012e0ad843302ba03840d380bc804b000c01287ab121a14aa012c0070f56000c48685ab0f720ea41cd85430b0a16b40d680ed003e041c0128104805b17642e882ff02e1001e04487ab010a0f1400385370bca14042d887a300de01241d980e4800f0f143d5808500060e7c00383e909fa176c2d685330f4601bc1d980491169001e00183ab078a0d7c01680070aca163c0258689018607bc28d863b0af5001e3d5800307560214016804500de1e8c1e283b3016a001c0a3813b0ae1051e1e287ab0186161409dc04901cb0fac45a40c3837a007c490808105fe0aba003c5230a4a226c0fc841f000e1e2205ac003010a0d7c02287a300de0ecc34480030f560fe4045c8ff0a25012e07280f708ce1012022c7ab006b23fc27a402d86be000c1d583c50f56021412c84ff09d2138c27a84f102ca1a2400f892109ce13cc08581cb08aa02d40bb804b008a022c25084a3005a051c252801d10ba21e4413827b006a04ec061814907f109661af87a304b205943d183c50f561a24132810b11a216ba132c7ab11a2144a12cc3c50a6a1a24085850684a708dc37f41938a3a1c9c0c985a082830f540a041af835e0f942bd424980060f141f28531073614ca114c7ab09ea23fc001421f842213bc0ec87a284230784106c1a10035076625d855503b20f143f2857b0216143a0ecc4bb0aaa07240d781d907ca042c2bd41e389de15ec2b9856f038e15520ecc3430a1d07261e986f4838f042c0c941af800615dc1cd857883330f940c441958ab2042c2cf4193804e237445d827d010615920c5c52d09d214a429a827d00dd05c600183a90b29026600185cb078a0f942e3839b0b9101be0378171129a02644624189800617841cd85d882ff05c43d183c5076622d40bd80d114e20fba0b8c06f120d055e11b84cb0311050e23182af02830cac11c82948223010c0ef817702ca05ec2b1894f022104f640d80028253000c29b83a50756) (ReplayFast.packedGroup 6 0x27f41ee853f01da29aa011c0030bb20ea40068023004a07242934025804a008c00683d3126200340ad800703ce07ac0ee824909d2148c29a82a301060a9c294852f019a09f40194025801a056c1e980030bb20ea4003856d035e05643d382a308c215bc1db83fe804700340ac87a702560774068802188f615aa006c003001a00ea00ec1050042041a009c0cd0102105c03c400d800e000c1e28013003a00bc14380230b62179428e82b704fa00340c987270a0223740168537004a047c4d6815f039a032402187990b9900b6026860b039a030a012c01d00460f14009802f000e179413e800d08f6159a006c51d0b6212ec17e853700a61404013800c804700bc1e2801d0026000c1cf8025005a057c0118a1f03de148431d85808047001c1e2828709760bf40118003073e00f42d6854b11f613f2011c5070a4a0534011403d84020dd407b846502c224241cb402d8976226c0fc8743082a10740f783eb0aa614ec2f0864301c60e42012c00700060074017802504fa0e7c0098045005a02ac0d48049029600f40858121077a03441ab844503a100f601e85188093000c1cf83ab0092042c2888519003e03b4083402d8006004c00e802f004a01140af8049021600b2024c00704fa0eec1f989ac808b23fc2ad403d878a02ac1f58a4c804b0f140128007002616bc001803d04560b8440a403d878a0d7c32487ef0dfe14d423280d1061211ec2a683730ac900be1e28003005e17942cf8025075624842c7402f807a16841ea80450b2208d40178295145e159c233898c808b004c2d8800700060e8c17685dd102a0d7c1158a2e805f00f400185a107aa001c00985b1056e248411a85dd146210a41ae802f00e900f600e8013000e000c1d5839f008a01242d2803d011212ec0fc889b00ea00a420e8a2f046a01bc2c640898aae24842b1403d80060eac1cf808b01a2001c0e2810b015604840a583f307720d5c2048a2f0396073c11a81ef010600f4278404980060eac00e8045073e057c044814d0092043c085812113fa0344045809d0a81022e1ea86a7072e08d42c6404580060e7c1d580450a3102262b78579124215b2024c0030026012447f85968093000c0038075041e02fc1cf83ab00260f54024832f010a04440524049878a014c03783e90b5a13f4024860e80df0d7c0378921145e1614115891880eb04a4294406f89e2248427940458c2a248428840358a3213f429985630106192a00ec3c500060f5c02280db072e074c1158235004a00742d0839f0b39009600185e5073e176a00eca4b000d004e00e8025002605041e28007006a15bc287857b0ada09f411b8a55051a13ba01ac141055e032c23a83250cf617ca012c01302820f140038003075600d42be81bd004a1f3c28040258bca168413e851d004e239a009c141003a004c12a82ac803b05041eb804502ae0aba009c01d009e010c102801302820f14003815f004a14dc2d085e50a3a140413e802711c2237408c817a804b000c003839f004a141c288851902f608dc3b6402582820f140a6802302ee05ec2de863b02c203440f780f70aae094c2b140238a6a14a4274827d004e238200ec025008a00740118085017e01bc448859080df269c0014023804a011400180230a020eac2784045800600d42c8839f089a163201ac00307460eac22685dc8047001c012800302820f1400e89a70b220534011402585f2045c0a184b28047160c2c7820f04fa02fc037401d8282000c28e83ab004a1442009c141078a001c18384bb0fca014410880b502be07ec02b801d004600d402280130c2a1424273827d03e2020c4b3404583c6143a01ac1e9065a029a011c4bb0006159c1d5810e803b0f1400185e5075602ca009c10b004616842a7827d03e226e2003c0070976004c3d580510aba08442b9801d0116049c2e083c50fca02d42df851502be07ec02b8022803b001c25d80130f560144001809b0b3200d428a81b7003a16e41d4839b0b0e16ec17c801f07ca1fa403a80570c1603b427b87c9020d0076009800701ba007201ac1c9000d004e00380350392004a020c04d014d004e29080410006001c0098035013202240a580d30b0206dc001813d024a0114013808c808b12ec02284f509da13fc513812109d6034409141258976165c2cf8559032a04844fe80d10a82048e24e80431219023625d813d011a048a069c003000e004c25d8035013202240a5859909ee009c09e8075024502660f4804d0c161e3c30685450f2e289a044c0410b0214842828035011201040098007097604f404c831d03fe08742d28027011a236c46b820706ee231a04cc0130b32009c00384bb0aba00d409e807513fa04942a280d102c9022600380030112034404c84f7008a139c513865109d606940a3849c813302240688035000e12ec02080d3029215d404c855f021627f42a38165834a194a0a4c007006a0104001808901a2034c0668149018215c410f82eb0ca201b40a3c06b0211034e001851301a6143a044c04100060224289850f09ce034e13385168113001c00980350082033425d800301a6051c044814982260d220a3c22909ed04f61e2819881a7166c04c855f09f2009c3154089818215bc0ec894a8083004c0038035000606d40f0801b042211cc30580430082089c05f80cb011214143fe85a48113)))) (q (q (q (ReplayFast.packedGroup 6 0x3ce0798a38825708e41544023856204ac383812b05be04ac0da80cb0e921814011804314a504ae0f081b5025611d422c830100de03f40a4416980ca1e6a0b3c23111f20da20b2c4350375058e153805481bf03740db801f0212037c0af415b8e761c2c3ca86e28073065c02b4037806e00e20abc9f1111a096c4f54153846208bc3544151834610e4076816d0192066a0a5c14b07f50536001843e826b04d43ba4149836e032c03f40df83ce037a0a3c6ad0cfe1ccc30c88310d8d050e02884bc817708b405d413f944e1a3a09ec0dd076104de47b88a5127e07dc4b6413587361df2097c8fb0c8904ae23a87d482531a7407141278466246a092c6e701461bda06fc0df07ae1822091c1b503c211d43e8412188ea079423b411f883e22a208cc41f0309030e0618938822f07ac1ec8134822301340b7410f818624da086c07513fd042e0f08051041903de528801a81d327fc4fa83b31379039e36083a70d49038e379876f0e021e02069c5d50b4608cc2d940c9897607fa061c0c305b20b544f640c393de0b5c4fb40bd83ce1f8205dc6d70e1208c438a40b1941227041d98a04802302c405d8928801f003c008892a816b27940a9898e8167118c11140ad8efe1e1c1cc877681570b4c16a893481170ea404540a58d7e140a04ec46708ca18e40c84083864a020a01ec1b10079026e0db86da80bb000c10c805d0ff502660778106811b106403f408b887a10043f94089886a0e5c0798806810b0c0c003408385e60892040c43506be0e5c52b8a3880f30c040e182ca80eb1dfc3c383df0f0901be09c841501f1018607883fe809f0d643e34029879200a2025c231058d012605686e5045e1c32016c02d114e01241d483a30ecd0126453877306ca229c1bd4045889e131201ec303086e045201dc1e701b20ec201cc1370236054201ac3df07420fd2019c45f08ba0a52017c1e1034100b634f86b30de21c12014c3610321009600188b280471a0c3e140218da21af40f8869480271a4c36781f10d75003637e876880171a1435881f10d91001e23588be800b0c0419c4003800a0034009800301ba29c40114003800a0034001843b00260154005800700420a1c0a082a5005220cc11580250c7e01bc17682ef0b5100a60038003000a003421d805502820a941e783c507de00a4016814b07fe117c14a822b0dc20092016c003005a0e8c278899d0b1100b627e899d0b91008600980210047000c2f083a30b290086011800300160014006843b0026015402388330456008401e850709d20a44294402194e20344010853a8047004c00286310006002c002800d0876004c02a8047000e0f3c1e283ef0046052c014820903de287c2ca83a3006a176a014c4ab0005008e1ff84710555004e001800b001a001402383cf078a001c18382a3003e00a40d68023005e00b417e8053054e004c08980cd03a6012c0c5402f800a00341518047000e007c0148023035a0f3c06e848d146212741158043122a144c2cb829109e900b600581ff000e0c1c0068005003e00a401181ad0546000c1e783c5005a0094115880d1066074c20e841101a206743fc878b00b60184512818a805b007c002800d0006008c0b14029800e003400f80050006008c15380290226181a014c8330456044c012c8150b69008e11b82f910661fe2009c2a704ea0334040400b801a00141e783c50846001c183847301ce002c3d980bd00521aac23483ef10660a4c15582370661002e006800501ce05740de83c507de03b421c810704e6201a002c00d000617641d4839b00460014005850f0a2214640de815d003e041c08480ed00360382005c023001605cc07085d901ae001400183a90736004c2bc856d003e00940d689590a79009608280ed061214f2009c023001605cc07085d901ae000c1d4800d037a0574084801f021a069c184853e8017001400185d907520034005810d0ada149c108801b036a0d0c0ae80ed00ca041a005c0050046003400f800b01c214940de815d0211002e002800d000617641cd84bb036e002c2bc81af005a155429e816b0f3e072a005c1b7003e000c2ec839b001a084400d834302ba0a8c021804d017e041c07680390ffa1672002c003001a17640118007004a0014009800b0a26141c18882a70a2d002e0028013004a000c003800d0bb2002c12485350a560c4c228400b82c6281a002c023004a03840018007001a17641d4839b021a144429383e512b2035c2c7853f02ea05ec34e81ad01da059c0b4800b12ea25e44bf813f05020012009c023004a03840018007001a17641cd82a3005e004c28c850709ce18541f2851b04fa00cc0bd88d3012e2542019c0070046003400185d9073614641f2851b04fa0d9c1454013800e00342ec8023004a00bc15180e100260924294853509d2009c13e828f06ce234a009c2f9003e081406b817b00860a9c009402f80061764011832d009e029c04281df018e242c29785170f6e157a012c4bb004a15aa016c16d005d009601281b70976000c10280230bb20034003813d005a07ec019835b00761424216816b03e204bc07489ca80771eb408589fd05461502019c51b0a9a07c430d89fc805f03b421c85d6805b05b4012801f036e062407684390336269408340258976000c01185d90752003408685110aae0f942c7810b0cbe) (ReplayFast.packedGroup 6 0x11431b811b010e23b401180d100fd008e08d81391302058402789b5023a1fdc3174017800a00e400b801d0b2a1ddc39c82ed0c0d005e00a8595000a007411d8001078e00e40fe801701460344011808787520e7408d8086815b009c47640a382721074111408791da1c7c31680270c0100e60008005054e0054002801d00020f94022823b00721652022c14d0c6e03e201cc015029a18dc002801d03fa046c00189ea8003001400a8001010e053401c867101ba18dc09c81610bce15a40e5851e8073001400080870072142c00a814d00ea18d402280978f0e0fdc36a4087803a0c9a01cc0050a1600540008087029a001431b82a1007203e2045c0030bce0fac0744039803a053431b85950072034404589010e81022e3da88cf074e1d1a01cc1450272010c0b0804f04620b14203836901c6039c0e58038810f0d8c1c24001800a007400a81fd0002037c33880dd02721074076814d0c6e048c11e86fe800300042ec407f8f6a0dbc36c815a80030004002801d055a0b3c03f80d1008a008e1b7836b09ba100420486fd087a008c09d407f855a007c000816a80470af4119802309be1bf43de867680471c8437e84310cf1006e31b82ed001500060118005003a00540fe842700360a7c0a683db0c6e021c00f800106a601fa043c14d0c6e07f42ca823b023623b404380d102520dba043c145027226040218161009e26d4162811d080e00e41b440238be2001200ec2f50045006e00280870046005400d801f048609e4401838d0039006e002808700460a7c2ca823b01a6034400a81fd0116051c00d815305da028c1b788ed123e258c1d380968037034400d84070116010c05682ed01460b12056c685015a0dbc3de811a81a70054043829f0b2a00140118363028a04e4021841f0216034c0a982ed01460ad416241538d0a054c056c3a90159054e3de8748828f18dc1d482ed02771ef434240d3847616540fe80d30c6e046c4f4402380a2008a043c363000a0c0417f859505ea0b6c04380d10117022c00d811b080e0dbc16080ad874e1d12043c00506020bfc2ca82f505b6051409c8043083e042c069811b0c49001600a80ad026e19c40a9808d027605c41688a4f07a20b6c2078415086a108426d81390642010c0688005010e294c0a3408783fa021c047816f0e0626ec30b861282e304dc04682b0829f01ac0b5408d803e0c0c046413b826e053c09b867102761be400a81370ce204ec00982a9149e105426d806b086a02b411d81fd04a205b60018156827704dc15482db027603440a980ad02da1c0c36f88ab0dd105b65278435082a136c02180d1010f1904043873f04620db20b5c0ef0209005e00b808e82a704dc0a982b102cf293c20882cc82a704dc5198303022a28d4003841108ba05a20a7c007055104ee09b8139082a293c15440f98d721a443b7816b01f104de0a685ee826b0afc1da843c824701d41f381218c2226fa08fc22d04621c6208dc22f04621c3a085c0b3042d03e635c81cb0c51013e027861c81db0f2411140d38116048452c84030e71022e1d4808b02ce1c42056c01503fa01440a7841f082a053405680a58c6e0292056c2fb044a117c07c40a5819a029204bc0970c05019606e8064808b01140564087880e0d64161873e80d3106c3e54059937a271c08d88f0809f1d040e586ae802f004c010801706b20da43ca823102a619d40f886c480930f9c0a6863700ea273a011c11f029d006e1b583a700920db200bc021073a004a00ac1b3002a008c17f8123003e032c150808701ba06fc08582050006090c0b8801701a60b842da40158006006c0f081b314a20164089801501da06ac09d810b0cd201a403a804e82270c84327404f87ea013a076c00301d901a609a849080b307840d9801b14a2008c0d581870216007c19c813b00f605b4248806900b2044c09b416d8006006c0d5813b00f60ce400a81b301da0f9c03a89e281db06ac0b681e103662944085843901da067c089805b13bd04ee085813a826b01a408989de808b04d41cf83a50ed50056085802303c206cc213801b0c1605cc15184730922011405f8331002a0ccc1a385d082e7006c0d5810b02e6000c0b88113822616cc16e85ce82e707840d9801b14a20ec40b6806900b605d407880ed044e052622e80f682431cd43aa874c809f1c8c3b9877b009e1d12062c2330e89024e19a875280f71d9419a875a807318a41d3863280630dbc2ea402f8382097c1318148804b00c4408825b012600940178095120500be488825b1225008e01c8173036600e4011802f024203f4246402f804605ec02681b3004600bc062805700f5021e1f08087040500e6011817908de00e20bcc179004605ec23a803882f7042c1824179804601343514039818a013401c40238216008a0bbc17707020e0c4ec417793160dfc4c84175833e25bc20887ca82d30fb40aa40f787da0602032c3cf0c11008e01181e1036a05d403281b508e607840b480f6802f25cc4b588f3002e225a0bac02302ea06d40f086ab068601a420c86e1000605c20bac1b508e607840a78415112600e4065830502e900e60da81e100720882032c14500ca12420baca5100f905ce0da81e105361f04035841509b505c60d989de820703bc0814023829a008a0b7c6eb066a1bba01cc14f007201da0a4c25f1041)) (q (ReplayFast.packedGroup 6 0x16047824700410006000801502a20012000c0010ce200340028437001e0144025895f048200ca007c001000a10dc0dc80cf14a1000625d80010022010c0078023029a0034016801b002600740898a53002d00b6152800c8023003c006802307a200140d18a5100920042007c051000a068c24e800d001e08ac0688141029a000c0184029848e1c1a011c005029a008c03a803b002a000c04b851e804700341e580f6803b17dc27085fc802f1ca4253872c80271abc27086b4801f0cac0518a50801b0034000c1b70c160002006c4bb036e00340078001086e012a007c023036e00040a6800f0086004c233831f063a04f41d880d10072011400184dc8027003c021814d001a008c3d5801701a203740098036802f053401181b700021eac00683b108ca005c32782a70051005e31c8298801f003401181b700020534528849d08ce034406e8143001e0074009c2a70c9d003e0db802300d200040268a50801b06dc000800d086e008c22c812d08be193a006c14d004606dc000804f00c208ec00b800d0006179c1f780b0801b05340db80010046013c030800f01a200341e3818107ba000c2c985df0baa10bc123807e801f004c02181b70002008c02780610762119c007802c802705340db80010046013c030801514a21274230846701a200340318013042e0324244406380022944233800e80c3037409e823d0139013e3d58022805b05340db8001002e00dc01680d107621ddc232881702d1008e0db8001004610dc02581b70002008c4b484590551005e00b8124803b00743bb4023829a06dc000803b009e008a01bc0370eed013e0db8001026e25a421b8149025900360168031001a13743bb404d88ce085a022c73d0e3e03543b040398e6e13843ae4037806e00341ac836b001a1c5c1cc80c4806f0db42038359058a1cf200ec01d001a230c3c0872311561d12014c5b30bbe168c2ea81270bd5008e2f385030ad2147c2d181c70b8500761b6869d06b21de200dc2a30dc1004e23283ef00c10046233829505460902007c639059900160db80018002001400a81e903ce02340ed801d00021194002801f001e026400a81e706f20602007c00103d2076c00a81e70026001404683e500390016009800108ca0134008800501ba0a94257400580260044285804d002a00040ed81fd03ce07a42ca804f00460a9411d8045002a00040ed80130022142c2ca81e903ce013400d82a50476013c0fe802304a20fc401b80fd01ea001401c802913ce09744f4400584760b6c03880630cc2003c002808700521c642ff80ad0c5100de08183fd08ca0602011c00103b60054009804d0022142c0f3804f07ca0a940a6859503fa005c11d86111369006e000801503b607f4009804d0022142c2ca804f0496006c0b640118002004c0118a4f082a01ec0c1803708c20594232808301fa296a007c9fb0022003a041c00100f6005404140378026059c011400f93e226f447889c7001e00dc4fd407b80021184011816500260b440be814e809f01ec2ca4023802a00040ed804d009e0aac0fe814d0226008a027c14d0c6d01160a68045002e021c045404d8026013404d82a5009d026e17d82d0810707a402b80cd00ed013e0008051002a076c0fe81e9029a0292026c01300a201240008467047e01440c682f50555012606e8657083a060a014c017009e0e8c05d401b854a08ea009c013000207a404680150002076c0fe801b0092006c000846501ed006e00a800103ce076c00d801d829a18d40a687850d861b54418869a802716540148001003a037402682b1002a076c230824d0482004c51a80150002076c00e804d049a0374014824105620c04009c0d103fa004c016803993e227ac0ab825713f2018c1a5893b05b227ea014c01d01ba00040be804d0562076c2308015005200e417988b9010500e61f3814d03fa00e2014c2b1000200740be804d00d20cea00ec2b1003a000423083011469007602680150002076c0fe801d009203ac120804d014e01440c1401d809a005400081db03fa079c00e814d07ce01d431b8120803b026c026800103b60054014802d014e060c126801c814f0004232841d02d100760fe8043003a27ac4f8815704ae01ac4fc40a388ca0a52026c2b1009a04da04dc00108ce014408c81828037000423283148027004c31b801b075204d203dc6370026006c13440398c6e00e2020c05700ed0006000878f008101362368164808300040888001002a0134020846308be06040a6807b1402000c0fe85e70c6e03a203dc00100820534197832314c6191c03d82a8812727fc4f98261111d022e3f587f50ef101fe1ac838a80b30e041bf899480530374014404d80020164026807b949e105426c404d8002135c026841d014e02cc1f5406f8d6e1b340f8868c80b30054000809b029a18dc0fe801506f218d40018058806f0a7401b400189760002032c0930ec5013e1d183a90e6100161d183a9027d000600080d9000a0194027806e80cb000406c80bd000a053c06c8165009f1174099404b860609fa01cc02d0219008e18286e1067201ec4fb401d8026002c00d804a800b00540fe800101b200140a683190c6e022a00bc11b023e1cda002c001079a1bd2000c0050002142c0328001000a0a9400a8005003a000401c82a70b2a08ec0fe8017029a) (ReplayFast.packedGroup 5 0x94002830f00a60102008c88b04c227ea003c46b079e0ffc003801104ee00a40094011800e0044138821b10660932008c3cf08d602440e1846b0022041a00ac8ef111600644fd4013878a0fba007c0590025003607883fd006d000e001802f0dd5000e00a80030eb600ac006874f001e1d6400b8753006a0f143ab401783861f9c22686cb1446188a006c0030eb600e400b800d0e5500e63a980030eb6070c00a800d0e560bec12a8247049e274a015c0030eb6070c015874f074e0e743ac80330ea500ae001875b03860054007875907421d4c3e9801706be1174395802b03ad003e0e1800f149e1cac20882b509a62032001c0030886005616d82e70eb6070c16582e30e950036006803b01a200e401786eb0462000432d80d70c4605640e1800700f2042416d82ab002a1fb42fd402f805e00e201dc039001a00044b4865b06121a1a006c039005e003401d402f805e00ee000865a801b1d643758231074e0dbc06880d70c4600f401d87130fee00343ab403d881617ea01dc3a70296045a017c03d0d0e1ee4021802e807305343ad402f83860c0c00f807c805b0f3c24b8452801b0f34006401b88da006a006ca1906ae0032014c43508d604b40148a7080570ad42694025886a11ac096809f079e20cc044826f0101006e237806e80130a9c00483cf054a00fc15d84ac8023257c0774009879e00240eb82a500360bd4015400980360c0415380550012006c036805b054e0d7c127833f000627844eb82d91265002600d82f5054a0a9c11e830105b60044004835f049e000c2218593004a140a00dc3cf0036075c1528471067e00241aa832500570a9c11e401b867e11c4004835506520a9419283cf054e12bc008841106be0dc4523824f005e006c00081ad029a19cc373812f0be9006e001801b09e10046153833f054a0024238801114de08f4192892280230f1406d82a501fe142c0b1814d0021006e4b0802d12e100261a780090036108c22d83cf042607bc05f820b0b010046001851f0a06179c2d180110b8500261e7842306a60174004401b818e032c00d8001008e287c0f6401b8072053400d80d1000200aa01cc351000d006e1e7847100360c0425f401b878a053453880e5069a0d4415382a50eb61e14392827d04a2006c50689d114160b5402f893c8013108c1e78471069e002201bc177016900ce23587d28013002423440238046043a018c307067100b604a88ea80530d7c21a80f2802f070c00b4027849e00ba011c0ab0185007614a82a8803700a43bf401785f60a7a00ac07100d602a2009c9f107122662008c02704fa23d2007c1c3013500361fa83dd02a9))) (q (q (ReplayFast.packedGroup 4 0x4da020c2cb026d00fe14f8136807b0c0c09b403b860204da01cca35026d00de01286c8806b00940fe402f804a057a016c115026d00ae01286ce80530bec09b4027838604da012c0b7026d008e09b803304a2275a00cc01701720062010c95f08d61164158400980121c7200ec237025500661358594802f091c2ca40038646000a008c7f9002100561ce8594800f001c2ca401387b2045c0ac801c8023009c2ca400f842a000a006c1fd004601bc0108335101500261188594800f0b8c1a44005800a002419e4005810a001c2358005001a03ec033812c801b001c0068969004a03bc0e18104801b11ac07e8101077e195a002c46b004a09440028007038622dc208865701fa27544b48025038605ac0038009004a0194128800c800b0f3c0038969004a03bc2358013002201cc042800708d603ec09684130142001c07e8969004a03bc0ae8047087600241b283f1002a07f4002800e802b001c023801102ba00242118379005a0332009c4bf01f628d2008c00702ba25a410081c30021003e122800e80230024000800702ba25a4122846b025a104432b80fd01360214209802501de011c21d836507e2004c02b807700a6124c007c01506f2024c0078065002100560b780148027001c235812d0822011c000815d12d2195c07e809b010a) (ReplayFast.packedGroup 3 0x2c19e800e801700fc00e800b04360042005c00b0036011c01f803908ba00b4208822307ce1184099800d01e204c2006c0410062011401f80570019007600f8042803701140168415001602bc0ea80348017011c017801b0002002c070401b8082011c084801f0561002e01c8461005a105451f803908ba00b420881d70082011c00e802d082200e422e81d70456011401f8047078a0f9c012801b0c9a002a012c035000200e422e802d08220a6406889cf1362272c1d9866708f60c243354021804204da006c025001900160028136806700cc09b401b803604da023c2d1026d002e012800a808b249c09b404384da)) (q (ReplayFast.packedGroup 2 0x17e4011800b05b61d1c4618019123a0344154822b0006004a00dc00f00361762000c00f00160b6c00086630052002432a4011801600f4008800b05b61dac01480090e7d007600582db005600f40148009006d006e00582db001100460078033001a0ac2007c03d0015003601d800b805a104c01c845f0082) (q (ReplayFast.packedGroup 1 0x82000c00f0002003400282b08003002c014800f00160b6c000869300121a12000c00d001e004400b801d0002174400d8739002a256430f80070182) (ReplayFast.packedGroup 0 0x9c000800b007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16210 : (runProg 6 (evenMask 217) (s16210,get4 s16210 0) p16210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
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
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h104 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u43 := (R (R (R u69 (R Z4620 u63 63) 69) u107 107) u127 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16210 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6548 u28 28) u101 101),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z7799,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R u57 Z2939 57),Z5049⟩,⟨⟨(R u76 Z598 76),(R Z6841 u28 28),(R u76 Z598 76),(R u76 Z598 76)⟩,Z1888,Z3352,Z5469⟩,⟨⟨(R u84 Z1013 84),(R Z7059 u77 77),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u76 Z2287 76),(R u69 Z4112 69),Z5703⟩,⟨⟨Z1337,Z7531,Z1337,Z1337⟩,Z2620,(R (R u69 (R Z4468 u63 63) 69) u127 127),Z5869⟩⟩,⟨⟨⟨Z261,(R (R Z6715 u70 70) u77 77),Z261,Z261⟩,Z1655,(R u126 (R u121 Z2992 121) 126),Z5285⟩,⟨⟨(R (R Z700 u70 70) u77 77),Z6868,(R (R Z700 u70 70) u77 77),(R (R Z700 u70 70) u77 77)⟩,(R u104 Z2067 104),Z3445,Z5522⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7173 u77 77),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u126 Z2382 126),(R (R u69 (R Z4252 u63 63) 69) u127 127),(R (R Z5746 u63 63) u127 127)⟩,⟨⟨Z1421,(R Z7622 u101 101),Z1421,Z1421⟩,Z2672,(R u69 Z4544 69),(R (R Z6064 u28 28) u70 70)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6753,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1762 u66 66) u97 97),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5355⟩,⟨⟨Z774,(R (R Z6924 u70 70) u77 77),Z774,Z774⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3642,Z5584⟩,⟨⟨(R u7 Z1143 7),(R Z7294 u77 77),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2454,(R u69 Z4328 69),Z5784⟩,⟨⟨(R u76 Z1439 76),(R (R Z7665 u85 85) u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2769 u85 85) u101 101),(R u69 Z4640 69),(R (R Z6288 u77 77) u116 116)⟩⟩,⟨⟨⟨(R u76 Z579 76),Z6803,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1828,(R u126 Z3203 126),(R (R Z5402 u63 63) u127 127)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R (R Z6986 u70 70) u101 101),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,(R u43 Z2245 43),Z3868,Z5665⟩,⟨⟨Z1235,(R (R (R Z7360 u28 28) u77 77) u116 116),Z1235,Z1235⟩,(R u121 Z2538 121),(R u69 Z4400 69),Z5845⟩,⟨⟨(R u126 Z1539 126),(R (R Z7766 u28 28) u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2848,(R (R u69 (R Z4708 u63 63) 69) u127 127),Z6440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6592,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7817 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2946 57),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R Z620 u5 5),(R Z6850 u101 101),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1931,Z3373,Z5490⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z7067 u77 77),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2306,(R u69 Z4196 69),Z5712⟩,⟨⟨Z1352,(R Z7588 u28 28),Z1352,Z1352⟩,Z2632,(R u69 Z4488 69),(R Z5956 u70 70)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z6721 u28 28) u70 70),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u1 Z1672 1),(R u57 Z3020 57),Z5301⟩,⟨⟨(R Z704 u70 70),(R (R Z6889 u70 70) u85 85),(R Z704 u70 70),(R Z704 u70 70)⟩,(R u104 (R Z2077 u103 103) 104),Z3498,Z5532⟩,⟨⟨Z1115,(R Z7200 u116 116),Z1115,Z1115⟩,(R u126 Z2390 126),(R u69 Z4272 69),Z5766⟩,⟨⟨(R u76 Z1426 76),(R (R Z7633 u28 28) u85 85),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2680,(R u69 Z4564 69),(R Z6212 u101 101)⟩⟩,⟨⟨⟨Z459,Z6760,Z459,Z459⟩,Z1788,Z3120,Z5371⟩,⟨⟨Z800,(R (R Z6936 u28 28) u70 70),Z800,Z800⟩,Z2177,Z3651,(R (R Z5616 u63 63) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R Z7299 u77 77),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R u69 Z4348 69),(R (R Z5788 u63 63) u127 127)⟩,⟨⟨Z1464,(R Z7734 u28 28),Z1464,Z1464⟩,(R u126 Z2803 126),(R u69 Z4656 69),Z6316⟩⟩,⟨⟨⟨(R u76 Z585 76),Z6811,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1838,(R u126 Z3210 126),(R (R Z5417 u63 63) u127 127)⟩,⟨⟨(R Z942 u20 20),(R (R Z6997 u28 28) u70 70),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2253,(R u69 Z4060 69),(R (R Z5671 u63 63) u127 127)⟩,⟨⟨(R u57 Z1245 57),(R Z7367 u77 77),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R u69 Z4416 69),Z5855⟩,⟨⟨(R u126 Z1545 126),Z7772,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2874 u87 87) u103 103),(R (R u69 (R Z4720 u63 63) 69) u127 127),(R (R Z6456 u28 28) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1634,(R Z7822 u101 101),Z1634,Z1634⟩,(R u121 Z2955 121),Z5248⟩,⟨⟨Z652,Z6856,Z652,Z652⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3386,Z5497⟩,⟨⟨Z1041,Z7074,Z1041,Z1041⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R u69 Z4208 69),(R (R Z5716 u63 63) u127 127)⟩,⟨⟨Z1372,(R Z7596 u28 28),Z1372,Z1372⟩,(R Z2661 u116 116),(R u69 Z4504 69),Z5996⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z6732 u77 77),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1726,(R u57 Z3033 57),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z6895 u70 70) u101 101),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u104 (R (R Z2081 u72 72) u103 103) 104),Z3506,(R (R Z5550 u63 63) u127 127)⟩,⟨⟨(R (R Z1126 u70 70) u85 85),(R (R Z7251 u28 28) u101 101),(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,Z2396,(R u69 Z4292 69),Z5774⟩,⟨⟨(R u76 Z1430 76),(R (R Z7643 u28 28) u85 85),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2732,(R u69 Z4580 69),(R Z6244 u77 77)⟩⟩,⟨⟨⟨(R u76 Z482 76),(R Z6766 u77 77),(R u76 Z482 76),(R u76 Z482 76)⟩,(R (R (R Z1816 u67 67) u103 103) u107 107),(R u126 (R u121 Z3156 121) 126),Z5378⟩,⟨⟨Z864,(R (R Z6940 u70 70) u101 101),Z864,Z864⟩,Z2188,Z3668,(R (R Z5646 u63 63) u127 127)⟩,⟨⟨(R Z1203 u20 20),(R (R Z7314 u77 77) u101 101),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u104 Z2498 104),(R u69 Z4364 69),Z5828⟩,⟨⟨(R Z1495 u85 85),(R (R Z7748 u28 28) u101 101),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u126 Z2812 126),(R (R u69 (R Z4672 u63 63) 69) u127 127),(R Z6356 u85 85)⟩⟩,⟨⟨⟨(R u76 Z590 76),Z6817,(R u76 Z590 76),(R u76 Z590 76)⟩,(R u104 Z1849 104),(R u126 Z3304 126),Z5447⟩,⟨⟨(R u84 Z997 84),(R (R Z7007 u70 70) u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2279,(R u69 Z4076 69),Z5693⟩,⟨⟨(R u121 Z1274 121),(R (R Z7451 u28 28) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2596,(R u69 Z4432 69),(R (R Z5859 u63 63) u127 127)⟩,⟨⟨Z1554,(R Z7780 u116 116),Z1554,Z1554⟩,Z2878,Z4971,(R Z6492 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u12 12),(R Z6704 u116 116),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1640,Z7831,Z1640,Z1640⟩,(R u121 Z2960 121),Z5271⟩,⟨⟨Z663,(R Z6863 u101 101),Z663,Z663⟩,(R u7 Z1992 7),Z3425,(R (R Z5507 u63 63) u127 127)⟩,⟨⟨Z1077,(R Z7107 u85 85),Z1077,Z1077⟩,(R (R Z2346 u77 77) u101 101),(R u69 Z4236 69),Z5741⟩,⟨⟨Z1384,(R Z7603 u116 116),Z1384,Z1384⟩,Z2667,(R u69 Z4524 69),(R Z6044 u70 70)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6748 u77 77),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1755,(R u121 Z3059 121),Z5320⟩,⟨⟨(R u7 Z722 7),(R (R Z6919 u70 70) u77 77),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u57 (R u43 Z2095 43) 57),Z3524,Z5575⟩,⟨⟨(R u7 Z1135 7),Z7262,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),(R u69 Z4308 69),(R (R Z5778 u63 63) u127 127)⟩,⟨⟨(R u84 Z1435 84),(R (R Z7654 u85 85) u101 101),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R u69 Z4628 69),(R Z6260 u77 77)⟩⟩,⟨⟨⟨(R u76 Z573 76),(R Z6772 u77 77),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1821,(R u126 Z3198 126),Z5395⟩,⟨⟨(R u84 Z901 84),(R (R (R Z6972 u28 28) u70 70) u85 85),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u43 Z2207 43),Z3821,Z5659⟩,⟨⟨(R u84 Z1221 84),(R (R (R Z7333 u28 28) u77 77) u85 85),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u57 Z2509 57),(R u69 Z4380 69),(R (R Z5836 u63 63) u127 127)⟩,⟨⟨(R u126 Z1530 126),(R Z7753 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2818 126),(R (R u69 (R Z4692 u63 63) 69) u127 127),(R Z6404 u85 85)⟩⟩,⟨⟨⟨(R u76 Z594 76),(R (R Z6823 u85 85) u101 101),(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z1868 u116 116),Z3319,Z5462⟩,⟨⟨(R u84 Z1004 84),(R Z7037 u77 77),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u76 Z2283 76),(R u69 Z4096 69),(R (R Z5697 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z7502 u28 28) u85 85),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2611,(R u69 Z4452 69),Z5864⟩,⟨⟨Z1580,(R Z7792 u116 116),Z1580,Z1580⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z5020 u63 63) u127 127),Z6524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6560 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z7801 u116 116),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u57 Z2940 57),Z5054⟩,⟨⟨Z609,(R (R Z6842 u28 28) u101 101),Z609,Z609⟩,(R Z1893 u5 5),Z3353,Z5471⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z7060 u77 77),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u76 Z2288 76),(R u69 Z4116 69),(R (R Z5704 u63 63) u127 127)⟩,⟨⟨Z1338,Z7532,Z1338,Z1338⟩,Z2623,(R u69 Z4472 69),(R (R Z5870 u63 63) u127 127)⟩⟩,⟨⟨⟨Z263,(R Z6716 u70 70),Z263,Z263⟩,Z1656,(R u126 (R u121 Z2996 121) 126),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R Z701 u77 77),(R Z6871 u101 101),(R Z701 u77 77),(R Z701 u77 77)⟩,(R u104 Z2068 104),Z3446,Z5525⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z7178 u28 28) u77 77),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u126 Z2384 126),(R u69 Z4260 69),Z5750⟩,⟨⟨(R u84 Z1422 84),Z7627,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2674,(R u69 Z4548 69),(R (R Z6080 u70 70) u101 101)⟩⟩,⟨⟨⟨Z440,Z6755,Z440,Z440⟩,(R (R Z1763 u66 66) u97 97),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5356⟩,⟨⟨(R Z779 u12 12),(R (R Z6925 u70 70) u77 77),(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3644,(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7295 u77 77) u85 85),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R u69 Z4332 69),(R (R Z5785 u63 63) u127 127)⟩,⟨⟨(R u84 (R u76 Z1440 76) 84),(R Z7672 u85 85),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R Z2770 u85 85) u101 101),(R u69 Z4644 69),(R Z6292 u77 77)⟩⟩,⟨⟨⟨(R u76 Z581 76),(R Z6806 u85 85),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1832,(R u126 Z3207 126),(R (R Z5407 u63 63) u127 127)⟩,⟨⟨Z917,(R Z6988 u70 70),Z917,Z917⟩,(R u43 Z2247 43),(R u69 Z3898 69),Z5668⟩,⟨⟨(R u57 Z1239 57),(R Z7362 u77 77),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2544 121),(R u69 Z4404 69),(R (R Z5846 u63 63) u127 127)⟩,⟨⟨(R u126 Z1541 126),(R Z7767 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2851 u63 63),Z4709,(R Z6444 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6596 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7819 u101 101),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2947 57),Z5222⟩,⟨⟨(R Z621 u5 5),Z6853,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3382,Z5492⟩,⟨⟨Z1032,(R Z7070 u85 85),Z1032,Z1032⟩,Z2308,Z4197,Z5713⟩,⟨⟨Z1358,(R Z7590 u28 28),Z1358,Z1358⟩,(R Z2634 u179 179),(R u69 Z4492 69),(R Z5968 u77 77)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z6722 u70 70),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1712,(R u57 (R u43 Z3021 43) 57),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z6891 u28 28) u70 70),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u104 (R (R Z2078 u72 72) u103 103) 104),Z3500,Z5544⟩,⟨⟨(R (R Z1123 u70 70) u85 85),(R Z7225 u116 116),(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,(R u126 Z2391 126),(R u69 Z4276 69),(R (R Z5767 u63 63) u127 127)⟩,⟨⟨Z1427,(R Z7634 u85 85),Z1427,Z1427⟩,Z2683,(R u69 Z4568 69),Z6224⟩⟩,⟨⟨⟨Z460,Z6761,Z460,Z460⟩,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R Z3121 u116 116),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R u76 Z803 76),(R Z6937 u70 70),(R u76 Z803 76),(R u76 Z803 76)⟩,Z2183,Z3663,(R (R Z5631 u63 63) u127 127)⟩,⟨⟨Z1182,(R Z7300 u77 77),Z1182,Z1182⟩,(R u104 Z2485 104),(R u69 Z4352 69),(R (R Z5822 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z7735 u28 28) u101 101),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 Z2806 126),(R u69 Z4660 69),(R Z6328 u101 101)⟩⟩,⟨⟨⟨(R u76 Z587 76),(R Z6812 u101 101),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R Z1839 u40 40) u164 164),(R u126 Z3301 126),Z5427⟩,⟨⟨Z943,(R (R (R Z6999 u28 28) u70 70) u116 116),Z943,Z943⟩,Z2254,(R u69 Z4064 69),(R (R Z5686 u63 63) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7375 u77 77) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R u69 (R Z4420 u63 63) 69) u127 127),(R (R Z5856 u63 63) u127 127)⟩,⟨⟨(R u126 Z1546 126),(R Z7774 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R u69 Z4724 69),(R Z6460 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6664 u101 101),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1635,Z7827,Z1635,Z1635⟩,(R u121 Z2956 121),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z653,Z6859,Z653,Z653⟩,(R u104 Z1961 104),Z3388,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R Z1044 u5 5),Z7075,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R u69 Z4216 69),(R (R Z5731 u63 63) u127 127)⟩,⟨⟨Z1373,Z7597,Z1373,Z1373⟩,(R Z2662 u116 116),(R u69 Z4508 69),(R Z6008 u101 101)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6733,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1729,(R u57 (R u43 Z3034 43) 57),Z5310⟩,⟨⟨(R u7 Z716 7),(R (R Z6899 u70 70) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2083,Z3517,(R (R Z5565 u63 63) u127 127)⟩,⟨⟨(R (R Z1127 u70 70) u85 85),(R (R Z7255 u28 28) u116 116),(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,Z2401,(R u69 Z4296 69),Z5775⟩,⟨⟨(R u84 Z1431 84),(R (R Z7648 u28 28) u85 85),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2735,(R u69 Z4584 69),(R (R Z6248 u77 77) u85 85)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z6767 u77 77) u85 85),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u126 (R u121 Z3157 121) 126),Z5380⟩,⟨⟨Z873,(R (R Z6953 u70 70) u101 101),Z873,Z873⟩,(R u43 Z2194 43),Z3670,(R (R Z5649 u63 63) u127 127)⟩,⟨⟨(R Z1205 u20 20),(R (R Z7322 u28 28) u77 77),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u104 Z2500 104),(R (R u69 (R Z4368 u63 63) 69) u127 127),(R (R Z5831 u63 63) u127 127)⟩,⟨⟨(R (R Z1497 u77 77) u85 85),(R Z7750 u28 28),(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,(R u126 Z2813 126),(R u69 Z4676 69),(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u76 Z591 76),(R (R Z6819 u28 28) u85 85),(R u76 Z591 76),(R u76 Z591 76)⟩,(R u104 Z1851 104),(R u126 Z3305 126),Z5452⟩,⟨⟨(R u84 Z998 84),(R (R Z7014 u70 70) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2280,(R u69 Z4080 69),Z5694⟩,⟨⟨Z1288,(R Z7466 u116 116),Z1288,Z1288⟩,(R Z2607 u116 116),(R u69 Z4440 69),Z5860⟩,⟨⟨Z1555,Z7781,Z1555,Z1555⟩,Z2885,Z4983,(R Z6496 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z6708,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1642,(R (R Z7842 u101 101) u116 116),Z1642,Z1642⟩,(R u121 Z2961 121),Z5273⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6865,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u7 Z1993 7),Z3427,(R (R Z5508 u63 63) u127 127)⟩,⟨⟨Z1079,(R Z7122 u101 101),Z1079,Z1079⟩,(R (R Z2347 u77 77) u101 101),(R u69 Z4240 69),(R (R Z5742 u63 63) u127 127)⟩,⟨⟨Z1389,(R Z7612 u101 101),Z1389,Z1389⟩,Z2668,(R u69 Z4528 69),(R Z6048 u70 70)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6749,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1759 u97 97),Z3071,Z5323⟩,⟨⟨(R u7 Z723 7),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2115 121),Z3545,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z7263 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R u69 (R Z4312 u63 63) 69) u127 127),Z5779⟩,⟨⟨(R u76 Z1436 76),(R Z7657 u85 85),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R u69 Z4632 69),(R Z6268 u77 77)⟩⟩,⟨⟨⟨(R u76 Z576 76),(R Z6776 u77 77),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1822,(R u126 Z3199 126),(R (R Z5396 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R (R Z6973 u70 70) u85 85),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2242,Z3823,Z5660⟩,⟨⟨Z1223,(R (R Z7343 u28 28) u77 77),Z1223,Z1223⟩,(R u57 Z2512 57),(R u69 Z4384 69),(R (R Z5837 u63 63) u127 127)⟩,⟨⟨(R u126 Z1533 126),(R (R Z7755 u28 28) u101 101),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2821,(R u69 Z4696 69),Z6408⟩⟩,⟨⟨⟨(R u76 Z595 76),(R Z6826 u85 85),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1874,Z3322,(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u84 Z1007 84),(R Z7055 u77 77),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u76 Z2284 76),(R u69 Z4100 69),Z5699⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7508 u85 85),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2612 u116 116),(R u69 Z4456 69),Z5866⟩,⟨⟨(R (R Z1600 u79 79) u87 87),(R Z7794 u116 116),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z5035 u63 63) u127 127),(R Z6528 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6568 u28 28),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1606,(R (R Z7806 u101 101) u116 116),Z1606,Z1606⟩,(R u57 Z2941 57),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z615,(R Z6845 u28 28),Z615,Z615⟩,(R Z1897 u5 5),Z3359,(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z7061 u77 77),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z2289 u107 107),(R (R u69 (R Z4120 u63 63) 69) u127 127),Z5705⟩,⟨⟨Z1340,(R Z7571 u85 85),Z1340,Z1340⟩,Z2626,(R u69 Z4476 69),(R (R Z5871 u63 63) u127 127)⟩⟩,⟨⟨⟨Z265,(R Z6718 u70 70),Z265,Z265⟩,Z1657,(R u126 (R u121 Z2997 121) 126),Z5294⟩,⟨⟨(R (R Z702 u70 70) u77 77),Z6878,(R (R Z702 u70 70) u77 77),(R (R Z702 u70 70) u77 77)⟩,(R u104 Z2070 104),Z3469,Z5530⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7179 u77 77),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u126 Z2386 126),(R u69 Z4264 69),(R (R Z5752 u63 63) u127 127)⟩,⟨⟨(R u76 Z1423 76),(R Z7630 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2677,(R (R u69 (R Z4552 u63 63) 69) u127 127),(R Z6092 u70 70)⟩⟩,⟨⟨⟨Z450,Z6756,Z450,Z450⟩,Z1765,(R Z3118 u116 116),Z5361⟩,⟨⟨(R u76 Z796 76),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3645,Z5598⟩,⟨⟨(R u7 Z1146 7),(R (R Z7297 u28 28) u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R u69 Z4340 69),Z5786⟩,⟨⟨Z1447,(R Z7682 u85 85),Z1447,Z1447⟩,(R (R Z2771 u85 85) u101 101),(R (R u69 (R Z4648 u63 63) 69) u127 127),(R Z6304 u85 85)⟩⟩,⟨⟨⟨(R u76 Z583 76),Z6809,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1833,(R u126 Z3208 126),Z5413⟩,⟨⟨(R Z938 u20 20),(R (R Z6992 u28 28) u70 70),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u43 Z2248 43),(R u69 Z3966 69),Z5669⟩,⟨⟨(R u57 Z1242 57),(R Z7363 u77 77),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2560,(R u69 Z4408 69),(R (R Z5852 u63 63) u127 127)⟩,⟨⟨(R u126 Z1542 126),(R (R Z7768 u28 28) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2852,(R u69 Z4712 69),Z6448⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6600,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7820 u101 101),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5227⟩,⟨⟨(R Z623 u5 5),(R Z6854 u116 116),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3384,(R (R Z5493 u63 63) u127 127)⟩,⟨⟨Z1034,(R Z7072 u28 28),Z1034,Z1034⟩,Z2310,(R u69 Z4200 69),Z5714⟩,⟨⟨Z1359,(R (R Z7591 u28 28) u101 101),Z1359,Z1359⟩,Z2658,(R u69 Z4496 69),(R Z5984 u85 85)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6728 u70 70),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1723,(R u57 Z3022 57),Z5305⟩,⟨⟨(R u7 Z710 7),(R Z6892 u70 70),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u104 (R (R Z2079 u72 72) u103 103) 104),Z3501,Z5545⟩,⟨⟨(R Z1124 u85 85),(R Z7227 u85 85),(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R u126 Z2393 126),(R u69 Z4284 69),Z5772⟩,⟨⟨(R u84 (R u76 Z1428 76) 84),(R (R Z7637 u85 85) u101 101),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R Z2692 u20 20),(R u69 Z4572 69),Z6232⟩⟩,⟨⟨⟨(R u76 Z478 76),Z6763,(R u76 Z478 76),(R u76 Z478 76)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z3123 u116 116),Z5374⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z6938 u70 70),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,Z2185,Z3665,(R (R Z5637 u63 63) u127 127)⟩,⟨⟨Z1197,(R (R Z7301 u77 77) u101 101),Z1197,Z1197⟩,(R u104 Z2489 104),(R u69 Z4356 69),Z5825⟩,⟨⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7737 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 Z2807 126),(R u69 Z4664 69),Z6340⟩⟩,⟨⟨⟨(R u76 Z588 76),Z6814,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u104 Z1845 104),(R u126 Z3302 126),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z7001 u70 70),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2256,(R u69 Z4068 69),Z5691⟩,⟨⟨(R u121 Z1265 121),(R Z7392 u77 77),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R u69 Z4424 69),Z5857⟩,⟨⟨Z1547,Z7778,Z1547,Z1547⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R u69 (R Z4728 u63 63) 69) u127 127),(R (R Z6472 u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6668 u101 101) u116 116),Z141,Z141⟩,⟨Z1637,(R Z7828 u116 116),Z1637,Z1637⟩,(R u121 Z2957 121),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z654,Z6860,Z654,Z654⟩,(R (R Z1975 u70 70) u101 101),Z3390,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R Z1046 u5 5),(R Z7076 u101 101),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z2342 u101 101),(R u69 Z4224 69),Z5738⟩,⟨⟨Z1378,Z7598,Z1378,Z1378⟩,(R Z2663 u116 116),(R (R u69 (R Z4512 u63 63) 69) u127 127),Z6020⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6735,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1750,(R u121 Z3046 121),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z6900 u70 70),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 (R u43 Z2086 43) 57),Z3519,Z5570⟩,⟨⟨(R Z1128 u70 70),Z7258,(R Z1128 u70 70),(R Z1128 u70 70)⟩,(R u43 Z2402 43),(R u69 Z4300 69),Z5776⟩,⟨⟨(R u76 Z1432 76),(R Z7652 u85 85),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2738,(R (R u69 (R Z4588 u63 63) 69) u127 127),(R Z6252 u77 77)⟩⟩,⟨⟨⟨(R Z514 u12 12),(R Z6770 u77 77),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1818,(R u126 Z3195 126),(R (R Z5381 u63 63) u127 127)⟩,⟨⟨Z881,(R Z6955 u70 70),Z881,Z881⟩,(R u43 Z2196 43),Z3756,(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R Z1207 u20 20),(R Z7323 u77 77),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2503,(R u69 Z4372 69),Z5832⟩,⟨⟨(R (R Z1498 u77 77) u85 85),(R Z7751 u28 28),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,(R u126 Z2815 126),(R u69 Z4688 69),Z6368⟩⟩,⟨⟨⟨(R u76 Z592 76),(R Z6820 u85 85),(R u76 Z592 76),(R u76 Z592 76)⟩,(R u104 Z1855 104),(R u126 Z3306 126),Z5454⟩,⟨⟨(R u84 Z999 84),(R (R (R Z7025 u70 70) u101 101) u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u76 Z2281 76),(R u69 Z4084 69),Z5695⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7491 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2608 u116 116),(R u69 Z4444 69),(R (R Z5861 u63 63) u127 127)⟩,⟨⟨Z1558,(R (R Z7785 u101 101) u116 116),Z1558,Z1558⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5000,Z6500⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6713 u70 70),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1653,(R Z7849 u116 116),Z1653,Z1653⟩,(R u121 Z2962 121),Z5275⟩,⟨⟨Z691,Z6866,Z691,Z691⟩,(R u7 Z1995 7),Z3441,Z5513⟩,⟨⟨Z1082,Z7127,Z1082,Z1082⟩,(R u126 Z2377 126),(R u69 Z4244 69),Z5744⟩,⟨⟨Z1390,Z7615,Z1390,Z1390⟩,Z2669,(R u69 Z4536 69),(R (R Z6056 u70 70) u85 85)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6751,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1760 u66 66) u97 97),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z6922 u28 28) u70 70) u77 77),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2138,Z3610,(R (R Z5580 u63 63) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z7272 u101 101),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R u69 Z4320 69),Z5781⟩,⟨⟨(R u84 (R u76 Z1437 76) 84),(R (R Z7658 u85 85) u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4633,(R (R Z6272 u77 77) u101 101)⟩⟩,⟨⟨⟨(R u76 Z577 76),(R Z6781 u85 85),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1826,(R u126 Z3201 126),Z5399⟩,⟨⟨(R u84 Z905 84),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u43 Z2243 43),Z3854,Z5661⟩,⟨⟨(R u84 Z1226 84),(R (R Z7358 u28 28) u77 77),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u57 Z2518 57),(R u69 Z4392 69),Z5841⟩,⟨⟨(R u126 Z1535 126),(R Z7763 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2825,(R u69 Z4700 69),Z6416⟩⟩,⟨⟨⟨(R u76 Z596 76),(R Z6829 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1879,Z3326,Z5466⟩,⟨⟨(R u84 Z1008 84),(R (R Z7056 u77 77) u85 85),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2285,(R u69 Z4104 69),Z5700⟩,⟨⟨Z1331,Z7518,Z1331,Z1331⟩,Z2613,(R u69 Z4460 69),(R (R Z5867 u63 63) u127 127)⟩,⟨⟨(R (R Z1602 u79 79) u127 127),Z7795,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u104 Z2914 104),Z5040,Z6532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6580 u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1614,(R Z7813 u116 116),Z1614,Z1614⟩,(R u57 Z2945 57),Z5215⟩,⟨⟨Z618,Z6849,Z618,Z618⟩,Z1924,Z3372,(R (R Z5487 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z7062 u77 77) u101 101),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2295,(R u69 Z4192 69),(R (R Z5707 u63 63) u127 127)⟩,⟨⟨Z1341,(R Z7577 u85 85),Z1341,Z1341⟩,Z2631,(R u69 Z4484 69),(R (R Z5872 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z6719 u70 70) u85 85),Z267,Z267⟩,Z1658,(R u126 (R u121 Z2998 121) 126),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R Z6879 u116 116),(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,(R u104 Z2073 104),Z3471,(R (R Z5531 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z7185 u77 77),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u126 Z2388 126),(R u69 Z4268 69),Z5761⟩,⟨⟨(R u84 Z1425 84),Z7631,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2678,(R u69 Z4560 69),(R Z6100 u70 70)⟩⟩,⟨⟨⟨Z457,(R Z6758 u101 101),Z457,Z457⟩,(R u43 Z1773 43),(R Z3119 u116 116),(R (R Z5362 u63 63) u127 127)⟩,⟨⟨(R u76 Z797 76),(R (R Z6934 u70 70) u85 85),(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3649,Z5611⟩,⟨⟨(R u7 Z1148 7),(R Z7298 u77 77),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R u69 Z4344 69),(R (R Z5787 u63 63) u127 127)⟩,⟨⟨Z1461,(R Z7703 u116 116),Z1461,Z1461⟩,(R u126 Z2800 126),(R u69 Z4652 69),Z6308⟩⟩,⟨⟨⟨(R u76 Z584 76),Z6810,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1834,(R u126 Z3209 126),(R (R Z5414 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z6995 u28 28) u70 70) u101 101),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u43 Z2250 43),(R u69 Z4056 69),Z5670⟩,⟨⟨(R u57 Z1244 57),(R (R Z7364 u77 77) u101 101),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2576,(R u69 Z4412 69),Z5854⟩,⟨⟨(R u126 Z1544 126),Z7769,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2872 u103 103) u127 127),(R u69 Z4716 69),(R Z6452 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6632 u101 101),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7821 u101 101) u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2954 121),Z5231⟩,⟨⟨(R Z625 u5 5),Z6855,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3385,Z5494⟩,⟨⟨Z1038,Z7073,Z1038,Z1038⟩,Z2313,(R u69 Z4204 69),Z5715⟩,⟨⟨(R (R Z1363 u28 28) u155 155),(R (R Z7595 u28 28) u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R Z2660 u116 116),(R u69 Z4500 69),Z5988⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6731,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1724,(R u57 (R u43 Z3032 43) 57),Z5308⟩,⟨⟨(R u7 Z713 7),(R Z6894 u70 70),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u104 (R (R Z2080 u72 72) u103 103) 104),Z3505,Z5549⟩,⟨⟨(R (R Z1125 u70 70) u85 85),(R Z7248 u28 28),(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,(R u126 Z2394 126),(R u69 Z4288 69),(R (R Z5773 u63 63) u127 127)⟩,⟨⟨(R u84 Z1429 84),(R Z7639 u85 85),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2719,(R u69 Z4576 69),(R Z6236 u77 77)⟩⟩,⟨⟨⟨(R u76 Z479 76),(R Z6764 u77 77),(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R (R Z1815 u67 67) u97 97) u107 107),(R u126 (R u121 Z3155 121) 126),Z5375⟩,⟨⟨(R u1 Z823 1),(R Z6939 u70 70),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2187,Z3666,(R (R Z5642 u63 63) u127 127)⟩,⟨⟨Z1198,(R (R Z7310 u28 28) u77 77),Z1198,Z1198⟩,(R u104 Z2495 104),(R u69 Z4360 69),(R (R Z5827 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7740 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u126 Z2809 126),(R u69 Z4668 69),Z6348⟩⟩,⟨⟨⟨(R u76 Z589 76),Z6815,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1846,(R u126 Z3303 126),Z5444⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z7006 u70 70),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,Z2259,(R u69 Z4072 69),(R (R Z5692 u63 63) u127 127)⟩,⟨⟨(R u121 Z1268 121),(R Z7449 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R u69 Z4428 69),Z5858⟩,⟨⟨Z1553,Z7779,Z1553,Z1553⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R u69 (R Z4732 u63 63) 69) u127 127),(R Z6484 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6672 u101 101),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1638,(R Z7830 u116 116),Z1638,Z1638⟩,(R u121 Z2958 121),Z5270⟩,⟨⟨Z657,(R Z6861 u116 116),Z657,Z657⟩,(R u7 Z1990 7),Z3422,(R (R Z5505 u63 63) u127 127)⟩,⟨⟨(R Z1049 u5 5),Z7081,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R (R Z2345 u77 77) u101 101),(R u69 Z4228 69),Z5740⟩,⟨⟨Z1379,Z7602,Z1379,Z1379⟩,(R Z2664 u116 116),(R u69 Z4516 69),Z6028⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6745,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1752,(R u121 Z3048 121),Z5317⟩,⟨⟨(R u7 Z720 7),(R (R Z6901 u70 70) u77 77),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u57 Z2089 57),Z3521,(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),Z7261,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),(R u69 Z4304 69),Z5777⟩,⟨⟨(R u84 (R u76 Z1434 76) 84),(R Z7653 u85 85),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R u69 Z4624 69),(R (R Z6256 u28 28) u77 77)⟩⟩,⟨⟨⟨(R (R (R (R Z545 u67 67) u73 73) u79 79) u107 107),(R Z6771 u77 77),(R (R (R (R Z545 u67 67) u73 73) u79 79) u107 107),(R (R (R (R Z545 u67 67) u73 73) u79 79) u107 107)⟩,Z1820,(R u126 Z3197 126),Z5390⟩,⟨⟨Z882,(R (R Z6971 u70 70) u85 85),Z882,Z882⟩,(R u43 Z2198 43),Z3800,Z5658⟩,⟨⟨(R u84 Z1219 84),(R (R Z7332 u77 77) u85 85),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2507,(R u69 Z4376 69),(R (R Z5834 u63 63) u127 127)⟩,⟨⟨(R (R Z1499 u77 77) u85 85),(R (R Z7752 u28 28) u116 116),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,(R u126 Z2816 126),(R (R Z4689 u63 63) u127 127),Z6400⟩⟩,⟨⟨⟨(R u76 Z593 76),(R Z6822 u85 85),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u104 Z1862 104),Z3318,Z5459⟩,⟨⟨(R u84 Z1002 84),(R Z7031 u70 70),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2282,(R u69 Z4092 69),Z5696⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7492,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2610 u116 116),(R u69 Z4448 69),(R (R Z5862 u63 63) u127 127)⟩,⟨⟨(R Z1579 u63 63),Z7791,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5019,(R Z6512 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z6714 u70 70),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1654,(R Z7852 u116 116),Z1654,Z1654⟩,(R u121 Z2963 121),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R Z6867 u116 116),(R (R Z699 u70 70) u77 77),(R (R Z699 u70 70) u77 77)⟩,(R u7 Z1997 7),Z3443,(R (R Z5520 u63 63) u127 127)⟩,⟨⟨Z1088,Z7137,Z1088,Z1088⟩,(R u126 Z2380 126),(R u69 Z4248 69),Z5745⟩,⟨⟨Z1391,(R (R Z7621 u101 101) u116 116),Z1391,Z1391⟩,Z2671,(R u69 Z4540 69),(R Z6060 u70 70)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6752 u85 85),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1761 u66 66) u97 97),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5353⟩,⟨⟨Z758,(R (R Z6923 u70 70) u77 77),Z758,Z758⟩,Z2151,Z3613,(R (R Z5583 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z7287,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R u69 Z4324 69),(R (R Z5782 u63 63) u127 127)⟩,⟨⟨(R u84 Z1438 84),(R Z7659 u85 85),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2766 u101 101),(R u69 Z4636 69),(R Z6284 u77 77)⟩⟩,⟨⟨⟨(R u76 Z578 76),Z6790,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1827,(R u126 Z3202 126),Z5401⟩,⟨⟨Z908,(R (R Z6978 u70 70) u85 85),Z908,Z908⟩,(R u43 Z2244 43),Z3866,(R (R Z5662 u63 63) u127 127)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R (R Z7359 u28 28) u77 77),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R u121 Z2535 121),(R u69 Z4396 69),(R (R Z5842 u63 63) u127 127)⟩,⟨⟨(R u126 Z1536 126),(R (R Z7764 u28 28) u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2826,(R u69 Z4704 69),(R Z6428 u101 101)⟩⟩,⟨⟨⟨(R u76 Z597 76),Z6830,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1885,Z3351,Z5467⟩,⟨⟨(R u84 Z1010 84),(R (R Z7058 u28 28) u77 77),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u76 Z2286 76),(R u69 Z4108 69),Z5702⟩,⟨⟨Z1336,(R (R Z7525 u28 28) u101 101),Z1336,Z1336⟩,Z2619,(R u69 Z4464 69),(R (R Z5868 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z7796 u116 116),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,(R Z2926 u116 116),Z5045,(R Z6536 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16210 ok16210)
