import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s25580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026919677798285323) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 128658162794596) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1103496268921569316) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 936849887629803542) (lf 15772442819) (lf 15772442819))) (node (node (lf 86321394720901) (lf 128658162089995) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167038635) (lf 1080992566852059208) (lf 129205167038635) (lf 129205167038635)) (node (lf 972888033719779464) (lf 1103503967650562116) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 891813892698193962) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 1116994973712973868) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 8855473108646722584676) (lf 12953460909) (lf 12953460909)) (node (lf 114912858317001) (lf 7305703361494888349704) (lf 114912858317001) (lf 114912858317001)) (lf 3293463)) (node (node (lf 1279039888305635348) (lf 8412724202890844700724) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 2039993) (lf 1103503963892465676) (lf 2039993) (lf 2039993)) (node (lf 122610245066955) (lf 8781623033578455236620) (lf 122610245066955) (lf 122610245066955)) (lf 3277151))) (node (node (node (lf 873787397950718084) (lf 126456320278539) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281699) (lf 9150503900445091135552) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 1103503965637296166) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 8191264178321450680342) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 1053941279320604700) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 9150611993433217990732) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053962173398221003) (lf 1103512765085892696) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1728691) (lf 7969930285327948841008) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 128657491591212) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 16443113520) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906966728) (lf 7969876220142187741192) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3162411)) (node (node (lf 8117414155484147122316) (lf 1035930181091246134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 1103500665894404116) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 891813891221798932) (lf 1826911) (lf 1826911)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 119860458258443) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 9150611986836148224064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106405347334) (lf 1103489672657010736) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121000009) (lf 7969849208440028119066) (lf 8121000009) (lf 8121000009))) (node (node (lf 3288473613) (lf 9150485866255372320796) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580074636) (lf 1080989262411497556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 936861435992506508) (lf 7231790284410349322248) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1949886) (lf 7453376422963449479230) (lf 1949886) (lf 1949886))) (node (node (lf 14564139157) (lf 1026922981702271028) (lf 14564139157) (lf 14564139157)) (node (lf 9002839869819446395028) (lf 1103475376321282056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352199) (lf 6272568601973985820684) (lf 14564352199) (lf 14564352199)) (lf 3506485)) (node (node (lf 14966595743) (lf 1026926280639807552) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 130851950936086) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070879) (lf 8191048005539336503318) (lf 14967070879) (lf 14967070879)) (lf 774704900767711243))) (node (node (node (lf 1188989885118226438) (lf 123159933149280) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416589989) (lf 1035947774485250120) (lf 12416589989) (lf 12416589989)) (node (lf 5973286983) (lf 13557497930) (lf 5973286983) (lf 5973286983)) (node (lf 16175194347) (lf 7969786163542802956324) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 1080990369036763238) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 7674566185375712411656) (lf 14027448519) (lf 14027448519)) (node (lf 3260681) (lf 8781587036667273412678) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 9150485879449511854132) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 1103469879031496716) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426865737) (lf 7305658327697637818380) (lf 66526426865737) (lf 66526426865737)) (lf 3211591)) (node (node (lf 12953329823) (lf 125356808634452) (lf 12953329823) (lf 12953329823)) (node (lf 35738356162593) (lf 1103489671583268896) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 7674593214670058078230) (lf 123710025113761) (lf 123710025113761)) (lf 1008900880973791243)))) (node (node (node (node (lf 548883) (lf 1116991672695062580) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1080990366889279590) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1103503965503078436) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 8191210135125922136086) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479126669) (lf 128658296324107) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199746654370) (lf 128656551346252) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12175202411205714526218) (lf 114362497499206) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1657386792661942320) (lf 7674737340853250474026) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147925125) (lf 900814489111822380) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607917) (lf 9150666049822886068324) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 882806691161735176) (lf 132505178595529) (lf 132505178595529)) (lf 3244315)) (node (node (lf 103914654638235) (lf 9150593965840568942644) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399648939) (lf 90169885884436) (lf 103916399648939) (lf 103916399648939)) (node (lf 999920078253867210) (lf 828744804740546580) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 119859653435456) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 1035933474257272896) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 96768432144426) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857387704486) (lf 7010483408616565243930) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1433745) (lf 119859250954268) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 9150666036628746534988) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 6272523563778688778248) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007221) (lf 891820490707484740) (lf 2007221) (lf 2007221))) (node (node (lf 14563860629) (lf 1053965469650518060) (lf 14563860629) (lf 14563860629)) (node (lf 6863008549520194945170) (lf 16443441240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609906933904) (lf 7969885227341442498568) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3440941)) (node (node (lf 2214846487) (lf 9150485880549023481910) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 1103473178237517846) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 7453376399873705295892) (lf 15101321435) (lf 15101321435)) (lf 3375481))) (node (node (node (lf 188423) (lf 128656551280651) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 1117021363334217792) (lf 12282290339) (lf 12282290339)) (node (lf 13893181639) (lf 111062486171696) (lf 13893181639) (lf 13893181639)) (node (lf 1621361844068057160) (lf 7969903251635556663322) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 3288604689) (lf 1026906483659014172) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 1117019159478976596) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 828744803935240200) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 8191327250706466537534) (lf 3195139) (lf 3195139))) (node (node (lf 14564139145) (lf 7379562419573154644020) (lf 14564139145) (lf 14564139145)) (node (lf 34638307581975) (lf 1103486371437723656) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564253847) (lf 7305586270103599759372) (lf 14564253847) (lf 14564253847)) (lf 3424567)) (node (node (lf 12819095703) (lf 109963645714504) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 134702523695130) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 7010483406417541988374) (lf 53332690018385) (lf 53332690018385)) (lf 918820094950866972))) (node (node (node (lf 13490069641) (lf 136354072682616) (lf 13490069641) (lf 13490069641)) (node (lf 828759099600830600) (lf 8412724213885960978504) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 14497022040) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058063) (lf 7969849213937586257956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659219) (lf 1053968767111708700) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1117024663613931632) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 7969732104954111623176) (lf 14966972619) (lf 14966972619)) (node (lf 3195149) (lf 7969930299621600002122) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 9150503893848021368884) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639157) (lf 1103475376589717516) (lf 12416639157) (lf 12416639157)) (node (lf 16711950553) (lf 7969759128750899150860) (lf 16711950553) (lf 16711950553)) (lf 3195211)) (node (node (lf 12953329821) (lf 123159933567072) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421881) (lf 1103496268653133856) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714764496) (lf 7231889371298733047830) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1080958476085461003)))) (node (node (node (node (lf 1335429) (lf 105565599039499) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1117024661466447984) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 96768163708966) (lf 15235342531) (lf 15235342531)) (node (lf 134155788370084) (lf 7969876227838769135638) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 112711552966797) (lf 1117024657037197323) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053944579064422562) (lf 1080983771027472460) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410282221763) (lf 1103496271471706186) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124760752) (lf 8191327239711350259754) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256632915856606773254) (lf 1053954474534076460) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174686353) (lf 1117024664687673456) (lf 16174686353) (lf 16174686353)) (node (lf 114912724066449) (lf 972878683709308936) (lf 114912724066449) (lf 114912724066449)) (lf 3490077)) (node (node (lf 121506572230797) (lf 9150611980239078457396) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911211163) (lf 134702523645972) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 7305604288900155785236) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506533))) (node (node (node (lf 4630814725) (lf 1035933474257109003) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 1026940574693621824) (lf 15369281669) (lf 15369281669)) (node (lf 1026932878649893058) (lf 114360618450986) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584145509) (lf 7969732114849716273178) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695879) (lf 1116994972639232028) (lf 1695879) (lf 1695879)) (node (lf 103915728511141) (lf 136354072559700) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 7305541231908302716936) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712106168) (lf 936857586492899398) (lf 16712106168) (lf 16712106168))) (node (node (lf 12416376969) (lf 8855473077860397006892) (lf 12416376969) (lf 12416376969)) (node (lf 169328347742228) (lf 81372987424776) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728659) (lf 7969930263337716285448) (lf 1728659) (lf 1728659)) (lf 3211569)) (node (node (lf 4228112411) (lf 8486529194683838267446) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 134702523662358) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 8781541973183208931348) (lf 1843423) (lf 1843423)) (lf 3506553))) (node (node (node (lf 1237127) (lf 125353386082388) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 9150503904843137646664) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 118759067680816) (lf 15503843527) (lf 15503843527)) (node (lf 129207851638955) (lf 7969759139746015428640) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 1116978477548601372) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 128657894621280) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 828747002958528520) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 8781541999571487998020) (lf 3318163) (lf 3318163))) (node (node (lf 972878684649324680) (lf 9150449850652492824628) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107957911) (lf 1103492968507588616) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060287918278) (lf 6272586616372495335436) (lf 122060287918278) (lf 122060287918278)) (lf 3350935)) (node (node (lf 53330676293663) (lf 1035937877941076040) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 111061009776666) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 6493992586751244533782) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1035913683047514123))) (node (node (node (lf 352267) (lf 1035951068658057312) (lf 352267) (lf 352267)) (node (lf 101166882259080) (lf 9150593976835685220424) (lf 101166882259080) (lf 101166882259080)) (node (lf 5973352521) (lf 1103490773108179006) (lf 5973352521) (lf 5973352521)) (node (lf 16040943847) (lf 7969930278730879074340) (lf 16040943847) (lf 16040943847))) (node (node (lf 10403111059) (lf 1117021360918298652) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 9150612004428334268512) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 7305658325498614562824) (lf 16040845519) (lf 16040845519)) (node (lf 3260687) (lf 8781623070961850581072) (lf 3260687) (lf 3260687))) (node (node (lf 981871590655615122) (lf 128654940733492) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622839) (lf 12349177868) (lf 16711622839) (lf 16711622839)) (node (lf 2040025) (lf 7305766414088694906892) (lf 2040025) (lf 2040025)) (lf 3342673)) (node (node (lf 123708011454621) (lf 131956026589296) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 1103478676735262756) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013430876934635680) (lf 7969759134248457289750) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 102266661404683)))) (node (node (node (node (lf 1597575) (lf 12483354708) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1053952276852965440) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1103492970520854566) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 8191246163922941165590) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828892453732493) (lf 9150359765465805717532) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 24741897609229) (lf 9150593979034708475980) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 118761215164496) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007251) (lf 7305766433879904206896) (lf 2007251) (lf 2007251))) (node (node (lf 1237139) (lf 1080958476085788716) (lf 1237139) (lf 1237139)) (node (lf 12550840499) (lf 16442982432) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353737) (lf 7969849198544423469064) (lf 132506252353737) (lf 132506252353737)) (lf 3162407)) (node (node (lf 6936696433977169445004) (lf 1080992565509881908) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844155546) (lf 1103490770289606676) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305037) (lf 7305658332095684329492) (lf 15101305037) (lf 15101305037)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 119860190306376) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 9150593972437638709312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 130853293113386) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584145481) (lf 7969759136447480545306) (lf 7584145481) (lf 7584145481))) (node (node (lf 927837191354318982) (lf 8265042150715703230492) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 846773498580123812) (lf 1080987063388209236) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724033677) (lf 8190984947447971807240) (lf 114912724033677) (lf 114912724033677)) (node (lf 1810621) (lf 972888582535184458) (lf 1810621) (lf 1810621))) (node (node (lf 12416458901) (lf 7379517383576880857140) (lf 12416458901) (lf 12416458901)) (node (lf 99517816152213) (lf 1103469878763061256) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922882998340) (lf 7969660049559096819724) (lf 186922882998340) (lf 186922882998340)) (lf 3375413)) (node (node (lf 6375858207) (lf 1117021362663129142) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211743) (lf 1103492969447112726) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070927) (lf 5903651740395191353366) (lf 14967070927) (lf 14967070927)) (lf 3416479))) (node (node (node (lf 1188959098322862084) (lf 15704580180) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508069) (lf 128656282910792) (lf 12416508069) (lf 12416508069)) (node (lf 4899528773) (lf 134703329247300) (lf 4899528773) (lf 4899528773)) (node (lf 129207784521898) (lf 7969903254934091546656) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879587985) (lf 8412724189696705167388) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 128658163056740) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 828750301493461000) (lf 6375989319) (lf 6375989319)) (node (lf 3547567) (lf 7969903275824812474438) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 8412616116499787612212) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 100617327796375) (lf 1103512759717183496) (lf 100617327796375) (lf 100617327796375)) (node (lf 122059885166742) (lf 7674566187574735667212) (lf 122059885166742) (lf 122059885166742)) (lf 3506497)) (node (node (lf 87046201075363972919820304) (lf 1026932877709574220) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819292335) (lf 1103478676466827296) (lf 12819292335) (lf 12819292335)) (node (lf 123710025212113) (lf 7674584207470803320854) (lf 123710025212113) (lf 123710025212113)) (lf 864785690750451723))) (node (node (node (lf 80999653353768227677749252) (lf 1117015860944044043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 9150611991234194735176) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 130854635290686) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 7969903258232626429990) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 9150395803058917769260) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 1080992568462671968) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418185) (lf 6494019600652427411464) (lf 62127843418185) (lf 62127843418185)) (lf 3162391)) (node (node (lf 18143888236565) (lf 1035947773143072820) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 1103496267310956556) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350171) (lf 8781541968785162420236) (lf 122610379350171) (lf 122610379350171)) (lf 3539285)) (node (node (lf 123708011454609) (lf 128657894359136) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194036617376) (lf 1103489671851704356) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789603) (lf 7674638250666331865110) (lf 15369789603) (lf 15369789603)) (lf 98965106884660))))) (node (node (node (node (node (lf 286725) (lf 1035926877187244043) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1080989267377651812) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 114360215797796) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 972878684648833046) (lf 15772442787) (lf 15772442787))) (node (node (lf 95117487743109) (lf 1080989262411497483) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082649251) (lf 1117021363871088712) (lf 102816082649251) (lf 102816082649251)) (node (lf 972891882211819656) (lf 1103512763743715396) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584210993) (lf 972878685991010346) (lf 7584210993) (lf 7584210993))) (node (node (lf 12147925139) (lf 864785692092792876) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 9150621013826612281444) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573325) (lf 7453277314084833198088) (lf 123709085573325) (lf 123709085573325)) (lf 3326231)) (node (node (lf 1279039888305635340) (lf 8486511179185817124916) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105016045559987) (lf 1103464382010146836) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 6051207677487115059220) (lf 122610245066907) (lf 122610245066907)) (lf 3318163))) (node (node (node (lf 872488965) (lf 15704997899) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 119859653017664) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342723) (lf 1103512761730449446) (lf 112713432342723) (lf 112713432342723)) (node (lf 127008828350631) (lf 7969930271034297679894) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 8855247889082935050268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 8855473095452583051340) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1053962173398212802) (lf 5682227753418909384712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 134155586912434) (lf 8191327243009885143088) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10805764245) (lf 1080983768879988780) (lf 10805764245) (lf 10805764245)) (node (lf 12282388627) (lf 2007224) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 8191237149027105013768) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195179)) (node (node (lf 8117414157133615890572) (lf 7379562420672666271798) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107373) (lf 1103512760522489876) (lf 12685107373) (lf 12685107373)) (node (lf 1576312652513787934) (lf 972878684514615316) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 1026932874287022156) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8855473088855513284672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 1103490772168654896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121098313) (lf 8191210137324945391642) (lf 8121098313) (lf 8121098313))) (node (node (lf 2214731785) (lf 8412634117704157593628) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1117018059967332436) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 7305577260705321746440) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1818814) (lf 7969885257028256448574) (lf 1818814) (lf 1818814))) (node (node (lf 12416458889) (lf 128655344173108) (lf 12416458889) (lf 12416458889)) (node (lf 9002857884217955877012) (lf 1103478674856214536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352151) (lf 6493929530858903093260) (lf 14564352151) (lf 14564352151)) (lf 3522869)) (node (node (lf 10671579287) (lf 128655746875456) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 1103469879971020826) (lf 106115691405487) (lf 106115691405487)) (node (lf 1827023) (lf 6125039690877872898070) (lf 1827023) (lf 1827023)) (lf 819740903148535836))) (node (node (node (lf 1122437) (lf 125358956118027) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 128657491820616) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 134704134553680) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090831) (lf 891813892295540772) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1543675923) (lf 1053967667600064540) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 1117019166055792742) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 7231862342004387381256) (lf 14966989007) (lf 14966989007)) (node (lf 3293449) (lf 8191327255104513048646) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 8412634130898297126964) (lf 120407060603027) (lf 120407060603027)) (node (lf 855784546461073558) (lf 1103472078054785036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769417) (lf 7453232280287582666764) (lf 66526963769417) (lf 66526963769417)) (lf 3227975)) (node (node (lf 15100813471) (lf 126456320278612) (lf 15100813471) (lf 15100813471)) (node (lf 175926223028272) (lf 1103490771094913056) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961617) (lf 7969741119849947774998) (lf 123709890961617) (lf 123709890961617)) (lf 1026915279751708683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1117019163908309094) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1103512761596231716) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 7305793441184017317910) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112711552868493) (lf 1080990361923141643) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053937981860438178) (lf 1080976068271833164) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 113813212455107) (lf 1103500669249847366) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507191877809) (lf 7969885246033140170794) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339626117) (lf 981894681472860204) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 1080992568865325158) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353743) (lf 891813890416492552) (lf 132506252353743) (lf 132506252353743)) (lf 3391773)) (node (node (lf 103914386186389) (lf 8486529193584326639668) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399583387) (lf 1103473178103300116) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253867162) (lf 7305586274501646270484) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 119859652853771) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 128655746039872) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342661) (lf 12349423658) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008761233574) (lf 7305631313796454940698) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1695889) (lf 1026922980091658268) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 123159932829780) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495239061920104460) (lf 6493884492663606050824) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2039929) (lf 936856486981271620) (lf 2039929) (lf 2039929))) (node (node (lf 10805764233) (lf 9150593961442522431532) (lf 10805764233) (lf 10805764233)) (node (lf 1482805) (lf 16443621486) (lf 1482805) (lf 1482805)) (node (lf 8855446076609772716176) (lf 8191246156226359771144) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3457325)) (node (node (lf 4228128799) (lf 1116992771199762486) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 93468555034646) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 7674737328758622568468) (lf 123710025195727) (lf 123710025195727)) (lf 3408249))) (node (node (node (lf 319495) (lf 1117004865827602443) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 9150666030031676768320) (lf 15503515811) (lf 15503515811)) (node (lf 15503794375) (lf 1103496269726875696) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962059) (lf 7969930273233320935450) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 1035913683047972892) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 131957099724884) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 7305586267904576503816) (lf 5436465227) (lf 5436465227)) (node (lf 3227907) (lf 8781623061066245931070) (lf 3227907) (lf 3227907))) (node (node (lf 828750302433935496) (lf 8412580087702768582708) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 170428463505446) (lf 1103489669972656136) (lf 170428463505446) (lf 170428463505446)) (node (lf 14967005383) (lf 7453160222693544607756) (lf 14967005383) (lf 14967005383)) (lf 3522871)) (node (node (lf 14966579351) (lf 119860190724168) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 12349292570) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 7231844335302459260950) (lf 53332690018337) (lf 53332690018337)) (lf 85770967351324))) (node (node (node (lf 1646729) (lf 136354072559627) (lf 1646729) (lf 1646729)) (node (lf 96768164659336) (lf 8486511190180933402696) (lf 96768164659336) (lf 96768164659336)) (node (lf 5973286981) (lf 134705074077790) (lf 5973286981) (lf 5973286981)) (node (lf 132507192058031) (lf 7674737337554715590692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 8855473069064303984668) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 8486529217773582450784) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 6494001586253917896712) (lf 16040714443) (lf 16040714443)) (node (lf 3244301) (lf 8191291228506517274698) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 1008905279020630068) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 1103478675124649996) (lf 12953526455) (lf 12953526455)) (node (lf 1843417) (lf 7969786150348663422988) (lf 1843417) (lf 1843417)) (lf 3293515)) (node (node (lf 15100813469) (lf 125358956822628) (lf 15100813469) (lf 15100813469)) (node (lf 106115691389089) (lf 1103500666699710496) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764448) (lf 7305676347593705472022) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1116987274648551468)))) (node (node (node (node (lf 1597573) (lf 109963645616135) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 900825484228100160) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1103486373450989606) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 7453376400973216923670) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 774704907479523460) (lf 7379472334386467536924) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 1117012568046501964) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 1103500669518282826) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507124760752) (lf 8781623050071129653290) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1252017190627065862) (lf 1008900880974118956) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 132504104607889) (lf 16442785800) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353741) (lf 999900281473581064) (lf 132506252353741) (lf 132506252353741)) (lf 3211553)) (node (node (lf 88521223348365) (lf 1053968768722321460) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 12349243412) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 7969687075554907602964) (lf 15101305051) (lf 15101305051)) (lf 3539301))) (node (node (node (lf 9463472261) (lf 1116998268757737483) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 1035947773948379200) (lf 99517413499013) (lf 99517413499013)) (node (lf 918844288368394372) (lf 1103500667370799146) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121016421) (lf 7305658335394219212826) (lf 8121016421) (lf 8121016421))) (node (node (lf 1433759) (lf 7379562406379015110684) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 1026943867054456916) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7453115184498247565320) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905573990584) (lf 972886383511928902) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14563860617) (lf 9150620983040286703660) (lf 14563860617) (lf 14563860617)) (node (lf 169328347742228) (lf 1103464381204840456) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 8191327221019652587528) (lf 14698569923) (lf 14698569923)) (lf 3244337)) (node (node (lf 6375596059) (lf 8855464076158700388406) (lf 6375596059) (lf 6375596059)) (node (lf 7084401006900703232156) (lf 1103486372377247766) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321375) (lf 7969903248337021779988) (lf 15101321375) (lf 15101321375)) (lf 3539321))) (node (node (node (lf 1368199) (lf 125351037141003) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 1008916274136907848) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 1103503966308384816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139978) (lf 891813892027105312) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879456909) (lf 128657491460124) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1080987070501879904) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 7305604282303086018568) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 7969930296323065118788) (lf 3449251) (lf 3449251))) (node (node (lf 972878685320429704) (lf 900818887158333492) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015777091751) (lf 1103496267042521096) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060287918230) (lf 7305604284502109274124) (lf 122060287918230) (lf 122060287918230)) (lf 3408193)) (node (node (lf 53330676293661) (lf 128656283746376) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325111) (lf 130852219371546) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315872) (lf 828752501456273430) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 1116978477548142603))) (node (node (node (lf 614411) (lf 1035951066443415563) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 8486529204579442917448) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 111063425695806) (lf 5436416009) (lf 5436416009)) (node (lf 131407411994831) (lf 8191327236412815376420) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 1053968771675111520) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8781650092566125297862) (lf 7453232278088559411208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293455)) (node (node (lf 981886983952629915) (lf 1080962874132299828) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526453) (lf 1103489670241091596) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 7453376395475658784780) (lf 15101272265) (lf 15101272265)) (lf 3391829)) (node (node (lf 12953329809) (lf 136354073100408) (lf 12953329809) (lf 12953329809)) (node (lf 869299194305118384) (lf 134702523777060) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504023779) (lf 7231916392896497319958) (lf 15504023779) (lf 15504023779)) (lf 864790088797028363)))) (node (node (node (node (lf 1335443) (lf 12482936843) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8855337980866691924032) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 1103496269055787046) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 8781541974282720559126) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828892453707908) (lf 7379508363183486566428) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055082509) (lf 8486529206778466173004) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 1103512764549021776) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007219) (lf 7969849220534656024624) (lf 2007219) (lf 2007219))) (node (node (lf 1302679) (lf 1116987273641623596) (lf 1302679) (lf 1302679)) (node (lf 12148170915) (lf 16443015204) (lf 12148170915) (lf 12148170915)) (node (lf 123709085524113) (lf 7305793433487435923464) (lf 123709085524113) (lf 123709085524113)) (lf 3227943)) (node (node (lf 8117288054694580748428) (lf 1117021362528911412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 846779546229620890) (lf 108861583835156) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304989) (lf 7969759133148945661972) (lf 15101304989) (lf 15101304989)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 1026930675263766600) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 8486529200181396406336) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 134702523875376) (lf 1630279) (lf 1630279)) (node (lf 8121016393) (lf 7969786158045244817434) (lf 8121016393) (lf 8121016393))) (node (node (lf 1187857) (lf 8412616103305648078876) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 1117015860944044116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301325) (lf 8781280757807751200776) (lf 121510062301325) (lf 121510062301325)) (node (lf 16376365244) (lf 972891881070067792) (lf 16376365244) (lf 16376365244))) (node (node (lf 14563942549) (lf 900822192135667764) (lf 14563942549) (lf 14563942549)) (node (lf 101716973625493) (lf 87970057289736) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922882998292) (lf 5903633720499123699724) (lf 186922882998292) (lf 186922882998292)) (lf 3391797)) (node (node (lf 10805829787) (lf 9150666024534118629430) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 1103496267982045206) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1827035) (lf 7010456384819777716246) (lf 1827035) (lf 1827035)) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 131950455947348) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 1080973869248577608) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 13154844740) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 7969930276531855818784) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 8486511165991677591580) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 1080989269525135460) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 7231844327605877866504) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 8191264204709729747014) (lf 3178761) (lf 3178761))) (node (node (lf 10404098780955983101962) (lf 8486403092794760036404) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 855785096552530086) (lf 81373255860236) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1777753) (lf 7969714092754625363980) (lf 1777753) (lf 1777753)) (lf 3522881)) (node (node (lf 10625756967207516225552) (lf 1117004870257147980) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12819292319) (lf 96767761055776) (lf 12819292319) (lf 12819292319)) (node (lf 123710025212065) (lf 7969732112650693017622) (lf 123710025212065) (lf 123710025212065)) (lf 918828887084204043))) (node (node (node (lf 81000833945388945089052676) (lf 1035953267681312868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 1053968770064498760) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013063) (lf 1103490773510832196) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911055) (lf 8191327237512327004198) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465157) (lf 7379517379178834346028) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030849709) (lf 1117021365481701472) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 7305676339897124077576) (lf 62128917192781) (lf 62128917192781)) (lf 3211543)) (node (node (lf 18143888236557) (lf 128657491656756) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581241) (lf 114358605185036) (lf 1581241) (lf 1581241)) (node (lf 121510733439179) (lf 7969903243938975268876) (lf 121510733439179) (lf 121510733439179)) (lf 3277145)) (node (node (lf 8265006124671624773776) (lf 1080987068354396256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869298094524989600) (lf 107763145932836) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15772475619) (lf 7969786155846221561878) (lf 15772475619) (lf 15772475619)) (lf 98961684070411))))) (node (node (node (node (node (lf 548869) (lf 128654941151284) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1117018064396681316) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1103500666968145956) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 7305766419586253045782) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112709673787525) (lf 1117018060974129252) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167055019) (lf 9150666034429723279432) (lf 129205167055019) (lf 129205167055019)) (node (lf 972891882211803272) (lf 1103492972668338246) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129856716849) (lf 7305766430581369323562) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626131) (lf 8412580083304722071596) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 1080992568731107428) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595533) (lf 7969786148149640167432) (lf 132505178595533) (lf 132505178595533)) (lf 3162395)) (node (node (lf 1279038238836817932) (lf 1053965470187388980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 1103469879568367636) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 6272568606372032331796) (lf 122610245001371) (lf 122610245001371)) (lf 3342687))) (node (node (node (lf 1409359877) (lf 131953878499339) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 1008911876090396736) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 130853024677926) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 8781587010278994346006) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 9150395794262824747036) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 9150621000632472748108) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 5903588682303826657288) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 8781623053369664536624) (lf 2040053) (lf 2040053))) (node (node (lf 10134659209) (lf 1117012565899018284) (lf 10134659209) (lf 10134659209)) (node (lf 12550824099) (lf 16443228222) (lf 12550824099) (lf 12550824099)) (node (lf 8855378520966094717072) (lf 7453376393276635529224) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3244331)) (node (node (lf 1302559) (lf 900819986669961270) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 1103469879702585366) (lf 12685107357) (lf 12685107357)) (node (lf 1576312652513787934) (lf 7305766418486741418004) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3539313))) (node (node (node (lf 1105927) (lf 1026932871938015243) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 9150620994035402981440) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113812943986883) (lf 108863462883376) (lf 113812943986883) (lf 113812943986883)) (node (lf 1621357445350457416) (lf 7305793443383040573466) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 3288473609) (lf 1053954473460334620) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 128658296324180) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 7453151213295266594824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15973728446) (lf 7969903271426765963326) (lf 15973728446) (lf 15973728446))) (node (node (lf 14563942537) (lf 1080966177230815284) (lf 14563942537) (lf 14563942537)) (node (lf 9002857885867424645268) (lf 134702523547656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967054535) (lf 828744804203675660) (lf 14967054535) (lf 14967054535)) (lf 3359031)) (node (node (lf 12819095707) (lf 1116998273187381312) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 1103475377529241626) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 6272613643467817746454) (lf 1826975) (lf 1826975)) (lf 102265050595339))) (node (node (node (lf 1187977) (lf 126458467762187) (lf 1187977) (lf 1187977)) (node (lf 12416491657) (lf 1080983770759037000) (lf 12416491657) (lf 12416491657)) (node (lf 4899528713) (lf 13960151120) (lf 4899528713) (lf 4899528713)) (node (lf 132507192090799) (lf 972878685588357156) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 8855464061865049227292) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 131957100593264) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7305649318299359805448) (lf 16040730831) (lf 16040730831)) (node (lf 3326217) (lf 8781623065464292442182) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 1053954475070947380) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719541) (lf 90169349013516) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549304248486494280) (lf 7969741114352389636108) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3342663)) (node (node (lf 123708011454623) (lf 131953878499412) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028256) (lf 108862389141536) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890896033) (lf 6494019608349008805910) (lf 123709890896033) (lf 123709890896033)) (lf 1035922479140667403)))) (node (node (node (node (lf 1106053) (lf 100064618512438) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 131957100331120) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 130852890460196) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 7453367393773962166294) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293049477) (lf 1117019159478976523) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064430763) (lf 1117004865827668044) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 1103503967784779846) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175186128) (lf 7969903260431649685546) (lf 16175186128) (lf 16175186128))) (node (node (lf 810733704834072708) (lf 8265042159511796252716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953460881) (lf 1117021365884354662) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556937) (lf 909828288926007304) (lf 123709085556937) (lf 123709085556937)) (lf 3440925)) (node (node (lf 121506572230805) (lf 1053967669210677300) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911276715) (lf 1103475377126588436) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253801626) (lf 7674521155976508391444) (lf 999920078253801626) (lf 999920078253801626)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 1026926274868150283) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 1080969471202066496) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 1103486373719425066) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387475110) (lf 7969714100451206758426) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1302663) (lf 1035930179346415644) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 15705260116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 828739306377019400) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 25233924184) (lf 972885284000301124) (lf 25233924184) (lf 25233924184))) (node (node (lf 12416458903) (lf 1053967668673806380) (lf 12416458903) (lf 12416458903)) (node (lf 20669964324) (lf 1103458883646619656) (lf 20669964324) (lf 20669964324)) (node (lf 1794259) (lf 7674755336560062316552) (lf 1794259) (lf 1794259)) (lf 3506477)) (node (node (lf 6375612447) (lf 1053965470321606710) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 1103478675795738646) (lf 12685058221) (lf 12685058221)) (node (lf 15101321435) (lf 7969885233938512265236) (lf 15101321435) (lf 15101321435)) (lf 3424633))) (node (node (node (lf 581639) (lf 14630838356) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 981896882375196744) (lf 12282355879) (lf 12282355879)) (node (lf 13893165251) (lf 114361021104176) (lf 13893165251) (lf 13893165251)) (node (lf 131407411962027) (lf 8191327230915257237530) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 128653330120732) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 136355146301524) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 7969669054559328321544) (lf 5436465223) (lf 5436465223)) (node (lf 3252619) (lf 7674737355146901635140) (lf 3252619) (lf 3252619))) (node (node (lf 972865490509791368) (lf 8486367063997741006900) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 170428463505430) (lf 1103490769484300296) (lf 170428463505430) (lf 170428463505430)) (node (lf 14161600663) (lf 7674521151578461880332) (lf 14161600663) (lf 14161600663)) (lf 3162431)) (node (node (lf 14966841503) (lf 1008916280176803912) (lf 14966841503) (lf 14966841503)) (node (lf 12953575607) (lf 1103490770692259866) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 7674566193072293806102) (lf 53332689952801) (lf 53332689952801)) (lf 119857237516316))) (node (node (node (lf 106507) (lf 1026943869403299936) (lf 106507) (lf 106507)) (node (lf 101166211170440) (lf 1053965471529566280) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166948361) (lf 15973417070) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194319) (lf 7969885242734605287460) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 9150620974244193681436) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 1053967672163467360) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 828753600028393480) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 8191327257303536304202) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 1026919677798547508) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526455) (lf 96766418878476) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 891813890684928012) (lf 16711885001) (lf 16711885001)) (lf 3391821)) (node (node (lf 106113677893777) (lf 126458468450406) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171377) (lf 1103503965234642976) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714698912) (lf 7453250300183650320406) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1116987273641295883)))) (node (node (node (node (lf 1204359) (lf 109963645616139) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 8265042170506912530496) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1103489671985922086) (lf 15235375299) (lf 15235375299)) (node (lf 134155788124324) (lf 7674737329858134196246) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 918820095555379332) (lf 1053936881274028060) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131685) (lf 8412724216084984234060) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 1103512764146368586) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174940336) (lf 891813893100847152) (lf 16174940336) (lf 16174940336))) (node (node (lf 1252030385236402182) (lf 1026915279752036396) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 8855301943827497320592) (lf 16442884116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085556881) (lf 7231979435594699227144) (lf 123709085556881) (lf 123709085556881)) (lf 3244321)) (node (node (lf 103914654638221) (lf 8855473082258443518004) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221098) (lf 1103486372243030036) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853197) (lf 7305631310497920057364) (lf 14832853197) (lf 14832853197)) (lf 3178857))) (node (node (node (lf 11074084997) (lf 918844284206678088) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 1117012567241195584) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 118758665027626) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6913040457) (lf 7969741122048971030554) (lf 6913040457) (lf 6913040457))) (node (node (lf 1695903) (lf 8412580074508629049372) (lf 1695903) (lf 1695903)) (node (lf 103915728511117) (lf 1035951066443415636) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 7674476113383164837896) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007261) (lf 999907981276201030) (lf 2007261) (lf 2007261))) (node (node (lf 14564139159) (lf 1117021361992040492) (lf 14564139159) (lf 14564139159)) (node (lf 101716973740197) (lf 82472499068936) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 8781623031379431981064) (lf 14698569875) (lf 14698569875)) (lf 3260721)) (node (node (lf 4228112407) (lf 9150611981338590085174) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1103489670912180246) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 7969930269934786052116) (lf 15101321423) (lf 15101321423)) (lf 3187075))) (node (node (node (lf 1630343) (lf 126452897726548) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1026930672914825288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 130853695766576) (lf 1646665) (lf 1646665)) (node (lf 130857656139946) (lf 7969885240535582031904) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14026940557) (lf 1080983767806246940) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1117015867520909408) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 7453178234893030866952) (lf 6375989323) (lf 6375989323)) (node (lf 3482023) (lf 8781623064364780814404) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320413320) (lf 981894682009731124) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091735) (lf 1103500665089097736) (lf 105015777091735) (lf 105015777091735)) (node (lf 118761350283414) (lf 7969687071156861091852) (lf 118761350283414) (lf 118761350283414)) (lf 3440961)) (node (node (lf 10625612834976808796176) (lf 1080973874214862920) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819325103) (lf 1103472079396962336) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457250336) (lf 7305649325995941199894) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 810742494416699403))) (node (node (node (lf 1155085) (lf 128657893621771) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 1053967670552854600) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5973286921) (lf 1103500668712976446) (lf 5973286921) (lf 5973286921)) (node (lf 131407411994799) (lf 8781623046772594769956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 1053941280394346540) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333661712) (lf 8855473106447699329120) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (lf 3326223)) (node (node (lf 981886983952621714) (lf 1116991671688134708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 1103490769752735756) (lf 12953526453) (lf 12953526453)) (node (lf 16711950553) (lf 7674737324360576057356) (lf 16711950553) (lf 16711950553)) (lf 3424597)) (node (node (lf 15100813457) (lf 1026943872825852000) (lf 15100813457) (lf 15100813457)) (node (lf 869299194305118368) (lf 12349374500) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772459235) (lf 7305703369191469744150) (lf 15772459235) (lf 15772459235)) (lf 900818890580885556)))) (node (node (node (node (lf 1597587) (lf 14631256075) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 9150485886046581620800) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 114360350015526) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 7674755344256643710998) (lf 6912794663) (lf 6912794663))) (node (node (lf 647185) (lf 8412526031313100505116) (lf 647185) (lf 647185)) (node (lf 1351106279510458404) (lf 1053967670821290060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981897982156300482) (lf 130855843250256) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1859795) (lf 7969885249331675054128) (lf 1859795) (lf 1859795))) (node (node (lf 1499287) (lf 1026940573351444524) (lf 1499287) (lf 1499287)) (node (lf 12148170899) (lf 16443031590) (lf 12148170899) (lf 12148170899)) (node (lf 132505178546321) (lf 7453367386077380771848) (lf 132505178546321) (lf 132505178546321)) (lf 3260711)) (node (node (lf 8117414157133615939732) (lf 9150666023434607001652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855786745484361882) (lf 1103492969312894996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832738461) (lf 7305703368091958116372) (lf 14832738461) (lf 14832738461)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 1080973870792310856) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199971) (lf 1053967670015983680) (lf 30239724199971) (lf 30239724199971)) (node (lf 12027628456416746422278) (lf 12349472816) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121098341) (lf 891813891624452122) (lf 8121098341) (lf 8121098341))) (node (node (lf 1140957193) (lf 1053952274437046300) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580123788) (lf 1035953265466703956) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793800333) (lf 6124985639985762959368) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040845503) (lf 999917876880851032) (lf 16040845503) (lf 16040845503))) (node (node (lf 12416360585) (lf 119859251150900) (lf 12416360585) (lf 12416360585)) (node (lf 9002857885867424759972) (lf 1103472077786349576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681532436) (lf 6051207673089068548108) (lf 186922681532436) (lf 186922681532436)) (lf 3424565)) (node (node (lf 10805829783) (lf 900825491073204288) (lf 10805829783) (lf 10805829783)) (node (lf 1432179870104141854) (lf 114359276273686) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14967070879) (lf 7305604289999667413014) (lf 14967070879) (lf 14967070879)) (lf 112159246352395))) (node (node (node (lf 9740205138888510980100) (lf 136348502523988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 1117002666804412488) (lf 12416589991) (lf 12416589991)) (node (lf 5436416071) (lf 134703463465030) (lf 5436416071) (lf 5436416071)) (node (lf 13503521126143398363182) (lf 8781623044573571514400) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027202705) (lf 8855446047466539712540) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 1117018066544164964) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 7305631303900850290696) (lf 7449862223) (lf 7449862223)) (node (lf 3211529) (lf 8781560015069509140550) (lf 3211529) (lf 3211529))) (node (node (lf 102815008792731) (lf 1053952276047659060) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552530070) (lf 1103464381473275916) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332287332425) (lf 7231862344203410636812) (lf 53332287332425) (lf 53332287332425)) (lf 3547567)) (node (node (lf 10805829789) (lf 14631256148) (lf 10805829789) (lf 10805829789)) (node (lf 7084410014100092207262) (lf 134702523744288) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025179345) (lf 6494001593950499291158) (lf 123710025179345) (lf 123710025179345)) (lf 94563637493771))) (node (node (node (lf 81000834017446539126980612) (lf 1035953265466703883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8855473093253559795784) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013061) (lf 1103496271069052996) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911023) (lf 8781623047872106397734) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 900822191598796844) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 9150666047623862812768) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 7453250292487068925960) (lf 62128917192777) (lf 62128917192777)) (lf 3227927)) (node (node (lf 15944730714125) (lf 1080983769416859700) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 1103500665357533196) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439131) (lf 7969930265536739541004) (lf 121510733439131) (lf 121510733439131)) (lf 3162463)) (node (node (lf 1335331) (lf 1117015865373425760) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1103490771363348516) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363)) (lf 119858848129076))))) (node (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 128658297012326) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 118758262374436) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 7969849206241004863510) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 128658296594534) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 1026932871938080844) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 1103496271203270726) (lf 1663051) (lf 1663051)) (node (lf 7583965233) (lf 7969849217236121141290) (lf 7583965233) (lf 7583965233))) (node (node (lf 12147990677) (lf 9150449846254446313516) (lf 12147990677) (lf 12147990677)) (node (lf 106114751766673) (lf 1117021365750136932) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 855785093397463048) (lf 123709085573321) (lf 123709085573321)) (lf 3195163)) (node (node (lf 1279039888305586188) (lf 8855446060660679245876) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105016045559963) (lf 1103472078591655956) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 6493929535256949604372) (lf 120410684874907) (lf 120410684874907)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 136351925075979) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 1026926274868314176) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311491) (lf 1103478677137915946) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857387704518) (lf 8191327228716233981974) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1302673) (lf 900822190525055004) (lf 1302673) (lf 1302673)) (node (lf 103915728511147) (lf 1117021364139524172) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 6124949611188743929864) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 972881985465417790) (lf 2007269) (lf 2007269))) (node (node (lf 12416376981) (lf 8412724198492798189612) (lf 12416376981) (lf 12416376981)) (node (lf 12550824083) (lf 16443375696) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966672) (lf 7674737322161552801800) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3391789)) (node (node (lf 2214846491) (lf 1053952276181876790) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 90170020102166) (lf 12953559221) (lf 12953559221)) (node (lf 192420910841886) (lf 7305793440084505690132) (lf 192420910841886) (lf 192420910841886)) (lf 3252619))) (node (node (node (lf 73735) (lf 1035940071326973963) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 1080992566315188288) (lf 11745419427) (lf 11745419427)) (node (lf 13490512067) (lf 1103492971191943216) (lf 13490512067) (lf 13490512067)) (node (lf 1621361844068073544) (lf 7453376403172240179226) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 5435957257) (lf 9150503880653881835548) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 1080990361923141716) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989720716) (lf 7674512142180183867400) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15973728446) (lf 7969930293024530235454) (lf 15973728446) (lf 15973728446))) (node (node (lf 14564139169) (lf 1116994974249844788) (lf 14564139169) (lf 14564139169)) (node (lf 1499191) (lf 12349145096) (lf 1499191) (lf 1499191)) (node (lf 14967054487) (lf 7231799293808627335180) (lf 14967054487) (lf 14967054487)) (lf 3408183)) (node (node (lf 14966579355) (lf 918844287629230152) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 93468823470106) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 6493974572352735019030) (lf 1843297) (lf 1843297)) (lf 900805696441352220))) (node (node (node (lf 13490069641) (lf 15705260043) (lf 13490069641) (lf 13490069641)) (node (lf 12416589961) (lf 1117012567778066504) (lf 12416589961) (lf 12416589961)) (node (lf 5436416069) (lf 134704671424600) (lf 5436416069) (lf 5436416069)) (node (lf 16175194343) (lf 7305766427282834440228) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 9150611967044938924060) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 136355147104376) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 7453223270889304653832) (lf 13893198023) (lf 13893198023)) (node (lf 3178765) (lf 8781650087062056714310) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 8855355988668131672116) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639157) (lf 1103473177566429196) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 7305676342096147333132) (lf 15101272265) (lf 15101272265)) (lf 3162443)) (node (node (lf 10805813393) (lf 136351925076052) (lf 10805813393) (lf 10805813393)) (node (lf 175926222913568) (lf 1103492970118201376) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709622460577) (lf 828755799991205910) (lf 123709622460577) (lf 123709622460577)) (lf 128654403534859)))) (node (node (node (node (lf 1204357) (lf 1080963973643681803) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 136355146842232) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1103478676869480486) (lf 14161600707) (lf 14161600707)) (node (lf 134155788370116) (lf 7674728322658879438870) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112711552835717) (lf 136355146301451) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053944578930204834) (lf 128657491853388) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129206509478091) (lf 1103512763877933126) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175186096) (lf 7969930282029413957674) (lf 16175186096) (lf 16175186096))) (node (node (lf 1237015) (lf 9150485875051465343020) (lf 1237015) (lf 1237015)) (node (lf 16174817457) (lf 9150666050922397696102) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579145) (lf 936849886690279432) (lf 132505178579145) (lf 132505178579145)) (lf 3473693)) (node (node (lf 103914386186381) (lf 8855464075059188760628) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911276699) (lf 1103478675661520916) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 7969669061156398088212) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 1035933476472012864) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 1116998268757901376) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 1103496269324222506) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 7305649328194964455450) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 1080966175620202524) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 131956025983060) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 7231754255613330292744) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712106200) (lf 909835988728627270) (lf 16712106200) (lf 16712106200))) (node (node (lf 14563942551) (lf 9150611975841031946284) (lf 14563942551) (lf 14563942551)) (node (lf 20669964308) (lf 1103463281693196296) (lf 20669964308) (lf 20669964308)) (node (lf 1728707) (lf 7969903241739952013320) (lf 1728707) (lf 1728707)) (lf 3178801)) (node (node (lf 2080595991) (lf 9150593966940080570422) (lf 2080595991) (lf 2080595991)) (node (lf 12685058205) (lf 96767089967126) (lf 12685058205) (lf 12685058205)) (node (lf 15101321423) (lf 8191246162823429537812) (lf 15101321423) (lf 15101321423)) (lf 3449251))) (node (node (node (lf 1122439) (lf 123154362794068) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 8486421118188385828936) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 1103500667773452336) (lf 15503777987) (lf 15503777987)) (node (lf 131407411765419) (lf 7969732118148251156512) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 1080949679992766492) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 1117024657037197396) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 5903651732698609958920) (lf 6376005711) (lf 6376005711)) (node (lf 3260675) (lf 7969885260326791331908) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320429716) (lf 1053947878001082420) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091763) (lf 108860778528776) (lf 105015777091763) (lf 105015777091763)) (node (lf 14966907031) (lf 7969669056758351577100) (lf 14966907031) (lf 14966907031)) (lf 3309887)) (node (node (lf 1318945) (lf 1026930678686318664) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 1103492969715548186) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 6272631657866327261206) (lf 53332287299617) (lf 53332287299617)) (lf 1026906483658555403))) (node (node (node (lf 221195) (lf 1026943867054456843) (lf 221195) (lf 221195)) (node (lf 101166882275464) (lf 8855446071655795523656) (lf 101166882275464) (lf 101166882275464)) (node (lf 4899512329) (lf 1103489673596534846) (lf 4899512329) (lf 4899512329)) (node (lf 16175194287) (lf 7969903257133114802212) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 1080992563899269148) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 8855464099248444571744) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 7231871349203642138632) (lf 16040714439) (lf 16040714439)) (node (lf 3244303) (lf 8781623067663315697738) (lf 3244303) (lf 3244303))) (node (node (lf 837756402579759250) (lf 1035926877187506228) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515703) (lf 134702523580428) (lf 1515703) (lf 1515703)) (node (lf 1777865) (lf 972878683977744396) (lf 1777865) (lf 1777865)) (lf 3457357)) (node (node (lf 123705863938193) (lf 15705260218) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 1103475378200330276) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976446263456) (lf 7674611229068567592982) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 819754097288069172)))) (node (node (node (node (lf 1335431) (lf 112162668904459) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8486403099391829803072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1103490771497566246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7969885235038023893014) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 8855211860285916020764) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055131661) (lf 8855446073854818779212) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 1103500669920936016) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007267) (lf 972878686393663536) (lf 2007267) (lf 2007267))) (node (node (lf 12282159251) (lf 128654403862572) (lf 12282159251) (lf 12282159251)) (node (lf 12282405043) (lf 16442933274) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579089) (lf 7305766411889671651336) (lf 132505178579089) (lf 132505178579089)) (lf 3277089)) (node (node (lf 121506840682637) (lf 9150620987438333214772) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844221082) (lf 1103489670777962516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 7969714097152671875092) (lf 14832853149) (lf 14832853149)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 109960223162440) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 8412724209487914467392) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 1103512761998884906) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121098343) (lf 7305676349792728727578) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695919) (lf 9150449837458353291292) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 128657893621844) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 7969624018563054534664) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007229) (lf 1071965575314260038) (lf 2007229) (lf 2007229))) (node (node (lf 10805747849) (lf 9150666019036560490540) (lf 10805747849) (lf 10805747849)) (node (lf 101716973740181) (lf 1103466580228128776) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 7305577262904345001996) (lf 48933972254741) (lf 48933972254741)) (lf 3309873)) (node (node (lf 6375596055) (lf 8855473083357955145782) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 1103490770423824406) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321375) (lf 8781623037976501747732) (lf 15101321375) (lf 15101321375)) (lf 3219847))) (node (node (node (lf 1122313) (lf 126450682986507) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 1035937872303784008) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 134702926594110) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857655943338) (lf 8781541979780278698016) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456905) (lf 1117012564825276444) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 1035953273251348580) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 7969687068957837836296) (lf 7449731147) (lf 7449731147)) (node (lf 3514795) (lf 7674755370644922777670) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 8265042163909842763828) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1103503963624030216) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060287819926) (lf 7305631306099873546252) (lf 122060287819926) (lf 122060287819926)) (lf 3473729)) (node (node (lf 10625756950164884652048) (lf 1117002671233892424) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819325087) (lf 1103473178908606496) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401054597152) (lf 7453223278585886048278) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 102266124468235))) (node (node (node (lf 42334217805837) (lf 1117015861950873696) (lf 42334217805837) (lf 42334217805837)) (node (lf 1342097980609806346) (lf 8855464086054305038408) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912455614661) (lf 1103503967247908926) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943823) (lf 7969885243834116915238) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 8855247897879028072492) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 9150621011627589025888) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 7969741112153366380552) (lf 53331750395977) (lf 53331750395977)) (lf 3195157)) (node (node (lf 1286173) (lf 1026940573888315444) (lf 1286173) (lf 1286173)) (node (lf 1515701) (lf 1103492968776024076) (lf 1515701) (lf 1515701)) (node (lf 122610379350219) (lf 7969885229540465754124) (lf 122610379350219) (lf 122610379350219)) (lf 3490133)) (node (node (lf 15101075617) (lf 1035951072080609376) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305052832) (lf 1103486373316771876) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789635) (lf 7453277321781414592534) (lf 15369789635) (lf 15369789635)) (lf 918833285130780683)))) (node (node (node (node (lf 1597603) (lf 125356808634379) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 8412634137495366893632) (lf 12148056227) (lf 12148056227)) (node (lf 55531042054213) (lf 1103500667102363686) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 7969903249436533407766) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 8486313007608072929308) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 8855464088253328293964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053955576194228418) (lf 1103503968992739416) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1859763) (lf 7969903263730184568880) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 1035947772606201900) (lf 10671546515) (lf 10671546515)) (node (lf 12550856883) (lf 16443064362) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353681) (lf 7674728314962298044424) (lf 132506252353681) (lf 132506252353681)) (lf 3309863)) (node (node (lf 8117414157133615939724) (lf 900822192269885494) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 1103496267847827476) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197264028) (lf 7969786154746709934100) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 112159246417996) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 8855464081656258527296) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 1103486374122078256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584129097) (lf 972878684917268506) (lf 7584129097) (lf 7584129097))) (node (node (lf 2214731789) (lf 8855337961075482624028) (lf 2214731789) (lf 2214731789)) (node (lf 846771849111306380) (lf 128658162090068) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769924) (lf 828743704423596040) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1949918) (lf 1071975470918910040) (lf 1949918) (lf 1949918))) (node (node (lf 14563844233) (lf 1008908583192756276) (lf 14563844233) (lf 14563844233)) (node (lf 9002857885867424759956) (lf 1103473177297993736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531272257522401300) (lf 6124994649384040972300) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3473717)) (node (node (lf 12819112095) (lf 105565599203392) (lf 12819112095) (lf 12819112095)) (node (lf 1432179319744348190) (lf 1103500666028621846) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14967070927) (lf 7969687076654419230742) (lf 14967070927) (lf 14967070927)) (lf 9060384779))) (node (node (node (lf 1188989884648439812) (lf 136347495596043) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416508041) (lf 1026940575230492744) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 134703731900490) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090855) (lf 7969759141945038684196) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7674638256168252833928) (lf 9150593952646429409308) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 128658297274470) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 7453205256490795139080) (lf 14027448523) (lf 14027448523)) (node (lf 3227913) (lf 7969930297422576746566) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 8855337974269622157364) (lf 120407194837147) (lf 120407194837147)) (node (lf 828762948696850582) (lf 1103466580496564236) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769429) (lf 7969732107153134878732) (lf 66526963769429) (lf 66526963769429)) (lf 3162439)) (node (node (lf 123705863954589) (lf 123157785346132) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 12349341728) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 7305658333195195957270) (lf 123710025179297) (lf 123710025179297)) (lf 119858310512651))) (node (node (node (lf 81000834017453136196747268) (lf 128658162376804) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 9150620998433449492552) (lf 129204227498147) (lf 129204227498147)) (node (lf 936859236700815496) (lf 1103500669115629636) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8855513644349823500462) (lf 7969786166841337839658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836931262867980292) (lf 1026922981165400108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686383) (lf 1053968771943546980) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298454544) (lf 7231916385199915925512) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3277079)) (node (node (lf 18143888187405) (lf 1117012566435889204) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 118756651761676) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 8191327223218675843084) (lf 121510733373595) (lf 121510733373595)) (lf 3244383)) (node (node (lf 2617548835) (lf 1035953271103864932) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1103492970386636836) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 909828289865531414) (lf 15504007331) (lf 15504007331)) (lf 119858847449099))))))
set_option maxRecDepth 524288 in
private def p25580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44c384815a9fd719642fa860304713f9e1018fe69eeb3dd40304fe989de10142294fe79f2a09da7f2c3dd05ce1afa7f1c1af01ce044a7f0c5190d293f7e2878694832b00ec06882b7032a024a7eec01b01e60cfc11c4fdb8dbe01627e7c1a702f200940ac4fc581aa12e404b4fbb880a10d27dac0590db61be43cc4fb38dfa044a390c071052a08043904fa98b3207ea7d3c40b08121a8a7c0c3dd05ce3dfe2d886be9efb01647bac6db0df2044a3dcc0c1005a0a6c3dc4721858a1c823dcc06d1ef91ede2678f748f6b0b247bf47af89ba169a3d3c4d51f011e8e0368fa68f3b06a47e7479b80aa3f123ccc1a91f691e5e0368fba80b3011c02c405f808e017a02dc04700b50906025824080fb01b403e407f80da01fa0adc06f02b510fe026843e80f301b403c443d809a10f2221c04d088511060268440848b012c12241138092044a08ac049022904460248110891301cc244407b80da01ea3c6c4fb095109de03882768adb1a942b647498f5e1d223b6c7b90ed91c9e3dc87268e171ee438546cb8f4e1b2a3b3c7b51f651d763da87668eb71d743ad47438eba1d0a3c5c78d0f151dde3c687768e231e34388476f8f461dba3c7c7a30f1d1d463a887988f0b1d443c247718ea21dc23c1c7830f391e063c187968ef71e6c3c047178f361dea367c79b0e2d1b263db86c880171b3c00546cb8d96002a364c6c900150566061804702b11d8e025876281cb069c0724f1b81b63c6a308c6a70c210d06354834086871aa41a1425580a60952229c05508a5185635386148c271a9c309433f8d520cfa1a2c6a906890cf6354833c9e5b1aa47964ef580a63bd27c8c2e71f2d05667d4805881cb01bc072817902b11cae30080208d5f1e8c395419b818a3e420ccc19b0d7206622b6c56d0d5d3f6616480c907c20bba390c72104ed3f5e29685909fab14b42c74fd38cc21b123a7c7830e9d1c163da87049fa301b4060829b005a01e27e7c0e302213f3600e84369f9706f405c4fc9803e10da378c44b0aa9090e025824281471bc40514fc78ae617c27e2c0dd09c202e27e1c0dd1f83138c05c4fbf85fa02e27dec2ff01713dae1f081d48bbf177c2aa47698ebe1b6a3b1c2cd1ed51d863b086ef8f6e1da2376c2d501710c2e18580b8800b028c37686ef0f6a1e9c36d8763000a10f202ec05305ae02e2002c00500b91c7e1a4871e9f77008c03e4fb98a2e02e237ac6f501453ede05186ed0f6a1b6c02e4fb5808e044a7d9c6ed01453ebe0238fae9f631b7c3994061808e01827d7c02700b13dfe1f082f29eeb173427f471f808e3dfc3c1871f0482001c0018f749eff011c37187011efd1c2637e87088ecb1d443b24fad85b61a327d5cfa107cd3ea67c981d49f4f011c05e807900b63e9636f86ea84eb01c413a4fa38dfa1c527c7c0d305663e3a7d0c7ad0ea93e7e2ac812f0aa11b5e36b87769e6b14ac2e947ad8f5e1eb2379c6f301451dce3dc87728e431c8479a82ee9f3b18cc5004f9b84ae0d6a7ccc5130d253e5e27280b89f13033c7c44f958f6a1c8238dc7a70e353e4e38a86df8f4e1b7a7c8c04b004a0162374c7b70dd13e3e01d80928e471edc3914f8380963e0a7c6c0a300f61bb43da86e69f17030414d82f09f1300cc0494f878dde028a7c2c7a70ec53e0e10182429f03100c2214f7f80b200040884f7d80f20bbc398c6e90f6e1cc27bbc4df01711cde39b80a28dfb1e9c37e47378de23cbc08846d18da21cda37cc7b50df13dc60248f768e333dc438c4f7b85c60d7a7bcc7b50e311c1e3db87068ebf1ed43af4f7781ce1b3605186ef0d9a1bf408946ff8dfe1e6c38e4f75822201647b9c6f91ee31ed436d46f78f6e1bda7b7c6d10e3d3db616f828c9ed7080c12047a181e205d236ac6d50f413da61178f388e97199c36046d98db21d2a36bc6d70f613d9e03281529ecb04741af4f638112131a39dc7b90e753d7e3548f5e9ec30ba41f14f5f862e0cfa358c6a50d611eee10580208e8b1eec3a2473d83a60f92369c73d07ca1b4c3aa4f5d80d6120a7adc5950d753d6628b86928eeb1ebc3ba4f578d4a1aba7aac39707320c941454f538e1a3d463d7873c9e9f0854170828a9e9b0eac35d4f4b85be0a227a4c2dd05151e262ca8495097d14ae3d687af0f11148629080ab0a55183e353860e9e8f003c00e84329e8b0824103839a9e870e5c1cd8f41840e3cfe16f828a8557081c15582889e7b0f1c1cb4f13881a3c4a79dc4e7081a128a79cc6a906e60e9c19e4a9b95362a7e54f86310c7a2a9254fcaa90c662a8a54dcaa1153e18dc54d4f379e6e34c422e8d289e6f11c42308d269e6b1ed43974f3387460e6a3a6c7b50e993cc61d486ba9e5f1e6c37f4f2d87420c6419e4f2b81620082105c20904161a8a794c4e909453c9e346869505b63c9627880b89e4716642614f218d3a154a3bec7b50ef93c7e2cc84c69e3b029405681fa8d671a943594f1b8bc2138c2944f19816607ea78bc3ef1e2b036418a4f1389ce1272788c5e50d7517662ec86ba9e1f1aa411786149e17101c7854f0d89c2015423b840508a53c2e2578f0989be1272783c52f0a621a8434c833d044b08dc11280209e0b16741d886ba9e071a641d58f018b3a1aea77fc2e105193bf610682889df7166435d4ef98a0e146c05c4ef781ee05c277ac20d05ba0952779c2ed0539) (q (ReplayFast.packedGroup 6 0x189a3c1c4b50ed7101c24e465d891219743c1876aa26b024c04b9133874a3c02898c52f082a1a8a897c041086d44b62ca848d0b7144ae0c5909ca253449435151278ace17a470d8ef8948f290c3388a46a24b13ac3258415093d448e1cf86baa243199c35f511f8ef20cc63a18330a23b04748759116a237166c2f65119879a1b0a88bc52d0b12445621c8558a22706fc85c511186fa1ac2155c5f51fea0aac329510f892a1312886c5f30c1d425e308860f0086425a885c425085a0082884c37700d605427e6c00f1f99441e01e809aa12b42543c95105844e0d12881c44b0c5544061d3833ca1ff03e429d50fd8d3a156287dc1f707f543e63bb8538a1ef167426150f5884214e2879c30f0d2943c6035856f21df112c24050ed8cbe1a3a875c56f0aa543a607e90e7865e1d0c872c7b30d59438e19787430ef115c62b88f56a093134c82450e18a5a16ec2c846d9869a1ab436c87b2a0ff1aa483f5067a0ce14ea86fc5b10bd5437633086929ab705f46ad4da39b4638fc0be8d6ea1b700f404b50d98426085435150d7a1360ec404a50d581ba149a869c49f094643462ca888c86af01cc26a87668467084c07982df03920e341ab8f4b07ba0ca411983a906ea04241a250cf838a0e440b750cd81b2432e0df80b8a19303640e080b8a18f0b5415290c5840e0a2274cce551d863a7474c81bf21793a661f883eb1d3129f6320863d14f929de31b863b0c6629da70dc0511c35210e77a826a906b431441a841f10854316210841b1075430e2b48f569c3701542ab4ddf89de1afa266ce1b0c36377a220c4cd08be411c22050c18a8a104435f862108a542fe312825482b706bc073815aa17b0b641ee50bb9fb61baa03ccfa500f1401e05e8023200617842918177200d42e616f80b8a16f031402c46cd80921b32384c0e302fa06bc38450b580860082859c5fd0d4542c604582bca15f0b14100829504e942b626d8619087d0bce34282f28873139c21c50ab838a0e4416f83dc8f0f0e447a545d18f0e1742854c5670865429e0698096a14b3d443aa50a38b3a02440d145758aea1aca850c107067d427e113833ca13b03ac0b742ab85c20aaa21cc40d08a510c621880130871426e06a8096a13300f425a9097880e10ca84ac743065912b621084aca1270dd41a250918b2a0244847c1650341423608e8558a1170c3c3475089874e08bc1a2508781b217a40e08f26a10b01ac0aa50838a3217c2840c69d0c22183c0218409086541fe1d386baa0fb0e9c19f507b823a0d7283cc2811e6541de2ad85e8a0eb17d432950738b2a12542c450718b2e41b2837c5f70c1d41b60b2858a8a5714ac356506b8bf20082834c06b0909419e3bb87b10d59418e18783faa0a31a9c35d47878f0e1dcc29d504d8bf217dc0104fa182ca2236296858a86170bec185487387461aea410c66f017115de410857710e616c482686be91131ab47d083e490cb07bc0ef80b890af0bb414f483185ce19fa410c57710e620c4432902d0aee21cc2d688570d861afc327882090fb03f40c2482180de01c458f8bc710420e1c35d48578d7e13ac33f82e70d8520c62c988648fcb0dec1fd47d18d2e194a386c2810ca915de444857710ca418c41888210fca1aec34c86a510ae22342af870d20a61f440b285bb0b15200e0a0819c8fcb01b4038905107460e8438787e510061abc1508219043621f4832c5f50c21418e410886520bb0f1c445c5bb0d85211e14083948aef15dc82e87d08aef15dc41890530e1e1dbc432807300da165442390570956222c830c4f520bf1984346457780de01cc41083c70d8621942bc857717a141762cb8864a0b70b8482cc2070515415e039806d20a91eb618083f28e1b1eb4386505589f612aa829c06f00da060a828c06f00da0e943e8818383a6060a3d6c7ad0d59413e271851f017141363308888a09716542c74e43807a0252704c4a10946101c78f4dc19b8206bc7044dc19b8236ec0db8e429b8306d40d881b91b81400e06d90029c1306cc0d88e08a093100c232843f208f1da402d4fc18382036c7e0504582fe01e2821c029018a4106237805a8de717ec32943bb85920f84379874f077540fe2cd81a2a07b164c2cc8171001e025281dc033012940e616d868b09ca19fa2dcc5b9206f14b42c45035838603c40b745838b063bda819c5730bdd3fe603c8ff903ad40c61f081ab02b140be0da8349022140b629685930b52162207bc16f02e603dc2c44eeb804e016a395c6030e553b5e77584cf09b23b5a775ceeb099a3b6a815c6210d4540a635486baa04f16c42f4440f8822103c3515025875e0cf2811c4bb032e0252810c34901c61d8c37f8110a03f3e9c21943ef87de1aea80ec4e108a5406e33686bea03307fc7d787190481405e18b833ca02b01440e480b89fcf0b347f3501387da1aea808c5b10d85403e3b884fea01b19dc35f500b8bea183a804c6610cad3f2e0288fcaa00f129403d5005817a008c02c50038bc207ea800c1cd07b90f161e280b89fff0b640e68fc29e4b07347924ffd87fe10f2331c66301713e460e480511f213fee0eb807b1ff31ba43894ff79f4e10d2792c2e71e493fd62fa86589d5f15247574eed9dde13747764d738c3a35ca7f9c32d0e761d4c1f14ff189c2148a7f7c6db0e0a03927f6c40508653e8e7d181128e13) (ReplayFast.packedGroup 6 0xac436818919a606840d783a50762044c14486fb19f61ba403d807f018220ba436c04f00aa32c407c8cdd034602fc3894189809e01545a681890d75213e22a8019001a10cc02a804f097211c4693484d909a156c02a80510aae16a42b8884f0ac621723cec0ad002a1e7241ac04f00aa014466580ad002a06d40d78d1719a61e760c4838702dd174600c800d0ba11c4e027805500a2332c0d480e300a633c405780ad008a20d40eb87150e261bf4383879d205e0d1c68b83e907ba0e1c0728cd2906b0154027817f196202b40528055009e0054006817702f245bc049476182fe3fea2d2c055009e039e3b08d1b08ce349a000c0e70002015402785a51b5e342a2d2c0e722ee015402785a50282330a417c2991a02098467247fd80aa014c31542cd858e0b322d2d1770002039c2d2476188ba3e3237ac45510690b361668cf88b4b013c22c81411981039e23780e680fb0a6c03e418b88e63b32073c0550002119475491770282369a000c45500320034219818b0b4a039c0008465009e129426c8053008a331c65e84af198a100c3b045a588ba000602a804f0002062c6d5847319850eee2d286f48317062c0a091768003062c8bb80e708aa00040a085e300aa20fc35d85e7003200346ca83bb08651e9e056801502ea117e1d281708777013c02a8cc300a2362c06181b70b8e168405684a5095e12e42898da91a6e01cc26a802310da36441dd80f702ee3fea1ddc04f00aa330c06180511b16014c6cc80af014a01141cf83a3070e0c546d28d9d06920eea000c45500aa062c8bb80e7016202940288523095e05046c58da9036e135402a80b1014a148c0a084b91a6e12bc6d48019001a10d40278055198602f4011806d00a2362c0298d990162029429184a50a5201148a180011b3a1a2c6d8861b105e21c20c5c455107e10648bb855b01ce015400c800d197e117c2198435095e1e9c6d087fd03161aea3fec04f0b42014c2c6884d04da0864117853f223e1ff23d3c45f08aa039c232804f0032003421984af1a1a1294201804f00a633b426c80450ec318743b087a68ddf1bbc244445f809e45e422f84651a1d117e8bc845f009e2d1a8bdc7030b4b1e142d25179809e015468584731d6132fe22a917701ce015400c800d0866166425b8595197e11946d08eb1027621842e68e52997f013c00c800d0866165425b85991a1e32fc09d88610b9a336236bc6d70a7121b6061886ca2ef039c2d08e1a8003031416387670d9a1b6c0008058a2eb11842358d1aa2e7015402784651e6d45c623784751d9d3e0e1668f828e3f06d438f45d18b3210ca073c0e70ba216c470d516f99a645a61d1816e9cab014c72a4d2b9b5a34a2689cb5508c22d32598c6710d8120fe00c800d0d4e10d22e8c0e71662013c2e8883f0bba0504689483f8ba22cc48b48d2a906b20d441f841d10a145a6027845d0282343a695c5d1009e015407385b11a5517460738b3100aa17442ee814108e63ad62328eb08ba3015423281411d69039e07385d09b5f11646844dad88b234826abc47308ea3b7a598c055009e2cc46618d5708e636aa6abcb3101ce013c02a8cc31b5e11d46d685dd0ba315c443b863b0c821742598c465166121b60bd8d568ba321c48a1886c81cf171c5a780e722d217440278053197a015466184550032003422c861d22de33022e8d1690b8e039c02a804f0ba2342c0a08d28a2d315c48b445d18ae245a42e84f8d88b2347a2e8d17101ce2d3c22a80b1014a014c02781411a6233dc29184590c3a129469084af1a5e3e342e8517188aa013c0738b4f00a633b400c800d08b21874684916f886a450c2e8c5d110a945b62f9861090f718ec320887aa2d71a742aa4e55809e09aa5cdc2d10e3d039e5cd80e7169e0154232847522d6050409c8e54a2d70504061846f08ea115405880a500aa3b3c76f8523094a12e46bb802300b21b74374807b02ee00540068377021945a62b1855d10b92e6e2328b9a9f1b100c26986170ec2110a417c07300aa01446c580531b32011432d82d30c36135c316908b028e20bc6ca81d303523e325cdc0551735039e02a80e708ca3682073c0e7027601548b3c47508ca3aca8b2c46f08ca3aa2895c45b1d55039e5a7845508ca02c4052805500a23ac46fe8e530a46030c8958e3d01ce1e6479786e100b2008c0148d6d09723aa2895c0b1014a148c02a8c5d0316221405880a50a46015462e8f5a831702b400a800d031644ac1d0810ca17711cc6854e2b9d020a5c74a4d57804642ec03d4d539aa638ac0be8d569aa705fc0bc8d52a2c700940718fb4a2c312543294b4f88e6015422e804f169d457e04884c68ec31d84244515d880612228adc1af1ee12216056801502e244cc0ba48098d4215623f5c7eb1012086c44251598f56455e39d832c8e6f0d2439b4b31809e2cc2667d157194a05f4667515782fe05e46515155a2a2342a8a9c055009e1174685437186e21ac28a6c3a522991f1e41b80fd0f8d454622f84691d51453e02a804f0905187e02a804f1a6a187c6944fb19f620bc2851c3b1214545362cb81650339452e02a80530cce18b28a4c3a10d75451e2cb86baa28b00a422d87a2a287015402991418be618aa328c64f0ca2189a89fc3a3072d44f62cb81a2a27707fc16982429e573cac229513989de114a89bc6730bf6))) (q (ReplayFast.packedGroup 6 0x3352406c6fb0225169641a85a48fd70dbc1ee462d906a01ec11e800b0b4a1fbc345805300aa18b41c0830504c20ddc30a804f08b221ec3f58ce28fdf115405880a50ad614a23e1c45916951e9e05780a506f60c523a7c04f08b2336a2e8c83f0ba11bbe0bf81791aa901ee005846500f6118400546cb896632ba03dc00101f20144027807b0299187e16383eb81921b3203dc00b22e6013c0298cf7047a000403d83eb1a320d241b6837503d220343e180fd0fdd01ee22a80b1014a000400587a70a4612942948053009e33dc071823d015a07ec3a781770dde32dc01586cb0df61c043748f6f00f60304682868b1a6a187c130913b19d11b2e0278b5500a633dc81781131a3206bc3658cd68f3b0f9c2eb878b0eb11bbe0278b5508aa17446d6423d809e20d411e91531a1d08f6005804f047a20d46d7423d8002013c02888351992038c0298ced168a002c22a80450ba232b443684a5095e12dc68684d30806044466c86ef0df640bc11e8d07035e3344365c79d0d7508f641a804f000201440cb8cc8822300ac03680e3035203fc05f86eb0dce1bf43658767047a044243bc1a901fe21c67d986ea90db1154427c019001a10ca2e8c0b1014a003425c852321ae174435d483588ca002a3ccc4d322b91c560d4819781c6044a03fc1b70225002e02a800b032e459438a800b000201540cb8c5d00fe009422a80b1015a029400a84731d62179c29184a5096e12e46b680bd00b21b74374807b02ee05f478e8e3d224605ba38ac00b00aa459c0cbc07f001601540cb884f0e2a11d474e4715909e115441a883f00fe0004005879900aa115405880a5001a1c546ab852321ae3c423ccc86d08aa01546ab8877110e11d406280b1015a029402a8053008a39dc3cc8ed9058e066c1f586db0dba1ba480388711dc5221e00c800d095e10ca43bc4751aed21c60db835690db015402884751c2d213e0a3807e909b06dc088471f858e031438f483580fe002c02a814722e120be17683e68f4f178470d4799818a015402980511c2e39dc7618713858e1c7a0cbc713032d062e237818a832f015422a8019001a065c0a3843322e10fc61308610832f0fc43a7819705d2073c02a80af015a02940a38d570d761e9c0fd85131e2e0e8c3cc47a787e21d3c0cb82e9039e1aec1d2879986de11d402a805300a2385c6bb8e991cee02f437b419780aa065c0a387148e9f02b4052859d1f511c566ab84b922e11c4e22a8055107e06220cbc455014a01540068095012e065c1d886bb0d4e20fc37a8c7a8def06d45cd407f80fe01545f2407f80fe11cc005407f80fe002c000805100aa385407180c3004a3ed22ecc5950985056e0bc815a899b02bc056838707b9063e05680a5002a00340c79169012501fe22a80b1015e02b4052805500a6014400a801700fe06a40d381ab035a36f47028e190bb21e9c1c3858502de1af42d683b10a520a2432b914b099a221a2ecc07f0352014402a81ad1c322edc00580010bb2014402a80c3004a115405880a50a4612942378e0b00b212e436e8d490dd203fa0c4c46f18f501fe37b84550162029403f8523094a002c00080c3004a015402880590db61b7437c86e901fe06246a446f78162029422a807f0a46002c00080c3004a015402884b900b21b6c37c846f1c160626071879880ff002c00080c3004a062403f42cd8bc61aea0c4cfdb0e2901fe2e3800b0002030c056805500a6014400a81d702ee05fc03f8d611aa635240b78189070e0e2c6b890211acd06260568177002a0154000800b00fe354c0b8859302fe01545ba86ba80ff05e40bb80ad014a005400680950b3212e4259807f031240b40b8418980aa2f3435d407f814a05dc006809302f2030c01280ad00aa014c0288045002a0abc15b83a302de391c7178e371c8a38cc6de84011f5e038c38486dc801701540278001015e02940068b4d1a1601fc694818919ba002c1668d270bc61bdc05f80c91962340435d9013056a435c28983148def178c2e3804f00aa2d3438986ba859b171c027805500a2332c0d480e302261bf438a8b4d015a029406581d70e2605dc0bf81791962334c81e86ba8017013c02a805119960004685818919ba06a407181130e021b4479786fb08aa002c5a78d268017013c02a8cdd0162029429185290d02002c166802b005e32c425c8d1a859b1294374804f00aa014466580e300a633c402280ff196212e468d84b3059a349467d84010e110b36052800d01260a4c0298055009e33c41548d01058e032417840ff82fe0b32005c4a50dee1ba4027805500a2332c66e80e300a633c407c80af008a003400b817721460dfc65884b90966346c692802f080203fc384807300160cac67d81ff0516339480582388e1301c410186c886ff00ac166c0bf00f5062602a804f00fe051c694407f809e015422a80ad014a0064006884d0aba14dc2b08d1b086601fc16681890b3207ec1bf8876859b013c028855b01f205320c4c04f00aa2d3435d804f00aa014466580e300a633c441a81130e021d3c0c48cd30f3a345c1688349077d0626027805500a2332c00c800d0866014c67880a500de1c2465890990972024c6928d27055e0ad42658d01059a03347b8407f88aa213400c800d00aa013c29b8d1b086612942ae80511996038c07c80af002e05dc2ce884f1962) (q (ReplayFast.packedGroup 6 0x15845364d018d3a154267fc429221933f62f9862699f703c40b84cf981b614a267bc6d3065d337e1e386c291a7337c05788d299eb14342f448d391a61b0c1eb86bf09d6128c67a84070a2a022c78f48d392f62ab44698ad101fa2b9c2af90e699eb128c00c90b899e703f44744cf181fa33be0e9818699db1ddc29e4cdf815e1a9435f84eb0946104c20a8cde99c703f46714ceb80420c9c674c5310d45339e07e88d299cb14c4090855899c7074c1f3c32f214a0f9a670c0fd11c5337e351838d0d85337628b869499b70f5c3614cd98ab61542655ccd509621a52057c0af19553346225862c815f124424685950122221466c83b10342067c2c58535015e0b04103803f19a102be05780d903ba1bb266cc885091a12440b1815f01220ec466c82c1015e0c0c37640af802e02bc1484cd9840e08a46684cd58d4a1aea655c59519562232669c3010581334614880af0041333e2af90e8999710bc11a86129957331c6554cc991e603f45674cc787221b0a662c63b15d5330e11586128feb00043fa4cc18456185265fc55d0abe29e265ec22b0c2132ee17086909973000441b4cb585c21a3a655c48d195532ce035814c995732ac05480a70522006c0b74cb181d60432657c1d3149514fe07e90e30a7d32ae65586c2995b2cfc1a48b32994f329c2e485cf17d932ae16f90cf038a005405c4ca980a201542ac4ca797d6173464f4ca58aba157c4b04ca3817e3fe25f2c0e91fb92f36296911c85e703341794b4f8186075a220c0c7088101f6016807c967711948b84b358b2a443a53ec63314f929de16c90cc8f6f0e948484275859e09d2065c0cb0f6d1ed606487b48f47008c3d1480d8b2e20321a7c4cb069d056e0e3815a94e70ebc85040ff805603fa4acc59d22bd22ee17290be910f035486b48858b2e3e8243dc1c1200521de1b9908890e303448114797817a1e5a436c39f1e791b5e18c86d68b07071c2c1464d8c9a3d3a427c2dd1df920fe01d8238906b128424f801f082641b4147480d82ca16323f7c1650fd7162c350839a8f9b13c43e4c2e101711f0e7a9832e8f7f086c15047bd80e201b410d876185421d3e39487379ea20cb2384c31f06b51bfe1e386c08deb0f3436046ef8ade155a36bc3a107291b3618c83a1072d1b2e06a80988d930a547ec465d89d60b84327867e8c5b14b42dd85508c3f16ec44645e3807e04322eec63d0c6e27fa2e8c63d0c6e2bfa2d2c6ef1ab638b2266c0dd01b217ba262c63f0c72190c58144a7894e3cda25dc95914aa03f445d44a788ca355a244cac908422a92221c6310c7e18f453f440194f229dc5394079804601e208ac6ff02290fa6067903a86ff17fc010434f8802129c244420d841a3d2203cc0bd00f2016211ec6010926194a102c025216d063e102825482270a0415c400b807a024a000c00b08ca0002088c59d03450006027800100a22cd203dc0e3004a030c7be402f8dae1ab2000c00b000208f403d8835005e044422e811308aa051c027884f094a063c59d42d38dce1d74244418f8056038c43b4113828e038c22a8053009e044c2e88cb3194a329c03984d305a6063c65542d38806134c22a884f094a013c02985d1194e1fbc340868b0c3a32ec169865c8227051c0718053009e34b467a8ce109a6100c0d481130e061d9430e8442822300bc22a8019001a10cc22a807b005e221c41a823d028e0004071804f094a12d41a78b4f19c206a4088434f906a002c027845d1969063e16383ea82b716140b8402f906a01ec11e81470002038c005845501620294027862d0b4a056c3a781a9005e148c25284b308b232bc088c17f10e20dfa022c6990ab100be0a3818f0e9e12ec07185c70bba0fa41ff802f008a1bd41a786a7059901160d4804f094a12cc022809d09b21d8465c404580a6013c02284c519d6044465544c58352038c029804f01921d84653861f19710d3e052800d21ae0d3a1f4c1a900a6013c6778cff1a460b1c06484d90d990d3e0588019093e12741f486b70dea178c2fa84cd0b0e0d3c35144bb88b2038c22a80b1014a013c66d8cff1a2a06a406483e11f46076c0ea85c702fe1b2c291415b801601ec41a85a5031e18b411e81470002038c029804f008a056c25d84d308b233bc66d8cff1a2a0b1c0d480c90e6d12ee02787bc82b7002c03d88350b4a063c316823d028e00040718053009e011400b84bb19be33cc68e8d0303520ffc01780c9101a1c1c37486c90e1207fc67e8ce7098a1e1c0ad8cd4898b0a4c1569045196512ee11e800b00f620d42d2862d000202bc05684d309760fa426287eb0d6e029400683a3226913160c7814701c6014c02784c519de33fc1638cdb07d706a41f544c58d7213141f485e306de13322f1c0f9009e333c0cc87cb08361f2225dc00b047a01ec41a85a5031e18b40a3800108aa02c4052804f0976178c29184c50d6a16742ca8885199e1f322f1c5e30d76013c3538b4b098a1bd225dc4d301c6014c02784bb0bba0b345ab8b39167e2d0c30fc1b70c3d12ee22a80b1014a148c25d804f0f861aea0c7c83f00e6013c0c784b30f7b116468e418f831e115405880a5009e148c3de82cd0f7e106c5a5483f80da013c22c8cae831f01bc0368071015e02b40278015002e063c6518ca907160a241d8816e831f01bc03980a5009e00340c790d70966) (ReplayFast.packedGroup 6 0x21fc38450458ea620ba81ec4190c1540ee1768ff29e7f1a948998f3ea0471b04810c4f10d8534762e184490aad14062808d1c9e7f063479f8fab9e9e2b6279fcf370ada1a941d28fab20423cfc20e9147125a2482810c6a5074a451c4bd4fab9e9e298a79fcf4f151d3cde1bc86b0831b3d3c0c646d58daa1d5a0c6c18d1f5625ea0c6c3a520a20c6479f818d1e6d404e86a80dd016e0c52803c0b50a4d29ce1bb8a72a0070c647b44ffb8a5e1a8a7d5c32b1f553fe601e81a09f5715c47d54fdd84b218aa7edc42d0c25200e0a388029f7b14b43514fb589d2127a7d5cf4f1f5625ea7d9c66d0a121a327d5cfab15cd3eb622584828497092c3154f6586de3d927d5cad1155a157c7d4d0e50d5a1d0c3d5832d0ee6086429c84190c293e8e1038d369f1b17cc3094f7d8896189a7b8c37b02a93d8e0ce81a101a2025a7b0c03704d53cfe79f8f430c213d5611886149e9f16ec4424f498ac62ad24d7c4290c1d26a64d7855d13513cfe34f85f910b1329679f8a2492a7254c4b089890aba25d24a9cf49194a158c4a94f4992ae15844b54f3f8ac6284a79ececd07293cde11783429e6b0fd413083f69e3b06fc0ce4f178c86256a788c9990c86257277ec9570c86261a771c3971d9b0c9419380209d870f8472c4e4f9c9e0f847304ea9878e0fd274cc3b50d8538be1928d3785aa0a2a676c3c71eaa0e64673c2e10d8133561ca864d0d4532ae203849e971313ec27b8a6496cb07b41fb4b05876a1b4e369832c947b03f419743e785da0f9a4d6c07716c924a6494863d0c8629d2494cb050c822a02488c2ed04363fca44ac03901a6024a43fc20d072921661cd8f3f072d1fbe238846b08c23b32250c69f07290e0e79a86ac830701dc0c140b18bf2088430840af815e2ab405780b10fde1a94361901b07aa0f5c25184a10172104c20a86a3070621fa3f7c0af15ce02bc3f7897b01623cec80d84a30d7e104c203866f10b215442ad8ce720cd1e4687c879090ff0c44655485999b602e428b859d1ec51fbe057901b09410e1e021843486671a5c31342a38b322442057c7ef19b602bc35f866f091a216474c40af8fde165405786a70d76187c1c386c2815f1fbc2ca8fa1224202bc19988a1112a238c474821b065a1cfc3c786af0c1618d420c82a311790cce3f780af1d52337c2ca8fa11aae123443f83330d8633541c3861e866703f42ca892904360ccc197874119da1ddc20c841f150614ec287855b1c5d0cce07e91210b2a333c69b9067066610e42ad87390a1e14b42a985e90e8a1b0c08789ad076a0d32494c935171224a243fc0fd0b2a1afc3378a3d10fe0cbc361873b076a0f5c3a980b907ca145c0e781d30bda2bb2754c48d100a1b0c1ea83d71d3302e428b8e7786221a52723c55f1305391630a8611085e41aa71ec3b51ec138de18783f29c673eb434a4e2f898e3e242424e0b8b0e1a8a151c50f1fbe131c17480750545381610d8dbda2b21ab26d7c311017124a66ca89289b3b14b4694c11d0aa532a628985ec9713419c28990769223144c2f448c586223ef241ac50f0d191fbe05787ef1b5e20d446680af1b5e20d424388c5122e2a2455f821b00ee0cb439f86af0ede0a8c6ce84aa918b36bc4b88835815e1fbc4888835118a22544718421125b086c84a860a906b22843f7c5970fde406c41a4911815e36f407e892d1a5224b40bb8911043632a424f801f003a004c11c810d171124b60bb892d153a01dc654849f003a004c04d810d16b536f6890898d132618cc31a899b0ada25726d7cd071952127a6d6c03b013536ae10d832c8fdf165c1d287ee9b53108467683329b4f1ac412e868e9b4b14643464da18d321aea6cec2e909ea1a526ccc4eb017134a62108d60996b0a2c16a8cb49953137c2bdc4eb0d190bee01d8094815f0e8c0578d290af60bec654901b093e006418580b91aa60af2654c0a7016a127c009809519511e4e19887929a6f34dc8334d958abe419a6c8c4df0bd10bee05480b705f6127c15e80130129354e06a86948af702bc2bd830504fa354c24f8019003a105484b910b0c1e185420a82350041362e1388d5b87d20b026a9c4df09d61a4a696c4211acd336626f849e8af702bc69a8d29074615ec8908d5b19b234b45668633158934b66a984211a5a23c46b3c0fd1ac30cbc676cced0e8134b669b8d2c9aa7354c69bc55b0c5933668908d5b157e14b466c8d369ab7266c4c68633132515ee35286c319aa1afc1c6857b2251355e1e986c29aa734b45534d37960e34b63568d2d0f5534d620684e7093d34b63b9853b0a7203f44718421118934a62cb81650b161a644394cc3880e330a693c1c90ab132a618282bc815f0e8c2ca848d015e336c36183d510e61a64654830b216202e2669c3a919a5348e31e864112bd341631e8641117d256631e863f1505234e1b58360815f02bc79d88d30b3a0ec404889591a0a348c0ba81a1033e3496091813b0aad348e00d801d052202dc2514d05816602d4682495991a602bc4ac86be9a3b144405c40b1803202c268dc52f0041345e7d586ac998f0474377495984f202441d8859d09d6128c00c840712b2331c0cf80db03bb077405c40b18162128a68ac41509453436185869291a702bc46989ee9a1713ac1708d049a0f1054203860e9a0b0a4400f84a29a0714c40104a6d8abe)))) (q (q (ReplayFast.packedGroup 6 0x56e1408399072a1a7c07a815b0cb13a0e2fd8e82a46b12cc01c909aa02f0d9c80b52338cbe1bca918c2e1237148be2af8dbca45b1adc35a819ca4570b44122522983fa193c1455227817a016a810d0210cfd365e17082909a7346cc3614bc38bd2036c2f5417d82fa2f0c0bf8b5e82fb05f40bc8b6082f734e46c9817b1b2d07660ec87358d9e1cd2912d0d9051103de0e2839101ed3d2e86c8f4a9b7706ac6dd522385a21d9a21fc40309a610fa910c0a7016a149290fc4df195548760e3816ea43701c40378d50a433007c00e83291f4d485e5758abd0abe2c0a90ac4952095484e2c985ad0b1536462d58d910b11470e0fb85b1238617ba908c11d02a5483e0628fb100b54836172818e9f93010c7e482388397156c6de40698aa215540e580b90a3a01a4241440b86ee102a905d1730042040c19f520987420d0a903c06b060d4816117916c8bfb17f4227862a881708bc0588f0f0c220d04205804102060082901c69d0b16163c20a8fb4a4031afc2dd91ff89d212728fec6a10aa547ee2fd8628879707841e583f8a3f30e9c8fc41bb873e0e641fb81bb23713d7e1b28f5ea3f30d9480b518f8086463a8fbc5bb22d147d62708550a3e70a1413c818c9f6f06ec06d8f769a17011c7db46cd8c9e1b3468591f30d321ad42c551f385c2193c2758d0b05220a3400f82a71eb6127a366c6cd015d47c60db819685bb0b7405c51ef89a6100c21e51ed851a0a2410a8652a3d7172c0d68b4ea3d3035426f84b3012a004c24e51e78bea19528f2c6610d1d478e3308654a3c3156c7ab51df81f245328eec0c500b5476e2fd870c9ea70cbc7a981809f27193c24f41d5818607547c9805a8707157c1c151d986f6054a430c86123af015402891d58a5a16ec2ac51d38cc241d2423c3a3108d4746386828109410bce16582f2a31b16848c649ab875e26aa831c3a720c544ee2cb913a9a17193c68541138746044a03ec0c100f946662c991988fd7165c3f5519187424642234c4690052016a38ec71d0dc2000e02c80030485456e037915aa39f144c32f849ea39b43dc0c64307889615bc24142f9860e0be405c51b18b2646c28e5c5b10bdd427e1d6909ea39313947bf51c78cfa1b028e2c56b21bd470e808856b1efe437c1e883cf09ca1ae405c80dd07f54706844874aa37f183c058910aa37b0eb435d4433808210ca8ddc5b70bd946e606d8f9690431b0417090a3073203d40b8466d8cda20828dbc3f3236b0b6c86451b387a20f3c05c51b18b5a17b2754c39f1d5146be035811d235b15bc0a84a6d94da29642b18ab69c6b1954427862e9737335c7208e35173636fa695cb3b1a5546ae090855509da154a8d4c35d04b20d8a8d3c32319d146962178f548bf3033c04b45b98b2e16e2190c6150c2217dc21942178bf208841248321042d468e34f835c8e0f1c1c36e51a1875607c481f519b828204fc137515d816e0b948cd45b9a2ba163c2dc81c70171148e26f8522a33f17e41118610a33b06fc0cc519b8a461a428bfc02102c23b8a11bc23722fd46662d4888ca1ef0e9487b4e838cbe1952730c84f0c51397e7418e97052e35ba6b5c1cd072d357e6af8e7f1ad60a647304d5f9abe0a5414d8d689abf357c14b8e5e8fd7058c3f5519785aa0b6c32a5097a12e41d28cac0430c1d464e103828ea3230c6419f518f880e008274dce9b139a15844ef4e9b8abe3a6a8c6c4d51dad462e209849ca2ff0ebc8bf51899c760f8471644ed89da114a8c3c1750339461680e91390d21460e0af858aa2cf1a548b3868ea2ff08948b9917ea3030b5c314517f820a0cfa8bec02500b545e620291729d37158c4e44e699d3639a414a8e869ccb3a5c73282951d0542ee22e90baa2ef04140104909921a157c484517386360c74010432386420c8a7e2c03d1f8945c6487892b0aba246a2a1c5430d4545be08c814aa2d314b48ae516789ca148a191c3230041459629883230d4543de2cd86ba994b024487b4361823a0d8251ccd1100f235ba4d5c107068926a64d489aa942b285450e8a2f0aba28e250acca50ac2157c50a515f81da03bc35141dd83ce07728aec5970b1145662fa8cbc998703cc2aa47eb8a6a162a1e2c3b10bea0a0432a87eb19860f12526c4fd17122932661c2810762024411582be8fd705942cb87eb0d7a0e621e2c2810bea196432a84eb198612721e1c3c307893ca60068019009e015421b84809c133c8c704848b1e51454e22384828e6f1cdc394829ca28718cc31e8994a27705942c751359266086c4cb51298bd217c42da8864a24318d4587511f8a32120a831c37320c544767d5833ca21f0f4c80850b7884242da87fc573210543e62d89120a1eb15ac871c1eb21bd435e1e39010a19f24dc10d899ca19b01ac2b98484a17f1dcc87f50b7883e2942859c3d5216319bc36050a58a1a3f1a851c3d519ce0e5228ac5150a0602e27d0c59b0b5a3e82850c6a306ff17f41bf424b8bfe092a835c165072d38de1b58e369f57087c1168020951f14bc859418d831a2a3c7d54f3f841a09aa547cf4f15a23d3c490906b1e7e157c5478f4f1c0a25ea84ac06b090142467e08154a113199c890868f1ffe1a32547cf3f0abe1aa47a786ad22661eac547877321e941de2e186be9e7f3cfc836cf4f15cd41ae7a78aac96cb0c4428e869090ff2d9405c4709863e) (q (ReplayFast.packedGroup 6 0x23042d481e78d6a1adc0f383111aa6068a2d4c55b1b5e1a642d485c90aa21384277868c8b9302d42718f268b531a942ad8daf0b52424417f868f0cca2a0a2d4c55b1b5e1a642a9811b049f1c5c05c40898ab636bc07c86a70d4a1aa434c8a69165614dc2d48a8512c229e422180fd11823dc45388089049e16842e585c90aa2154c228852917d204b463140898ab61ad435386b70d4a02a405380ab00ca079c9368b1d03462854043808922e210c41768c40849f156c6d786b50d4e1adc34c90830aa2154c640844f08a2046c21a80b900c600f4021824f034604b413650838ab636bc34b9083212211442788626a123077405c81c72459420e3528697049e18a433a8a829ee31ad487145a994d22cac2ad86b50d4e1a94354855d0b52264457880fd21c6239a2d4cb2b0d6a1a94354863f133a2bf407e88f303d617ac2d48ae896571a9c3528b2a94d31a9c5348f710c82190c5604a698ab61a9c2b0855f210629a42d89264a1071ad43548d230c7a03f445f90e314dd3dc63538a550c7a296a595cac3159e18fc52e4b1f8d4e1a9404049b98d3207040de8552847f17142a9408195862b3c3188ac880d31a5c03480810896093c315408180d2020411f86a50d361adc8518a0a847f156c6d780f900d61ff435a86a70d4a1aa411f8ca70abe26e490b898b01fa438c47049b9994e1ad4354863d22862bd407e90e311d508fe0548716810303e42b280690d4a02048418631047e26ec17f868f0cca26e211fc06b1626009411f4b1d83d23dc211fc45500d601a41619091076a2c4c02f86db1f2a46bc58e861b047e2cac13b82e1163d46be17286c0a12346bc30d9090a35f2c741718b24a24f19bc347509196560b9c59250838d4a1a9c34d86b7214628122b2c36f235d020607c855b00d61ff46d786990c6618dc2b2855f010215442d880a90d4e420a2b2c0a90e2e329a040c0a901f2156c03587fd1b5e1a9c2af80810aca420e577871785fe19b434745659b5e1ad4353908311ca07ac0a6854f0bd502062ad86a70d521c5c07e9083131d01a62ad806b017603e404080690896156c03587fd017636bc35380b924c61f94653855f21222bbc3198564a1231a9c3528e778c6e18f490b4ca78d4e329c67dc6370c7a2af2653c6a716cb2b043198ac68ffb1a6408d8553038205322b2c44b00d602ec6d786b50d3215942a9811b0172449c57a87e58a3a39da2b2c44b017636bc2a7814d03823f0486480b90d2a498c57a40698ab601ac05d8daf01f21a642aa85510906046c05c87e500d23f0477c92690aca18f43fe88dd1193157c46745658aca1ff60be85bb19f51c5e35386a90abe03f44c045658d4e23242af88d881771a64224855109c6120a040c06b0ab636bc07c86b50d4e1adc35286a901762b0c4c880fd11ce07740d1814d02361f9405c844701aa02240408437090902ee035855b1b5e03e434c80bb0aca1c5c2258553029a070435280b903ba2d943fe47178ab615942248447089636bc08d854f194e02e45b287168acb01ac6d780f90d2e1a9434c85550aa2120c08d84e30fca189c03487fc8177156c6d780bb0ac936be34c805100aa15522b2c55b0d32159427784472122154c08d8ca70e2e49d46d78694a4eb147405c4ca78ab61a642a9811b01f21ad435b86a5194e18c405c927501b6035428e81a311e549d603584850d4a02e493a927703ba036434a88f2a4ef1ad435b86a50346037c18888f2a4eb1a9c352803d01a610dc34a808911e5329e2ad86990aa6046c07c86b50d4e1adc3528ac911da14dc05c912703ba068c040808915ee329c06a843718f942462b284ef00d603e4352854f029a07048dc90c903ba1a543fec0fb0e2f1a9435487170c622b3c07e899c8e2f1a943548ac901fa265a2b2c06b01f21a642aa85510906046408d84e30fca46e434c85510d4a02e403492690b7605c40be80fb91da18c447940bb80d6156c07c86970d4a1aa434c87fd08960c1c2aa855109ca046c3f280fb017646e44528ef91312074c58c40fb81f21a9435480fb0e2e03f42b289508fcb077493a4717916e15961bd909081f71adc3528a2f1f823f0c3f240bb8ab61a642258555023601ac18384e50d2e1ff422a80f90d4a46e493a927711a2159407d871701723be437080bb157601640e98b38a4ef03e42ad86970ffa112c27286990aa246e493a80fd0d4a16ec46b52758d6a1adc0d19269017149ce17f824d04dd420e35a9082a10f46d434650838a323f848439082a4e30b8415c526f8a3a1a52936c6b50d6e077405c80d3034549ae33591b8a4d303540678482a4cf16cc79352658d6a1a9c3548a69097607ac2f552638d6a146c930c1f50be1497e2fd8654a4bb19843468fff0d1d496e0e08cdea36f0f1c81186c30d820e7c8db8ea8a4b317ec3388654a4af021c16044138826160425147ad87520f343d65255878e0fca929d0d9051549462fd844b249f19c4313524d818a3eba925c251220549262ad8cd0a34f469c01051b589e246d2923c6710d7d203624a880ca48b1714361524380d609aa6b5c1c71ad549063388628a47f14b48c542c5808e031416280a28f730f8416487b8a47b18f447043cb87960f3436083f903e619b291dc11d0aa93ffe35f8fff0d8148e62c9859b02e117e635c82bc806700cc2fc52378076426a705ce0b0735) (ReplayFast.packedGroup 6 0x411c8f740ef81de346a1e4c1f31ecd0d861b7824d07920d82075c0eb02e10256068803901291bc62b786f0949b19843604783949a2e2454844c58cb20afc27587828803100426291210c8218ec5805121898a2c2430384c522414afe00f8289051e0b8411e52bd892a402294acf3b252a3a0a8dfc28107460afa84ac56f2129449e17f91269eab46fc058904d22163d5295dc65f23b54ae618486948cc719943314343875a45cc1a15093874e424a7edc5f31fb53d7e1d391f9007e3d7a95bc31706d204241a052b58d7210ea7cdc3ad044e405a1b2c3a7062e47e41b28f9b07e540ce0fa903288bf117c1ca4d9980a60b946cc52b38a1a3c7a958c9930c6e2662337c5970c3e16ec7a78f710d86057c5e6866f07b946f635491bca55f0a0432c52ad892a1962955c22b22d9432e17390ca8f7305fc3dc519d87560fda542c1c5233929f616d868b0629110e259909b00263362200c40114fa110c54250db8966026225ac4b521b5482618c9208a553186c7c14005808e00121acc02700b61b6c7ca90ae841f083c1ac8254a54f17d430952a58a4a166429450ad88ca42b2951c1ad06ad3e5e06e8f9684830d2412052a18e9a0ef27c2cf8523dd4a7e251849f0b2a162a94ec6230d453e5e16d8f96a537030c02d522b8692045491552998d1614a294bd0d905214a562fd864f0c514a4e06c8fcaa43f0b94277867ea16b06ac1648766a07f01c41678f86848b1c64122501b9f4e42d2003c0070481104e2748412924312bc90f41d99fb20f840d581d88bbf177c2ac4887817219b480d84e30d251c261e983a10d8219843844097910e49140e681bf0ada025c2b385190bdd221e922862505ca13bc229801f07b6095204bd24507b6025a108c305207d025e92281cd0cc2029c31282e5117600440c781c9037e15bc035815321d609742968fdf042212144908097110e0ae2490c2bb12424a4c6af4a37946e157c513529395ce4a46568855f15594a3e1f08e50a4fb15043514dd1831e09c26a1c3a324f934f669e8299052a350a69ecd3d052e3742946ca2f116e03f44a8528b8a9a1a8a944c32306b9460e2cb91828423007c1088611086d4a1e6028063170d4a161ff90ac8e4716d480d46fb8df61c8c13a52838072043238bc03d0d4e1c5a940c04102191c5e2038716991f322c0318b988c33186430d861d191d18666118619182d49fe0318b2e9aa700f46a951fb8cbe47ea004c009087949f679981c50729078e0f185eea4f7462c24e90c90d4549e60f185ea8af3071c2bc8172a4ef1a8c1c6865881eb03d40b752758cca1a3a938c4671dbd49b61109064a4d7007c21a526988ee183a933d16d04aa09aa87fc59b03d643fa932c07716b5498e10c8dbc8b4b13ec2eb418780ee03f40c3417b8b4a05ea927c21922d948b612c82baa43b0f34808418b88ca062a88fd11f03f538ae7158d6c86b70944315869f06b5485e1cf8398a3eb17ec92750e38a1e1ae421484c70c2a3e3c7ef50c9803e00741945091844e26aa825c01d0a66412c90e858885530e8c15482d90736071405c487f876221fa771c02102da3b8a842c5f5003a0a04193870d1fea3ccc275816d0939420e14083a302260afc0698094a07f0eb411382b89ee316ec35f4cbf8d6a15ac2f84b738ade42123cbcfa50f2d2c762b3902694e31a9c3548a6ba286262c31b898e818f031c0628c4a94d30174314487f85f221fa26fc4b301aa137c2924a55860a3f7a4dcc6b520223dfc81390df05ce26e48dc495383fe0b1c12148b994a603f445c47fd897210c238bc4b5086d172e240848324d2172625c8e428b671a9c35286a9132203f447345af836a065a234c0c708d116a634c85508a171ad421dc1e30b6617aa127c0fd1181079e3368f7e8113170c80d40698d521a944a986a722e2086c5618cbf15e1018e07c86a70d5201a404480630876142c127831103ce1a3c25d86330cce29ac2af8a56849f156c04485a91b5e16bc127855b0d32046c11f45af9b5e1a642e491f48b5303e434a83110b521a347198daf0d323c9c05c84ef0aa116a608d87fd1372099c0a7450b8d4e15843208563156510ee03480890ab610ec230847108ea11ac2d78b1c887701a403180890ab636bc35a86a7087614dc52a86330b52295c28585eb0b6629c4827450b8a3e142c0f185ca887710ec2d485af8d4e1a64289843118f631642d785e1025a154a2d7c68101f21ad42f58be10a9e05345da82670e2a1a3c62087010d7a1b443da8c6e88771a6421d85b10aa116a66d786b50bd238cc2f886950b5e4322031c0890b521184238847508d6018a2e5d26b14d202e2031cb1d0ab6172c38b8062963b1a9c63e8b53190e26a601b8fba80c7156c6d780f90d4a1a6458e806316e6354c81f8f710aa6053c5da836f04be099c4d48c150d1e0d247928c6ea07f050c62c4f71826231626a9c6a71f752dce2ad86990aaa04c462e4b1d9b5e1ff45a58b4d09c23c3405c8a718cd629a617f868e8e2f1a9c0328b4b16a6145c21845cb8b96019428f8b528b9736bc35a85cb24ce17a22e5c0f90d4e1a642858513086231ec5a585cb07d22dcc38b812b0bc2154a38bcdaf0d6a1a942f58be10b66413c0bf82ff0d1e199447845cb9b5e1ad435b81eb0bd640fc848854f00660bfc0a7868f04ca49c22d4c0f90d4a1aa452e896101fa))) (q (q (ReplayFast.packedGroup 6 0x8047244205821a05420d9c3a322aa0ec40cd81730ad603040d9836f1c7d06ce2b583a322aa0ec40cd8173018238ec2e383a91f0239041648e3f036646240fa887b027204b40a18e1b1c9a155c7908dc11b2636fc66b8675032e01240628e490dfa01cc100c4d51f0d06ce14982c9036638b409c812d0286364c6df8cd7040a3dcc2d741b38356076a0cdc56b256903062b586b90b6217ac060819b025a3a5c2b586b90b6217ac0cd812d0256048c0ab82b50526368c51c419b818215ac35c85b124f2386c5e185c722aa155c790867503360bdc2b5855709c2386c05c419b9d463a7c0cd8dfa818315ac35c85b11c3617ac5e180c10366155c27092e083673e447bf419b836609d2060c56b0d7216c42f585c722aa0ec414980c123d20abc15b819b03620b141dd83c904023a4413a8df0879339cc6ed827589aa45ec7f14201840209d439286df0dfa49347f18ccd0286380a1ddce8d1cde387c10086fb1fc50b16096812b1d720b240d88d11008e031475e806f09aa0eea0cdcec91d8a3a1c0d984d50b461dfc3bd86fd058a3f8c68c812b1c0d03062b586b90b6249e470d85eb1786171c8aa80c11d9206cc0cd8e070aae3c847f186750e063b143c284d50b45066e0968ea6818315ac35c85b124f217ac5e1815722aa0ec41d1819b01821c4c1e48b011c06048c6d188a896030b248ad84d51d790f262b587130d7216c42f5815722aa0a4c65b812302563ae478583c91a223ab46d191451d651cd610e822900410f262b585b11c36055c8aa86b70e6a1a7c2088f1307922c0239ac6b924f22f0c39a4cb78ad61ae42d892791c362f0c8aa85571e421cd633a8eb88e27030416481b10ad61ae42d892791c3617ac5e185c722aa04b40a185571e42138465b87130e6a34bc33acf77081a3c4c79d83c904f6195433a901c9a5f387c69786f71cf11c4e7138d330e2639ea65bc2e905ba48b239ac06f09aa0eec8ad80471999066e1648d7f1ade04e4096814316b6353c65b8fe3018a3cbc8ad86e109aa13740cd8d7b1b0236646b241db81920bbc39a81daa43f054c0aa811925053dee7bd9288a43706fc92251cf8d8647068138cf521bd45fe1d189f2830303f43e18180a2ab0ea41d183b12121445e06186f6a1c706d491550918d7216ec30f86c3082a424244ec981113a074c4a550a58a261a5220ac52d0d721adc2dd8f710c3e1b0c82583d907b622342c484eb206a1054892864b02de156400d90c10c421814871867e915f22bc07e894499ef074c07e8cf6911b14b42dd888ca12307145c4508985ee0c0c05c4caf95fa32bc479488d911a40d42a9499393264b5a825c52d0b76187c36186a3038a03d22a3c547222d40ce472898f158243a458445478a8e40d4446502f8cc23dc26efc94113c227d44558ccf14091e0e3c18c649b5f170c6ef4cf581b64b921e4c59919e90b461bd83c884830b4412049b99b5e26e2788c4912095056e1d1815a858b01c41624d91818a01824c9c5931b211d2e4c9874a9ba3037494c4ced8a3640ca673c625243d29f606e8a7c99b70ddc84847ad86d61eb2653c5fb24812c7e6538b1e8a1715ac2854be58046489a16ec05305b902560c98094933701b490d47a183861e822e4c0d50b9120861ea882093330e948bf46698cd2473a4c9d14b211126361e78ce6930b0314824497b801e2f924b8c599214925961cf8cec92bb170466d47c98ca6196427787c8929f374413747bb807e1eea003c6fd0e36001c81748a185c2193c82c480588b24a12337d1551d6115a647a89990cde15c44cd8569130a20148e092e713262574319898d1eaa14c408c897121d616841c1466f8cde263447a89990ae2266c402863325b919be47a899925d2253c2b4898503a622844b2866f12f525964b889650ee63c4488684190a71259678887ab12c93c462b489850ae2266c2af897092cb15c4356899a91eb15c44cd8569130a25c42af868125d2253c9718f1111ea259417684fb12860634450879d83a61e72958c36b1fed3c4678892b086270c4c93752e992f641744a152e7900a18ec96ed1c113253c464cc863d25ba3c422b4c5b10ad14b8e4cc92b10c7a4b8a96fc4291981234e12888d299eb15cc67a52dd99fe26322b4d2dd0ad24b7c96e85671e214b76361880525ba2f0c2f585e90d7e4b9627290caa5c74aac4c652e1a022432c7bf52df8ad616c440292dd178617ac80881bf03cd15a62b4899a9d333a641f252dd8b2625ea654c59919514b6e0458e08a5b316b435f52d7978614942f452d5a58a3bd41ca526b808649ac11c418181fa0602791c431086a00f4791529989ca4a62969c5c10d7d4b468c180b8a59f460c05c85c11a71460e2df900c8b7316e424c80b90b7b16f48c152cd8ce21bca965c0f306514b2616082bb0746365a843d0870d29373e02084349a7b373c69e8d40a58f09a4962c2e304a90d961e683649fef3fdc36152c3820e2dca6cec5bb1b394b060f99178a4ab0e7c92a4bcd8b7616545e651ef8b7646d62969072a2f30c341fd5121a3664914336467b8cf61afa823c4290c293fde1fa83f3236a1b027f2c05522f1373e03a8d3d1b9e0a6c6f24f6780823fda068c0d10131128e26385950946130268dc6610de92e267f286c2833f067c01c819c9603139c21c854d0a9e1a8c2fd929e834300fc01d81a09523) (ReplayFast.packedGroup 6 0x5462d89246814b18048ff405380a602945338a63002a0f1c3608a4d021b19c4532863714c10296000801506fa46da02ac5952245014e2dd8cdf0029013e330908a802b274c00a902f139500564ea89d3139600544eb8f710ce218dc4e84015802a44444de40198b2a1254839858d1e0614d40b740159396005449d86a90032013a028c5ad0bd5013e02789d7002a24ec4e588a700a2273402986ad0f561dcc02a81cf139214ec07c817902fe0ddc3c28bcb16e240d47c4814a80ab013c4eb89cb00a2273402990e50eb616b474c40538b26156c4464051914e074c2e3804f13ae005449d8813102a01444cf8e9b0d5a345c44487b1076e0ee43c583770ba6175c5ef8c69099e033409d81450ece2e4c5a386db22f9014600a893b06d2005449d8317114e074c02883e5076a41ea028c04f13ae272c3ad90e50ab63672027c0151e6e24ea00cc3af228d005600a857113ad005e2dd8552802b27244e989cb002a273474d8ccf1b7a1ab445382190f561dcc29c8419254e273c2108e05138e23f40488b34802b272c2c9801501fa43d445340159396164c1ef90e70ab63674102400d8002042c8bb4001814a00041be86b1000321a43e580a500aa01440278019001a000400a80170d520dd40fb815310c2014c3d384351a561f1a029c0a500aa013c24184811e5212dc1f74017802a1f2c0528053009e003400b830106f608e4136401580021fd40528051009e0054006837b23b205440f4810c8feb0294029804f06ea1fe23e3c7cb014a014c027830f04da20f4117863d107500062b5856f0ab632e483388610f8e00023e5c0a500a6013c1bd826e8f8f0dec05247a78ac6157c41b46ef8b3241fa000ccb90002029407c8d19039e07a41c187c70b421fd483e805500a220220fbc0a500a2013c0fb81528bab167c35d438184324192056c22f20c902960008839014a02b42ea83810dde1e9c428885d0c7a216a3d3c5d5014a02b437783812296214442e863310a91bbe2ea838104c21bbc8f291d715591bbe02a805310b6217431b914110a9029637787a7015a21ec42e88290f9634cc43081d31052175400a800d06ee395408682e9014a156c68b47a78dde1e9c1828e548f4f1bbc43d80ad10ba43fc8a5885510320634832863310a11bbe37780ad0f4e216c31e863710a24aac42a47a78baa1e9c72a46ef815a17541c0885c815b02b443d8868815b15bc02a80510dde1684028804f0b6221842af83830d5a073c3d590bf0299029605680a500aa0144027911f029934ce2b98519229d34be1da8fd290f70e042ea47f9845e09b22eac87b10c234cc69780ad014a0154028804f0ade1bbc6aa81510b42073c0fd80f9020e1fe419787410f16120c27a85d490f7013c0288d2f0ae6054c0f5857300aa014402786ef10f6120a6aac051009e15bc0a94d339a5e01440278d3301f246b2699c6b11a5e15bc4348e1b1b2a16c44304869a3ae21a2697c0011073475c41c4d1980a2013c0a54829a3ae20a2688c6a10d0a0a1c1cd4d0380823fe266bd0790d361aea666c30f080132de8d98ff699470dec9604151809e01440a84bc38ca619641709224973714147dc4b0187b64912537d0b30d821a3434786bf07ae3f0a51cd12123661b024acca110c7e275a494c929160e2564588419989ce48fa0bac199031a05d24f4c35d0581277622c92708b031604274918a93370e8c1ca493d8aaa45ac350890d9ff6469a454c8a91c26135470c48a989b2134c71047078d461a1629a86848de31bc42978d028d0b14cc01044ff89a21a1427f46038bc64a0430941b5a55e13ac38640df83ea037a0d8ca1b117e074c537400786923f6416480070e6506be07287070df506a6301827f0ca9069e0d381af035206d471441a79152069c0d88dc8915336ec6dc47a187460a0415e4785875a441222fc45f073909062758f92822b06d41a4811504811dfe0e2838f01e90e360628fb1208502d605380b50a51066e0cd91ff023a18048988655071a49ea3bdc5610abe2432398c10103311c9629685528e272d6c6cd82971b3d1c0e49989370c6224ba33ac67503311bee01280c300b119d689e87a08b5f037429445a38d2a130c069800a836706cc8cf910a8017130c00584be879313ac3b543bb84321b4a1aec0c122aa15c48bf4173838e05ca162c4051b5e114a100c11d06de0d72060c0c122aa0e8c10089e8856f01f43988f8a856310a48054201a2aa0e8c158820121ce157c4ee42b5876a2932158c3a3075a455449e420187460eb48aa893d04020e8c8aa83b101fa22a2100c3a322aa2772060c3a307521ae4060855b04020812157c6f90e290a9e275849c84eb08ac18286150d1e467c83286950b924b22102c5b10d86437c0df8b88836706cc307420186de03042ad83b1075a1ae408e8205040216c48fe4205801a00540278204840341ec8e08f7e8367413411a861483373c4c8c5855482f70c8c7bd40c1818215ac35c902681830e8c8aa83b1033605cc2b580c11c7e0dbc1d191550762066c0b980c10ad606cc15a8d55056238c401685c707520a4c7c08e41040238b40d58ca3017e05ec093813d04ba2e6a100c0c10ad60e8c8aa83b1033605cc0d982a71c72390416782b51336355406e83a910f604e409681431c3639346c98dbf0aae3c846e08cd70b5e012433a80bd0dfa)) (q (ReplayFast.packedGroup 6 0x29325c9d12717261a525cdc2df01492e4e28b88868f8f16d43e345818b0202925a3c3cd0dea0db44d383f8950b40843604a83994628e2540d2610171286e50d86be8a8f16ec2a34a7b81523c6253bc6710d8d0be60ae82f894eb170c05c4a6f9a8a374c14c8de68cf7170c33d4a6d862a0b6416d86c694cb2e2454286c294c7071478e49cb8112272a530c3c7073e0dd44e94a5f86f6285a4abc30d12ad160e2c18171064e3352406c59b10191f360698098800300043e6493d800224f252ec001173528e60008cb68e0f0004383468580021a1250ec00114dd286e00091ce921b000448646f180021bc23ddc0010f751cd600087349433000484441b3800206ca0bdc00102f51f2600087c8942f00048db45b9800216e250ac00119e9275e00092ce93a700047fb49d18002421a462c00111890d0e000834281df0004077437f80020dfa4e7c0012141198e00086629397000451c49c980023dda4e3c001203526f6000918e934f00047cb49a58002432a4d1c0012511221e000888685530004154487f800221fa4cfc0011dc52666000904c93270004675495780023efa1e5c001079525260008d3892770004918493980023cf20f3c00103cd0be600082f891fb00048d948fb8002470a469c001237122fe0008fb68817000420548bd8002482a336c0010cd922e60008f54837700040dd48b3800226620eec00103b908de0008236878700041e148a7800245ca28ac0010a290c8e00083228a030004280489b80023eaa449c0011d9921ee0008e4490d3000488548658002444a376c0010dd9218600090b890bb000453b430b80020c2a42dc00110c921560008fc090a30004792483d80023c9a112c001044920ee0008f068173000405c483980023be2010c001004120de3308281014a1afa414c59b21e920663008ffa902b0c641bb909e84030c7c1e9820090270d3c386480d800244a2404c0010cc24af48c187f925a609ec1858f5925a11fe63308495257a47b416f8a4c8feb34d42c845478a8e22323e5c5bb22311f1e00085130b6e0c2c349866125b619b23d3c4872465152e2a5922485230a446cb878985be1b023b3c5fb1c690d6e1e6911906d60d6c2a788d28e8700041e692b08e7b0944653473980021c8c8278d0c8b030b7c8f685811e95029680480a523c51cae000925c8e4b00047ff45d7a3ea3c4c96645d380ee06122c0d18b0b0240322c3c3a319ad128614084a1255d12ee04d910700764a9a1f7c001237229f45ed43919e461e22127c24f07224852127c4950d7a195a029d073101a1a7402941b183d64532086c3a12051005e2968016802b15c400a40f7874a451a029c595092a4ab407b858c802b04340298a83002a156c0d88a6c802b014c086824f002a29ec3338f70802b04342dd80531506296408680150d5a1eac3b9853b01f218cc53a8885117a03f42b4822f2411093e086805314b224a41f785f30d4e00547a7852d0d4622f418c856901fa093a1f7c05315022a0c31b8a7a80a70fbc2fa810d00a6198425d405380a60fbc2fa810d0ce212ee8b0909680a704342dd805307de17d4353810d002a14b431686a3087216441c98ff480a704342dd86c3021a16ec29683ef0bea1a9c00a805324ee04d488a44b78ad606c2234ca5d216e29e21f7c10d0b760fbc33086be87df491c20041b18b2606c21dbc3a5211d0d3e000872a849f15a48738a82836300042d691cf25b1014e1db834f002a0f4c1da810d1e9e16ec0298961127215a44af889b03621c94087834d0e921d541f186370d06256c3388c6c8363156c44481d30ad6255a029c10d0b7600547a783b7069e0f4c1da8053049e03e419787390e821d0c39d87450eee1d4c1f183e505d2073c0d882ed01f211a42ad872507de043c1a689a688d3439429d8a5c87df0054392810f024a0d3490f87a111f506c62dd852d150206c48f785930ad6264a127c10d002a3d3c5c9824f07de296c07e88be849f093c52e43ef821a2e4c00a8f4f076e0ed41f7855b0ad643946de88b90eb608641f1873d05d20bb445e811311250fbe08685bb0a5a00547a7834f07a60ed46348725021e0fbc07e855f117a22e48f7859313250fbe52c89a5069a1d1c39d832d043218f483284ba876f0d3c0868053002a286c4a483b708d23d3c1f788b288d3014c00a83d313460ed419787390e821d143bb834b047611a450e86b30ab614ec509446980a6286431b8ca7142d0ede1a7805312920edc0298a1d021a16ec234855b0e4a04b450a8593238911a6029810d002a3d3c45990e707df03f450943b7869e014c4a486a500a600541e989a314320ed40868f4f0b7622cc50980fd147a1ce43a087450eee0d3429d810f0ab647f41f7437982060df21a7c3b7002a04342348379069d11a600a83b706321aa40868fbd0bea17ec20043ef8a5a16ec7b887250ab21a8c33b90c0877319c48ed434f80020e8418c833f067a00fc35986a91eb615d4081813f0a42407c5a38c6518b611a436d875d069e318424d87bb0b0e34421dbc01506320e8479b8377067a08bc494437d800244721b4c001043e3eac3008706821b00041b48a65021a29bc00a43698002298c00a857114ce18dc31e8a6114be47d42fd86a720ca402c0588405008633aa086c10d0ae2299a086ca630cc20432102c5b5201907de1ea86790d81) (ReplayFast.packedGroup 6 0x271e1878695005e14744e549a18d3e0c6c18e88690c1d262e2b791529287391c4b748e180d60dec0c7c30f04e209bc0c782e50d1d22b63bf81c5213a0cfa006c3af045a087c0064709874a224c835451f86ee4b0a1d7c3af204a0d1408588a6801b0ebc00688a7067d102e18c83a11e5a41641ca44098d9627fa017c015005e296411786110d3e102a17dc6ad0f561dcc29c8ac4805f00bc00a403385f60ae2017c02f0c8618ec5858033005e102428f83b10b36414452c451f8c761904384851f04ea2af2384c63b0c8209d44c5451f84ea158431d864121d22382204c03308120ec452c86a71e0a0c14115925722cd1026019802f04ea1c22019c015005e18ec0198561158900ce2b4863b0c8200cc01784090a3e166c1d2905115fd147e28f863b138d147e31d802f19e6439a204c63b006600bc0c687091f522b12019c015005e18ec019856113c500ce2b48643128600bc456851f134200cc52c9127022e439c6de80f904321854391885b081216dc88d8fc514c9296631d8641005e2bfa4d0c63b005e045c4d049439286005252bca570c6e296a4a1c02f0c7635140178a59128618ec6de86ad04321eac30a8773083214e44e34a598c76190457f48ad805e18ec4e390e701fa22b24e3c02f15891ea656389c715e91c2631d864111c22af43848ccf13151d162d6877f0d85160e0e3858281cf062c0734667a1763ad46874033861e429435687a90e8a19cc1da834b047636f4873821901f209ac01991a0805f199c955802f14b200bc3a58643159500be017801483631a9c77d402f8362199c11786670ac200ba0d8c0150e96190c53885610c861d2c0d84a818fd636ea0d8d06701f22b9450681b10319275610c89d494e315a42b0892893ab10647c6402f9f1a106401749a38ad224a687380fd11dd199e3558929002a19043338f7115b1266605c816b2331257e1bb86a906323cb48c8821f045a0dfe081837f18d1221e0f8818c90bb113c453451f941218ec4ea445f87a6117a20acd5b04d5102628f80b88493479c7fa86770939079e01d803f0345072e0ee81a282f73a1c9478e7e822f079c204811702f608bc2b4417b83ce10240bd8615085a109419181cb06ce37047969025082a27ba0e5c11703ce10242b4417b82f636fc0f381171a22257a0bdc1e70812045c58080891bce231466e80b924de36742b4411783960cac0f388870d4e0dbc08e806b0aca15bc0a98d1d022e10b421289a302f621740ee8da3250218348b241178ade047468e806b06de054c2b28a710492121406d8527208e045c4cc83db03f5221e44381ca927b1f9405c41cb9502079c353811d179a086411882210c1a24341918405039624f25e6c11d06de381c54081e7081236fc704842f084e2f344d183d313dd38260f38409023a0dbc3538611064242048d18041006e00f41e683d907a6052c13892971e2a030415f4e0781122c040f38cdd210236fc54082c5211a231434786bd0b7610241b7907b063e27ba540c1e70c1e18542fb8dbb1b7e1a7454091aa9bcf0f648584dbf9b7e079a6e9c5bb206d257e4af86371e2d257e4af863b1329045e1b7860f1172045c8d14dc98b363d326e0c22f202d271e66788ea88131a9c2fa90652016367c65e80b11b7626f44e38409063e2f0a6dfc6a70be609442fe916522da36ee05882310041266601f8101133136e605480b70a4d368e035836f04e1367e35385f522c932ee14582d5197526664cc860e9b3b0d9c18b822f1e1e18441a085f7086535162b08f489a230c5c20542fb85f60af2662c021133221ee213860e86db1854213887a840328540a641e786da08043918b0103ce147e462851e93ff441c01984848e131904662436d8e120db4100808906de01ac2b7927303ba4842384cd11002a1904100863b1602022446291e515fd0db61b68d9f04023444575863b002a3514576436d84021c2431d801506da3672384cd9f0402344465c83671f361c244ff4cdda24e2c0404488c519ba02e26cfc2010c820054443cb010112231434a91270a3a221a6a2c661149a35143464d9d86de01ac580856f24221f940fd4d9b8b261aea6ccc30b0d290f061cf83c11c6d245603b891486db0db410083cb861e0f2a6c9c52d0b7935fe8f686569adf1a742c44d55a2d240d47eb4d4587b60f6469cc5090a3a02e2699d0a501a6382268cc4cd0a3f147c34a4d118e96080266bc0431ec1331e1828fe0950308640e5473d839a02e2100c6ab0e7a100410082498ace04741b7806b202216c47bf8d1d242233b44d242018e7a08043558249080129c61b5811d0ade01ac1b082d12422078405c8449198e21547ae42498c6618f4563863d0c662bd468688eb199e450c5388367023a15bc0358cd715020924223893c9a1b18f43198ae11e9e282239ec73d040233d632080148deb446427886f499d716c450d4a8186de01ac1248cd719d600840819108887715cc21d8839150120362cd8573101a10ec41c473d84a2492c34f8f6484a7094c315420184021cf45004ceb80d6335c124811700410926124821f04d9335e11692b6997332e455e473d94061cf42ee4cd591ca2b04667898e9973262c66788e0996f0e8c8e84c6981de1a8a297c52f139d316e0fc917897b7197c8454bcb8936194a339c1f12339139e339913709ce1bca2c0c6610b02))))) (q (q (q (ReplayFast.packedGroup 6 0x342222bc66f08ae44ac6874457a2a2115c68448efa1a22a9a474cd0f08de3aaa471c59720a113ce7a784f291b7086415048cd8b3221ea028c59300a1232e0a08127002d21ee2b58cea907b16546e948398b2a2232410c5f30e0d1d1682d86c486db34cc41e42258e8a08941b645d3916a24142e98a1e8f8f16ec2cf47b78b36159a3d8c5c514e90b5e16b82548f5336bc860437986320de227fc5ad0f8d033606684fe8f17144c78f43b78b2e0eda250c3a309411dee2ca8f108e8b17dc43d44c5898a1952378c0b3104116e629685b88c5b009c81845d1819242d20ecc0c903b1170e2b588fa875f170c8b84237846e0eba2e1c9090ef6158c48945738d421d1490945098ab63eb21b3c5c315050d7e18b836704a20d7c3548121151e226a283c22d00820d12241c67b150510568cc89ee86fb0f5c1ea80b886830f5c6b586c282d30ddc453837c82571b042e188fc812f28243198a02805f05a4095863d15b228042e88abf005e2bb42af87a9031a336c47a90e70d5a03e43d8914d0f6e1e2c0e785a5153900be56c8097005e164c41c416982d200bc20a83410ad2141c924929084eb08643084169805e04ac31b8415068209d4503816915bd105620a8341868200ba224c24b05f6157c5b2412b919604aa0b4c597031a059465e92df240504ae31681690892025c1bb802f00d6084409582fb022e2d942af84831062074c68b82e9129e29ec5ef4483812e1bc40b4437d917a006c1be4449805e0d040b4412b825610564148168825700bc09581eb0a3d04ae3d4802f012e15cc284841508923474241812b23950d0611789a106ee0d0408188b89197025c5728f4f141920e620a8b1c85670acc85345678ace33aa418ca3f0c66290a1bcc37707420de48c847a982d248140b4862d0c7a257c50046f194c22832316c16912be025c50645c9845a0424849442b8a62330c351416982d215a2108c2110c6e48f20b4c42b0c5a18dc562863704ea05a401790cd0b9223a2316c275005e025c0b490cd0c5a1724477462d812e2b2a2e4c4191acd14361188fda84eb15a413a863708562b144748ccf15e5141e9278dbc87d30fa4421442b82d2481c01742fb95de18cc57a421191d618cc47241698ad200bc108850d08560bec0b482750c6e236c2af88ca85f710ac17d85070c6e23a2283c0971252233a215c02f04221434283816904ea18dc215855f15e505a6017850d19fe05a2283c02f0422143417d82750c6e141a17dc02f0422143467f82fa8423025c01784150421141e8748ac4842315a42838637005e1724108842b8ab62ab46688ac48423172428382110d9610ac4668637005e36f410c8ac51512245c7c6807708fa2dfa2e4c5070c6e00bc2e4855b0abe2b446688af28b93141c874842b0c6e1ab43d5877311d236f44ea8538885710ac283c097005e09d420ac507082a142213ac09704e90aee08b89b30c6626da13ac2bb04e910ae31e842a8aaf138c27286be8857439c6708abe842300bc108850d25be05a60b4802f0497112c84a824b084610ac01081190de10aee565855f15f1084604b802f022e0aec9558cc1197a08ac2e48f0d08fa084417b90390aae20e454281cd0d7d155e04b90d509c6340215dc097005e0aec0b485070a1340444188f7e82d3025c355816905f50aee01782bb082b146c22590110b623dfc2b38f910aad0aee017844b05f6156c31682bb012e2b92205c9870abe25ca17dc2fb057718f415d42fb812e09d215dc8e311e909d64d18aca82d309d473b87a90c6605a2108c2bb1dea490a0b4ccd515dd054e0aa80e902a5047e0e486c28183171435f4097823e025c1d8802f022e0844060816884230c14955822b042105a608f830502d21a5213ac9430c6608764c0855f12d905a63a589e3023e00bc2848a5b02d108469218ef50571025e08f802f012e030605380ab0a3a366204bc02f1f66045c08f802f0e96295410883050d1e05a413a855b00d6025c10e80c114b6365c0194097860a490c77a80970b960aea108c305075a102c1084275823e00bc13a874b198e0bea205cef5044e105217fc16b047e16343508d6a847f05ac2c74169861619b434741678172405411f411f805e102c01787e505fe059c01788b9138e3ecc89385310d4e473405c89ff0b8a047c1da85530ab2156c23d869505d2270a0b3c02f1f66449c49e802f05fe3ecc25188b9003a127c89380b10516271c0b381690b3e41441d9822f1e1e184434e811f0b8a14d62a984790ab10e7687e860e82cf0c9c1eb8167073905a629a85c102d216424ffd2450cda1b02189c3131395128e2879047085226bc7ef8f8f0bee128a17fc02f08160bfa4c5c55f13c10bfe3a582ff031a278a279cd930b762e2217fc02f05fe102e28c85b101123dfc2b390111a3226942f742ff93161d2c017811713fe0e8418c837700d6464479681031e86087c1be92d504de0bfc188840b07ae231433680eb1a7216fc24b844509e527fe3a589e39f3a281a4e1d0e50eb60f8c4e1498b805e29642ad89ff13c601ac08b80892166296c69c88c50d2241a47ae898b1f9210dc92180111175296e1eb924493c7143c7ef8fb313c6231252cc74b05f715a46de82fb11c72afc5768ccf11c50bee319860905f527fe3a586ab1bbe18cc50349e38ade486c2e2811b20d243ac65985312501) (q (ReplayFast.packedGroup 6 0x95496291ae81373c2434640999b5a1f347c48099013609ac054801104a908de2db83dc844f06fc36141a98caa195c300849c80bb27cc01cc317044e0eb401782370ce200e419e878500ba08f41bf405d862e0eb41138039005e08dc9668671194e47d427385d70566362c18192d300b900e618b802f046e19c40d485fb075a089c3548039047a329c12e82c1011e0d0c8af802080730c5c0178237259a089c65391f509ce175c206803904ba0b8a01cc671035217ec35482dd066e00e438342dd8ce2497c1a1808325a60b7211bc3171f360eb411386ab0906105c1bb833d063608dc03584008917126c2454493a0021afa245c5c10d8622b42c84317862e120e1178457a0ca00ba208c41113a911361a78bcb00410c5e20b831687eb19c42fd8457001a18bc20692cc862f113401786710bf60fd418b4457909e4962228c9b30c6e26c2226c02f07ea025a222c5bb002e047e08f8b88884720c431e86371475025e2ee80968843198481785810d7d105e395802e882b47bc01743398ce20ce2207c6611efd0fee31e863315c10fd618c86a910320de21d3c259194d0dd632f835e81d70dcc10a885906ce03aa1b9c39b05de03aa1b3c0b305160bba1b2cae10c662b6a1afc5fb1ef90ce62fd83179cc21952177c395038a0e6a171c3ad05810b5e0b285970a66126c2c742b3881a0032136c601257e042a112c7ef13ba3b4c22e8ece83d307a41128ac284b72d94567423784e20b5c13642258836107c55041e9883a107c54641e58a8a1fd20c7c58b0b220bbc2bd929e82d31e3c30540b588a644e421c80b71afd024e05980a7062900d61b985c3006a024c0f4851e812729842e483a702d200d46518373016a089c049818f084628e42ab848b0981063e53083a7194617240b4801f06e61aa42ea8685074e274c51c88ad031d02d61d3803506e61aa479c86a10d3e274c51c88ad088a063c05a85d4831f16fc24b414b8cee41da09dc6a90b763dc43428fd70936192c45386a2826f2a5c2af8a8a824b1a840e68d268217124c32c410788422b3a082c63715ad02d6211848b082d00d61b9803520c602d41d3813706ea0d1201ac035016a0e9c7b4822f10ee20ec34f813f024a15542838612806b02d4082825b006a0e9c083833f114e17f40c74107816a041413183a7026e0fea082d101016a0e9c1a2813f024a0d9c8fe40b5820a400c05a81e906e60e9c1fd80b506e6041411b8013003a0e9c11281071356052c1598674820b041405a8373074e07a41fd4105861e04ec05a83a706e60cfc08581050d520034297818f8d62100209dc13b06720c6418e80b506e60e9c17e830d045a07a40a5811b0cea02e4159912d0b3a461a09dc373135602d609d921d016904ee1b980b502760e9c87d413b861e04ec05a822f031e1bbc218418f816a0dcc1d38c5b0dde005433791c90a4904ee05a8373031e440435083a7068a0fec1af81230276177a0c7c373016a063c0f280b506e60e9c79688ad08290816497863f126d07961d38c5b0409063e17e8373074e0d1488080b518b61a841fa812303ca177c05c845108ad02d61b986b106ca02d41b9818f0e9602d605a82e306e60e9c4e589e285c70c5c1b983a7089e0b8c1a2833f063a226a171c317016a0dcc09dc6a904e200fc19c821f127a188c13740b5862e04ec1b983a7121202d41a2833f1f1e0c7428384c1081a226a05ac13b062e103c21c82fd06022254171822f045a3eec26080b50f35103e18b84510b5e0c5c1b983a70d52481400a840f067a3d9c10f822d117a0fca207c317089e17244534317862e0dcc1d3906306ce271a1afc3a70e350c5e09d831706be3da4200435f86e60e9c18d88fb063217241d381690ef60c341af88fd13dd0d7e1b98666862f0dcc1d3848285c70dcc1d39101063623ec17e8456827704ec1b98733062e1aa42078f5f23f20e9c6e08f9b043e0b8c79584ed0a6225ec45e855285c70d7c8fc413b936e14841b983a702760bf418682e30e66280c10f822d089a22f42388014917b1aa493e8411117911361b98339114e00542268471017215240f0814a94070dcc22b49d593aa1562399c373136e14843334457a20209b418d825485c70dcc1d382e3089e115c10f822d1179115e1b983a7068a44041bfc109114d0b8e4db8521240a10c4399413b936e14841b9837f027621dc00a84310cdd04ee290837313c608bc218894f04de0b8c1fc801502760fca1bfc9b70a420dcc1d3837f068a0cfc43b822d08620054453844f08ad0dfe35489e3007e0ce410f837e93c70dcc13849d5825215424e5c21f11f526de18789b6938f349419f86a11f3d141e2838fe4938734d47418438936f0e9c1b983fb03e6272a253c027152111c62538fed07e70fcc23a846b08e2347a4d1cd2b167645d24d0c5fb127b33a42978020897f35346f782971bf1039e25f843901cd24a600e843487e70fcc233846f1a61199e333801491fb14a4272823d02d1081610288fc922f0b8414448e9869e1952399c0e700290fce76984731a410dd61ba83a704c60fec1f9806503c21ccc33686908e6728548454497892e1642291c4b10a451c6e880831b11d10bbe2588cd88007031416382ef0e661b7c38d8002854b0a947d1490989c216ba482c02500462d6a47dc26f258a0fca474d2c707e519be474847308ce) (ReplayFast.packedGroup 6 0x14e330880922c21a740298a4c826f04dc0cdc02f0c8200540a9841524a20fea0a9c661106904ee24a92af09421a7402941378c0e003409b401d803a05c209bc1b504320bec183819b0c7a36f409b813b03360bec355802f0c6619041278a9f002a0dec0a9424f805e2f6c4708a4e83370bec0da86ab005e066c0a88a9e83371904319802f049e066a17dc3e9060e0eb417d8641081200ba17dc63d0c66108c47582fb199e2d92211c3df02750eb61838641075a128c31e863311d634b45b243ad836a08646de855b002a3f8428c8cc704c63f24242430787d20f7c18384c50a3e348a183c6410c660c1c2519142860f00bc0da824f075a00ba0a9c06b06be0c1c272852701b6054a1f4c02f0c8218cc31e83e9002a04ec2118a4706bd04ee09d802e87d31904319863d002a105c0179251005e28241cf821c8553190401784170a360052127d0ed0cbe17ec12b8628843b052c12741b5801a026422b83e912c6026422b83e9118606d454a8ccf150d06d604c8457005e1aac207815115350266006802f022e127422b809907d206d410e813b092e190c31b80150552494465c42a9a4a22baa09dd02f0cc2287409d421d9302227410e82a9131e14ac2d2449d88ae0fa424e852f081e155c560863702a22af22abd0e90ac200548088f7f0b620544676809707ae07a2297c40f02a229aa24ec40f02a20842154c98112da227410e83831112168469741b5801a00bc297845701320fa445a8a27129603f48338a370aae420c8df81130552004c041869f093a06d48cb89988aaf026422b83e90f86174c0ab9199146114be04c845707d22702273c35d07650aa68df908320f2211c08982a9001e07140b89239036a16ac24c8d6e81d70ee407543e9805e1aac20b83e90c822a7c204d25100290fa61f48417001a00bc22b8641002a18f428f84e70d5610242978d2d04b624641dc89e48a5f084446788971b2a0ee445744099c0a102446444e78c7a23746968ab8881338142ad82930812139a28fc02f0a3749448a144f58b420ed453b44c58c6600bc2628633001a19843a591e50d1a250c44f898305d213d43ce44c5801a1d2c4a643e982060fa4251c151005d0fa622b86ab1536003422b86ab0c7a29ac1088d2d04b5066e0cd8a4e875b00344ad819b8cc23692081c40f005d026604c837b024a00bc25189d70bad026622b819b06f6026450b83e88133115c0cd83ad098a02641bd851b0abe297c4f040998d56115c262819b06f600340818a6b1536084404c90e716e203f448a451b91b22a5449389f500ee49543e68b708207115c262819b06f60c3c92a8a0111fe2764455866100ee040c5b843e98f9627aa0cdc51b07d20dec50b855b001a19ec12786b70d7222344f78671248e1bcc0cd86c087d3147c3d683e88a3f003401781170c7a18cc04c872b1262265455184e711d5146e28d84c586f6131228dc00d08ae00bc320872b002a4944283c6330c7a29ac702893089db16fc35f4451822e1142273c21b135913161d483011b15054e2b781528983086c03b8d5c82a701ac5b9815321e10fa618083a919a60fa415c44a380ca0c34138410b8c02042a0cdc4e90335093e1bd8a8280a7093c0294359818a0d62154c0d305510fe60f983f8892f125c577415b82b61b0a24ed2af036a127224bc8e5199e2b0217cc2810942485c65b84eb05f1037e28d806701bd124e864913089170eac8a344839bce2c0405c44698762238a210d15f0c051046216842511650fde3538f3083cb19ec0f2415382a64a021fac66123cd0f3e1e38a4c875b0dec2e143a18b763ef466f832886ff046c8ec4379878e0e7c2fa8ea907e20fda1bbc3a3050213121b9c7972009076e16483e103b50da6841803d237d0d1614d8d6c868704d42ac433fa3ce41d414480b70ed50c760539006863311fc00a40b381660f6c54243178ce2479a11bc3d90d8508be21c91390cad08b67a08744843f1af439c41e98cf219dc05c41e58f62252209dc661149a0cf45cd86be824b0f3c8e3410995e2239c0e98a4082071f34365869280bb3ecc2514039a01600ba01ac98d21890036006895f1e6e0034354805d0a5a16ec01a81090206275442e89ce806b00341bb80390f0a00d41fa8a0e806b00e402e83770f0a00d42969091063a283a075c67124be491c360827b046d003679b800c815b2974348400d801a03ac05686a9226503ae0568815015a0c641d0800d0d520ddc1bc833f10323fec898883d01d502b6006803913e647bc507400d815a003418c8a72801b0ddc3588039141e0ddc3588377015a01748fb849b001902b61bb80ad1e5a08b410f81250d0a08bc8c883190d521a8c2dd813b0822181209dc22d043e0c64354836902da04ea092c377015a3cb410f9191045a03bc18c909f07420dcc35486a30c9a3dfc2ea411f83d211a2056c377006a02b47cd83ad213e0794222856f023e16ec350814b0d862e24245845302490796056837700ba15d42cf91bc815b02b401c86a908423cdc50740ad9e6e02b208fc5bb023e0792056c0ad0072283a056c0ad1e6e00e418b431d8d520cfc1a2869f063a2f0c24d889a867b19842498a4c820f041c55443378cb2194c33c90c4863709242038ff4862f282c50282e38c6228420f2c5bb0a5a11145c486c30ab207140f242dd92362a3403b88d08567))) (q (ReplayFast.packedGroup 6 0x121c1b8822d1226294c31c863515722acc182822b00a615641904487957608b44898ab713be0a041dc8ab509122acc1fa8637157108b62438a25045a15ec4ef422d956e08b455c8487144a12f455d821d0c6e190c5598ab514a61a9c2fa850d221a02c4212899313bd12f62439111144908b62438a250526444455d89df078208741168ab2890f15c455d802f001a25ac2438ab905da130425e863d156513063388637156912f655d802f23ce09cc22b82190e6d12263188ab9090f2aac8178ab6846f08dc5c4447181520b6c53443778f6a1744397433f8c9e3bfa198c3c9067d0c260648f6a85a700a494d42a389e202e213ac29b06e50266252809884c73e1437541e385a601f203fc07f10c106ee52e85d8834308ac22b418587c61b5434440f78432115a029c35d04561854353906500a60ba40d880f700a2003422b8571149215a457d8acd19c623c20b4cacf149626744798ce315f903de1d4830100a71aec25e82c080a30ec41bb401382d22914505801311da014456480f700a62bda07bc05101ee1a9c50583a31b362b8a07bc01311da2b240288a0b160603dc00689970a061f0c6b08419083e122453f8599256601d40c281570b0e2c3207bcaf7002623b4564805102d229145058053801a265c2818b0d147a338c3a082e90e221e8403a8cee80a300344cb893300262b242818169148a004c4768ae30f860cbc58687410e761ddc3a9853b0ab6014c0e781d300a22bda029c01311da05a45228187105e2a940298b0e8027078c50582a304ea063457182d702ca165c131893301ee2c0c0098b0f074a086c0dd83b50e1212240d08d0317f509d65058b0d15c608962cb81650b0d03de5868013161e05a41518af7141629141e285f512660bb407b8ff523ce121c32d8225154a13ec344879f0f4a1cec3b6875b0f1a0f8c20c83b50c261b5c10c832d132d03de139800d132e004c5878a0b078a24cc0b48a450bea03dc39f8757105e073c57191df065d03de35782748027282c0098b030d4e03da009ca0b002603de07b8ae2802700345058b0d0cc21a5c8f1870d002644d458d42a395c63e8450541bb865605a45228933226a40ea0b4ca0b078e05a40dd8a0b196e2c320ddc33102d20a8c1848a0b161a0a0433281ba86630a8c95c816885470cc41518a0b02d2056c58643318546282c0b483a9066209e41cc816515c50cc61518a0b02d20cc40ae921705022a12198c87f01560bbc54242a3878e282a0b4c1e3161a0a8c58186a702d2140c19588ed126617d41988aa5097601dc2108b5a854705a4195913505462a945868331a3de2b8a151c4a50a0612243c9860a82d305a458186a709162b8a0b4c933001a265c1319135091236ac0b4873e84c72c34112ca0b05f62b8a0f1c00d132d034606885ab002903462f485ab0b360a8c06881b5044a078c021847083c70a8c2f4859b01a206d411283f281a303440f1869504c21aca112c2630d29078e2f4859312fe16ac2f485930546078c5588a930836299a0f1c0d10bd2164c2cd8ab111ae03f40f187790a79078e10c833081a316ac06886150c2245b47f48d0081a3430c2f4859b054617bc34a830501a216ac218822509de078c4624225844a18544b08a7914a22304487811f098116ae0f18fe1099a0b6c7ae84ef01711696271873c8b3b15b400a458f893a26421b0c36b06c1160626288f88af70e7c3a14575a0ea3c4c67e43cb87560dde3538f0086d307c479a430f8bea0f1414092a706ee4ab41b4428986d60f2a11cc3c502b508b61e3830f21161a54058912723ca0a2c0dd4209846a088c01041ef81c621320f3c2092595077e863868e8137241402c4013840e15d42cd8289074a414411c8013008600fc01d81e7076e1e2c0f781df013632ec2f0822c81371aec04d86630fa115d6395818d2325026e327809a8513081c14490c724ea464a11cc207001a08e217cc3c705f2056a0e5c0f9039509d613a8ef28ab302c430a803719ae499c054915c884717d4805915911724194212856f0852046419b80170845042e353813b0bea0a04665810b112641e46a18ef70d4501fe05480a707b9002637c875f09b2002403f44b189621aea2abc68b0e490d9e007892882e30d9c0b888588a5f006c00782388a57402c8328d9f084a36ea28fc0b1234a331228dc5f522c11466307861100862432287ca5d098d141e47880fd1599140e56480fd11d9131648d80fd1131128e3388766892f107c24b448f8156123c281800a893b26743188996849709b412544978f22182a224c31f07a6211a211cf131e123d721fcc03f04710d861b083cd0dea49144ab83f901710fee33090dd149a1afc0e68a5c83d7166c0f58fc687d3003c0b181011ec5024604883e90a1e33d21f4c02f20be024667a809107231edc09b43078472081c7f5424b892a0e42048c6070c82005431e8449026e0fa40488293005e190400a817700d6092c24a8b35194a11f41838f048497190400a824b07f50fa63038641002a18f4224800d07d110567d28be485f716741d28da105f508760178137075608721f4c6070a0e19041258014825704ac35f43ad8f621b0a17cc2f90f410c1e5aa87a316f908f611e8655050e008217dc49522750bbe0f48cb6849f0c9c39a408f87460a048df808f0116042c449893905de0df40f4848f0cad) (q (ReplayFast.packedGroup 6 0xaa625b886a8353217c43e81a883bb077425b857110d507762b881dd0fda15c44478571104e089443541dd8ae2209c149818d0ae2077417d886a83bb15c44358293031a0e94037807300e2165c0b28bd1178e126432791f3050e07741f4819f08990a9e259909a852341e4140832707320f5c0ef4253801a1fca048c091222221aa10bc07300da35cc6b141b382ca165c1d5806f00e601b40389123110a1a6c5e28bcf16be13a41e1824101a6035434941a9801a202a048d11120ba209a03fc641002a00bc0d99251043a00bc048807f1a1a04da03fc661011240bc52680c1035220dc03f41b3805e49440ba86330c7a1cac49841758c0e1aac0ba81b3043600bc32080150e5636f42af9251010106ce00682a882eb105c319802f0c7a19042048af48243231c51081d3153104762a286be816708ac4f4401d927200741cc40b189aa169a057c02f15cd02ae0f9812a80cf195415386588037006c0448b010e96231415e868f0156183c30a80af0d3e048403391a881570f3c0448b01118a1a5406d80d523ca02c41448cdd00361a9c0598cb5023a0c7c6ab8fa70b7602aa08ec089160223148f28371022e283a077c5bb1aaa4752059c6a706ba27a482882230bf2183428c831f052102ae0068f47086605d42cf905108be0eca033c6bd0739006e00d86150442159405583db07b20f4c1e6801b001a1a9c01f80ef023a15bc694923b002e1ec422380670f760404242850109ce1752055c0ab0d3e04748d440ab8c1e006e05581b3003610b4212832310d2048429883630a6a09343d8401b803622e2055c2530ada10a421281b3042e14ac35380ab093e02cc45c91650c1a115c5734253885a109419186a7089617cc129893c842f1f944ff41b3885a109419186a707a60fec8b2890d042e06cc2958f6c87f70f4c2b685f50c1a115c507412b87f6252409586790f61108e558905d13cd0a8e5c886ba8383070415143c387860e5a209c435007a0b0215dc04b2445096e15d863d08a103ee07d88e68103096c67d808086ff18f400942278b6e089c8dd42d98cda02e436082d90d2507860f0837e87f702ac33b812a879f022424142379ea205be07b832c816716ec3e591f71fae02cc7b88d57046e05bc33f8daf19c90e861e7818c8737086458242c58cbe0b12184c1ab061108b61d8822c87171664247437d80021fe21bac0d521b50b4e23682d284a717fc129436d881626720b9c58302e50d7e3e583a081cf1154073421f8b6e087a19dc6a71041002e0059064861717d495783c5137a042c8424239878e08e217fca4d1c7a0fea141c2830ae22622162cda723f50a0e2b48283130618dc395898685071d2c2b4867106be3bf2092c6710dfe049213ec235061d05a6006816884f309e4006893f050609f44fa82ff005e498c832427d858a09f2141c9f9050609e4162842313e90b16162863d13f50b1613c82c513ea15c44fe802f06ea18cc4fb42c584f20b1417fc56d13f90b1613c8423005d09e613c857113fa3a6c0068dbd127d0af622982c520dd09e610c827920ca27e2141d1e113f909e613c827d8ae227f213cc9cd0c8227d211fc6a70801084e31d801483bf07a4409410d8af60872056c10d205a341c05640af8c2a183c2fb8dba815b04342c980af015a103c7da8cd90bd906ee19d85e2831f063c26a84dd1db9063e76d84d71dcd0436861840f02062b9a068d1950c2102be0568513236216648dd8ca9081e0db2056c00d015a1a3405780ad0ad60342057c9d1015b179c2f085e51435002e0ef91e68003000495e800a81171aec34d8394801700040458595001602b4893895d14ba168a056c165239a1adc34d839a8017165408680af091a170424340018b2a000424a800b0716161435d86a9015d002e0458001092a32d41418215042612442ca800b0826170452e868d0d7a0e5c35b86a28017063c0578699229100062ca80010d760e2c7ea40018b2a1a6411f8589001600042ec400b8d3216542c4823f0016000628285170dda0004347400b8d3244ec04585950016034c34a408b8b2a0e8c263827d05fe0c140dd82c10572022c13c8001015906ee13e859507461aec17f84c7057a09e415681ba857b0c1434d83a3057a266c04588510d2614141be427d898e0e8c2ca8585091a0c2c35d83a30d360c146b5913f07362184045851704f90c2e2638491091a16142ca83a30036003c193899f1ad60e6c430830b04f2022c160850f0b2a41447ef8386898f13c42ca85890d321654439427d87460af416084c704fa26f2278c13b001a02ba260c31b007112264dd8631136904963538671024a122492344bd84560c3a205c97d0ad20aae26084570456102c2d684c10d4e366c22b84bd0556126c2788a81076513c626086a7081612f42c985f51b92412a25ec4c10d4e102c2fa8fa10ae63ef2205c4c1097a115c10c897312ce102c4a2823511ee13c47fa8273040e1434342913b114601dc15087290eea13be27785388a1b1304281c457008600e2278c4c108ae08c424d84c1128a17d435388931f7908d62fa92af044608d4842849b004113be20c8038898313048a1898e8983263c01792511a4512f68f7856889130c5c2a58766890f23145c9432194d6163a116c08d0579014e243822d1226014c55a874b25562ae4559863f0ada294a029c4870ada) (ReplayFast.packedGroup 6 0x1b3c0eb85cd23d61b6c3be874d1f2a00ac0ac83df0dbe01e41498047035e024481880f70216043404c8c510276023c106864f0162312209dc05105761bdc26c8baf0a92311204cc05114fa326412e8c1d05761bdc26c8099024b1524644410d835a02fc0bf80790df61b6c015815907be1b8436781d70b9a01cc0d78091206203dc1498c6514fa30f2085c293021a29f40858c64821b30a4167903f077e09dc26c834703fa080c62288bb011d042e1498a7d18620a641308c0281ef3e541498c6d18aa2f4c07b8c3905320b3c606827704ae080c61240f780a2327406e82d504ba309415d86f7099202640e180b8812306bc039817f0df61b8436791eb035a02fc36d86f900f20a4c0158159008e024414d829705d64a8c38a80f7021a0494085820717a61e1c63c4125986a04d45d5410d980e04d45d3410b840e2284639878717a103de6368bf518562284630409180e606b40bf80bf0df61b8436781d70b9a01e4015815907be0a4c0488c65187a29f46364091835a05fc05f86fb0dc21b3c0eb8079005605641f187550e921d4c39380730b9a47ac36d877d1ef21be41ef8091055e0d343b1829d203202842d34099978229f45de409185260d2c0f7808f04ba314409a8bae811f304460e8a7d184901ce0d686fb0db61df43d7407181520a2c1468325042a150a037cdbd128101b636289a70bd9019e1e383ab05f20a043618cb7010e0e640e381e880171984005405592d2229403b88f880a3024408b8051012218dc2bb8643081208e2028c067101e08e415a806700aa203c11c80510ea601b41f1406784721cac04880670aee18cc11c800d1106102c8ac84570fd20864086406780aa1d1c11c8ca704760d2c1da8b3080ab003411c806704320154038830f00de02443558073036a08941dc8837010101ce047823880e3019c10c806f1035019e39d806700aa01bc039813b00e101ce39d832d0ffd01c602a807100e611a41504073896e1cec0488117035101c625b806f00aa1cec11c8449046a06a2037c06f00aa1db411c8091036a042c039816e80df09f402a8239011e01c440e40558e4e003407b800d0472086402a87dd0ff6086c832885280ab024410c845700de08643b6809100aa0264039881f10c60e942cb8165162e1aea07bc0f70e7604920d4c09100fe0af209dc219047204ec8ab800d0fe105be4208225102d01c611c80910276066c40f406d85d2479202ac72700da01c40b7805502de1c9c11c8051012201b403881a902ea1efc42b829f05d200343fb87ff055600042898fe1049506a63ed81dd00de1f7c385823900da21f43eb82fb0f8105be393823900a201b403887e3108a215c431837d1105049619687d4821708e40488457036a218c112881e80cf0cb43fd40558fba1efc0d440518122105c02880910216019c0288055001a201c0488457043208ac08687e880ab0154085809121e6422c0d0827d005e045c01c8bdb1e163c347e28577241a085a028c0910216045c10e805500a2218a086c06d00e21d82028c0910c86005402880910c6e15dc356802f0d4e17ec2ad88b9089610aa02ac05520ba042a02ac0910216094c10e881f00aa02440d08825021602440178637024a15da02ac0910216015400a802f0c762f6c2bb405582160a240858091005e2f6c470405182161eac028805502de0aa4006870b03660434048821d1a36208a039c07300da12b2086c10d012106ce048806f00da200440f8853000221f43e781b305ae00ba15ec32d10010aa640e809110c60f0410e416f8122019e441810d1049015600680550f561cec048836102de068439d823900ce00043ff819187020cb2033c5f503221a9c891806f00da01c425d82a91a0e0af4033857f1aa10af6154864f21150aa604881910976115c2fa92330ca615dc906900b042e43cc9348fe8847300bc0484191815a0e820b7c09102de201a02ac7ab0e760034048816f0fe101463d5876d02160244129821d00aa00340c883f7055208e402882a185421fc2154c76d00e601b443384b70b2a0aa20c8c3a91102207c1e382f90502056c90b819101150aa643a905510910a86385806f00da1f1443e881a81ef01b403882a080ab024410e87ab0e4e01b40388055110203dc3f340558122087415487e308ae1f7c3d5876d00aa1f6c82b84b70fc101562fa86a70a364ab4170805521890aa615e800d05510af6048821d0f561c9c03680710542086415e831f0e4e01c403682a10432024410e876d0e7606d422b83ab0b2e207c422832f02ca415c07c819d03e221ba18fc7ab0e4e01c403682a10432024410e870b00de09f440f82fb0f9e21f442942bd8122115c43142a9812208743d5872700da01c440088db04fb115c048425386c2042a028c6a700a2372440b905704f1042e08581170121042e129809100da01c408587d90f7a20b411b872901ef03dc150410b812200bc154882d057a2044085827d10550af61e288108553024401781371022089441541dd801a1f52048c571012106a600687fa8123024441982a9112207743e9806d00e20af43f688570e5a1c440d442bd911e21ac154889100e601b415e870f0ede209c09d84b71096415443c42bd83ba1f4c0d4c06f00da06a2154c86b03ba1f4c0488833055221e482988270002212c387876f00e601b444790610955)))) (q (q (ReplayFast.packedGroup 6 0x24653e80dd025640e203cc071013a028426482930b42185c3128079004a02446f1855301d2016c36d8f791f06029c1708df081d311bc0cc84af1c21029e7c18243245237c2048c62500e213242d0847b0a8202442f380db19f2148c3359295117e162a048c0710b42132403c86250c2e0094038800f013e0a4c2d08091174a370c05380731b89029e04e84c905263e0c7bc86db00b611bc6e58fc51a76023c14b8dc68123009437d802b02b21b6c0bb8f7906ea2d7469f8f8300e6350203cc621081a0a4c03c8e03176236248af92350a821eec0398a6e80f30a4c03c8d8f246a353c0478dfb052e0a6c6f888a11bb5023e1498a7d01ba252203cc40d052611ec0a08b83011e19a426f8b5b00f2361c53e89a707da12c4910408f9ba2361c03c8b5b01aa12cc7f8407985260a5c14d8d851142360a039c2e100e501c600784cf00e2380471180790282363203cc4cf09ba389426c8e1509aa38740508293028e373404886170c4a378437d8719014d01c603884d9099e3b7c2a68c9709aa3ba426e8ef11d76027404f80a1099204b40938e5b1b6a0094047917d03aa01e436d817702f240ac351874d1c9644943258d15206a000433f83bd05ce3b1a047c4cf1b6a1354774805708aa0fcc01590991af901e601284cf013a027c050917d03aa1b6c0bb81790e9a392c3bf83bd1d8d01ce327925280e313642678124801f136426784dd00e2023c03883df09aa136426e80a109920a4c2d0807300f23bbc75f8ee5081a062c21c854d01d236dc0c783df081a10e42a680e91b6e328473a81af21b206a400780f301e2268486941af85263a4c14c8d8108863a0c26f41a98a9a328486c802103524a74096825d0466397475283e11d9506a673a861700ae39f40ff82431ef21b6c37d8e5d01b606f4376826a81d3328414980e9246a1eec6c08e7505360a647528e9301ba0b5486c825d062a47ec69b418b89ba01e475f812700f2137426a8eef1d7e0a4c6db818b031f04ec6c0802b025a39720c5c4dd00f2027422a84d91dca11dc76a802900b61b8c3c08057052639d4304818b1d4a0bb414a86450c923a4c30b81171085062e06e83df0992168408d88c514d901e626c84dd00f211ec085c1351d6d02c62a4818e80f3136426e82930a9202c46bc8fc500f102c626e84d90a9204bc72b802b025236c203cc0991da101ce03884dd178101c602b84d509b2133c14985a100e202c403c80731bf6387c04dc10b1be20a5c14a8d4f0276376a039c09d0526026c6fb8df508f610e430b86251bba062c4508de51f063de436d80731be600a482040739bea37dc20684af008642a4039418b9bea37dc21c862500ae09aa04dc293013622a40b7c47b02de352c7e2818a82df11ec5dc829305360a5c6eb8ded040e193448b818b008605ba0c5c0991c1905be202899281370a4c04d80bf817e37ac32788a10886375414d8d48817f0a4c14b82951a9204ec6ea409b88f6103480e8625017e193c8fd84df1a7a026404d84af008642a429040bf881a407431280570526110c490826b1142026404dcd47052e37a203cc0b100e2015c26a84d9013605bc7578079052602fc32788a1041a09a205fc0bf0a9238aa05fc12f01aa3e442a480bf1ca505be1498eb90216397c732813b80760a9a04dc0b100e21354264813501363a7c09d8e8d05c205bc06d80d51cb235ec0bfc02b02f7049c6d9416f9f223f2c7618ec482770a5c6bd80d51f223b141f0812d1cb1026e628813b0526015c085809d02de12cc04d8d6882df0a4c02b810b013a05bc14a817b0137357c093809b0db609647f38d6482f70a4c06a92371f2239a40968e4e82df35a406a8f91025a05ea09dc29300ae042c14b8c34821b01d414b810d024e1c4a086c12d00563942085c64f11423cfa07bc2931db23a7407b8d7705360a5c73688a11d1503de14982a7088600ec3278e6d052a3a2a072c17706e902fe1f08ec107c20a4c05f8d71054e110c01d864f1cce0a5474240bf85260a6c14b8e6711423a12058c07109aa136426784c90b4202c405f80e51d6204d476f40e587be153407b85491d763a8464b812d1cb60f8476382e7024e0d540e483dd1b6a1bec36d870501ca392c1c786a3224a192c68a80010cfd02fe26480bf1dae03de2a48ee8817f049475d8ea11dbe103464b83df0a9a40ac1a8812d1cb60f8476382e703920f74338838f21a502c67118e1d1c2a0244312805708960264707826b0526228484c84be814f090c7c181ff1bde22846ec409988de0052048c56f087101c61ef84d509b2133c04e80a10526168453e809100e2380470e8e150a8202648758438813329f430b86251bc202647bc86db04c23ebc6ec409984863e0c0ff8def1bb2193c1524071852629f426c84cf00e21524758407184c2152416d829314fa136426784c90b4246346438e6b013202e40698d7505323a24327807081330a4c53e8e6b00ae029c04981c903861b3474482991aea12d40c5831881230a4c1ef8a7d099e388c1ef84cf052629f464b84d91dbe13547748ebb05b6027426482611ce2024418a80d30a9a35f414c8e8f0cba193c19f8e2f205502461308e71004e0b6c9498e5b118a070c725812700b23fbc6da408f9c4a3bc42a48ee080f3152474a40739bf237dc6fa847b13861482015c073035a05fc05f86fb0dc2) (q (ReplayFast.packedGroup 6 0x3d622a800a81df0e1c20940bf817e03bc3558ccc81df02fc355802f23ca100205fc01706b6087405f83c713d502fe1ad821d002e1b043388ad8802f16ec00b401992ae467200bc017017e00641d58ca28033460c4a44017a0ba02fc36183d1003206d410c8017096e446410e800d00df01bc4c58278817f417400b9119043a280200bc0170d4e1f2c82e856f1ee2222c1e880ef017e16541e585470be6412a05fc0bf08ad03be8fb90e101de03d43d48fbc817f1a9c006849309d6127c89282410ce23ef411781e723a9005e353800d0f9641747b880170b76355405f8457224a079c7de40bf879602fa079c5630aba2ac2078c9430d5a1eac3b984ef12dd03b60ab818081d303b40748a2e81db0dc403c40e9822e01e62b88a2f01d228b403c8643142501e603c856d145d01e603c80e9145a00bc22b81a1117208c41108637144628a419c8327067501e62b68a2f00f2289a074c0e9145203cc51380ed06e203c2076c0f301da289a079c0f3003600ba076c0ed00fe03ce2b88a2e81e318cc51740ed815a03b48618a2e81db289c0748633145103a687c8a2b1d0648cc2fd82c5145e26fc95d8287120605d451386a70183341c0688992813717146939244809f06ac16483090d9e026a00dc5f50c1e013c8e98d070cc20fd42fa80ad0d4e293400d80c124020b7c1ee842f050e264a029c56300a5039607289e71e9e2ac2072c42301ca014c51788d103a62b34074800d084628bc4ba86d30432086c8328ac281d30ed44458ab081cb12dc55840bfa0ba20e2058c6a70841028e076916e80a301441bb400580a2001204fc0511a15027602883ea81370144051407380a23e1a01dc03b18cd007631f800b803a002c039859d15d101ce395801d001601ca02ec07719e1002e00a805d0626002a02ec00b13e20f1c808805c811f0e7c1e3836880bb017410e8adb08ae0864006897d15a648bc557405d8af627c2005c05d13e2023c4f5800b13dd023e3a5863313d90176047805d002a026c0a9802e8137066c56d405d811e017400a82b115c901763539133002a0ac402e408f811e0054017872b013600bc22b8219001a25f401c8dbd155e106418d855f1ac203f41428ad3101a235204dc117082e248c56d839102e9023e047809b022e01fc017883715b5026e047910f005e03ac41b8364811f115c111802f061600e200ec01d011e068400e808f0c7a27ac56c83b90209019e1e3806702b5023e2ce8a67003a01cc8ac8add0c62494400940738b3a2b9a00ec0730b3a00740478a67146a026c04f8ae7124a02748f3409f946a027c57385f51fea402c4d783c881431cec0c8409f924a02761398ae707021d3c779409b8b3a249451a807315ba244431883b500261b043388ae6811f0074039808f002a027404d863d005e19c4082409b88ae086401785f5201619c44d7831b04e6026a04ec63d005e027431b925115ad027601784570bea41d48f38219135e3c4c13991f5013708dc39486371de628ca047c90b0c7a247401786370072247c21486710ae900762ce8015011e026c1e3839f003a027c110809d1e69027e83290d703190076050801d20ca2b9a00ec39f078e08841188f3524b6027c00e898d051502861e3839f08ae088479a809d005e027e92d83c70d4e17d489189af0b3e176c0fc81e90d890276208900b110d026e04d89f2812308842fa80912015026e0478457044200bc01c85f501230cdc2148330811f023c1bd8a1713d5023e047821d0c62004c5738671194e1b0492f83c7109d023e1b58a170c7a27ca039c00d0b3a25fc039895480f30e4403f4073801a00bc31e863700e625dc4bc8cff0ae901ce006802f0c6e19c44bc407180e20a6414d8c2680e32fbc14b8bf08077018c5c8400f89921684007807100f20244047803b09b213540398549026a0a4c74a809b0c9e228422183451cc5026e74a82931d0238ac14a813b1cc501ce09a8eae807713540398eb919263a7c04d809d1af603540938f911b663b1404f8e5901623a3414a8e6f0076065443886ba813f027c05086fb25421b6a04ec29305360a5c737905b1d19026e26a84d901ee01cc75c8e9f09920a4c04d809d1af602c40bf8e58816306f449d409d85c2193406a87c91f96070c72c8e491f9e05ea04dc2931fea3a3414b82951af639bc01d800d060d01ce04e829300e6313c04d864f18661c8414b8c0502762df204dcc4f18ce0a4c2218b7d053604344508c0480e7136426a80f70b42026c0398d3508721444053cf910d8501ce79d82930886029c35080731cbe357c0938351066a079c38990711eae0dec017928c814f1884945409b814e136426a80f70c96026c65340a789b2135407b864b0c9e1684786854d201634a433c86a30232046c21c850111a6272469c8f1301aa397c6af800d1eae232c10c820b03ce0d7c389914d251a36f4190409b85ca1894107928a812301e4038800f0526026c26e8ebf0b42136426a8091013e04b40938e5d1b6e00ac0128d8101ca056204dc4d909ba1524085409181623bb203cc4dd178201c426a80791c3e0a4c26485a1115211ec26a8dff012205bc6fb4091977229f434580dd07da4a9435d407980e2136414980791c2e2edc6fe80911bea29f44d3868b07da12c4166831c81230a4c05f407980e2015c1498079087211ec048809b1bf5) (ReplayFast.packedGroup 6 0x96430b8549176a00b46208c15058e005423a8c7f018a466c0a3871d172e2f847978714817f1a9c20384af086d02ee0118a90816f1a9c23b8fba816b0b1c12291dc815b316425c8b6e80af015c05240a98052009c5fc40a5814a06245a640a588b211945a540a396ea1194596409b88de119c5a94089843616ca03dc6a70d4a2812016c089005a0c3417e81e4805b02243a5807b0126022430b8697014a028c18a80d701a6026c225910304ba095c6318b4516de2fcc62e802d0881026e03d80890126028c78a80a5013632fc35280150d5202a4056807f219e2bf4595855d092d02b635386a500da2c22054c6a70d4a18fc3218af109fa2c9a051c69701450296049869701ba269c8c0831480f7022405280a9039a0724022844b002a113c34c8553038a06fc0d286b50d4e1adc285890900f602d463182a308ce02b205ac1cd038a06fc35a86a70d6e1a9407c8a6318d62f745e480b518c501ee00a86b50d4e1adc35282671006050403d8b3716a62ce45ab8b2f016b17340bc88df1a0a236203dc47317d22e7c03d8bba815b373c62c40a98cf62862052c2f706060eb2051c0b708e1026e34d808904a23d92048c0d903f5022604486a70d4a026c04884008137022435a86a70d4a02a4352806d0026022435386a906422c7c59186a505d2025c3188afd14960dbc67188f309e62ba204bc6a50d4e2bc4520836f19c6239c2798adc812315bc03581e10176255a044c08904ce2c8a044c55706220224036868d1c661ad435386a50d3227fc16c8167013615bc7f4801501ce047c5a5847318f901060208fba810f01e4043806d011b0dec50b8a0e810f444403cc07900da15c456640798ae200342b4806d00f1020620f853e80f32bec52488f103a606046968ae70b76055c477406d805e045c01c808700f201b4040872b011902060068087007201e439586ab06421aac040408d826e2bbc31b8aea810308446678080810f045c04385f50d4e01e4006808d08ae08ac19b84931b7602442ad85f50d4e02d4215409188ae08ac046855b010e005c2228090811b0034036801b00f2115c10c80bf0c6e028a043d26d0bea1a9c04380c11fe9021e01c85f50d4e01b4068860f1326109c6838fa707120e4c87085d480f301e435385f3005e19c418b907519fa103404382870a06264a043c02f06724aac03cc02f022e029404b800d002e00e409b806d0d56021c00a80531b7a1ab410c87ab0f6606d439d875b24b20a1403c82ff011901e609b8079147a22d2052c00d002e00e409b806d010e00540298283113a25b44a5888909ea0e0a04bc339001a005c01c813700da1aac33885fb010e005402983b90caa09ec19e808d8c8640ca043d251005d00e604b806d082e00e41d2802f001a029410c8f45010e1a9c2fa8231011a002c02986430145023616b88930e0d021e04b8039074a02947a28087001a20fc1fc83b70119029601c84571e9e023204bc0970a0600e40b2808c812f00e40b08165082e1aac017834f012e08f4338913301ea08fa04bc097005e00e40b08165011a36ec80586a71f4e0e4c18d408d822e01b420b808c812f00e40b2811700da105c22b808d801601fc3218ada810f00bc037c281074a021c15f87a1060608a40374087874a021c046806f852205840ae81de807301bc1d8803880df029420b802f0672025a01cc117005e00e4056806d002e003405280df01d603c433c806f04320afc04385b880df01fc03740f18fd61b1c32a88e90d3a08b42de90bc81d71fac2cb864f04f609fc363844d07ba07140df819e81bf165c00b858d02be2e22056c5bb0071029601c81a1005e17d422b8337093636ec2dd87ea807300e40d080a4807301b408b807f13d601b401c8053001500e608b802f0bea1a9c00680ad00da115c01c83390432431490c8249135e084c05fcdbd01e102b60178679014a1e248f340a5822e01b403f89ea814736f420540538ac2014a036c82900d9023e35390f680db01b42cc808f0d5600bc1c580a3014a0544054c567080102962cc86610a263e64113831105b1028e808802f00da06c400b808f001a0ecc0fb838b0b320f5c1c280b90a2a479c35e81f50bd901b625b806d022e028c00680ad0d560db425b86430015028e09b800d12ed01b604781b5005e028c0fb8dad202216c40a8814b081e0f5c052855b017202a426680df00d902a625b80a50ac2002a052d2630369028e0da808f096e40447bf82e7218a040c01781510982025a047c117096e00bc0478a4d0e46198435f85b7043e13fc05280a910c1023e25b81a1002e1aac01780eb01ea1002036ca570426190c5634065a222005c1e380ab11162b9a01aca050436251a00bc0bf0342005c03289ef00ca02fc01a83cb0d4e005c1cf83c719be25940b986c080cb0d8405f803507961a9c00b8065073e0f1c66f86c102e621b4193851e80cb02fc22b80bf044202fc01a806504da14c46dd4065817e17d4353800d0d460ca4095837b03e601940514035811e005c05f845700da00d4353800d0bea0cdc12483610925023e036801713dd01b605f8457078e337c360806d011e06340fb837903da0702047c0bf08ae01b435380170b3e448a036c3c70d82408c66f80bf0d4e0e7c00b808f0b6e1bc40b980b912ca07e41bc401983e2166c33980190b6a01b205fc017017e))) (q (q (ReplayFast.packedGroup 6 0xf60518003005e11dc02f80b708aa01a401686a7011203542e58717007a05dc6428bff188e10dc01391dd07fa1b6c370875f0d9e42b464a84e50a4e02e42e3885b034a2d3c5f340898d4e3f340518003005e11dc02f80b708aa00b435b86a50d520b0405f9281036a036c490808b17e22dac5c782dd00aa02242c0408b800600b435b82c100be00bc22a80e116c6022c6d186511de9038600181b5005e1154034928701bf1a9c35286a906b20a6c2c087030ca22e3206dc02d0d6e0b0435286a917fe311c5bb8b9d0536160205fc087005a05dc05e8bff188e2ddc7758fa51fa102f635a86a70d6e101c05f912f0179028e001802f08ee017c05b86b50d4e1adc0518b51080e1c5c25780bf225e036c05ecd03117e068a05bc69705ca189c05e40a3814600b45a1802f00d211dc05b86b501be03542e58fc50a4e02e40bb82930b8e216c59c85eb03b207345a440df814600bc23b8b4d00062cf40168b4308aa2cb406d817704c63f4206dcb3d005a2d0c596829b0d6e0b043538fcd0d4a1aa494081b50b022cba051c02f08ee2d3420184d300062cf40168b43094a12e40f18b2c805f01a4001802d0d4e1a5c3528015080209ac06d84a501c2037c25784b9005e194c31280a301ce344a070c46b08de2d5206fcb4b08ea31fa06dc003005a1a94353826b0802005403486970862268c27086250a4a03540178653081a4802017c02d0d6e0b0435386a5005e083406d4069800600b42b7801504d601a406880a481b701c410240d18d4e1a9406d840080d3000c01686a50d4e15bc135840104e201a400a86970d6e10c425284af09720b04070814101be1894329802f041a034206fc02d0146037c0738b4316922cf43dc8b3881cf00b4232837318860a6c5fe40e18d4e15bc001802d0d4a09c413584010d32036c19986bd0685037e5cc8465165d036e312811c81b32cf43048b4a81a31a9449a8071805a01c45b58b63052a2da2060c2e509ca000c01686a70d2e1adc352867f04e201b436183531dea095415c865900221c0c153807116d6022c5b140bd848e0934159404b800600b434d86b70d4a368c0368ef500260e54025405f8006017a05bc69909c6154205ac475165101a609780db1e36179c29484e10089014e00a805300d1025601680c5010e02540318b8e8153105403e408b965a0d645b44087805a031405e8b6a80bf00b4135403f84362542018cc0516aa31d46458beb018a0b240d5805b013e1b8c26d84d30da2328464986c90cba30ca004c0a9169600c459e40038d4e1a5c35286a91646000c02180b7017e0964315806d0026186400483070cb209ec15684e508322c7c35486a70d4a0c8435a86b71ace35840e580fa8013000c59182590d2e010c05b862b0d4a01b400986190d361adc272867f2146012a001c0090056000c06082190d2e440c35286a70d520c840318dbc80132c8c1b7802b0012000c06084550d4e1a5c35286a9007e11ec09a81470c560c8458f801301fa017c0788cac807f00241da800301f2030435a869b0d6e1a94240803f13ce0d04043808a807f030424084e1164600ac00483b5000603e435a869b0d6e1a9401f80b50026012c045839702ba021e36086c31276153c0a6407b8d4a18c4574405f8d4e1a94244404b8d4a2844318807a807f012c35a86a70d2e1a9407d803f0b65012e35a86970d4a1aa40bb80fd0b66127401fc629074e19f421d80868057096459140099646096400180c108aa2c8c0048135025a120401f84470a9e04640318735193e2fac60f81ad005a313c06280250096017c36d82c700560d5c5be813b192502d634b9102807f04d40318b548013000c060803f01f211540168c0f182a2cfc5d48c131b221b6c3af80b5163e14dc60f847b182e00244028c210d7a308a05ac69701b100fe00180f901821a5c0688bb301b200b45d68b33004a2ed45d984550d4a2c7c01f853708f62edc30e80130db202d2068c0030182115401680d1187e2d246378d910db61be47bc80df163e14dc2b78c7481bf03e434b86170c5618a47c1847b185a053417091f101b6070463b40d1800603e4060869701a20366315862908f60802068c00301822c7c2b7803f81f21a5c3528481029a138406d89a510ca195401780130c36328429b8c828007030422a8b23005a096400180db028e04e40968481165e2e3c5c58b8309c203146c886f70db62e547bc89a510ca2e8c9548b8c80072c8c06882590182115407380df01d612042a78447164a1a94353825901d6053401f836f163e1aa4190802d0d361adc07b81bb196203842978397034e0a4c07a80f10202040c5d68bb5174a0f840ed8003199e0362081c6a50d4e0d24871825b05c626d2080c02d181e2ea40628f7481eb00b407a40f782ee04040788021167e2ccc0fe811481eb2d0c59f8b39000e2cca078c02d01e22eb45ec9117181d03c60628d910dc21b3c1848ba50dee2f5a075c02d028204d45978b8f17162e5438f8b8281cf037c06084550d7a3dc400540df9646030434c90eb024e2c52068c0c11646112c06840d98d4e1a9406290430dc61b4417a86311409035e1ca8a0481a31a5c7ee40c1802a029406084e11646005401686b708de11ac12c8b552336051c597856b0a52148406a806d02222cac20f85b281832c8c5a580150d4e1a9423a840118fe) (ReplayFast.packedGroup 6 0x162434d81470282068c0b8828f00e2007c4828549010e12940078029035a01641b986db16ba2d6c37c819680530dcc5b04023800a005400f802508de051c016869918822f8406283430a9205045da9163172d003e002801f005a314c00a86a708ca11bc6468c811aa610142188b81070e12940114005804a007c00480030d0200b428e802f08f611f4347800518a6320482186e30da201140168c531f2231dc3da812f17d90016016868f08fa11ec2ad851d08aa1a04022810f1f2200146208c4300520ffc26c843d0eca1b9402d80c3025a2f62002c00f09b200146378ffd0ed2410a002c4d9018a06e41648004801f03140238c7b18e2410c0dc82c90dbe0e340078072805f1a642a98003005a0024347851d014d009600f800900061a040168025187631ac0178bdd0062147401d8c670b5211dc62c868f05a61b8c7c886d10f6a315a01dc51d005a30ec023868108f61a3c62e84d91f22014462b4031805e2f746358025003e00240018031002a06b40168c3b018a011c35a86a70d6e04a42a4811b0546317422d8c59086212bc25280ad14ba317c07f82c306ae1b9a018c015005e007c3538c6708da118c62c8c5d00820552017c025025e048c01d40258d32154c004804508f6005400f846f0d32154c004804508f6007c01686a7187631646a9840508620e1c5b784a504ea2fca011c2751811007e34c80230aa6008c5ab8009008a2ccc5a2847b036e01240168b43028e050459c8b2f0192065c38086fd0da23dbc0168b4300061a04347801f0c2e197c3358625167e0b1c4a98f8305e22cf45a0829320b1007e001802d0d1e2d0c8c28439003e2d441b788bb09aa2cfc163807280472d1409a812724fe2d52004c003005a1a52001c003001200bc3438b26801300b4004826f06f600fc58c8003162600bc018803f06de1a9400a86a700da008c584810712e232bc01e84f300f5008e01680031626031c0178009006200fc01182c700c21b8c36882f10d4a1aa41b686a700da24b45844023805a031c60d8bd7008600940148023171630545b381410e2e018460f8c190dca173c265900e8087016c37186e50da21dc43da80cb1826308435e8c230596134406682f303a2027a01fc02d001209ac35386a5000600c400a803f00da2c24354836d04320cb439f81470f1e40f4242403f805a002413740319626000c2398b26805f00b4590402b8d4e1a942d98ac280130024001802d0d4e1a94354802b18960c84036803f006200bc10d8295161230bc1768ef506d6290201fc00318c600ae004802b005e2c6c016806d0d4a1a9c354832104362c243438b20805f2c8c004802f06de3bd2017c02b005a002435b82b90d4e1a940368702804f1a9c35286a9007e2902004c02d1642185c0018009005e1a0c3438c9b0c4a318c0018c8708ca005423f802d018e1a9c35b82590062009c77590490dba324437484eb080e1c5c5bc82c100fa3f442528177225e0224655402f8c2e0024001802f04a200f622a803d0c8e191409b81eb00fd00f63a886e51b2100c6600825918c500be3538015013611942398c8718fa3eec31284311aa6010c64d84a516f200bc600400980061a9c5a986870012005404d845d16962d342188d531f7618942528b2d00862d6459e802f85960ada004c617001201b45aa845500062d4c343802d0d4e1adc35286a90c8e2c243ca875f168a096459e80d9219e11e41608b4d0e2e10fc5a840098a12000e034802f006212042258003005a00bc01880091686036413584550d4e1a940368b090d062d6406086bd00950026034802f0062000c01686a70d4a1aa40048bf11882182413890ef06422c7c03689b906f6025a004c003005a09ac017803100d21204225802f08aa000c01880090d4e1a94354832100da00f434182cb1612483c10d8b1a807b01b4034802f00621204001802d007a013c35286a7161200b434b86b70d520ae449b90cf00e22fe4605810719ce12cc32c403d80061a9402f803d1635017e318837e807b000c016802f08aa00c400480c500b61b6c7ca90af007a013e6d18ef4807b00bc22a86a70d361adc3528c37018201b435e80d6806300bc22a8069000600b423b805f016e00f46028b55189e322c01391dd0db61d7c0458c930806261402790ad0c2e215465086bd0061022e0168c4f180a1a9c35b84070e2e12bc49080bd225e0b045be8089836a037a027c02f08aa01a401e8b55005a313c0018c05004e477436d875f08ee322c02f8403130a42b430b80c1194100f60178477005a028c01e8089009e022c061809517b1013e00180bb005e11dc03485cb007a028c02f80b708aa0314027802723ba02a437086cf191e05dc06a819317c618b48f58c710b4a3232027c0c502ee03540238477016e11545fe84d3015200945c3819317aa364402786e117ee1b3c2d291eb181102ee044803d0146000c0178477010e022c05d8bfd16c6008c05440bb810e00b435b82c10d4e3f3422a86a50d52009c8ee86dd0dd202a45ba829b1fa205dc94081b50b022e62054c4551521022e001802f08aa00b40454089807a028c001802f08ee115401684a50972021c044808b9886129c5f84089810e02245fe80bb16c5022601391dd0db61b743ae86e900fa1e645ba403d814600bc22a8003005a00f425284af09722ffc62380a916ed)) (q (ReplayFast.packedGroup 6 0x562ae8014800b162c00240938b1a0012048c5910009023e24a8004811b1264002408b82d60012044c57d0009021e0b68004810314cc002407f8b26001203ec52d0009004603c836d11ea0044002407b89f6015a011c079012600340148055008e074c3e6809120263562008c3a30502004408991bf01a6008c17781e907aa13b405c402387ae008a008c07b255e004424d824e80f70a0434f86011e6605b439a407380ae014c039832f00f21cec822805080f31cac2b8800080db058c002401780da005a01ac06d006901d603680e480ab01b402a407380da0482038c06d02d101be03684c480d301b4664406580da2562031c06d195d0186036928c80b701b44e2405980da292a02bc06d12d1014e0368a2080a301b4554404f80da231a026c06d11bd012e03688f2809301b444c404780da2542022c06d128d010e036891a808301b449b403f80da24aa01ec06d120d00ee0368afc807301b44ed403780da2402018c06d142100be03688b6805b01b4458402b80da23e2014c06d1149002e0368ace800301b4000808d14910006036800115f612dc573400180da00a4478800d0ad22b3451e87410e22141c01583df03a600b449a8187154e2b9c000800a805b01b40068569005223c41ef85c700f2005c2838acd147a1d043888cef00ea338c17480b2805701b4507402980da283c036906c804f16ec002402589360012011c16b073100461d192af0502004200ed1b50009000e00180048037162400240198b2e001200bc00715e20074006899114822b0c00c801711ce03f43e18cef140a01d458387a105d2338a00cc019001a264407e801b1542001c578801d148224bc3e1805c803723340028ac3003a006c08488e70b2a00344c880ed0c3d007652f8a0480373d3c502401991ce005e50280139e9e0012001c003091500460018e0a801f000c351400b8ad22c4449a83e7149100262ca8004800f12dc002c571000e00e40024007800e0014573806f13e5001e0058011001a25fc0048add124a086c196873f0ede003c56a80071526107427b86350952004c3d38ae68023002456e801d15d1003e4f98005000643da004c009000a27cc1e28ae6801327cc0048007000a002c22a800f078e0194008801706f2063200bc0050b3646ec00c40118a42488400c400f95ce24940048ae9146a0bb40038a93001613e422a8005011e17d456a85210f060fc46264009800600144f9801b2399001e0018005226627ca002c00500da002400388d71562359c005841b10f616645494009801a001403690c312fd001e86180058ae200140368ad4800b001c002801b015d00160368add001a25fc46b80051561001e00389f1000e002c321857113e5001e2b880af0012001c0368ae8800f001c007806d1469003e0058011001e01b431f8adc80230034321897e801f01b400780a10ea5003e56a81d3097a20bc49240098ae201b446b400786f6005c8888a1713e5001600580f30101000e001806b0022001400380030d4e1a5c352840104be18a2002c015001200142308c5c800b0054004800508d63162004c007005a1a3c001806b0012000c099800700061a9c34b86a50045002600380030d4e1a5c352800f00120044011c4010c52097c6334011800e004200fc06d0025003e0078009000e0ccc016868f003d003e2a28023000e00b400181490286003c6508c4f177e327c5f580e30596137404e4023800601ac01280030046053c003802d0d1e1a9c34b86a50802189c0688628804b000c09f8c6680470514633401f8d4e1a94200400f8006052400f400780122c8c0018015029204f40038ba108c211ac5cc8005172d001e5918003004600b435b800f0582097c067829302620524012869900c62fac6278bbf183e001c63a88510aa5008e1328002801f000c591813d0292009400a806d005a1a9c3528029004624bc48d841f004e018c63f8205001e1a52013c6b5170e2e845cb8053001e17c2011c02500062c8c09e86b50d6e00a47c4819d06f60dbc036802d00462e1c5c78b85004e0a541f08b8d21562e52011c02500062c8c09e86b50d6e00a47c4819d06f60dbc0a4806d250e009c031802d189e008c14a90ab186500a60018b23027a04c40a4802500da1ad435b81a3005201c4017802b00c63012015c6b700062c8c09e80250d6a068c036802b029204c401486a50d52086c1b7837b114a25440be90ab00c6008a017c02d170e2e3c14d8b5a8053005400186a70d4a1aa434c892f1236160420f8b97006e3eec2aa40259646050c0014023805a31d462783e117d5007e09e8ba0801f1a9c3fe400980d6000a002c0030d4e26a2001c01f00120014001802d0d2a1f94271800f0d1d007e0018009005a1a5428e89fe802300b4347400f85ce1cf2004c009002a11d4589400980122d540078015014a0024353843116aa003c5a6804d005a2d0c00280030d021a5434784af0a2e2d4442884d3169201445a281471671002601686a7001202640078c4f18fe10c46a98405094a2df41c382751809003e2a280048013002400a86a70862015a004c01500ae129401686a70d52003c621800909722dd41b98293053649ac5fe400f88ca0052002c01f000a005405a80050d4e008c01286990012000c2188343080a0e1c25c84af1e1a48cc7dd8011005a1adc07783670d6a) (ReplayFast.packedGroup 5 0x15c400d800b00f2003400380090062011401b82790006016c007800103a600b2000c0090006016c0038279001a011403c8031001600dc01c84fb001e073c1768001000a005c2fa8011189a0fc463240118bea001c03c852120ca22e419b813b00da1cc2002c07900620ce402f4003800601e400480310072001c13c84fb001600dc000800d000a1b2c25d8dad006a300a002c009001600b402b8001015601e40188039000e09e427d8b7b1b720c74290837b168e01ac0958ca301ba1ae400882d1206a0012008c47b0946253a007c001105e1d4c39d832d0432086c832801680130024005c00122b2005c005807900620194928805e8017005c0038079001a004c00883a307720a04033805f0052018c02c80330f42044c1cd8281133612840418025112500260098079001e0084034800b0082012c52f8059065e1d0438880070076017402880090031003e007802114be001c00a804900de00fc01e81d31ea6055c0024015802a006e013801d000100560108a5f000e003c011804d009e13ec340807d004e001400d8001010e491c0468025003e18c400b88b9002a14842298c6506863262011c007003301d407e832b0f8601f40138005003600040ab808f10fa01dc039400f8042297c340800f00120064000400f800e003c024806f007e0cbc0e9873b0ea60f941da8022801f1a04013800900021b0c00783b51222005a010c00d14be011c01380208047009c361401980a600340078017004600f410d801900c236a4074402380b2003c00b805b0772017a007c02f00fe003400c800f06da0a0c0388043097600ac02a802305da2db2021c00d0129003e00c800d00fe003c03d84bb0bea02c404080850d860ed404482ed007e33dc021408987023fca042c01900fe1f1a03dc04d009e012c02484fb05da009c35f86c30cb60ed40c2400f8bea003c842830f255e0094104400f803201fc2fa86b9005a09e400781d300fa009c35f86c301220ed432783bb00f500be00685f5003202c4017806100a6016c25e84bb24ca00f2040c051009601a49328040801f15e404486c30efe003a03dd2a7057e0ae41818e4280e30a0c03d836c802b005403a83ae80af00dc03b803880530ba4182830100e10086003809500520a0c0e980450132015c1ef802b001215a403c8093011e0db4043808b00360bb434e80810cb2194c170828703d20fbc01080850985015e014828303a60254015805703061c443ac8079012d026614183df012a00ac0ab856900f20db4176809300ae015427d8023189a1b2c5b640938012023c0494097905e0db204ac0110089001603e80270009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25580 : (runProg 6 (evenMask 217) (s25580,get4 s25580 0) p25580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h69 h76 h84 h106 h107 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s25580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4291,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5573 u29 29) u53 53),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z6382,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z7252 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z284,(R Z4679 u53 53),Z284,Z284⟩,⟨Z1058,(R Z5702 u53 53),Z1058,Z1058⟩,⟨(R Z1868 u116 116),Z6618,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2878,(R Z7645 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z467 76),(R Z5233 u29 29),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1219 84),Z5854,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2057,Z6832,Z2057,Z2057⟩,Z3428⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5397,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6090,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2332,Z7033,Z2332,Z2332⟩,Z3754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4403 u29 29),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z894 84),Z5606,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z6438,Z1729,Z1729⟩,⟨Z2651,Z7280,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),(R Z4948 u53 53),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5741,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1921 u69 69),Z6698,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2963 121),Z7723,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5288 u45 45) u53 53),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1276 121),(R u61 Z5911 61),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2077,Z6859,Z2077,Z2077⟩,Z3517⟩,⟨⟨Z703,(R Z5426 u29 29),Z703,Z703⟩,⟨(R u126 Z1533 126),Z6154,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2401,(R Z7130 u28 28),Z2401,Z2401⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4523 u45 45),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z5641,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1790 u43 43),Z6502,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2680 52),Z7366,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z337 7),Z5000,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u118 118),(R Z5776 u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1973 u118 118),Z6740,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7776,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5334 u29 29),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1338,Z5982,Z1338,Z1338⟩,⟨(R u107 Z2217 107),Z6905,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3569⟩,⟨⟨(R u71 Z740 71),(R Z5515 u29 29),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,(R u61 Z6231 61),Z1580,Z1580⟩,⟨(R u127 Z2443 127),Z7185,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4055⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4622 u45 45),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R Z5682 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1826 52),(R u61 (R Z6547 u28 28) 61),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u127 Z2853 127),Z7518,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z387,Z5042,Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z5829 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6788,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3355,Z7826,Z3355,Z3355⟩⟩,⟨⟨Z631,Z5361,Z631,Z631⟩,⟨(R Z1392 u123 123),Z6042,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2256,Z6964,Z2256,Z2256⟩,Z3644⟩,⟨⟨(R u76 Z790 76),(R (R Z5545 u29 29) u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1614,Z6318,Z1614,Z1614⟩,⟨Z2489,Z7222,Z2489,Z2489⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5578 u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z6390,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2576 52),Z7262,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z288,(R Z4695 u53 53),Z288,Z288⟩,⟨(R Z1070 u69 69),(R (R Z5713 u53 53) u106 106),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1893 u45 45),(R u61 Z6635 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7668,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5248 u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1223,Z5860,Z1223,Z1223⟩,⟨Z2062,(R Z6840 u28 28),Z2062,Z2062⟩,Z3445⟩,⟨⟨Z681,Z5401,Z681,Z681⟩,⟨Z1478,(R u61 Z6115 61),Z1478,Z1478⟩,⟨(R Z2342 u125 125),(R Z7043 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4438 u45 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z5612 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1750,(R u61 Z6451 61),Z1750,Z1750⟩,⟨(R (R Z2661 u116 116) u123 123),Z7298,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4971 u29 29) u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,Z5750,Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),Z6719,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z5294 u53 53),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1282,(R u61 Z5939 61),Z1282,Z1282⟩,⟨Z2081,Z6865,Z2081,Z2081⟩,Z3530⟩,⟨⟨(R u7 Z710 7),Z5452,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),Z6182,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),Z7152,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4539 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R Z5648 u53 53),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1796 107),(R u61 Z6511 61),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z7384,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5015 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5781 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z6754 u28 28),Z1977,Z1977⟩,⟨Z3319,Z7791,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z592 76),Z5340,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1358,Z5994,Z1358,Z1358⟩,⟨(R u107 Z2224 107),Z6910,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3575⟩,⟨⟨(R u71 Z748 71),(R (R Z5522 u29 29) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,(R Z6254 u28 28),Z1584,Z1584⟩,⟨Z2459,Z7193,Z2459,Z2459⟩,Z4078⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4642 u45 45),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),Z5687,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R u61 (R Z6555 u28 28) 61),Z1831,Z1831⟩,⟨Z2857,Z7535,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z415 65),(R Z5047 u53 53),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5835 u45 45),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6802,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3373,Z7833,Z3373,Z3373⟩⟩,⟨⟨Z638,Z5371,Z638,Z638⟩,⟨(R u76 Z1423 76),Z6054,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u107 Z2274 107),Z6978,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3663⟩,⟨⟨(R u76 Z796 76),(R (R Z5559 u29 29) u45 45),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1633,Z6330,Z1633,Z1633⟩,⟨(R Z2501 u128 128),Z7230,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4371 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5584 u29 29),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R u61 Z6407 61),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7268,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z293,Z4723,Z293,Z293⟩,⟨(R Z1075 u69 69),(R Z5729 u45 45),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1902,Z6654,Z1902,Z1902⟩,⟨(R (R Z2927 u116 116) u118 118),Z7682,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5264 u53 53),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1227 84),(R Z5869 u53 53),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2069,(R Z6844 u28 28),Z2069,Z2069⟩,Z3456⟩,⟨⟨Z687,Z5406,Z687,Z687⟩,⟨Z1487,(R Z6130 u28 28),Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z7061,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4451,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z5626 u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1759 u106 106),(R u61 Z6475 61),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u52 Z2667 52),Z7316,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4977 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1113,(R (R Z5766 u45 45) u106 106),Z1113,Z1113⟩,⟨Z1952,Z6724,Z1952,Z1952⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7749 u28 28),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z5304,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u61 Z5959 61),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6874,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3546⟩,⟨⟨(R u7 Z719 7),Z5494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1546 126),(R Z6194 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7157,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4566 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z5661,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u107 Z1808 107),(R u61 Z6519 61),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2764,Z7430,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),(R Z5019 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R (R Z5819 u45 45) u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R Z6769 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,Z7802,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z596 76),Z5350,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1370,Z6006,Z1370,Z1370⟩,⟨(R (R u107 Z2236 107) u123 123),Z6920,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3613⟩,⟨⟨Z768,(R Z5527 u29 29),Z768,Z768⟩,⟨(R u127 Z1589 127),(R u61 Z6271 61),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7204,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4654,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5691,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 Z1835 52),Z6574,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u127 Z2862 127),Z7557,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5052 u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5841,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2023 71),Z6811,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3386,Z7845,Z3386,Z3386⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5378 u53 53) u106 106),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1429 84),(R u61 (R Z6063 u28 28) 61),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7002,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3696⟩,⟨⟨Z800,(R (R Z5563 u29 29) u45 45),Z800,Z800⟩,⟨Z1649,Z6358,Z1649,Z1649⟩,⟨(R Z2506 u128 128),Z7234,(R Z2506 u128 128),(R Z2506 u128 128)⟩,(R Z4259 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4382 u29 29) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5594 u53 53),Z864,Z864⟩,⟨Z1712,Z6426,Z1712,Z1712⟩,⟨(R u52 Z2619 52),Z7275,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R Z297 u69 69),Z4935,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1082,Z5736,Z1082,Z1082⟩,⟨Z1911,(R u61 Z6675 61),Z1911,Z1911⟩,⟨(R u121 Z2952 121),Z7698,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5274 u106 106),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1268 121),(R u61 Z5895 61),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2073,Z6852,Z2073,Z2073⟩,Z3498⟩,⟨⟨Z699,(R Z5412 u53 53),Z699,Z699⟩,⟨(R Z1497 u125 125),Z6142,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2388 126),Z7100,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4482 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z5636,Z915,Z915⟩,⟨(R Z1764 u106 106),(R u61 Z6491 61),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u52 Z2672 52),Z7339,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4995,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1124 u118 118),(R Z5771 u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1963,Z6728,Z1963,Z1963⟩,⟨(R u126 Z3209 126),(R Z7755 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z584 76),Z5315,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1322,Z5970,Z1322,Z1322⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6897,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R Z5504 u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1559,Z6210,Z1559,Z1559⟩,⟨(R u107 Z2438 107),Z7173,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4574 u53 53) u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z998 84),(R (R Z5668 u53 53) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1821 52),(R Z6538 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7475,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z5036,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R (R Z5824 u45 45) u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z6783 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3339,Z7819,Z3339,Z3339⟩⟩,⟨⟨(R Z620 u29 29),Z5357,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1381,Z6026,Z1381,Z1381⟩,⟨(R (R u107 Z2241 107) u123 123),Z6941,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3618⟩,⟨⟨Z782,(R Z5536 u29 29),Z782,Z782⟩,⟨(R u127 Z1597 127),Z6306,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2482,Z7210,Z2482,Z2482⟩,Z4203⟩⟩,⟨⟨⟨Z268,Z4667,Z268,Z268⟩,⟨Z1051,Z5696,Z1051,Z1051⟩,⟨Z1846,(R u61 Z6599 61),Z1846,Z1846⟩,⟨(R u127 Z2866 127),Z7619,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z440,Z5206,Z440,Z440⟩,⟨Z1210,(R Z5847 u53 53),Z1210,Z1210⟩,⟨Z2042,Z6818,Z2042,Z2042⟩,Z3422⟩,⟨⟨Z653,(R Z5392 u45 45),Z653,Z653⟩,⟨(R u84 Z1435 84),Z6082,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2325,Z7021,Z2325,Z2325⟩,Z3715⟩,⟨⟨Z804,(R (R Z5568 u29 29) u53 53),Z804,Z804⟩,⟨(R Z1657 u128 128),Z6370,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2542 121),Z7243,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4274 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4295,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5574 u29 29),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R u61 Z6383 61),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z7253 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z285,Z4683,Z285,Z285⟩,⟨Z1060,(R Z5703 u53 53),Z1060,Z1060⟩,⟨(R Z1869 u116 116),Z6626,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2885 52),(R Z7648 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5237 u106 106),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1220 84),Z5855,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2058,Z6833,Z2058,Z2058⟩,Z3430⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5398,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1474,Z6102,Z1474,Z1474⟩,⟨Z2334,Z7039,Z2334,Z2334⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4407 u29 29) u53 53),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R (R Z5609 u45 45) u106 106),Z897,Z897⟩,⟨Z1739,Z6446,Z1739,Z1739⟩,⟨Z2655,Z7283,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z4949,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5744,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1923 u69 69),Z6715,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7727,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5289 u45 45),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1277 121),(R u61 (R Z5915 u28 28) 61),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z6860,Z2078,Z2078⟩,Z3519⟩,⟨⟨Z704,Z5431,Z704,Z704⟩,⟨(R u126 Z1535 126),Z6166,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z7133 u28 28),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5644,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1791 u43 43),Z6506,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2683 52),Z7367,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z339 7),Z5006,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5777 u106 106),Z1129,Z1129⟩,⟨(R Z1974 u118 118),Z6741,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7778,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5336 u29 29) u53 53),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1339,Z5986,Z1339,Z1339⟩,⟨(R u107 Z2219 107),Z6906,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3570⟩,⟨⟨(R u71 Z742 71),(R (R Z5517 u29 29) u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,Z6234,Z1581,Z1581⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7189,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z4062⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4627 u45 45),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1008 84),(R (R Z5683 u45 45) u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1827,(R Z6550 u28 28),Z1827,Z1827⟩,⟨Z2854,(R Z7524 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z389 1),(R Z5043 u53 53),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5830 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6798,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3357,Z7827,Z3357,Z3357⟩⟩,⟨⟨Z632,Z5367,Z632,Z632⟩,⟨(R Z1393 u123 123),Z6046,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2259,Z6965,Z2259,Z2259⟩,Z3645⟩,⟨⟨(R u76 Z791 76),(R (R Z5546 u29 29) u106 106),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6322,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2491,Z7223,Z2491,Z2491⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4307,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5579 u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z6398,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7265,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z289,Z4699,Z289,Z289⟩,⟨(R Z1072 u69 69),(R Z5714 u106 106),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1898,Z6638,Z1898,Z1898⟩,⟨Z2914,Z7669,Z2914,Z2914⟩⟩,⟨⟨Z483,(R Z5250 u45 45),Z483,Z483⟩,⟨Z1224,(R Z5863 u53 53),Z1224,Z1224⟩,⟨Z2064,(R Z6841 u28 28),Z2064,Z2064⟩,Z3452⟩,⟨⟨Z684,Z5403,Z684,Z684⟩,⟨Z1481,Z6118,Z1481,Z1481⟩,⟨(R Z2344 u125 125),Z7046,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4439 u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R (R Z5613 u53 53) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1751,(R u61 (R Z6455 u28 28) 61),Z1751,Z1751⟩,⟨(R (R Z2663 u116 116) u123 123),Z7300,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4973 u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,(R (R Z5761 u45 45) u106 106),Z1107,Z1107⟩,⟨(R (R Z1948 u46 46) u54 54),Z6720,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3071,(R Z7743 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z577 76),Z5296,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1288,(R u61 Z5951 61),Z1288,Z1288⟩,⟨Z2082,Z6866,Z2082,Z2082⟩,Z3531⟩,⟨⟨(R u7 Z713 7),(R Z5471 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),(R u61 Z6187 61),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z7153,Z2429,Z2429⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4547,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),Z5650,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1799 107),Z6514,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2757,Z7388,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),(R Z5016 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R Z5783 u53 53) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z6757,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3321,Z7793,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z593 76),Z5346,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5998,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2226 107),Z6911,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3579⟩,⟨⟨(R u71 Z749 71),(R (R Z5524 u29 29) u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,(R u61 (R Z6255 u28 28) 61),Z1585,Z1585⟩,⟨Z2461,Z7194,Z2461,Z2461⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4643 u45 45),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5688,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u52 Z1832 52),(R Z6558 u28 28),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2858,Z7547,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z418 65),Z5048,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,Z5838,Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6807,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3375,Z7834,Z3375,Z3375⟩⟩,⟨⟨Z641,(R Z5375 u106 106),Z641,Z641⟩,⟨(R u84 Z1425 84),Z6058,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6988,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3668⟩,⟨⟨(R u76 Z797 76),(R (R Z5560 u29 29) u45 45),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1638,Z6334,Z1638,Z1638⟩,⟨(R Z2503 u128 128),Z7231,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4373 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5588 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z6414,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u118 118),Z7272,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z294 u69 69),Z4925,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1076,(R Z5730 u45 45),Z1076,Z1076⟩,⟨Z1903,Z6658,Z1903,Z1903⟩,⟨(R (R Z2928 u118 118) u128 128),Z7684,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5270 u106 106),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1228,(R u61 Z5875 61),Z1228,Z1228⟩,⟨Z2070,(R Z6845 u28 28),Z2070,Z2070⟩,Z3470⟩,⟨⟨Z689,(R Z5408 u53 53),Z689,Z689⟩,⟨Z1490,(R u61 (R Z6131 u28 28) 61),Z1490,Z1490⟩,⟨(R u126 Z2377 126),Z7064,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4463,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R Z5627 u45 45),Z907,Z907⟩,⟨(R Z1760 u106 106),Z6478,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2668 52),Z7325,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4979,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R Z5768 u106 106),Z1114,Z1114⟩,⟨Z1954,Z6725,Z1954,Z1954⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z7750 u28 28),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z5305,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5962,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6878,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3547⟩,⟨⟨(R u7 Z720 7),Z5496,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1547,Z6198,Z1547,Z1547⟩,⟨(R u107 Z2434 107),Z7159,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4567 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z5665 u106 106),Z958,Z958⟩,⟨Z1814,Z6522,Z1814,Z1814⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7446 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5032 u45 45) u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5820 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z6772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,Z7808,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z597 76),(R Z5353 u106 106),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1372,Z6010,Z1372,Z1372⟩,⟨(R (R u107 Z2238 107) u123 123),Z6925,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3615⟩,⟨⟨Z774,(R (R Z5528 u29 29) u53 53),Z774,Z774⟩,⟨(R u127 Z1592 127),(R u61 Z6291 61),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7205 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4655,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5693,Z1023,Z1023⟩,⟨(R u52 Z1837 52),(R u61 Z6579 61),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2863,Z7561,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z427 65),Z5054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5843 u53 53),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2024,Z6812,Z2024,Z2024⟩,Z3388⟩,⟨⟨(R Z649 u69 69),(R Z5379 u106 106),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1431 84),Z6070,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u76 Z2286 76),Z7016,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3708⟩,⟨⟨(R u76 Z801 76),(R (R Z5564 u29 29) u45 45),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1654 u128 128),(R Z6362 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2535 121),Z7240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4383 u29 29) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5595,Z882,Z882⟩,⟨Z1723,Z6430,Z1723,Z1723⟩,⟨(R u52 Z2620 52),Z7277,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z298 u69 69),Z4940,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1088,Z5738,Z1088,Z1088⟩,⟨Z1914,Z6686,Z1914,Z1914⟩,⟨(R u121 Z2953 121),Z7701,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5275 u106 106),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u121 Z1270 121),(R u61 Z5899 61),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2074,Z6856,Z2074,Z2074⟩,Z3501⟩,⟨⟨Z700,(R Z5413 u53 53),Z700,Z700⟩,⟨(R Z1498 u125 125),(R u61 Z6143 61),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2390 126),Z7114,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4490,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z5638,Z917,Z917⟩,⟨Z1765,(R Z6494 u28 28),Z1765,Z1765⟩,⟨(R u52 Z2674 52),Z7349,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z334,Z4996,Z334,Z334⟩,⟨(R Z1125 u118 118),(R Z5772 u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1965,Z6730,Z1965,Z1965⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7759 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5328 u29 29),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1328,(R u61 Z5971 61),Z1328,Z1328⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6902,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3564⟩,⟨⟨(R u71 Z733 71),Z5506,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u29 29),Z6214,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7179,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3881⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4578 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z999 84),(R Z5669 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,(R u61 (R Z6539 u28 28) 61),Z1822,Z1822⟩,⟨Z2825,Z7479,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z5037,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R Z5825 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6785,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,Z7820,Z3351,Z3351⟩⟩,⟨⟨(R Z621 u45 45),Z5358,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1389 u123 123),(R u61 Z6031 61),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2242,Z6942,Z2242,Z2242⟩,Z3619⟩,⟨⟨(R Z783 u12 12),(R Z5540 u29 29),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1598 127),(R u61 Z6307 61),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2484,Z7211,Z2484,Z2484⟩,Z4211⟩⟩,⟨⟨⟨Z269,Z4674,Z269,Z269⟩,⟨Z1053,(R Z5698 u53 53),Z1053,Z1053⟩,⟨Z1849,Z6602,Z1849,Z1849⟩,⟨(R u127 Z2868 127),Z7627,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z457,Z5210,Z457,Z457⟩,⟨Z1212,(R Z5848 u53 53),Z1212,Z1212⟩,⟨Z2044,Z6822,Z2044,Z2044⟩,Z3424⟩,⟨⟨Z654,(R (R Z5393 u45 45) u53 53),Z654,Z654⟩,⟨(R u84 (R u76 Z1437 76) 84),(R u61 Z6083 61),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2326,Z7023,Z2326,Z2326⟩,Z3729⟩,⟨⟨Z808,(R Z5569 u29 29),Z808,Z808⟩,⟨(R Z1658 u128 128),(R u61 Z6371 61),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2544 121),Z7244,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4275 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4298 u53 53),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5575 u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6386,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,Z7258,Z2556,Z2556⟩⟩,⟨⟨Z286,Z4686,Z286,Z286⟩,⟨Z1064,Z5705,Z1064,Z1064⟩,⟨(R Z1870 u116 116),Z6630,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2888,Z7653,Z2888,Z2888⟩⟩,⟨⟨Z472,Z5241,Z472,Z472⟩,⟨(R u84 Z1221 84),(R Z5857 u53 53),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2059,Z6835,Z2059,Z2059⟩,Z3441⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5399 u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,Z6110,Z1475,Z1475⟩,⟨Z2336,Z7041,Z2336,Z2336⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4411 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,(R Z5610 u106 106),Z899,Z899⟩,⟨Z1741,(R u61 Z6447 61),Z1741,Z1741⟩,⟨Z2658,Z7286,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z4950,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5745,Z1103,Z1103⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7729,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5290 u45 45),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1279 121),(R u61 Z5919 61),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2079,Z6863,Z2079,Z2079⟩,Z3521⟩,⟨⟨Z705,(R Z5444 u106 106),Z705,Z705⟩,⟨(R u126 Z1536 126),Z6174,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7138,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3832⟩⟩,⟨⟨⟨Z88,Z4531,Z88,Z88⟩,⟨(R Z942 u20 20),Z5645,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1792,(R u61 Z6507 61),Z1792,Z1792⟩,⟨(R u52 (R Z2689 u20 20) 52),Z7370,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5008 u53 53),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5779 u53 53) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u118 118),Z6742,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7783,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5337 u29 29),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1340,(R Z5990 u28 28),Z1340,Z1340⟩,⟨(R u107 Z2220 107),(R Z6907 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R Z5519 u29 29),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,Z6246,Z1582,Z1582⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7190,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,(R Z4067 u29 29)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4631 u45 45),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1010 84),(R Z5684 u45 45),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1828 52),(R u61 (R Z6551 u28 28) 61),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2855,(R Z7527 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),Z5044,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R (R Z5832 u45 45) u53 53),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6799,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3359,Z7829,Z3359,Z3359⟩⟩,⟨⟨Z635,(R Z5369 u53 53),Z635,Z635⟩,⟨Z1421,(R u61 Z6047 61),Z1421,Z1421⟩,⟨(R (R Z2266 u12 12) u43 43),Z6967,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3651⟩,⟨⟨Z794,(R (R Z5548 u29 29) u106 106),Z794,Z794⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u61 Z6323 61),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z7227,Z2495,Z2495⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4330 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z5581 u29 29) u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R u61 Z6399 61),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z7266,Z2596,Z2596⟩⟩,⟨⟨Z290,Z4703,Z290,Z290⟩,⟨(R Z1073 u69 69),(R Z5715 u106 106),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1899,Z6642,Z1899,Z1899⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7674,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z491 u106 106),Z5251,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u84 Z1225 84),(R Z5864 u53 53),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2067,(R Z6842 u28 28),Z2067,Z2067⟩,Z3454⟩,⟨⟨Z685,(R Z5404 u53 53),Z685,Z685⟩,⟨Z1484,Z6122,Z1484,Z1484⟩,⟨(R Z2345 u125 125),Z7048,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4447,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R Z5614 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,Z6458,Z1754,Z1754⟩,⟨(R (R Z2664 u116 116) u123 123),Z7303,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4974 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R (R (R Z5764 u45 45) u53 53) u106 106),Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6721 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7744 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5299 u53 53),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5954,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6869,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3533⟩,⟨⟨(R u7 Z714 7),(R Z5490 u53 53),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),Z6190,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2430 127),Z7154,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4558 u45 45) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z5655 u45 45),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1802 107),(R u61 Z6515 61),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2758,Z7392,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5017 u53 53) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z5784 u53 53) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z6760,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3322,Z7798,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z594 76),Z5347,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6002,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2230 107),Z6912,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3606⟩,⟨⟨(R u71 Z751 71),(R Z5525 u29 29),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1586 127),Z6266,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2463,Z7197,Z2463,Z2463⟩,(R Z4090 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4650,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5689 u53 53),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1833,(R u61 (R Z6567 u28 28) 61),Z1833,Z1833⟩,⟨(R u127 Z2859 127),Z7548,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z421 65),Z5049,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,(R Z5839 u53 53),Z1197,Z1197⟩,⟨(R u71 Z2021 71),(R Z6808 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,Z7837,Z3382,Z3382⟩⟩,⟨⟨Z644,(R Z5376 u106 106),Z644,Z644⟩,⟨(R u76 Z1426 76),(R u61 Z6059 61),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2276 107),(R Z6994 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3672⟩,⟨⟨Z798,(R (R Z5561 u29 29) u45 45),Z798,Z798⟩,⟨Z1643,Z6338,Z1643,Z1643⟩,⟨(R Z2504 u128 128),Z7232,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4375 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5591,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z6418,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7273,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4933 u53 53),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1077,Z5732,Z1077,Z1077⟩,⟨Z1905,Z6670,Z1905,Z1905⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7690 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5271 u106 106),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1232,(R u61 Z5883 61),Z1232,Z1232⟩,⟨Z2071,Z6848,Z2071,Z2071⟩,Z3471⟩,⟨⟨Z692,Z5409,Z692,Z692⟩,⟨(R Z1495 u125 125),Z6134,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2382 126),Z7075,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R Z5630 u45 45),Z909,Z909⟩,⟨(R Z1762 u106 106),(R u61 Z6479 61),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2669 52),Z7328,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4985,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1116,(R Z5769 u106 106),Z1116,Z1116⟩,⟨Z1957,Z6726,Z1957,Z1957⟩,⟨(R u126 Z3205 126),(R Z7751 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5308 u53 53),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1316,(R u61 Z5963 61),Z1316,Z1316⟩,⟨(R u121 Z2128 121),Z6880,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3548⟩,⟨⟨(R u7 Z722 7),Z5497,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z6202,Z1553,Z1553⟩,⟨(R u127 Z2435 127),Z7163,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4570 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5666 u106 106),Z969,Z969⟩,⟨Z1818,(R u61 Z6531 61),Z1818,Z1818⟩,⟨(R (R Z2767 u118 118) u125 125),Z7470,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5033 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5821 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6773,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3335,Z7814,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z598 76),(R Z5355 u45 45),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1373,Z6014,Z1373,Z1373⟩,⟨(R (R u107 Z2239 107) u123 123),Z6928,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3616⟩,⟨⟨(R Z779 u12 12),(R Z5529 u29 29),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1594 127),Z6294,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7208,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z4191⟩⟩,⟨⟨⟨Z247,(R Z4659 u53 53),Z247,Z247⟩,⟨(R Z1044 u29 29),(R Z5694 u53 53),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 Z1838 52),Z6586,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2864,Z7563,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R Z5204 u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u20 20),Z5844,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2030,Z6813,Z2030,Z2030⟩,Z3390⟩,⟨⟨(R Z651 u69 69),(R Z5380 u106 106),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u76 Z1432 76),Z6074,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u76 Z2287 76),Z7017,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3710⟩,⟨⟨(R u76 Z802 76),(R Z5566 u29 29),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1655 u128 128),(R u61 (R Z6363 u28 28) 61),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2538 121),Z7241,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4391 u29 29) u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z5596,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,(R u61 Z6431 61),Z1724,Z1724⟩,⟨(R u52 Z2623 52),Z7278,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4946,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5739 u53 53),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1919 u69 69),(R u61 Z6687 61),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2961 121),Z7714,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5286 u45 45),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u121 Z1271 121),(R u61 Z5903 61),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2075,Z6857,Z2075,Z2075⟩,Z3503⟩,⟨⟨Z701,Z5415,Z701,Z701⟩,⟨(R Z1499 u125 125),Z6146,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2394 126),Z7121,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4502,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,(R Z5639 u53 53),Z928,Z928⟩,⟨(R Z1787 u43 43),(R u61 (R Z6495 u28 28) 61),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2677 52),(R Z7355 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4998 u53 53),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u118 118),(R Z5774 u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1968,Z6735,Z1968,Z1968⟩,⟨(R u127 Z3257 127),(R Z7763 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5332 u29 29) u45 45),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1336,Z5974,Z1336,Z1336⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6903,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3566⟩,⟨⟨(R u71 Z736 71),(R Z5509 u29 29),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1577 u29 29) u63 63),(R u61 Z6215 61),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u107 Z2440 107),Z7181,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3931⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4582 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5670 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1824 52),(R Z6542 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2848 u53 53),Z7485,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z370 71),Z5039,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5826 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6786,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3352,Z7822,Z3352,Z3352⟩⟩,⟨⟨Z628,(R Z5359 u53 53),Z628,Z628⟩,⟨(R Z1390 u123 123),Z6034,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2253,Z6951,Z2253,Z2253⟩,Z3620⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5543 u29 29) u45 45) u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1600,(R Z6310 u28 28),Z1600,Z1600⟩,⟨Z2485,Z7216,Z2485,Z2485⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨Z270,Z4675,Z270,Z270⟩,⟨Z1054,Z5699,Z1054,Z1054⟩,⟨Z1855,Z6610,Z1855,Z1855⟩,⟨(R u127 Z2869 127),Z7629,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z459,(R Z5223 u29 29),Z459,Z459⟩,⟨(R u84 Z1213 84),Z5850,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2047,Z6823,Z2047,Z2047⟩,Z3425⟩,⟨⟨Z657,(R Z5394 u45 45),Z657,Z657⟩,⟨(R u84 Z1438 84),Z6086,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2328,Z7027,Z2328,Z2328⟩,Z3750⟩,⟨⟨Z811,(R Z5570 u29 29),Z811,Z811⟩,⟨Z1659,Z6374,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4282 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5577 u29 29) u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R u61 Z6387 61),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z7261,Z2560,Z2560⟩⟩,⟨⟨Z287,(R Z4694 u53 53),Z287,Z287⟩,⟨Z1067,(R Z5711 u106 106),Z1067,Z1067⟩,⟨Z1871,Z6634,Z1871,Z1871⟩,⟨(R u52 Z2897 52),Z7656,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z478 76),Z5245,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1222,(R Z5858 u53 53),Z1222,Z1222⟩,⟨Z2061,(R Z6839 u28 28),Z2061,Z2061⟩,Z3443⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5400,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1476,Z6114,Z1476,Z1476⟩,⟨Z2339,Z7042,Z2339,Z2339⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4415 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R Z5611 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1744,Z6450,Z1744,Z1744⟩,⟨(R (R Z2660 u116 116) u123 123),Z7287,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4967 u29 29),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1104,(R Z5748 u53 53),Z1104,Z1104⟩,⟨Z1925,Z6718,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7737 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),Z5292,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1280 121),(R u61 Z5935 61),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2080,Z6864,Z2080,Z2080⟩,Z3528⟩,⟨⟨(R u7 Z707 7),(R Z5450 u53 53),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),(R u61 Z6179 61),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z7145,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4535,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R Z5647 u53 53),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u107 Z1793 107),Z6510,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7377,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z5010,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z5780 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u118 118),Z6743,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7787,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z591 76),(R Z5338 u29 29),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1341,(R u61 (R Z5991 u28 28) 61),Z1341,Z1341⟩,⟨(R u107 Z2222 107),Z6909,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3574⟩,⟨⟨(R u71 Z746 71),(R Z5521 u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1583 127),(R u61 Z6247 61),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2454,Z7191,Z2454,Z2454⟩,Z4074⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4635 u45 45) u53 53),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u84 Z1013 84),(R Z5685 u45 45),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u52 Z1830 52),(R Z6554 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u127 Z2856 127),Z7532,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u1 Z398 1),Z5045,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5833 u45 45) u53 53),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3372,Z7831,Z3372,Z3372⟩⟩,⟨⟨Z637,Z5370,Z637,Z637⟩,⟨(R u84 Z1422 84),Z6050,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2273 107),Z6975,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3661⟩,⟨⟨(R u76 Z795 76),(R (R Z5549 u29 29) u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6326,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2498,(R Z7228 u28 28),Z2498,Z2498⟩,(R Z4239 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5582 u29 29) u53 53),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z6406,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7267,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z292,(R Z4715 u53 53),Z292,Z292⟩,⟨(R Z1074 u69 69),(R (R Z5728 u45 45) u53 53),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1900,Z6650,Z1900,Z1900⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7678,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z493,Z5256,Z493,Z493⟩,⟨(R u84 Z1226 84),Z5866,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2068,(R Z6843 u28 28),Z2068,Z2068⟩,Z3455⟩,⟨⟨Z686,Z5405,Z686,Z686⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,⟨(R Z2346 u125 125),Z7049,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4450,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),(R Z5615 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,Z6474,Z1757,Z1757⟩,⟨(R Z2665 u123 123),Z7313,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4976 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,(R (R Z5765 u45 45) u106 106),Z1110,Z1110⟩,⟨Z1951,Z6723,Z1951,Z1951⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7748 u28 28),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z5301,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5958,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6870,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),Z5492,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1545 126),(R u61 Z6191 61),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u107 Z2432 107),Z7155,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4562 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),Z5658,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u107 Z1805 107),Z6518,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2761,Z7407,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),(R Z5018 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5786 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z6764,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3323,Z7799,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z595 76),(R Z5348 u53 53),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1368,(R u61 Z6003 61),Z1368,Z1368⟩,⟨(R u107 Z2233 107),Z6913,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3611⟩,⟨⟨Z758,(R Z5526 u29 29),Z758,Z758⟩,⟨(R u127 Z1588 127),Z6270,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2472,Z7203,Z2472,Z2472⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4651,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5690,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u52 Z1834 52),Z6570,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u127 Z2860 127),Z7553,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5051 u53 53),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5840,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),Z6810,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3385,Z7839,Z3385,Z3385⟩⟩,⟨⟨(R Z646 u69 69),(R Z5377 u106 106),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6062 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6997 u28 28),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3675⟩,⟨⟨Z799,(R (R (R Z5562 u29 29) u45 45) u53 53),Z799,Z799⟩,⟨Z1646,Z6354,Z1646,Z1646⟩,⟨(R Z2505 u128 128),Z7233,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4379 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z5593,Z859,Z859⟩,⟨Z1706,Z6422,Z1706,Z1706⟩,⟨Z2613,Z7274,Z2613,Z2613⟩⟩,⟨⟨(R Z296 u69 69),Z4934,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1079,Z5735,Z1079,Z1079⟩,⟨Z1908,Z6674,Z1908,Z1908⟩,⟨(R u121 Z2951 121),(R Z7693 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5273 u53 53) u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1265 121),(R u61 Z5891 61),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2072,Z6849,Z2072,Z2072⟩,Z3472⟩,⟨⟨Z693,Z5410,Z693,Z693⟩,⟨(R Z1496 u125 125),Z6138,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2384 126),Z7078,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4474 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,Z5632,Z910,Z910⟩,⟨(R Z1763 u106 106),Z6490,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 Z2671 52),Z7336,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4989,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,(R (R Z5770 u53 53) u106 106),Z1119,Z1119⟩,⟨Z1961,Z6727,Z1961,Z1961⟩,⟨(R u126 Z3206 126),(R Z7753 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z583 76),Z5310,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1317,Z5966,Z1317,Z1317⟩,⟨Z2151,Z6894,Z2151,Z2151⟩,Z3550⟩,⟨⟨(R u7 Z723 7),Z5500,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,Z6206,Z1558,Z1558⟩,⟨(R u127 Z2437 127),Z7169,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4571 u106 106),Z141,Z141⟩,⟨(R u84 Z997 84),(R Z5667 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,(R Z6534 u28 28),Z1819,Z1819⟩,⟨(R (R Z2769 u118 118) u125 125),Z7473,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5034 u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5823 u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6775,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3337,Z7818,Z3337,Z3337⟩⟩,⟨⟨Z599,Z5356,Z599,Z599⟩,⟨Z1379,Z6018,Z1379,Z1379⟩,⟨(R (R u107 Z2240 107) u123 123),Z6939,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3617⟩,⟨⟨(R Z780 u12 12),(R Z5530 u29 29),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 Z1595 127),Z6298,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7209,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z4199 u29 29)⟩⟩,⟨⟨⟨Z267,Z4666,Z267,Z267⟩,⟨(R (R Z1049 u29 29) u53 53),Z5695,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1845,Z6590,Z1845,Z1845⟩,⟨(R u127 Z2865 127),Z7614,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z431 65),Z5205,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5845,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2041,Z6814,Z2041,Z2041⟩,Z3413⟩,⟨⟨Z652,(R Z5391 u45 45),Z652,Z652⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6078,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2323,Z7018,Z2323,Z2323⟩,Z3713⟩,⟨⟨(R u76 Z803 76),(R Z5567 u29 29),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1656 u128 128),Z6366,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2541 121),Z7242,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4399 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z5602,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1726,Z6434,Z1726,Z1726⟩,⟨Z2632,Z7279,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),Z4947,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5740,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1920 u69 69),Z6690,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2962 121),Z7719,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z532 107),(R Z5287 u45 45),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1274 121),(R u61 Z5907 61),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2076,Z6858,Z2076,Z2076⟩,Z3505⟩,⟨⟨Z702,(R Z5419 u29 29),Z702,Z702⟩,⟨(R u126 Z1530 126),Z6150,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2396 u106 106),Z7124,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4514 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z5640,Z932,Z932⟩,⟨Z1788,Z6498,Z1788,Z1788⟩,⟨(R u52 Z2678 52),(R Z7358 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4999,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u118 118),(R (R Z5775 u53 53) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1971 u118 118),(R Z6738 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7765 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5333 u29 29),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1337,Z5978,Z1337,Z1337⟩,⟨(R (R Z2162 u46 46) u58 58),Z6904,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3568⟩,⟨⟨(R u71 Z739 71),(R (R Z5511 u29 29) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6218,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u127 Z2441 127),Z7184,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4583 u106 106),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1004 84),(R Z5681 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,(R Z6546 u28 28),Z1825,Z1825⟩,⟨Z2852,Z7508,Z2852,Z2852⟩⟩,⟨⟨Z386,Z5040,Z386,Z386⟩,⟨(R u71 Z1169 71),(R (R Z5828 u45 45) u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6787,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3353,Z7823,Z3353,Z3353⟩⟩,⟨⟨Z629,Z5360,Z629,Z629⟩,⟨(R Z1391 u123 123),Z6038,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2254,Z6955,Z2254,Z2254⟩,Z3642⟩,⟨⟨Z788,(R (R Z5544 u29 29) u106 106),Z788,Z788⟩,⟨Z1606,(R u61 (R Z6311 u28 28) 61),Z1606,Z1606⟩,⟨Z2487,Z7220,Z2487,Z2487⟩,(R Z4223 u45 45)⟩⟩,⟨⟨⟨Z272,(R Z4678 u53 53),Z272,Z272⟩,⟨Z1056,Z5700,Z1056,Z1056⟩,⟨(R Z1867 u116 116),Z6614,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2874,Z7639,Z2874,Z2874⟩⟩,⟨⟨(R Z461 u12 12),(R Z5229 u29 29),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1215 84),(R Z5853 u53 53),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2055,Z6831,Z2055,Z2055⟩,Z3427⟩,⟨⟨Z663,(R Z5395 u45 45),Z663,Z663⟩,⟨(R u76 Z1439 76),(R u61 Z6087 61),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,Z7031,Z2330,Z2330⟩,Z3753⟩,⟨⟨(R u1 Z814 1),(R Z5572 u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z7251 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4283 u45 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25580 ok25580)
