import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s15423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1130491477735243802) (lf 90117) (lf 90117)) (lf 3959873587) (lf 2105565) (lf 12214681654)) (node (node (lf 1433735) (lf 101165807435784) (lf 1433735) (lf 1433735)) (lf 175926223028272) (lf 3244331) (lf 9371756731943835041836)) (node (lf 8117414157133615939732) (lf 1558297154224209946) (lf 3539327) (lf 8486367065097252634678)) (node (lf 12349472934) (lf 630829) (lf 864791193341919286) (lf 125351439925324))) (node (node (node (lf 1597575) (lf 1130507970812559392) (lf 1597575) (lf 1597575)) (lf 11437512784544503578646) (lf 2105599) (lf 868428)) (node (node (lf 12013756563) (lf 7453205258689818394636) (lf 12013756563) (lf 12013756563)) (lf 12027664488512300269574) (lf 3391803) (lf 94564443062316)) (node (lf 53330676293661) (lf 69825364451407) (lf 1138764) (lf 1144014369366818870)) (node (lf 3288703019) (lf 2023669) (lf 9329000524) (lf 1035947768177016922))) (node (node (node (lf 11074183301) (lf 1130500274902138922) (lf 11074183301) (lf 11074183301)) (lf 16711622837) (lf 3211529) (lf 810733699934355484)) (node (node (lf 10256632915856606773254) (lf 999900282413105174) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7449862223) (lf 3539285) (lf 9372062976718496792620)) (node (lf 12013838499) (lf 15369789635) (lf 17046790270) (lf 125351037239354)) (node (lf 4228259887) (lf 2007221) (lf 139647305891946) (lf 137999849668616))) (node (node (node (lf 1269899) (lf 138004682702958) (lf 1269899) (lf 1269899)) (lf 35738356244535) (lf 3293463) (lf 954848888547278876)) (node (node (lf 119857237680266) (lf 104465953521726) (lf 119857237680266) (lf 119857237680266)) (lf 186922681532436) (lf 3391859) (lf 9150566944242804670516)) (node (lf 125906229502117) (lf 1108016365720846502) (lf 94567328596012) (lf 9371927879724791709760)) (node (lf 16040583343) (lf 17114783927) (lf 116559775957036) (lf 1130534357749841932)))) (node (node (node (node (lf 548875) (lf 1130500273828397082) (lf 548875) (lf 548875)) (lf 12282388627) (lf 1153058959936684220) (lf 14630469690)) (node (node (lf 3288473613) (lf 5534689831825006821388) (lf 3288473613) (lf 3288473613)) (lf 106115691389105) (lf 3244337) (lf 8412535047308448284716)) (node (lf 2214846491) (lf 9224362949183415074970) (lf 10470121500) (lf 954863183003811894)) (node (lf 58827831877675) (lf 69826438291535) (lf 1144014369970962486) (lf 136347495776332))) (node (node (node (lf 1335443) (lf 1130494776941264932) (lf 1335443) (lf 1335443)) (lf 7010591510958326464662) (lf 2105537) (lf 14227947604)) (node (node (lf 10182836931262867980292) (lf 7010456383720266088468) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 58829979639883) (lf 3350935) (lf 1144008871808434220)) (node (lf 12886220956) (lf 17047478490) (lf 14362435670) (lf 1035933474257109050)) (node (lf 97318390292645) (lf 2023635) (lf 1144031962157006934) (lf 125351439925344))) (node (node (node (lf 319495) (lf 1130514568553513002) (lf 319495) (lf 319495)) (lf 34638576050203) (lf 3195149) (lf 9371756723147742019612)) (node (node (lf 100065692762246) (lf 7453205266386399789082) (lf 100065692762246) (lf 100065692762246)) (lf 6107619411) (lf 3391835) (lf 1026919677798334516)) (node (lf 15235113123) (lf 7047258181) (lf 864776899690758172) (lf 1144039658134208570)) (node (lf 4228243495) (lf 8121147479) (lf 10469457948) (lf 138001460477960))) (node (node (node (lf 80999653353768227677749252) (lf 138001460822078) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 96111964126363120197550110) (lf 3277083) (lf 954848890023739420)) (node (node (lf 18143888236565) (lf 122052770775110) (lf 18143888236565) (lf 18143888236565)) (lf 52232641372183) (lf 3424633) (lf 1144013269855109172)) (node (lf 10847144907794593103878) (lf 1108016365720846502) (lf 1144008871808172039) (lf 9371972915721065496640)) (node (lf 1369129474381430800) (lf 9372063017957162926262) (lf 12080070708) (lf 1130507970007253012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 137999044624410) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 169328347742228) (lf 1720444884563509310) (lf 17046683706)) (node (node (lf 1204243) (lf 7453151215494289850380) (lf 1204243) (lf 1204243)) (lf 9445602264933595545776) (lf 3391797) (lf 963864884029112364)) (node (lf 2080595991) (lf 14832803997) (lf 12080734260) (lf 8486466144289054965814)) (node (lf 90068884532267570048622602) (lf 17114718383) (lf 119855827861562) (lf 1026937269984690260))) (node (node (node (lf 872488965) (lf 1130534359360454692) (lf 872488965) (lf 872488965)) (lf 9076653869361651826838) (lf 3252619) (lf 868448)) (node (node (lf 99516339626117) (lf 828750302298767380) (lf 99516339626117) (lf 99516339626117)) (lf 13624688778) (lf 3506497) (lf 981879283881033772)) (node (lf 1573025) (lf 193520556818464) (lf 1138784) (lf 6443073594)) (node (lf 846773498580123812) (lf 2056371) (lf 1144034161180262490) (lf 9372063008604333998182))) (node (node (node (lf 1188959098322862084) (lf 1130507971886301232) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1414162721943142426) (lf 3260687) (lf 8412535038512355262492)) (node (node (lf 50031738724379) (lf 101165808025632) (lf 50031738724379) (lf 50031738724379)) (lf 14295916739) (lf 3408225) (lf 9150449850652492824628)) (node (lf 12148056227) (lf 134155788370084) (lf 981870486713761799) (lf 139646433312826)) (node (lf 11879702695) (lf 7986798679) (lf 125354795368476) (lf 138004682096648))) (node (node (node (lf 94567463469188) (lf 138004682096710) (lf 94567463469188) (lf 94567463469188)) (lf 140200551833775) (lf 3277089) (lf 85769021292572)) (node (lf 1279039888305635348) (lf 16711868629) (lf 3187075) (lf 981884780365168694)) (node (lf 15503646887) (lf 7449960491) (lf 98965106671668) (lf 1026937269984591948)) (node (lf 12953460911) (lf 25233924200) (lf 12080382004) (lf 1130494776001740822)))) (node (node (node (node (lf 1335429) (lf 1130534358689366042) (lf 1335429) (lf 1335429)) (lf 9002857884217955877012) (lf 9445881521099734106334) (lf 12885770304)) (node (node (lf 10403094675) (lf 7453178237092054122508) (lf 10403094675) (lf 10403094675)) (lf 1597507) (lf 3359031) (lf 8412580083304722071596)) (node (lf 6375596055) (lf 69825498701915) (lf 1138746) (lf 1026920777712959542)) (node (lf 95668988559498) (lf 974931) (lf 139647305891898) (lf 9371981935014948159574))) (node (node (node (lf 1409392645) (lf 137999849930790) (lf 1409392645) (lf 1409392645)) (lf 12953526455) (lf 3514795) (lf 15301689444)) (node (node (lf 954862087519248530) (lf 828750302432985110) (lf 954862087519248530) (lf 954862087519248530)) (lf 6375989323) (lf 3227975) (lf 1026915280154820652)) (node (lf 6644080675) (lf 6913040483) (lf 1138794) (lf 1144030862041055290)) (node (lf 846773498580074636) (lf 9224480056518695862450) (lf 1144040758250029158) (lf 137998775795720))) (node (node (node (lf 221195) (lf 138000521297968) (lf 221195) (lf 221195)) (lf 12685058221) (lf 3277077) (lf 1026906483658801180)) (node (node (lf 85232590957989897477251082) (lf 855785096081817648) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 14698569875) (lf 3539297) (lf 1116991671688069172)) (node (lf 15369347237) (lf 57731273252903) (lf 85768349646855) (lf 8043735284817523802176)) (node (lf 12819226795) (lf 16712130775) (lf 98967589650476) (lf 1130500272888872972))) (node (node (node (lf 385055) (lf 138003608305758) (lf 385055) (lf 385055)) (lf 1144019871287656622) (lf 3260711) (lf 9371981903129110954012)) (node (lf 88521223348365) (lf 1794139) (lf 3383707) (lf 1116992771199549494)) (node (lf 12416589991) (lf 876621) (lf 98965375500340) (lf 125351037239372)) (node (lf 1581233) (lf 2056411) (lf 139650057355316) (lf 137998776188950))))) (node (node (node (node (node (lf 155653) (lf 1130493676758532122) (lf 155653) (lf 155653)) (lf 3959840787) (lf 2105533) (lf 12885426234)) (node (node (lf 11678072966) (lf 999887084514967560) (lf 11678072966) (lf 11678072966)) (lf 175926223028256) (lf 3260715) (lf 819749694074175532)) (node (lf 8117414157133615939724) (lf 1558295504352788506) (lf 1105931) (lf 864791191127326774)) (node (lf 12349472932) (lf 1957999) (lf 1026920779659116598) (lf 1117018059967332428))) (node (node (node (lf 1204363) (lf 1130514567882424352) (lf 1204363) (lf 1204363)) (lf 105015777091751) (lf 17249067201) (lf 16643981388)) (node (node (lf 7748434236364146507923) (lf 5682272796012252938260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12027736546106338197510) (lf 3440955) (lf 1026915279751970860)) (node (lf 53330676293649) (lf 105784551419033653416149022) (lf 14228185172) (lf 9372062982216054931510)) (node (lf 24741897609229) (lf 2056437) (lf 116557561544788) (lf 9371981937213971415130))) (node (node (node (lf 1105927) (lf 138001058709546) (lf 1105927) (lf 1105927)) (lf 16711688377) (lf 3260681) (lf 8043591149838238384156)) (node (node (lf 10256777031044682629126) (lf 6272613645666841002010) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1728595) (lf 3359063) (lf 8486322028001467220020)) (node (lf 15235063971) (lf 15369789603) (lf 774704906874748956) (lf 126450683084858)) (node (lf 3154468903) (lf 2023543) (lf 94568469331996) (lf 138000118136840))) (node (node (node (lf 1400971) (lf 138001460543550) (lf 1400971) (lf 1400971)) (lf 69823350956091) (lf 3326231) (lf 1116978477548535836)) (node (node (lf 981870491076804746) (lf 1071961177267748926) (lf 981870491076804746) (lf 981870491076804746)) (lf 1098999269653364884) (lf 3252619) (lf 1026919677798645812)) (node (lf 125906229436549) (lf 130857387704486) (lf 864785695783780396) (lf 1026926274868412480)) (node (lf 1450033) (lf 16577781975) (lf 125355869110316) (lf 1130485979774369812)))) (node (node (node (node (lf 286739) (lf 138001058578458) (lf 286739) (lf 286739)) (lf 1482805) (lf 69826438225983) (lf 786490)) (node (node (lf 2214731785) (lf 6272559594774731063308) (lf 2214731785) (lf 2214731785)) (lf 106115691389089) (lf 3260721) (lf 819749697295401004)) (node (lf 2214846487) (lf 9224371956382669815962) (lf 11543830572) (lf 8412670160794827784246)) (node (lf 58827831894059) (lf 13503584176538449985582) (lf 1144014370239397942) (lf 139646433312844))) (node (node (node (lf 1597587) (lf 1130496975964553252) (lf 1597587) (lf 1597587)) (lf 9076653869361651925158) (lf 3187075) (lf 136353669906516)) (node (node (lf 10182981046450943836164) (lf 693635711173345300) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 58829979607107) (lf 3375425) (lf 954857686116761644)) (node (lf 1319068) (lf 17047478486) (lf 14630838362) (lf 105560230330426)) (node (lf 97318390292621) (lf 2023603) (lf 1035947770123173978) (lf 1144039658134208608))) (node (node (node (lf 581639) (lf 1130525563669954602) (lf 581639) (lf 581639)) (lf 1414164371814629418) (lf 3162383) (lf 7084369465202851627036)) (node (node (lf 117657878806662) (lf 828753601639006240) (lf 117657878806662) (lf 117657878806662)) (lf 5839151123) (lf 3318163) (lf 1116991671687921716)) (node (lf 1351717) (lf 7047258149) (lf 85771235721244) (lf 126450951569466)) (node (lf 7449468967) (lf 8121147447) (lf 105563585773596) (lf 16844898312))) (node (node (node (lf 81000834017446539126980612) (lf 1130534361105285182) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115691372719) (lf 3490077) (lf 981870487116922908)) (node (node (lf 18143888236557) (lf 1071978764487606342) (lf 18143888236557) (lf 18143888236557)) (lf 12618104422856248672278) (lf 3449251) (lf 1026919678201331764)) (node (lf 10847144912193109417990) (lf 66527500755045) (lf 1144008872412823596) (lf 9371981922920320254016)) (node (lf 11879702701) (lf 2039929) (lf 105565196386356) (lf 1130534358286712852)))) (node (node (node (node (lf 1106053) (lf 1130514567479771162) (lf 1106053) (lf 1106053)) (lf 103916265447589) (lf 140204310388959) (lf 12885524544)) (node (node (lf 1543675923) (lf 6272586616372495335436) (lf 1543675923) (lf 1543675923)) (lf 9445602264933595480224) (lf 3424565) (lf 981879282807029804)) (node (lf 4228112411) (lf 1826911) (lf 12214919222) (lf 9371927874227233570870)) (node (lf 90068884532267569981440010) (lf 139654017630382) (lf 119856096297018) (lf 1144030862041153620))) (node (node (node (lf 1409359877) (lf 1130496976098770982) (lf 1409359877) (lf 1409359877)) (lf 9076653868811560468630) (lf 3285391) (lf 16643981408)) (node (node (lf 117110136348821) (lf 7010483405318030360596) (lf 117110136348821) (lf 117110136348821)) (lf 14631395466) (lf 3522881) (lf 9150566939844758159404)) (node (lf 1335331) (lf 193520556818464) (lf 15301927012) (lf 7114162234)) (node (lf 792728653582860428) (lf 1859795) (lf 1144034161448697946) (lf 1144050653250650218))) (node (node (node (lf 1188959098322862084) (lf 138000521019440) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12953559221) (lf 3293455) (lf 8486322014807327686684)) (node (node (lf 50031738740763) (lf 855771897110446112) (lf 50031738740763) (lf 50031738740763)) (lf 14295916691) (lf 3440993) (lf 954862082686812212)) (node (lf 125906229436579) (lf 16376438948) (lf 981870489734168604) (lf 105559559340096)) (node (lf 12819243183) (lf 7986798647) (lf 126454307012636) (lf 1130488178260787212))) (node (node (node (lf 253969) (lf 1130525565817438282) (lf 253969) (lf 253969)) (lf 105565935550638) (lf 3162407) (lf 1144000075715575836)) (node (lf 88521223397525) (lf 2040023) (lf 3219847) (lf 1026920777309962294)) (node (lf 8486322024707295297670) (lf 7181262891) (lf 98965375254580) (lf 116555346772044)) (node (lf 12953460909) (lf 16712130745) (lf 125356405981236) (lf 1130496975025029142)))) (node (node (node (node (lf 1138823) (lf 1130496975696117792) (lf 1138823) (lf 1138823)) (lf 1499191) (lf 9445881521099734106302) (lf 139650862661696)) (node (node (lf 12013707411) (lf 6272613637970259607564) (lf 12013707411) (lf 12013707411)) (lf 5033746499) (lf 3424567) (lf 864785693569187884)) (node (lf 6375858207) (lf 69825498701911) (lf 12886007872) (lf 9371972910223507357750)) (node (lf 1417261) (lf 974899) (lf 105560230330379) (lf 1026940568519573594))) (node (node (node (lf 2483200005) (lf 1130514568285077542) (lf 2483200005) (lf 2483200005)) (lf 136902151184567) (lf 3547567) (lf 136354743648356)) (node (node (lf 954862087049461892) (lf 720658410730946582) (lf 954862087049461892) (lf 954862087049461892)) (lf 7449731147) (lf 3195211) (lf 9371972904725949218860)) (node (lf 2886000675) (lf 7181475939) (lf 16644104312) (lf 1035947767908483130)) (node (lf 1433647) (lf 2040053) (lf 1144040757645852683) (lf 137999044263944))) (node (node (node (lf 352267) (lf 1130534360165761072) (lf 352267) (lf 352267)) (lf 12685058205) (lf 3162391) (lf 864776895462899740)) (node (node (lf 85232590957989897410068490) (lf 104465953226814) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1744981) (lf 3285391) (lf 1144013269854945332)) (node (lf 12148056197) (lf 61029808365639) (lf 1026906486007955484) (lf 954868681233039424)) (node (lf 16040452267) (lf 16712130743) (lf 100067101294636) (lf 1130507969470382092))) (node (node (node (lf 647215) (lf 1130534363252768862) (lf 647215) (lf 647215)) (lf 139650796011694) (lf 3309863) (lf 1116978477548781596)) (node (lf 121506840682645) (lf 52232909905947) (lf 3408255) (lf 7822284278442500816950)) (node (lf 12416589989) (lf 876589) (lf 1144013270459334708) (lf 126450683084876)) (node (lf 1466419) (lf 2105595) (lf 12214288438) (lf 1130514567211335702))))) (node (node (node (node (node (lf 286725) (lf 1130494776270176282) (lf 286725) (lf 286725)) (lf 12282405043) (lf 2007229) (lf 622650)) (node (node (lf 1140957193) (lf 104465953177608) (lf 1140957193) (lf 1140957193)) (lf 1441187619047604256) (lf 3178801) (lf 7084369473998944649260)) (node (lf 8117414155484147122316) (lf 9224371956933029675210) (lf 117656804573195) (lf 9150449851752004452406)) (node (lf 1400875) (lf 69826438324327) (lf 1035927978913873974) (lf 126450951569484))) (node (node (node (lf 1335435) (lf 1130525562998865952) (lf 1335435) (lf 1335435)) (lf 105015777091735) (lf 2105593) (lf 119860995244116)) (node (node (lf 1220629) (lf 5903633724897170210836) (lf 1220629) (lf 1220629)) (lf 50032947060803) (lf 3522875) (lf 94565114150956)) (node (lf 10625612834976808796176) (lf 140202699612375) (lf 14228217940) (lf 981890277923356730)) (node (lf 26941055082509) (lf 2056439) (lf 981902375571374166) (lf 1117012562409242714))) (node (node (node (lf 73735) (lf 1130507971483648042) (lf 73735) (lf 73735)) (lf 1116998273120780468) (lf 3293449) (lf 8412526031313100505116)) (node (node (lf 84023517546408279781031942) (lf 7010483408616565243930) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 5839167571) (lf 3424599) (lf 819754095341912116)) (node (lf 11476983971) (lf 1035953273856082082) (lf 774704907143184412) (lf 125351439925306)) (node (lf 4228243499) (lf 8523817079) (lf 98966515908636) (lf 138000520839176))) (node (node (node (lf 1663115) (lf 1130514569895690302) (lf 1663115) (lf 1663115)) (lf 69823350956087) (lf 3195163) (lf 1144000075715411996)) (node (node (lf 119857170497674) (lf 122058139484230) (lf 119857170497674) (lf 119857170497674)) (lf 1761367) (lf 3375481) (lf 1035926877187604532)) (node (lf 1368103) (lf 135255434215590) (lf 981879282806915079) (lf 1026926275271098432)) (node (lf 11215908654132681342992) (lf 16577781943) (lf 11543593004) (lf 1130494775867523092)))) (node (node (node (node (lf 548883) (lf 1130507970409906202) (lf 548883) (lf 548883)) (lf 169328347856932) (lf 1720444884563640414) (lf 15301640250)) (node (node (lf 3288473609) (lf 7010429357724455305228) (lf 3288473609) (lf 3288473609)) (lf 106115691323553) (lf 3309873) (lf 9371765739143089799212)) (node (lf 4228128799) (lf 14832853205) (lf 11543863340) (lf 8486457137089800208438)) (node (lf 90067113590792198824411146) (lf 17114718439) (lf 105562444922938) (lf 1144050653250650188))) (node (node (node (lf 1597603) (lf 1130507971080994852) (lf 1597603) (lf 1597603)) (lf 9076653869361651925142) (lf 3195139) (lf 14362165334)) (node (node (lf 99516339626131) (lf 7453178241490100633620) (lf 99516339626131) (lf 99516339626131)) (lf 99740291179273090748661770) (lf 3408193) (lf 963864885371519020)) (node (lf 12886220956) (lf 139652943790294) (lf 14630871130) (lf 1116998268757737530)) (node (lf 95119232770189) (lf 2056419) (lf 1035947770391609434) (lf 139646433312864))) (node (node (node (lf 1237127) (lf 1130534359763107882) (lf 1237127) (lf 1237127)) (lf 1414164371814629402) (lf 3211535) (lf 819740899189112860)) (node (node (lf 1269787) (lf 747685506053357600) (lf 1269787) (lf 1269787)) (lf 14430150867) (lf 3342687) (lf 8412580087702768582708)) (node (lf 55528894341157) (lf 16376439010) (lf 954848892238331932) (lf 1144040757645852730)) (node (lf 7449600047) (lf 8523800663) (lf 116558702215196) (lf 138002265882632))) (node (node (node (lf 774704907278172292) (lf 138002265882694) (lf 774704907278172292) (lf 774704907278172292)) (lf 140200686117047) (lf 3522845) (lf 9371927859933582409756)) (node (node (lf 15944730714125) (lf 1071978764487688286) (lf 15944730714125) (lf 15944730714125)) (lf 1108007568553951382) (lf 3506553) (lf 1144013269855191092)) (node (lf 12282355879) (lf 7449960547) (lf 1144008872681259052) (lf 1116998268758081600)) (node (lf 12953460911) (lf 206716307161192) (lf 12080218164) (lf 1130488178931875862)))) (node (node (node (node (lf 1138821) (lf 1130525562596212762) (lf 1138821) (lf 1138821)) (lf 9002857885867424759972) (lf 140204310257855) (lf 116561118134336)) (node (node (lf 1812111379) (lf 7010456379322219577356) (lf 1812111379) (lf 1812111379)) (lf 9445602264933327044768) (lf 3506485) (lf 94565114003500)) (node (lf 6375596059) (lf 53332690034775) (lf 12214951990) (lf 1026920777310273590)) (node (lf 95669055742090) (lf 1958065) (lf 9060565050) (lf 981902373625217110))) (node (node (node (lf 2483101701) (lf 1130500274633703462) (lf 2483101701) (lf 2483101701)) (lf 106115288719541) (lf 3318163) (lf 17046683744)) (node (node (lf 810733704834072708) (lf 720657308937617428) (lf 810733704834072708) (lf 810733704834072708)) (lf 119860392116362) (lf 3547567) (lf 9371927868729675431980)) (node (lf 2617548835) (lf 23623114784) (lf 15436144742) (lf 136347495530554)) (node (lf 846773498580123788) (lf 1859763) (lf 1117018060974129252) (lf 137998104625160))) (node (node (node (lf 1188959098322862084) (lf 1130514568956166192) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12953559213) (lf 3178773) (lf 9371765730346996776988)) (node (node (lf 50031738707987) (lf 999900283486847014) (lf 50031738707987) (lf 50031738707987)) (lf 14698602707) (lf 3490145) (lf 1026919677798481972)) (node (lf 12148121765) (lf 1892455) (lf 981870486713761803) (lf 105560230428736)) (node (lf 16040468655) (lf 7986667575) (lf 10469851164) (lf 1130494775330652172))) (node (node (node (lf 385041) (lf 138002266128458) (lf 385041) (lf 385041)) (lf 139650863194294) (lf 3211559) (lf 9150611967044938924060)) (node (lf 88521223397517) (lf 2040021) (lf 3416479) (lf 1035927976698921014)) (node (lf 11879637157) (lf 61030076604459) (lf 981883684142137396) (lf 1117009263874179148)) (node (lf 1450157) (lf 1153058410315284664) (lf 12080463924) (lf 1130500273559961622)))) (node (node (node (node (lf 1204359) (lf 1130500274231050272) (lf 1204359) (lf 1204359)) (lf 34638307581975) (lf 9445881521099733975230) (lf 14227767372)) (node (node (lf 14161191059) (lf 7010483400919983849484) (lf 14161191059) (lf 14161191059)) (lf 15235375299) (lf 3522871) (lf 9371810775139363586092)) (node (lf 1318945) (lf 69825498701903) (lf 12886040640) (lf 9371981917422762115126)) (node (lf 26941055131685) (lf 679987) (lf 105562445267008) (lf 119853881753690))) (node (node (node (lf 10000375941) (lf 1130525563401519142) (lf 10000375941) (lf 10000375941)) (lf 16711622839) (lf 3383707) (lf 16643981418)) (node (node (lf 954862087519248516) (lf 8191102048734865047574) (lf 954862087519248516) (lf 954862087519248516)) (lf 6375989319) (lf 3391829) (lf 1116987273641803820)) (node (lf 11208532131) (lf 7181492323) (lf 16644137080) (lf 119853881704506)) (node (lf 3288719403) (lf 2007269) (lf 136348502524010) (lf 137999446966280))) (node (node (node (lf 614411) (lf 138001461477438) (lf 614411) (lf 614411)) (lf 12684992669) (lf 3227927) (lf 7822284264148849655836)) (node (node (lf 120407060603027) (lf 104465953243198) (lf 120407060603027) (lf 120407060603027)) (lf 186922681647172) (lf 3309935) (lf 9150539922645040398388)) (node (lf 15369412773) (lf 56631493189671) (lf 85771235967004) (lf 9371900858127027437632)) (node (lf 12819226791) (lf 17114783975) (lf 105564659515436) (lf 1130514566540247052))) (node (node (node (lf 81605370723245044590002182) (lf 138004682096744) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1581121) (lf 3162411) (lf 810742496027377708)) (node (lf 6936696433977169445004) (lf 52232909840411) (lf 3441023) (lf 8043645207327418089526)) (node (lf 101166882275492) (lf 827469) (lf 100064618299446) (lf 7114326092)) (node (lf 3691421747) (lf 2056413) (lf 12214599734) (lf 1130525562327777302))))) (node (node (node (node (node (lf 548869) (lf 1130496975293464602) (lf 548869) (lf 548869)) (lf 12282388643) (lf 1810621) (lf 14227767354)) (node (node (lf 2214731789) (lf 104458302767112) (lf 2214731789) (lf 2214731789)) (lf 175926222913568) (lf 3211569) (lf 819749695282135084)) (node (lf 8117414157133615890572) (lf 9224371956933029675162) (lf 10470088732) (lf 100062672289846)) (node (lf 32438747504683) (lf 69826438324271) (lf 100064618692662) (lf 1144040757645852748))) (node (node (node (lf 1597579) (lf 1130534359092019232) (lf 1597579) (lf 1597579)) (lf 105015642742935) (lf 17249018049) (lf 125358553464916)) (node (node (lf 46732801187861) (lf 6272586620770541846548) (lf 46732801187861) (lf 46732801187861)) (lf 58829979623499) (lf 3211583) (lf 1116987273641558060)) (node (lf 10625756950164884652048) (lf 14967062742) (lf 14362402902) (lf 1026926274868150330)) (node (lf 3288703013) (lf 2023651) (lf 1035945568885194763) (lf 1144034160576118874))) (node (node (node (lf 188423) (lf 138000118366250) (lf 188423) (lf 188423)) (lf 34638576115755) (lf 3178765) (lf 9150395794262824747036)) (node (node (lf 118209782145171) (lf 720660607472500762) (lf 118209782145171) (lf 118209782145171)) (lf 6107603027) (lf 3359067) (lf 98961147248692)) (node (lf 12013887651) (lf 6778806341) (lf 810733704162213916) (lf 1117018059967332410)) (node (lf 7449468971) (lf 8121147495) (lf 100066027552796) (lf 16845832200))) (node (node (node (lf 1155085) (lf 1130525565012131902) (lf 1155085) (lf 1155085)) (lf 69823216705591) (lf 3244315) (lf 8043735265026314502172)) (node (node (lf 1286173) (lf 104460584534078) (lf 1286173) (lf 1286173)) (lf 47834326425623) (lf 3408249) (lf 1116991671688233012)) (node (lf 10846928735012479320070) (lf 135255904018598) (lf 94567328989228) (lf 9150611986836148224064)) (node (lf 1369121227842879504) (lf 16577650871) (lf 100067638165556) (lf 1130496974890811412)))) (node (node (node (node (lf 548899) (lf 137999044608026) (lf 548899) (lf 548899)) (lf 169328347856916) (lf 1720444884563640382) (lf 868410)) (node (node (lf 3288604689) (lf 666609715362562060) (lf 3288604689) (lf 3288604689)) (lf 7121298999747529801888) (lf 3375413) (lf 864785690750566444)) (node (lf 6375612447) (lf 14832853149) (lf 12080701492) (lf 9371900852629469298742)) (node (lf 90068884478223274941366282) (lf 16040911023) (lf 117656804573242) (lf 9371927890719907987540))) (node (node (node (lf 7158066364012550996100) (lf 1130525563267301412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076626847213796245654) (lf 3219847) (lf 15301640288)) (node (node (lf 117108525670547) (lf 6272613642368306118676) (lf 117108525670547) (lf 117108525670547)) (lf 99740291233317385788735498) (lf 3440961) (lf 8486484153190006341676)) (node (lf 12886220956) (lf 23623114846) (lf 1106016) (lf 116553870311482)) (node (lf 97318390243469) (lf 2056403) (lf 119856096428122) (lf 1144039658134257764))) (node (node (node (lf 1368199) (lf 138001058758704) (lf 1368199) (lf 1368199)) (lf 1414164371814563866) (lf 3244303) (lf 819740900531290140)) (node (node (lf 50029725442067) (lf 101165807747104) (lf 50029725442067) (lf 50029725442067)) (lf 14698586323) (lf 3375457) (lf 864790091615698996)) (node (lf 11611185315) (lf 134155788370084) (lf 963856091224653852) (lf 136347495776314)) (node (lf 11879702699) (lf 8523800631) (lf 119857237147676) (lf 138003608223752))) (node (node (node (lf 85771370446980) (lf 138003608223814) (lf 85771370446980) (lf 85771370446980)) (lf 140200686117039) (lf 3244321) (lf 1026906483659112476)) (node (lf 18143888187405) (lf 1761493) (lf 3539321) (lf 9372062981116543303732)) (node (lf 15503581351) (lf 7449960523) (lf 819754097288069172) (lf 1144019866924957760)) (node (lf 1450159) (lf 25233924214) (lf 119858847760436) (lf 1130491477466808342)))) (node (node (node (node (lf 1204357) (lf 137999044902938) (lf 1204357) (lf 1204357)) (lf 9002857885867424759956) (lf 140203773386943) (lf 125357211287616)) (node (node (lf 1812127763) (lf 693631313126834188) (lf 1812127763) (lf 1812127763)) (lf 9445602263833815416992) (lf 3522869) (lf 1144008871808286764)) (node (lf 4228112407) (lf 53332690034767) (lf 1105978) (lf 8486529194683838267446)) (node (lf 94569476931722) (lf 17181819056) (lf 139647037456442) (lf 9371927891819419615318))) (node (node (node (lf 4630585349) (lf 1130507971215212582) (lf 4630585349) (lf 4630585349)) (lf 12416639157) (lf 3449251) (lf 126459138850916)) (node (node (lf 954848892909928580) (lf 7453205263087864905748) (lf 954848892909928580) (lf 954848892909928580)) (lf 5302214727) (lf 3162439) (lf 94565114314796)) (node (lf 2885984291) (lf 1859683) (lf 1106026) (lf 1026937269984591930)) (node (lf 846771849111306380) (lf 1728691) (lf 1144039658738401380) (lf 137998641561608))) (node (node (node (lf 106507) (lf 1130525564072607792) (lf 106507) (lf 106507)) (lf 12953559197) (lf 3195157) (lf 85767007715356)) (node (node (lf 85232590831888008332066826) (lf 999890383050162214) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14430134419) (lf 3514795) (lf 98963160662068)) (node (lf 11611185285) (lf 61029942616103) (lf 981870490002604060) (lf 1116998268757835840)) (node (lf 11745452199) (lf 17114800375) (lf 139648446742556) (lf 1130496974353940492))) (node (node (node (lf 253963) (lf 1130534361910591562) (lf 253963) (lf 253963)) (lf 139650863194286) (lf 3227943) (lf 9371972895929856196636)) (node (lf 86322065875085) (lf 16644751572) (lf 3359103) (lf 100062672142390)) (node (lf 12416508069) (lf 876645) (lf 1035926879402246196) (lf 1144030862041055308)) (node (lf 12953460909) (lf 2089211) (lf 136351522422836) (lf 1130507970141470742)))) (node (node (node (node (lf 1335431) (lf 138001058627616) (lf 1335431) (lf 1335431)) (lf 11437512784544503578662) (lf 17249067257) (lf 15301640268)) (node (node (lf 10403111059) (lf 720652910891106316) (lf 10403111059) (lf 10403111059)) (lf 55531042086981) (lf 3359035) (lf 954857684640301100)) (node (lf 53330676293663) (lf 69825364451415) (lf 1105996) (lf 1116992771199942710)) (node (lf 26941055131661) (lf 1666396739890462770) (lf 1144019867797536832) (lf 9150612001129799385178))) (node (node (node (lf 11074117765) (lf 1130534359494672422) (lf 11074117765) (lf 11074117765)) (lf 12953526453) (lf 3178761) (lf 17046683754)) (node (node (lf 1237015) (lf 855785094336987158) (lf 1237015) (lf 1237015)) (lf 7449731143) (lf 3490133) (lf 1144008871808679980)) (node (lf 11476967587) (lf 15504023779) (lf 17046757502) (lf 1144034160575987770)) (node (lf 3288719399) (lf 2007253) (lf 139647037456490) (lf 137999715434504))) (node (node (node (lf 1155211) (lf 138003608961118) (lf 1155211) (lf 1155211)) (lf 1564735) (lf 3277079) (lf 9371810766343270563868)) (node (node (lf 85772310036618) (lf 999903583229689918) (lf 85772310036618) (lf 85772310036618)) (lf 186922681647124) (lf 3359091) (lf 9371900851529957670964)) (node (lf 15369281669) (lf 61029808136231) (lf 819749699241558060) (lf 9150566950839874437184)) (node (lf 16040452263) (lf 17114783959) (lf 11543347244) (lf 1130525561656688652))) (node (node (node (lf 1433739) (lf 999881586956746760) (lf 1433739) (lf 1433739)) (lf 35738356162593) (lf 3195179) (lf 810742498040643628)) (node (lf 8117288054694580748428) (lf 1558297154224275482) (lf 3506559) (lf 8412580088802280210486)) (node (lf 11812520100) (lf 827437) (lf 100064886734902) (lf 136347495694412)) (node (lf 3959857203) (lf 2056381) (lf 125356540198966) (lf 1130534358420930582))))))
set_option maxRecDepth 524288 in
private def p15423 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9dc11c827a92e7023c04687bc92db042c08888008d83063c23f86c103cd25ae019805092cb0fdc1d883a5051608bc13d496190760d7c436495f8436258a4aec80506be2042036c03f00d9256e02d80490276254c4acc18f08ea13cc23f4955889613c422346ad85760afc436443180fa112c227842b086210fc25c86ad00a910d621a81e692a704ec0b4495180be0fe4159494d805206624a4c0f5103921661ab8858928b01844ae490780fa112c215848503cd2186028800301811b0627984868d6b138c22e46b388ba138c2274435886a1232358c111022a1ff2356c00705451a0602c805b100d178e278845a806b011c01a808b0adb014403e8955087d15ae26d846889170fec1cb4479828a0662219c3f70512088c13a40f9843609f42f1407780ee03e442d81d307ee07cc13b40f981f201dc1ff81e3036207642b5805f069b066400f8082867706fc02483f700fa255c227827d086209d423b821b02cd03e62b580f901ce06be01f806f80be01ba0d6c1dd045d03e619d821b0ad601dc0d7885b0fa202340228433104e06b442681bd07ee0d3413b812903ba03e441f87eb12c600cc2458472869b10cc1a640f581ea159219dc433104e0fdc19d827488671f442b58077035a21342b681dd107e06bc42d81bd07ee11e4219827488f315ac03b81af10b606b4426813b037a086c23c89608bc7079448381668adb04742b58077035e0ffc1fd83f704f609dc11c82968ad701dc2b581d307ee09dc03b856d0ad70ffc0da81b900c6076409f8198896f13c425b456989e61132146c3f703a60a3413b407780ee21822b2c3f900c203820c5c3b1074a0134027822f129901de217884d07ee062c145882700ee216c14482750436089411187ff107e011c09d81c302f6059c41887d108e600d4045848b885610fc028428b87ee0a2c13b4077885e213403b819d1062067c3f0803f00be062c413848b01ce01b2245c1bd07ee09dc219c27d0865062e03b842f109a0fdc03f81bb03a6216c0ce819f10621f8401f806d01ce062c13a827d0516209c219c08f12ca04942388433091607a20c5c07f085e213403b81d310b60674418819f0fc200fc03681dd107e04ec0dd821b044a1ffc3e88479104e03d407c818a88f301240b38473085610fc046896508f2000c0284479809203040b3845f09b611e20c5c819012e044402487eb0fa200cc04680878182014422d84f1087d01de1fb818b04ea25141fb83f9010e1ad40c5827703ba09d403b842f109a0ec41d2825f0ffe08bc4a4823d079a1acc20788fb11ed062e13e842f109a0fe404386930d62062c2b2807700b60fdc4b681d312b6216a164c1f9052d021e03b842f109a016c1fb80870ad21a5c35f818b059209f42b581d310b6254c1a6c82706770a2c43042c987ee09d44a2842f109a021c1fb827703ba09d435f869700ee0d342f183b1074a1ffc1178949047a08dc16486c10d020f2447b81ff0676139427c84de8ad710bc42680870ad515b614488608ad70fdc2b6856b010510be031842e810f0fe41fb895100b6257c356804d00ee0fdc4a7896b04f6086c113883f009204ec0e1816708ee10c4227807d12b20a3441380870fc2017c041495992b2216a4b5c3f900fe257440c82fd056621da4afc95f0d5925264b58091012e2522356c6ad12e321ec4b7c3f907ee0ca24b6c3f704f608e4430496b808e0fdc13a8277043606ec0ee80c5107e25a6230813b02ce10d423d46ad863e0c4c1a685e3075e0e9417683770d59259e23d807d086a114a4afc3f7128a09d24aec3f912b910be0ec819480ef25944138077103204443ff886107ee0894145827480ef2594413807700e60fe403080e101e6039c07a87eb0fc200e40348449085e121c4b2882700f201cc1fb895f04ee09f414681e510b525961fc8109021620643ff806112b9258e09d816692bf0fe41fb807f12bd25864a287fe92bf25441fc8119022a1ffc40c895d813e03924adc32910f6253c4ab8959811a1f424abc1e500fa12144aac4f10895254e1fc83f7011e0794242842b089601f44a78951865221ea4a7c2bd10e125361fb808104f5252e47d83ec869b0eb41d1834c929320644a3c3f900c203924a2c22510c1250e1fb81e104ed25061fd83f704d607e41c98396893b10841c6841a887710ec24e493f897e0fbc21cc43909d924f621e892089ef0f1449b843d887a13da49dc0d101e124e625f81ff087212541074937878a104248cc919093d24d6273849189ea1242499c4e707dd24be1e0892e887b10f427283ee92630b1416f492f840a085a496c0a5041d24ae1ce820e92530f141f74141828200ba493c1210661249621e84aa92470b1c17f4921879e104248fc43d09560a0a24cc4f90931124e0908282886f124c1418437095d24760fe820e92370fdc1eb841a898f13e4263491989f2139248bc43709360882261c4f909852456275849283e307c40414345805200ac1a24913865e244627484eb09a5243e1de834c921b107c1fa490b879e099410f4909878208fc1298214920f11cc0a1c4f1090905060a081430771241617c83f706522402481c3f70ea124063e682fd0f9d23fe1e0815d06a50cee19d839e91fb103c47dc4e511f313e427b48f787920fba47ac3cb07dd23ce16882d3005d23c61008261049523be0a281d702e5) (q (ReplayFast.packedGroup 6 0x1afc131869a869f01244038681027625644b1410d807e05ec01a834f021a20121a7c80d07120ffc1fb83fb08f20e8c1a786950d7e098c34d823905210d3e1ff834e874720341ff8165069f06c40bb880a82d70d2c395416587ee0d3c34a410d806a05ec1c4803f07fe0fec0b2810d052208e4121816a87130ffc031805f036a159a0b5c16b0b0e020a0b5c16b02f6202401f880d038200d41ff83f704ce087435f85bf0f661fb406480290332201c0d8895b02b2205c1b587ae82d705ec404803f101a070401a83ff0d2a165437b874f043a1fb406480290332201c0d8895b02b2205c1b58744821b04340988800821b00fc402804902f6202440681c1006a0fdc086827f011e1cac2cd876f03ca255c133848909c611dc0b589850712206201fc17b007e250c404429782ee06c2101c289101505ee0fc803502f626441fb827682f707d40bd880d04060fdc35f826303f21a6a0bdc20307620e941fb8945052e05e4119817b069607cc1a7c6bf04ce1a2a1a5c3f706960984133876e86970fdc39082630e0505ee1d683a3052e05ec1a7894507620e940bc8233105a21a4255844106961c62220c20303c60804220824c895707e40fa869a88830a04492849e852f251410183b1074a0fdc116829703e61afc220868a852f0ec41d2822d04060fdc14b87030ede1106133885c852f0ec41d2822d04060fdc42e826304c21c82101c1f50d2907b613286f682eb05d411541a5926a083201ac0350c1d05364b1826503d100fe4c8898f12ea213a01ac3b1074a0fdc01a8991007e05344a28940830f0fdc0fc8276829b00fc4054067879a0c6c208403f806a26444ba4035806a00fc101849f09f212ac0338851030e05ec41682810299061e01f885c80cf00d401f880d128a1fdc0cd8247108a061c101849f09f2123c0ce819f0fb6038c3f4809300ce068e0ff820c806b00fc101849f09f2123c0cd821b040207b40d28247108a061c01a883710ba05dc0bc882d033a214201ac21b034a066c123884500b60a5c0ce81a310a21f6c3e489450fee01841fc80e501ea00740158821021600d404182b503aa219415d886a848f0184123429790ba01840cd882d041a05ec3e48851052e1f6c0cf8845027e065a14bc08d01ee25143fb80e30fd2024c4bd898b132506961fb81a483db086c01f83f7101a06964c8827a807f066c1fb803f034a086c100826704c217042df876f03da201c0cb8029028a201410e80c90fd907b61fb85c104be066c1d8871f12121bb40f68247832e085e014894683db0e8c1d683f7133a20aa0d2c03f04be080c24f84f9091e066c1ff83b1074a0fec10b829704c6091c0d28061128a08b4381829103da06544214297807e097c22089450349091e1d183ad048e08e411b86cf041a052c1a7899e848f0e8c1d68703052e08340a58996842f00fc12f83b1074a085a101c3b1074a080c12f803f04a2080410bc1ff034a25142208263048e085c0bb829704661c0a10bc94500c20ffc1d183f907620e9411686c5042e0264072424787620e941238297121208b4362424787fe0e8c1d886cf0e0608dc10a41a58336201c0318197032a006409f81cf100620240d280710fa500fe0c38247133200fc13189a1101605dc0bd87bb100a2024022808d0857258c21584729343200c405814d87460eb41a7899f0e061c640a68296933f08e411b86cf029a1d9201fc3a3075a0fdc390803f1006268411b899e93430ffc1d183b1075a0fdc10a899e807f202c1fb85c1033605ec404819f0fa600fc038499f8dda26760a6834f0f5d091e123899984ce26624cdc1f9052526661fb863e8e3f0ffc1fd899502960fdc121823f0f661bb41068457892e12d427788f4848f2514123825f07620e94220826308ae052c4cc817704661c0c14b82430e3e08341e2897e933325141ff83b1074a0fec4cc4457928a0ffc1d883a507f6115c4ccc22d0e0626560fc829088af0ec422b823712121c0a22bc94508820e8c1d684570d8a1c0c121871f078a26544cbc14d069e1c624cac20d12ff125c25a84ef07dd115e1d183ad04720d3c1bf876488830e8c1d883ad074a0fdc390822d046605dc1a7837f0f5d080e126824f040608040ff818700cf11043e480670f7511064bf880d08ae208407a87db010a110222bc08b088303dc0228051087e110427884f308e6115c4b1883713261f6c0d1819f105a05d4428499380c20fe407187e90152039c07040e380c20fe407140f780c20fe401880330fb61fa4071c09901ee038a4bfc3f71322019c13b880b052f08e411f86c480cf26441ff83fd07f20fdc030897f01c2263c4ba8277052e019c083828d109d26460f081d309150a5e0fc83ff07f6122c3ec81e101ea25d414b498f928a0ec41d283f703c6122c0f08975128309ec13b8941045d263610082670499262e22b84f30881262640383751025240648087ba9287250c0f1848b130f07844c2c3ad074a0fdc4c1c365072526060de81bf1065250e0f1848b03c20fdc4a1827b128305c44a04839857a20e2112c3f7044a09ea4bfc099128d25d61fb897492db25b43f681090fdd15a60c7807d0ad211fa19dc06303b206540cc819b02660cea4bec08d01121ed24bdc04912d50316023807d0d6603124bcc3f907ee0b94174832d107910ae215848503d125de27c849e92eb) (ReplayFast.packedGroup 6 0x64443d82bb00b2044c02281cd00fa1134279847f107a00c44258375049204ec0c94031832202a443d82bb00b2044c02281cd00fa00c442b8063039a241c0cd8197027e069c417403180c61134279842d089613c4223819100b201140e781ab032a06643ef819b026600c40358069054a033c008437187f2019439082b485fb0d6443e42b3811a10c2112c07710d506461fc86f7032101ae018806a83230bf40c8845305fa0acc42480a904490ace054849f00b204540c881bb008a0bf40e78855011a0e2a0c8c0a905fa21dc24f811500b201141fb848d1092071c265886504f6086c0c8807d089a113c27984e308fe117423b82b306e10646045808d0322208a265c84907ee092420585990b2e020a246c0a905fa21dc24f811500b21584046808510aa06ac3ee4453932221921c5c07d08a6132c26e887703b2073c432885508160e2c1bd890686e3071c1fb883b091a219413d821b06e1123641d813b038e0164124848d031915860228063028a066441d8133039625840b44371808a258a112c37110ed02a62cd80a900b201144398225037607540ef81e103b6215c41e88671096023409d811310de0adc0b4835910f10896054887300b20fdc1ca88570d2a212c2b081130d62219c112827b044e06022b0c1bd07ee0e4c1aa886f0943023415b843087130a2442f42b3844e0e2425040a9815201fc17e811500b20fe415985608dfb023404287d88ac3077c0ea81bb10aa20ec43a886d09d3023415e8359086112361bd819281530bf408a8059008a0fdc05483950d2a166c432884910aa09dc04681bd04fa07a424684cb08a601f415e886c83230a3442a40a985fa02a41fb839306aa1a540c8859b072a1a542748083009e2612274c85507fe15820c8c11500b2211c2748191057a02140e084308d2b018c1a6456180be1f740da819f0ac1166e1fc86f681ab018c04140d385ca032a054c0d101aa1c0c05480d301020784389886681a71ff41fb80d310ce09ec13b821b04fa07b4412828b10bd034e12487131096007c00d8198815303440698059008a1bf438f81bb03aa07840ed8695108a166c42880850062067c05480688e3f0fe437b871e8e430084041471f87ee0e4c1aa83950dfa0bf438180d501a2034c02c84a110ca215413d8277011a086c13e81ed104625941d1884910da06f415e84308e070134381871310ce0784112885e8e270924425806303b6020a381c6fd05fa0fe438186f710c91c0e1d683a507ee078413d8393044e0d92016c06303b6066401683f905691bf612482fd07f21bb442486f780ca0aca376c3ad074a0fdc031814503b6260a367c39510a51b1643d82e90ffd1a5643387db05fa1a52274c84b0fae0bf42744191872a2102007c24906ea003c0c844a18ffa0bf43fd4433838a21140e3886a855f00d44c48818855b0dd415741c5838a1282155c43310bd06460c883810559003e0e28249001a003c06d82ab032510c602284308d5b1ab443882b710ed1b06225807c8d2b254443245c1897a070442245bf827605a22cdc2bd10c5161e2c381cb039a20da2c3c83f039221aa1b8c3f7081609241b8875082d3259c0b444f586ea2112270c4f509c20e7a244c3f907ee122413082650e7d159e1fc83f70dfa1d84133872484d3092413441a9909a06a441844e992a22122264c0450ad912f60e281bd10a112ae01880330faa038c3f244a1839a213223dc27f03d1021e02284a1099611ec0b3800b000a021a250c045088a1184430449f8582253a244c3f907ee1c4c13186f0890f214410e87f488fb0fdc0e9827a88cf1ad423341a9827e06a223cc1cf106506ae02f81ab032902a64aa807c80a700cc022808b01d2014c4c580a88873210412488508747018c0a2428783ae0a1a0d4c0630352065a1c4c09701810d3e1fb81d304ed0d2e1318280852f13d425041ed808a022c085812501821ad423741e7851a20220ebc10d095d05160a281d7033107962fa818f8c52029c2ea417b887212fa0b5c9110661059627a84c88287247c24f410d89d613a2070c80d128a1fda044c9451015015e27a84bc807f07fc1074035806a05ec01f810d128a050c3fb80571042042c023885107120fe40728029003a00ac0708089010504de15a88648113214442281bd00b6023c1c483f9056a219404481df106e04ec360408990a221140de805b011e022443540e1928a1fdc085808f008e0fe40cc81bb03b60acc435886500ba022615d890680af0e240a1885107f2039407080f50052026407387db0fd2015c044803900d2112422384f309e2121c23e8137033206ec0f341378fb6015c4288845037a063c09d8137106e20b40bb885c828725141c483ff07f20fec0a181e502ca05ac14980e501ea00a40da819903b60e5a0f2c38907fe0ec41d28233045a05b423c8177047206c4220414387120ffc1d883a504fa11040a18233045a05b423c8296821b00fc406834f021a050e13e834b03da240a086c035007e20341a7817b1012070408688070d020e8c402813b0f76063c046847d02860792086c03f101a04341fb81db103218fc1fc83f709550d3e086817b101200fc40681c1006a0ec41d2821b02da20141158239069e076c40c83f907ee159c24484ab0edd159e40c83f907ee240c255c40b06522052244c3f704c618fa220c3f70d2a))) (q (ReplayFast.packedGroup 6 0x14042800b00621f6c112895110ca0dd441b822507f20eb41d2836910c60d7c3d0403187f2003c006824900160fdc39f873d075a0e941b4873b070a20fc17e8870801b003c002808d00160fe41fb800d0dfa25bc428885b1082017c42b8145081620d401888590f4500c6002808d001a002c37e805f108205141d683a506c100360078005010a002c4b782ab001a013c1d181d1038e212a006c005010a00c44b7800b034e003c1c483f9075a0e941fb835f06d216ac06a87a280170e54002808d07f2003c005885104921822002c06b09160364002806b07ee078413b827b072609f410d80750b3605c403d896f022a003441c883c822b215415c885681b3045443180d90492003c1fc8608822b045406c800507f20fdc15e81cd03d30ca443341cd800a0af415b806b001e09244b7818507fe0fe44398951036a1f7c0e4c19f0d250456035811510a5059e2448566822b001403582bd12de215a06cc00501b2127c4b882bf0229053613f856681b3001403ac0a9108e0af44b7884a801702a4420400580d6122c00283f703c209ec1c98171001501b60f0827b043609dc13e800d808a10aa005c987000b002c03a8059001a01ac00283a30b820fdc0ef806d01b20e4c1aa843110c503660ef804f001e0ab2036c1df07460fdc1c983550862211a002c005001701ac245400580ea01ac0028167097a218c02c804500fa1134279847f08ca003400783f907ee092439f859301b6036400580e7031a066c0cf819d00da011403e844f09c611dc22584f1090a05320b3c167015221120b3c075001a016402281c100fa112c2788485015207a423d827d0262206a002c00500d612f4006800f00b201141fc807d089a13cc232847f02ce20dc124859301b6036400580e7031a066c0cf819d00db1f54036882882cf113c2718477089613c4242804512c6254c10d835903d212244344005801a1bb40e6884502260012006c06b0916003403581e107ee0e4c13d83ad074a0d94111884e801b01ac245806b10a601ac42881130dda003442040d384920874378400d80b2011403584bd00fa113c27184b9089a13cc2328185001e0fe421c859101b6024400680970542034c3fa400580b2011403e844f09c611dc22684f308ca112c2788485087e003c419884500aa000c00280db02ce09840f4419790ae0ba43fa413590a204d442d40779302070c41a406b832e01dc035411592de21ba03bc1d106e20e54356406b832e0744035811303920a3403ac96f022901ae0cb81d10746013c0f1800f019a0ffc1fe83f907ee01ac03a828d04ee09ec13e821b044e1b3c03b838706e2020c02f85af02060dd42ab882301d61f721c3c81b0fe6025c04181ed00be03ac3eb407580d6065c0e8804f03c6003c367807506df08941b8845301050ab61fc84dc838f0fe41fb884d108a102c2d98082826b0fe41fb824908161cfa035c19703a20e8c00783f7026a09ec10d8227072a01dc0e382ad12de01aa156c3a5075e0c4c176836e838f04d40cb83f703a209ec11383a3001e016402287f306e2071c3fd807d055a0e2c226436f80b20fe41fb809705d21e543cb8387018904d60cb81d10746003c02c8045072a10cc03e844d09e612ec1b7848d00b201140cb83a303a20e54219807d009e003c1fc813509bb09242c9808286df21141128371055a219209ac19703a20e8c00783f907ee04d420583710f4e0dbc424445388a6219203ac3a3001e0fe44388075108e092439e84cb86ea21b2246c44d09e612ec0cb83a312de003c02c887b1096166c43982ad85360ab2035c06b1095120617480c2822b044c08a8866832f065c0c3c1d3030d11e61fb81d304ee0a24146881e888f25bc4334197832e003c1ca844710c5114e1fc806309ea16ba223c225106e0fe41d683a506be0da42d585ad0f421cec04181cf108a07ac0c486ae832f003c0cb896f072a127c43d82bf0711065e4b7800f07f20fdc1ca8197107a20fc205873f0b6216cc041824908f1065e0898059008a0e542c3807d0b0e003c1fc83ad074a0fdc1b48389032e0d7c2d5873b0f46092406ac40b01aa212a0cbc44d09e611fc007805907f204d4124813b032e1cf21c5c4f309750e261fc83f710de21c4205873f0b62092442380d5839e0352018c83300621f52155c7db00622112152c07d0d66030a0e6c3ad074a0fdc0dd8982800f01f4225844f09e2138c21f84b9000e0a820e4c0cd07ee04244b68821044e09ea0d5c3f90353019415a418b8316020a09fc04f027d069e42680310fc1065e1bd818c800f001c02a419592c216fa007c96f001d04d622784e308ee21340318145107e097c2c380450352073c09a819902ce007c014821b043a03243ff4087843a021a0c8c1c1039220d2054c1db0d29003e2cd800e80d721ec03581c7057e0164022813b06be05a203ac1d106e1003e054819110f60164439800f01160234042882510ae1f7c146805f10ce00c442583750492165403a813f83a2020a03ac08d10ae02143ef8031109601d443d883d0276064c24084e308ee04fc1ab8878827f01d40228952819f0d7c3a54031839e06aa007c19110e6003c018886680d720f4155848a806302a40c8848b07ee074c1c48276801f02a40c8887b057601640228113039a01f422684f308ca11fc25d80310746003c42540318152) (q (ReplayFast.packedGroup 6 0x1ac0f68119104901ae3f7810f0ff90016006802900e601e40058005008a0fdc402880900d6018c21781d90332066c13b827b026603e2035c005005201cc03c800b07ee069c0368806805300a403a800b006600a6014806507f200b40148011801a00144028809037e00442454029801600a40ee804f044e01aa03ac00b00630774018406b801600a4019c3f703ba09ec1118005101500a600583b1074a00a40198945039a0d3c23e8289045d00ce046808b001600140f388008053002c1fc83b1074a0fdc01981bb04ee09ec13e821b00d601844a2856501ca259411780e700520244144819900ee062a035c00b07ee06ec13b8005100a06fc10188088067003424583f900660184072801d001601560f080828067003400288091026201401982b912de2052019c00510260174005804507ee01f419d844f034e201c27181e108ee257c13d400d801600141d883a507ee074c13b827b05120224117400b800a0fe4005880d00c203940158137000a002c070880d07f200340e680f707ee01740198837074601ec02a84c9023207a202ac2b710c500ce002800b01c200cc08c8446806700340058851000a038440683f900c2039404c87e9039a25ec21f84f108b6112c0df805d012201141fb807d01860ae4172832d10cd002e2cd800a805b039401582b480230014022802d035600ac4a3880f101220444028807006e023402a843f09e211cc03589528017001401a808700160e8c0d3894502360044436808700160e8c0d383f900c2039404c800d039a0714022805d00661ab403e4033800a00d41d18045089613c421f803306ea25ac3f34033889613c421f804512d61faa005c00507f20fdc005800d010e00442c381c7039a251411280870b0e003400881c7006601d415c82bb12e101d6123805d07f201840728091039a2514022807d089e138c22e807500ba035203ac0450fea036441a403387f201840728091128a021409a4011810e0034002803500220e8c0d38945039a046c1fc81c507ee0ca40d383f900c2039404889450d5a001401a80450066017403e844f09c6117403a811506ea1b140614115808a12044254075822a1ffa019c04510921fec439805b05d20a92008c1d107f20fdc19480870b0e003409f8061128a07341fc80e501221ab4022819500fa113c271845d0066021c0068587027e25140ca83f900c2039404883b1074a08cc0e686ad002201d412380d5833603520cac3af074a0bb41d6836900ba21dc3fd887312c20ba42d340d5808a241a03ac855090e1fd40cb805d0189004609f8945039a1ab4022801100ea035402d8194827f1ab400283f907ee2064409880500160d7c02e800505662022043c005027e021c02781df1022089e0308082810f07441fc83f7065200341138061039a0fe4072801d0106076c0c88045010e20cc255883d00b620e42b64087801a04fc1138945039a064404387f8844f001440980050152201c1b98034827f0fe409f806101ca007411381df0105089e09f894503a200340e68191130a076c00882259076021c3fd41d1800a0fe41fb800a839b022c04689490df9004614d82b700ba06441fc806101ca02444a2804500fa112c226844f09e213cc271843f085a117423b81cd002200ce3f88979018500461fc806101ca02640488945008a04ec00880330fc608744b141cd87f2018407280990fce25ec419413f801a00141fc83f71012204c0e0805d027e077c1c983550942002e194800a827f0034002880907f20fdc1948005100a01740e0800b102a13a440b407b897a1704420400d800a00d41fc839500f62034112806101ca00ac0068375026d003603d800d039e211203dc39500f60e8c0e88031027d01ee00283f900f6073403282b5102200ac07241cd80f60e542c38005006a0fe40e38061128a03940188091039e04d4265894510921fcc08b8084826b01143ff884d107e045c10e8969026902161fc806101ca02444a28005006a011402e82bb06ea20cc3f9821d0182117c26d845100fa022c042881b01ea1f5a06ac00500160fe403080e501222514022884d10f604d402d849f08be136c22880d500f9071e002881080f70fe41fb8329074a0e541d683690b0e001402283f907ee002c03d8065056a00ac14c8947103220544ae82bf08160a8c2dd84b909c6113c03e808512a21f4a03dc3a5072a0eb41b48587000a00d41d883f7075e1ab40e38945006208cc17681cf00ea016c0e6837512c221cc3fd840b00f507361fc806101ca02444a2800500161ffc362883f043a031406ac08b010a03520e3c3a5075a0da400283f71032201440a81a708160d7c03181cf0b72020a018c3f90061069e00282ae83171fcc0f6881a827f001401a881906e2262203dc2e90f3101d61d283ad06d2212c03d8074826b01143ff80d9107d046e08b87ff0ff604561ba87f281b3087406040d5904e03d43f0407b909a0d7c419407587ee213441987f30816087438e406b86b2205a018c06101ca0074041400f896e10fa006c00507f220344228061129a0392005c11702361ff44a28814800b0014045808d0016003437e881d00be122c0f0828b031500360058005011611e2005c005011a003c005800d006225bc09a88568063003c0058031009e07441b7800f006200341fc82490b2604fa018c00d001e) (ReplayFast.packedGroup 6 0x842171c367074e0d8a076c2e3118e03b444f42e381de03a444b42b987ba0ae214cc37f0ab508ee1ed823b05310b3e12b812a85930b24474835711d50b261ac835f11d904de09b841085470b24297853f05460b3c28982fd05320f64195830504be0b8a182c8df04ce145a17ec5130a5e0b2429f851b04ca0b8e4908137826e13fa167c081009e013409a83db053209da151c2c90a7e0fcc15142bf822a1402151c04f04820a8c11e850f0a36144c0fe8265079e104427d85010922045410682bf05010b261eb80e104820a8c11e852f0a36144c28781fd009e0cbc26884d909220454106814b02fe078c14082610a2d0afe0a581e302fd0aee10e88d28573013c1c68366856b143c0d1851685670c3c20442b1809e0134102822e81c30f5c07042af87c2034a0a2c111012e03a40a2429d853a036a156c5f30ba2029c31342ab8a0e148c053850e85530f1c1f642a587ce0ee2118c399073608c2111c3e104da088a151c24305310a8619f890e8537099414141b7853609f20b0c05f00c605840db429b80be018c0f981550365038e1ee80e2842f085c2a24299884e021214ac0f9066909f6286838104f90a3e0ae808a851b25fc107428b88ae083a144c1890a7109fe273849103450886031822104fe03ac07688ae84ff088402f8063111603a444d427d86f61682134c2c705bd08960328061061a0892124c5090a22029c29242479146222407588a484630b7c107822981fe13020b3c05f00460054030816700a1089e02f80630369089616780c08447108c06541eb84b207aa10ac2550429088602f806300c2224c46180ef114d086610c858b04c6160210cc26104ce167a10bc37b0ab9085602f8063042901ee032806105aa0c9403d421583e606d20f5c155036d062e02f8061031607aa0f6c3cb03d9062e0c588b301da2272101c91709f907ae0f588c483db08841f7843b09dd067e1e0819e83d722a40778894831703a4075888c82930f7c0654147828e05241dc407180e209740374133831623d2007c00f026507a6256828283cf011c15241d987ca0ee20e9c915095d0746133893c839f109c20440bd85aa032205cc0bd002e02e20e6c2cf01110726131824e838f0f9c17641c587ce08b20e0c42903f20e5a0d3c1fd04ca08820cfc2530811066618980c8832f10a41644195885210220c9c343068200ba0c8c1eb010506361c880828317075c14141878166037a0bbc4a3013f04341f74037806e023401c400f801e00e203ec09f00f90286050807c82e710d42304169862210220b3c0bb0622040a043c205010d05360e98082828b030c2338058819f033c13940c584360312067c1e1019d04fe21a8444826f03e4197413584520eac11840d7809205a2029c09500a500b6085802c800b0014480405980b2035a099c04b0541030e02380c2824b13ac262411b89d6126a08bc4f10d81045625a84b2822712d425240ff896a125a07ec4b508d903e626b84d481ef135c25f40f589ae11aa072c4f901c903ce25484cc81cb137c1cf40e387ee1272070c3bb121901c602f807081bf0f0410c40db80ca0ac206cc04f02e50356031819881a70fdc20d40cf87ee1062065c3f7083903261fc830681830fe418440a987f20c1204cc04d019502461de835281170ef41a84089877e0b8a043c3c1042902161dd83f480fb018406f407b87f20c2a03cc04f11dd01de00287ce80eb00143e54069800a1f0202ec0050f71014607f840701f9011602280eb01d22242022c8a101da22da01cc04500a100d614a8403051d00360c3800b801a002c00287cd00ba033401a894500c200141ff83b1074a0fec3e487c50f7200e40e08047022e0a4c4b987bd00ea09fc1238145033608cc4ab82a9029900e602e856501e6039c07a8945000a0fe41fb87c50f7225f43da87b70382011c08b803900ee01a422484f3089a01f415c83290f9d01de002819b033e091c3e14075928a00143e289730f721ef408b827f00ea1edc0498005128a1ee4023805d07f20fdc2b280e7024a11bc23884e309b6117422880c300fa0b9415c832d0f9d01d600287c30f8a0ffc07187b5036a067c1b98440805b024c0604011800a1f1a006c00b019a00d403080050f9a0e543e883750f86073c10b8198801700143dd80050f92002c124802d001a0e8c0028075002205dc3e34011800a1f141ff83f90f7e06c40084075800a2412005c00d0746002a016c00d000a05e43e3400d80620034016407383b60e4a008c19d0d250036008848b01520034014c0050f99003600883f907ee0ca4005806d00e60fe41fb83290022064402c80050f8200a44808049027600342798475094e01d44af816680eb013402f82490226016413e82690436032400b809101b611a426d8483031a066c0384073849200441ff81b5000a0fe448081c90f6901b600287c48067114403e4031800a1eea016c0050f9100460088063039e0d32014c3b1074a08cc00283f90f821ee43e4890101a500460058395055e00141d683a50f821f243e687d104920dd41b480cf0f95003623f80050f821f2409d824906e6064a005c7c3000b00340058031000900360058033000b0fe40028065005a0044002c005001a00a4245406b89b61162014c00b128a0fdc0f0827704f6259413e821b12de0fe403080e50122159407389450052)))) (q (q (ReplayFast.packedGroup 6 0xf8c151419588562352009c013032a0a8c29d4195802614ec1ec83d70865004e009851b032a14bc159852b062a0c641af42b38a5e0acc18783c307de13b407c85070617048419a42b38786143c1f784e7052e065418983a901920334159835706150eee13084368617149c1ef830b0a7d0d5e00981950a1e0ea418980c9019a0acc10d83eb01020914139851704c21052159c52f07860fbc273829706ae0c6c159851286af144c1f38357086e163a1abc3e707760d5a21ac2610b2d105602688bf05d22372209c2630af90cce27680f902460cca165c09305960baa1ddc2630b1d06560ca80130a3613dc1318516832b06541afc53f07be149a1abc3e707c216a20cac19505670f8429f41958a7e0f0c1f5801307de139424c824507ba143c28d85350a26065420984150a2e09841c988e306be23720cac04f009a230447288d505ce14d41dd8512803b0fac17b401386ae14bc00983c307ed004e287852f06ae065421a83e107860ea41f784e709220acc21c85130026007405a891d05560c34044443b86fa14ca159c42304ae0acc21cc52707430c5429542b387420014159443783fe093221ac52f032a0f8a219c3e30a5d0eee1ae83ba80bb0d7c02e442b809a08744604357832a0d5c21582f6886303344c6442b832a14bc15183d707c501de187807687c714fc18d852686af0bd429d419585de0f6429d83df07c60f9c1e181950aee0fbc27284990af615bc040827b0ae208041338305043e0d5c1af88e6832b0f9c28983c30a5e0fbc273849107be10c412b81950a5614fc18c842a832b095c1d08005061e0652218c2ab123910be1ef804d05aa10ba20dc3e7083510be19282ec883708dc158422f809e01341da83a7045d103e02781f903010ee61868408855f108415743938402098410f4361885207dc1cb435180de06e2083c04f009a0f9408383b504650cfe129840e8163096c058410b8216030a0eac1d5010509be137808283a7074c06d428f867e0a3a1a0c341121d05e60bc8232845b0ed41d3822c820f0f941b2410387460d841c780d4815b0d44217402f84b6041c08180ad005d07260c481c8833b0674140438187020dec399402f80c200ba1a1c403072d0bee13282630d050b66131824c8187024c06142a5852e138417d824c83c307841c941a786361a4206ec3cf034d036e131828281830814152409d861e0b6406e80db0181012e04e804a8413022c1da83410686037c056802e840f081c104802e860b0f1420d4049878a0c12001c0490005012e39682670e0900060258000813b099413186f88137026c04e83b8885f0f1c3cc442d86f21872207c23f032d0afe15f840e885710a427284ed11f203e449b833104be04744cd441980ae10620adc4291329027e033809f09f905460a8815b005d109e1bd8764883b10841c6814d072d0eee1e583ba83a7074c107441b91fa0fba20cc4d1083102c6058816301bd106618d832e869b0f2c1a6441188220e041bc868a88231c1c1bd8686869b24fc1a643f792260fba1c4c38907020de435543898ee60dec34f437187120dc20ecc3bd067e07621f9c3f707e5057e0af8090881b0f2c1e3870c88170f141e583c70e390416030805f02090ff6098810087170e2c1bc837b0d510e2e35f83810f150e161c5838487eb0b0c1ce83f487ef0dec1bc86a087eb24b404443f38efa0e0435b43db86fe1a6a0b5c16b07dd0f4e1e283c70f0d0f460f181ce877707f4270893282ef04840bb43af863610321d2c1fd07a603920d4c2c5035224720d2c1a511e90e7e2128084847b04842f8408587b608f404243998cc20de4334439583fa08321c5c37906f61a9a1c4c37b06f219f21bac375070f0e1c1bf837d0d490e1e35c83810f010e1635e83810f110dd61bc837706f61a8a1b8c67f07021b5a1b4c1e303610aa61b582a88463029c010c231004105de132817686b30de41bb8778869f0de4369432d865a1bac1be86d6865b0de41bb86d4834b07f40d2430787ee0f7c1dc42b7824218ba143c3e306d1044608883ee845304842ea409f878a027a108c261026500a620f802883a3099409941cf850e0fba0dfc3cf04ca103a010c3ef09ce124402b8020835308a416f4177886e24720b0c0a70bad044610884e681e30b5c06381c6818b029c2e5409791f2003a03bc3bb039d01d618388f480d30f140bb405d86b20d3a023c159012100c631d83770c7900b609080f080530f5c065402192560b7a00fc3cf03a1003e1328920801b011c0164005803e020406a801d128e1a04026805d0062025c03a802107f206a401482b7001a013c03481bf07ee001403b832d05ca0444005896512e6031413d400984b20582003c41f1235000600380010012003a1b7c3b506c90d9e1db822e86c7098409088b286a70c9405e435187a20f241e687b0869f0f144a5840c827b04f406c434d858e0b7219dc05709a20cd2191c29509d90c2e4c68516860b10f420641e78216023c0f341ab810209ca09dc04f02fd045e0278304800b0c4c0268021003a0ebc1d283f900ba06ac4a382ed05d200142d240f3864603cc23140d7809a0ecc1d382ec80870af4021811905d21414001c08d037e045c0f3843f000600e2036c13b01ad0036036802103560032184c97f007d0c1e273849112390c16171853485fb0cfc04542118922) (q (ReplayFast.packedGroup 6 0xcc40e980a70ce6012432741d38f260124384409984b2179c12a825904ba0bbc0bb809903a617e204cc19904aa096412e82ef02ee09d404c86df0c9202e4030812d06c61ba204cc2590be2096412e85c50bee066409083cf04aa096412e82ef02ee026410a419984aa09640cc85ea83a70f3c133840709ee0fbc18984e7017a0a5c218419984aa096412e82ef02ee0b54203819903a502661c1809883a703ac12a82f30ead06660cc864b04621bea0ccc3cb07de0c2427384e503a60a5c47c8267131a066449041778c0617a430882090bf6182c0bb85c8841317240538606809309841008049001d033e19283df019d02ee36c86630e6a1d5c3bf80bb0f1907760ee863081d7011c075420384c613da050c2d506a6028418340eb86f20df431c40bb824203aa04bc09701750666066819883f7098c21b41478d921cdc32c82310e8d040e1da83ab07620edc0a3810283ef0f341d741418282038a037c42900dd02b61f580ac80ab001400a805483df096c104414185721072060c3c1018102b61e280ac81e703cc0614041808205020f5c3a906cd0776114861883af036c0eb8928826f0c6c09b41d586ee0f6a0e9c75d014e197a0e1c1f5031a0e5a0cfc05b0ad1062e0ee80d880d709b4035418784021382024c04909f614042488297022a00fc06d814505b105d613f8928829b0ed44874099884a0262069c4230522075406940cf819e032a037c255029900f601e806e82cf0f7c21080d28097012c3914161884207bc0fb415f921e057c0c9411782e20b8a035c253040a01ac11a8175052101b60e1806c820b096c0c340ef82b20bf203bc25300ed01b602d806c81db0dfc1be85de816f07d410d4085810a02dc1bf80ba81cf045c3a682610e3902ee38d876904c21d2205bc37f012f025c37f82670e4d025e13282630de500a608b82650051021604286850d1e099c34e408585f61a34130869680f7081c0e24065803201bc0d940638bc2170c05385d880c305842fc405f91760aec46640518e1e1ce4130875c805f0b1420c82dc8053098c37a4027824224ea00dc0b30035008e0b881808037096c1888104802b025c0e980b7004e14440e98015003600a40db802f00a2008c02f851900c208dc497406184b20a24286405f803608941f5807f04e6062c042806100be1662030c01b00fe09cc0c5822507d6086402fc07b05ed01460e9801500360884011404591ea246447840238046085a017c1b70a9208842c68023005e06242ce402f867e158a00ac0970029008e02f806303d5005601381d30046005405a85750a8e15cc2bc82a7005d009e10581d300460054013822500a2039c05a802f0a5a14841538538805f019402f8061008a00bc46480ef113101460e9805f00c202ec02881fb0ab902ee10581d30046005405a80b781da09f2013c0290416074c02f8061002a008c05d80510492009c030820b00be005401180bb00a2092405b80210b4502de1058015004602ec02f806100a209240178373044100be032805f00c20114456402780421532012c429033d006e112801b00be009c0118015004a02dc05d830f005d02660fa8396805300a404bc05f00c607ac13e4029805214f2042c26304ca15fa014c20300fe017c011801500c202640e9816700a2100c05280bb010a09cc112802905e214742a085190a2214b428a8529007e0c7c04b848e80530a4c01441d3840604c2075c1ff03a50266101812901320bd41244099802a008c05a805f00c21424075851105e60bd404c85290a4a14c412382e91262130402b80ff09a20a8c11d89270a390a8e48e851485270894178832681db09740b340eb81da03aa12bc3ab06dd088e1c682e2843709640aa81b0842b098c15f80da8407085413e41fb86f2152a0fbc391072d05b60f7816d030107ce1c78396800f107c003839683b708fc0ad41cd84c223c4140818506d105a61df825d02d106ae122817c806706f4019414d877e0fe41dc4007829a001a0d4c2670402092a0cac3110111045e3b5872904ce1c0206ac1db01a903ae44788b501d622aa072c201049902ae30d86350242175a043c25503e606c2035c25300d501de11a892e80d708d4043405d84aa07dc214829280930f3c10189208073095c01c400d801a149a01cc3bf02d1003600680490072107c00982a30626032c29783150436001429582f50356017412b807680bb148c28782ab035100e629d82f7001a0f5402e830d0071017629788f709da03e41d0832e8073143c01c8516801b0034193831305460bdc186850f00ba145a033c08b0a65003629785130a2e003418a852b0a1e0e7c17b830d00bb14ec1e48038807710ec28f403987d60c2417b80a503990036024852f009a0a8c29d850f0a260f2447b822309ce139427681310a36145c24884c301f20ccc18481a3124e0b2c01d82f705b602ac22a806b0bc6110c01c8883001a21fa024c3570a4e004c02e80e50a5e0fac195853f0636019c024824507060702072c52f0a7e0c6c0248383022d019e47b84e511f20f24027804d0636019c024825f070608cc0fd82c9009e013446b88bd06b60b9c072405d8a5e23dc27288f9065601740ca853e80bb14bc195853f11ee139447c804f009a0c6c033804911ca235412f838300ba04d41718584832b013c18d819500cd0d5e297853b0567) (ReplayFast.packedGroup 6 0x82c273800f052e144c00183110166096c0808013819a014428b4003812614ec297852711ee13b407c83c90a36141c0908003124d0006049853b000214ba007c04d009e04d412f822f03d6001428780c10562149c1f0809f0a7d0006000822f009a013c0f5801305b6024c002850f01820bda001c51b009e013409788b9119e232c4408043039d000600080670a36013c02685030262144c45c88cf119622041e588f5043a05ac27782bd0232045400182848003019c28d8123023e149c28983cb11ea139c272805711f21264000851700b60fda000c5130a36020416f8269073a14ac217853f04f2003c0df831d04ca242c44281cb00022372033c2e505b6024c17b40138126082c009852f009e013429d800d00ce0c4c1fb83c507960f1c29f85130a6a04d41178417050d019e02680a705da035c28982c305aa0f2c0fe81a511ea14ac0a584e7069a13841a3806681770bbc00640a9886a1622053c04f009a07ac0e340a1800a102204cc3ef02f624c204ac2f30019024e07082f3056614ba046c26f01a501fe1d181b080b310a41cb404b91e6022201bc08d027e00da024c8f511f606fa01fc3b705a20b4c0a8810480670bcc12e8027007e011c019403f804e0bcc319803f004e0bcc02487a506ee011c3cf403f8096048419d8059007e029c134405985de009c179862a8097012412a802700960bcc3af404b808e009c02582550ece0ddc3b6404b80b20954025405984aa097401f8603018a02a201fc0590092097412c82550bd617c42e285ef0bd20e7c01f40598092096412e80270c8e1b8436580d100b201fc0b2892305de1b7203fc02704b2095412e80590da2191c37384d1124d016612c82550626100c01380490dc21b9c18c86ef07be032c12f825d0c8e1b4409081e904b21b2c12e864701a20a5c0b2824d049e0e74050830280970bc430a403f81a204842f3826102860142019c67506ee19ea013c2ef004d00b6326837d0ca1009e01680330126016401f849501ea0254024825d00fe009c025407f806600b412e80210731012e2018021007e1244256849501f2199c09084930096097c03f878e80b3012412a825d012a00b4049803308060bbc010803f091e25dc26381ff0eb2197404c80d107ce016204cc03f092a03dc0ff826905161bea04ac047005a024c0ff80330092097412a8403012a1d8c337879b01a200fc24784c712ee093402881fb04be1c543d583e701960c4c17f82c705de1e4204ac25506fa1d4c1be802d012600cc01f80ff09de0aa43bd802d0066024c01f848f12ee0ddc024825d0ce20254068879c812b07fc0fd824d04be038c3d640938c160954301825d0b9200b4019812106460fbc1cd820f052a1252016c0930092096412a8033080617a42f785f10bd60344090802d01fa03d426c84b100960a0c2fc825f07be032c18989268127096412e85c480670054177825d04b20aac17780330092097412c8093017a190a049c259006617c404982550bd602642fc8403038501a61bc86d4806702942038033059a022202cc43704a2097c04a8069060100ce12a803300b2185204ac3730eb501a6189831901961d7202cc25504ba0314019c033014e0bbc12e842d031d00ce12e82ef0b9a024c0ff825d00b20b1c01985d3078e0fbc27384e1066e0ce448785d080b3012412e85ce806700cc12e80ef0ba20ddc2ae81408067024c0ff804904ba066c01980590ab219cc13183c503ae080c4948305064205d4034810909ce13bc14b82a5022a092c09c836d069606f4047819e80b3097402480930066026402c83ef078e19e4150867706fa199202cc25d01260124019809909da03e419a825d04aa02aa019c1ff0aa21554335866d04c6075c1018929063a01a408f812309ce13bc04a8059052e04542b5824b00660d2a04cc3190405024e177825904ba02ea03fc0990661016e130820111ea04cc0f684e709de043c049810b052e045435a88f101ca0a04237805b037a03a40a2808f03ce0c5c093407b80fe081c1f381ad00f502f631280a70bdd02ee10485e8815324e413440a186e617d204cc3130291014613080e48097048406d404985e60124189825d00960bbc075825904aa014415080bd01420f4c1f784ed01f20264309405180920c4c12e804b05de03ac12c825500a20ddc05440998132249c39840998176080c04c40a981521e243aa82030f1502f632b865b0c82199433181ff078a080c146872f014e195a05dc6c704061b6a054c14706ee1cca050c7750db2029c05d40998cca08c43bb406980d207ea03ec6e30c8a0484366404980920b5412e8407017a01f40e34051855a1e0c3b880210da9012e16a8407080a0c94050829d0151012612a8403019e0bbc12e825904aa05dc0cc809900920984131865500a2029c01082f3009501260e9825504ba02ac0e980990332095412c825d05de05dc16a82f905ca101c07981210246047c0618437019a032418980490b8d030e0cd825504b209741778177013207fc0cc82e50b8e0a5c25681130a02128c08d891501ba242c0df820f0502030c0e5817281e707fc17c82e50bfa0124189810f017a03341dd84a30226245408d8501041e03740df82c101e5074e12a825904ba0bbc0bb809903fe066416a82f905ca101c14184ad0962124414b80f9041e10dc06680c90626))) (q (ReplayFast.packedGroup 6 0xfa202fc0450042004c0fa806700f2060401083eb0489006602a81ab00f2077c0d980d9003201c202ec0450026011c0fa802d077e00841f58015072e02041a183fb084201540518157001a0004044834501360bbc1f44001816a000201dc25900b900a604b836b005100b601d8045005a097402ec1f502aa02a201dc045008e0114010806106c200ec021840b00e607841f7808700ba139c276814b023a124407c833500be068c050403b8076018602283eb004200b412e81f5002601540a580610bea020c03440618042020c03080ff09de0fbc1e583c70e2d01860d183950de501560d580790361004e00a8055002500f61bb85fe805b01140fa8047007a10841cb802d04aa024a016c021008a0054023803d028200b402bc1f500c202da016c04503ea011c01e8161002a050401083eb005a052c0d5807900ca0362016c07b07de13b407c80210106023c19a807d034a00b201ec045014e00f2027c07f035500f602283eb00ae011401e81f50042019c027806180f205540bf403d808a07d402783c104b202dc0aa81030079015e01382f6807b00f406f404f808a04b41f581f50042091405c81830296015c02780ab00c222c202bc3c500420fac12280ad06920ddc0f28056815b02e409682ad1162044403e402d805a08c438540a980fe05fa041c36b0105029e0fa825506c2024e04980d5014700640a783508127095404980868087108400a804300a20e5a014c02901cd0286371836b0dc9027e028816680f700841e583c7081a194c11886c280bf1d041b5874280570f1c03d4017802a0c444878017076600ac02f404586ea23fc048814b00420114208404180821c6a02cc1f90306060409e81df00b102760ad827b00ab0e3c0b782e2809b013434483770d1501361bd837f0e310126026808b076a02c2012c04903820154012407b87920f2c3884067812606c2031c1530019007e00f860c809f1b7c0d2870e808b06941b840418ed21ebc35d874903120112010c021002a004c1388391055d005e00b809106820ef400a890f07660eb41d38040806b0de41bd85de805702bc0ca4021804201ec150809105de02b40a588ff008e027a010c3eb05ee01ec00a804f004200ac04e832901e1008603d804707d60bdc03d8035002a013c0158017029a031c010823700cd008603d8015009e0b5c0638035029a02e405180cd071624a41b8838909ce0084118829700c6079406281c90b91019e03381c4813f0dc41f9838b02ea0fdc1c081a680af0fbc273805705c204441a785f481330e8c0be409586f217d2049c1af0369019e033827680f701ec31c807b0119023e1ac87a8811b0de430f407b86d601ec041c37d06ee1e1201ec03d037100d601a8015010500d611c81f902b60b3c01a403b8852005401d81f30025020e1358012810310041cb40418082022203dc117071e0054009402383f2008a036c1710445012e0ea84270d31012612981da807f006c01f401f84ce08041e2804911ea084427384e509de007c08782970932045416081a9043e0d2c047806c80030004025406b80020232020c001008100fe000803e80cf000403d405f8002064a003c001000d014e000826e80a300040c6404f8002057a026c00103dd010e0008190807700040f840138002020a006c00111e500161f0806a8003000400682430009003600081f9009e060429d8013001a14bc000823900860c4c06b890f0075010e19784d3021a0fbc1e5851280270004027823f0301003e0598105076e0652002c40f0001000e05981948003145c000850f0006149c0078523058a010c0028535078e0fbc27381ff09c20cf429b40018006149c0078523058a013400080430a36001429a83c707de13bc08a84e50932139c14b8081041608dc289851704e60e4c130818700a20a0c1ae8053110d003e02680a50002010c28d80050a6a0f1c1f784e7052e003c05d83110262096c11b81010026144a026c0010086146c0028535078e0fbc2738297001e013412d82370a26017c29183110166004c1fe405f8006149c02180050a6a0f1c04c404d808602ec28780210a45000e00180010a36010c0028535078e145c1f784ef022a139c14b83eb048a144c13088f1050206140d081e30436142a001c52f0086001429a83c707de13b407c84e70922013c026841b07ce0ad4001825f04660edc0e38313065d000e0a5851b0086001429a83c707de13bc08a80030501010e29d80430001003e00782f30a7614bc283851b0242001429a83c706460fba007c00f0002003412082f6801f001429a82f50a76146c29783c707de13b407c800f061a017c185854f062a154a02fc51b124e141a007c0bb0002017c10983c7001d017e02f83bf0141017e29783c70176017c007c5070a3614bc090800e80bf000411b851b025205740aa80670242017c2c1837f0abd019e14c854280bf0f1c1f784ef022a146c027804d053604cc12f805f06d610842db40058002019c00280430b79001600080050087090404a400580ce00041bb804f04ae00142da804303b20a3c12240678572013c17183830a36019c12f81070126012420940938152146a033c04f05c60e0c182853e80b709840ce88f080870ecc1d4804f06c9003e1e8813a8007078c09d40018002148c17781310a5e000429180930a76146c293800d11ee) (q (ReplayFast.packedGroup 5 0x14311400180020034048814b07e2139c24880030016068c004860e801b003400b8638801702542f6400785e618b43188007001e18fc30c800b04761804133860e801f001c31f80110c620bcc316831b079a0bd431482c5084a002c197862104be099426984cf053e180409288f90c720bac0fb890f017e0e0c007839680230bd4314863105e600bc31640078a720144003400f874e0ed40bc822c801b0df41bb862080170f3409b4003801a08dc001400586f218f2001c005008e000a002c00d048200140054003800a003412080030061003600781550019003e47f8374801b07d404c80b68017000c1c240058016108c002823f001600341ee8058801b002c11f8253036e01aa005c253047e003403b800a801b094c11f8197025603ec012400b813a0162004c3790c09000e00186010012000c023803c80130034001c00911fe003c00183868013000c00083cb001e0fb4277811509ce0a5c24885f503fa083430c85e500b6183a001c00f00060044004803303ea089c00083cb07da13bc08a81dd03a20a0c12f809f0c7d00260088003006600041e5800f07da13bc08a84e7052e0fac004801302aa0734005401383ea00041e5800f07da139c24883eb048a17d41ca814b0305004630c800f802e011c01a400982b203bc004803303ea0152005c74506fa1cca004c0090091000e00e80030c02002c0238003001b0dec2ed400b8006180401e8003802a000c0058047001a0dc2001c015001e00ac00083ed0032000c009833d062200441964003807e000a00cc63906fa188200ac001002a011c00c801b06f6177200dc3eb025a23fc0488245029623440d2823d0b890066000801507d604b40ee88d111fe091200ac015002f0ddc04640158c320774108860e80270ddc31b401189ce124427283f50749002e00d800a801f004c00883eb048a0a84007803d0c01003e150800f00220cb41f581a5029609740fa804e802700441f58245000204b446882a103ba0ddc2e882b70c2d004601d828f0026004411b80228027004410283e5046e05c4115806d02da09da007c00f04ea000404288e080230044129823f036e056c029809c80230d54007804b009a03b400f8040801f09f40a0400d80ea0694052814b032a0ecc045400b8166003c0ca816300c5000601080450026015c0228013005a0004037836108521bdc0538043007207840054001808a07d4009802d033600841f5800104ba005c02a814f048a00440c08169027a062c21081bb0052236446d80371109000602281f5002600b41df802107d60054023805d0032055c0a7800d00be0ffc2038027000202241a2809b0086) (ReplayFast.packedGroup 0 0x1a00140008002800b011c01a80068007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15423 : (runProg 6 (evenMask 217) (s15423,get4 s15423 0) p15423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h93 h100 h104 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u100 Z2062 100) 104) 120)
  have u102 := (R u120 (R u104 (R u100 Z2068 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s15423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6236,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u57 Z1248 57),(R u126 Z3202 126),(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨(R u71 Z328 71),(R (R Z6783 u28 28) u68 68),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3521,Z5207⟩,⟨Z701,(R (R Z2319 u46 46) u61 61),Z3886,Z5438⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R u62 (R u54 Z2792 54) 62),Z4320,(R (R Z5739 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6316,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1364 u28 28),(R u126 (R u120 Z3292 120) 126),(R (R (R (R Z4855 u12 12) u76 76) u102 102) u117 117)⟩,⟨⟨(R u65 Z430 65),Z6940,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1787 u36 36),Z3591,(R (R Z5261 u102 102) u112 112)⟩,⟨Z774,Z2415,(R (R (R Z4008 u12 12) u76 76) u102 102),(R Z5505 u117 117)⟩,⟨(R u54 Z1080 54),(R u121 Z2949 121),(R (R Z4540 u102 102) u117 117),(R Z5828 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6452,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1435 84),Z3352,(R Z4941 u102 102)⟩,⟨⟨(R Z514 u12 12),(R Z7254 u28 28),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u7 Z1997 7),Z3715,Z5312⟩,⟨(R u65 Z845 65),(R u121 Z2541 121),(R (R Z4048 u12 12) u76 76),(R (R Z5566 u93 93) u112 112)⟩,⟨(R u7 Z1137 7),(R u126 (R u121 Z2998 121) 126),(R Z4720 u117 117),(R Z5980 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6568 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1554,Z3428,(R Z5002 u102 102)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z7739 u28 28) u116 116),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3835,Z5395⟩,⟨Z908,(R Z2661 u116 116),(R Z4200 u93 93),Z5631⟩,⟨(R u71 Z1175 71),(R u121 Z3057 121),(R (R Z4774 u12 12) u76 76),Z6100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6252,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u121 Z1277 121),(R u126 (R Z3210 u118 118) 126),(R (R (R Z4818 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z337 7),Z6884,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1637,Z3547,Z5216⟩,⟨(R u7 Z707 7),Z2346,(R (R Z3976 u12 12) u76 76),(R Z5466 u112 112)⟩,⟨Z1032,Z2842,Z4366,(R (R Z5748 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6352,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1388,(R u126 (R u120 Z3305 120) 126),(R (R (R Z4864 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z461 u12 12),Z7059,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1885,Z3613,(R Z5267 u102 102)⟩,⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z4016 u12 12) u76 76),(R Z5516 u93 93)⟩,⟨Z1103,(R u121 Z2956 121),Z4618,(R (R Z5839 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1461,Z3373,Z4951⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z7301,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,(R u57 Z2095 57),Z3735,(R Z5334 u93 93)⟩,⟨(R u65 Z856 65),(R u54 Z2572 54),Z4072,(R Z5576 u93 93)⟩,⟨(R u7 Z1146 7),(R u57 Z3021 57),(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z5996 u68 68)⟩⟩,⟨⟨⟨Z268,(R Z6596 u116 116),Z268,Z268⟩,Z1574,Z3446,(R Z5017 u117 117)⟩,⟨⟨Z653,(R (R Z7830 u99 99) u116 116),Z653,Z653⟩,Z2207,Z3860,(R Z5402 u112 112)⟩,⟨(R Z940 u20 20),(R Z2665 u99 99),Z4249,Z5642⟩,⟨(R (R Z1207 u20 20) u56 56),Z3069,(R (R (R Z4785 u12 12) u76 76) u93 93),Z6136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6268 u99 99),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z3234 u61 61) u64 64),(R (R (R Z4825 u12 12) u76 76) u93 93)⟩,⟨⟨Z387,Z6895,Z387,Z387⟩,Z1654,Z3564,(R Z5226 u93 93)⟩,⟨(R u7 Z716 7),(R u126 Z2393 126),(R (R Z3988 u12 12) u76 76),Z5476⟩,⟨Z1047,(R u120 Z2860 120),(R Z4390 u93 93),(R Z5768 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6400,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1392,Z3322,(R (R (R (R Z4885 u12 12) u76 76) u112 112) u117 117)⟩,⟨⟨Z483,(R Z7072 u28 28),Z483,Z483⟩,(R (R (R Z1920 u102 102) u103 103) u117 117),Z3618,(R Z5288 u117 117)⟩,⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z4024 u12 12) u76 76) u112 112),(R (R (R Z5535 u93 93) u102 102) u112 112)⟩,⟨(R Z1124 u118 118),(R u121 Z2960 121),Z4646,Z5868⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6500,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R Z1472 u30 30) u61 61),Z3386,Z4960⟩,⟨⟨Z609,(R (R Z7451 u28 28) u116 116),Z609,Z609⟩,(R u121 Z2117 121),Z3759,Z5350⟩,⟨(R u84 Z892 84),(R (R Z2611 u98 98) u118 118),Z4089,(R (R Z5583 u93 93) u117 117)⟩,⟨(R u71 Z1161 71),(R u57 Z3032 57),(R (R Z4745 u12 12) u76 76),(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z6652 u99 99),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1597,Z3472,(R (R Z5038 u112 112) u117 117)⟩,⟨(R (R Z675 u30 30) u46 46),(R u108 Z2271 108),Z3866,(R Z5423 u93 93)⟩,⟨(R u84 Z952 84),(R u54 Z2723 54),(R Z4258 u93 93),(R Z5711 u102 102)⟩,⟨(R u120 Z1217 120),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4792 u12 12) u76 76) u112 112),Z6184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6292,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1339,Z3258,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z418 65),Z6926,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1659,Z3572,Z5241⟩,⟨(R u7 Z723 7),Z2404,(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z5495 u117 117)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u57 Z2940 57),(R Z4420 u93 93),Z5810⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6424 u99 99),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z1425 84),Z3337,(R (R (R Z4890 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z489 u76 76),(R Z7192 u28 28),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u7 Z1992 7),Z3645,(R Z5299 u117 117)⟩,⟨(R u1 Z821 1),(R u57 Z2509 57),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z5550 u93 93)⟩,⟨(R Z1128 u118 118),(R u121 Z2964 121),Z4706,(R Z5964 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6528 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 Z1544 126),Z3417,(R Z4973 u93 93)⟩,⟨⟨Z623,(R Z7688 u28 28),Z623,Z623⟩,(R u121 Z2128 121),Z3764,(R Z5371 u102 102)⟩,⟨(R u84 Z903 84),Z2623,(R Z4093 u112 112),Z5609⟩,⟨(R u71 Z1169 71),(R u121 Z3047 121),(R (R Z4768 u12 12) u76 76),Z6060⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6704 u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1604 u79 79),Z3503,Z5050⟩,⟨Z689,Z2295,Z3881,(R Z5429 u93 93)⟩,⟨(R u84 Z1001 84),(R u62 (R u54 Z2780 54) 62),(R Z4300 u117 117),(R (R Z5732 u102 102) u112 112)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u126 (R u121 Z3156 121) 126),(R (R Z4798 u12 12) u76 76),(R Z6208 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6240,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1254 57),(R u126 Z3203 126),(R (R (R Z4813 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R Z6790 u68 68),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3522,(R Z5208 u93 93)⟩,⟨Z702,(R (R Z2320 u46 46) u61 61),(R (R Z3895 u12 12) u76 76),(R Z5439 u117 117)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z2825,Z4346,(R Z5741 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6328,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1372,(R u126 Z3294 126),(R (R (R Z4857 u12 12) u76 76) u102 102)⟩,⟨⟨Z436,Z7037,Z436,Z436⟩,(R Z1788 u36 36),Z3593,(R Z5262 u102 102)⟩,⟨Z778,Z2423,(R (R Z4010 u12 12) u76 76),Z5508⟩,⟨Z1082,(R u121 Z2950 121),(R Z4576 u117 117),Z5831⟩⟩,⟨⟨⟨Z88,(R Z6456 u28 28),Z88,Z88⟩,(R u84 Z1438 84),Z3355,Z4944⟩,⟨⟨(R Z515 u12 12),Z7295,(R Z515 u12 12),(R Z515 u12 12)⟩,Z2083,Z3716,Z5322⟩,⟨(R u65 Z847 65),(R u121 Z2542 121),Z4054,(R (R Z5567 u93 93) u112 112)⟩,⟨(R u7 Z1141 7),Z3018,(R (R Z4734 u12 12) u76 76),(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6576 u99 99),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1557,Z3430,(R Z5010 u102 102)⟩,⟨⟨(R Z650 u93 93),(R Z7740 u28 28),(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z2187 u98 98),Z3854,(R Z5397 u112 112)⟩,⟨Z910,(R (R Z2662 u99 99) u116 116),Z4204,(R Z5632 u112 112)⟩,⟨Z1182,(R u121 Z3058 121),(R (R Z4778 u12 12) u76 76),Z6104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6256 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1288,Z3231,(R (R (R (R Z4819 u12 12) u76 76) u93 93) u112 112)⟩,⟨⟨(R u7 Z339 7),Z6889,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1638,Z3548,(R Z5218 u117 117)⟩,⟨(R u7 Z710 7),Z2347,(R (R Z3982 u12 12) u76 76),Z5467⟩,⟨Z1038,(R Z2849 u56 56),Z4368,(R (R Z5749 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6356,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1389,Z3318,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),(R Z7061 u99 99),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1888,Z3614,(R Z5273 u117 117)⟩,⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z4018 u12 12) u76 76),(R (R Z5517 u93 93) u117 117)⟩,⟨Z1105,(R u121 Z2957 121),Z4630,(R Z5842 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6484,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1469 u30 30) u61 61),Z3382,Z4953⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z7413 u28 28),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,(R u57 Z2099 57),Z3756,(R Z5338 u93 93)⟩,⟨Z864,(R u54 Z2573 54),(R Z4080 u102 102),(R (R Z5577 u93 93) u117 117)⟩,⟨(R u7 Z1148 7),(R u57 Z3022 57),(R (R Z4738 u12 12) u76 76),(R (R Z6004 u68 68) u99 99)⟩⟩,⟨⟨⟨Z270,Z6600,Z270,Z270⟩,Z1584,Z3456,(R Z5029 u112 112)⟩,⟨⟨Z654,(R Z7831 u99 99),Z654,Z654⟩,(R Z2212 u44 44),Z3861,(R Z5404 u117 117)⟩,⟨(R Z942 u20 20),Z2668,Z4250,Z5646⟩,⟨(R u120 Z1212 120),Z3071,(R (R Z4786 u12 12) u76 76),Z6168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6272,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1325,Z3254,(R (R (R Z4827 u12 12) u76 76) u102 102)⟩,⟨⟨(R u1 Z389 1),Z6920,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1656,Z3566,(R Z5227 u93 93)⟩,⟨(R u7 Z719 7),Z2401,(R (R Z3990 u12 12) u76 76),Z5487⟩,⟨Z1049,(R (R Z2877 u103 103) u117 117),(R Z4392 u93 93),(R Z5773 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6404,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1393,Z3324,(R (R (R Z4887 u12 12) u76 76) u112 112)⟩,⟨⟨Z485,Z7073,Z485,Z485⟩,(R (R (R Z1921 u102 102) u103 103) u117 117),Z3619,Z5290⟩,⟨Z811,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R Z4026 u12 12) u76 76),(R (R (R Z5538 u93 93) u102 102) u117 117)⟩,⟨(R Z1125 u118 118),(R u121 Z2961 121),Z4648,(R Z5871 u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z6508 u99 99),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u126 Z1539 126),Z3388,Z4961⟩,⟨⟨Z615,(R Z7459 u116 116),Z615,Z615⟩,(R u121 Z2119 121),Z3760,(R Z5363 u102 102)⟩,⟨Z899,(R (R (R Z2612 u98 98) u116 116) u118 118),Z4090,(R (R Z5601 u102 102) u112 112)⟩,⟨(R u71 Z1163 71),(R u57 Z3033 57),(R (R Z4746 u12 12) u76 76),Z6040⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6664,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1600 u79 79) u93 93),Z3498,(R Z5041 u112 112)⟩,⟨Z679,(R u108 (R u100 Z2276 100) 108),Z3868,(R Z5425 u93 93)⟩,⟨Z969,(R u54 Z2729 54),(R Z4272 u102 102),(R (R Z5713 u102 102) u117 117)⟩,⟨(R u84 Z1219 84),(R u108 Z3107 108),(R (R Z4793 u12 12) u76 76),Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6304,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1341,Z3259,(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z6934,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u1 Z1672 1),Z3575,(R Z5243 u117 117)⟩,⟨(R u7 Z725 7),Z2407,(R (R Z3998 u12 12) u76 76),Z5498⟩,⟨Z1076,(R u57 Z2941 57),(R Z4455 u117 117),(R Z5817 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6428,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1427,Z3339,(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),(R Z7200 u116 116),(R Z490 u76 76),(R Z490 u76 76)⟩,(R u7 Z1993 7),Z3663,Z5302⟩,⟨(R u1 Z823 1),(R u57 Z2512 57),(R (R Z4042 u12 12) u76 76),(R Z5561 u93 93)⟩,⟨Z1129,(R u126 (R u121 Z2992 121) 126),Z4707,(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6532,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 Z1545 126),Z3422,(R Z4980 u102 102)⟩,⟨⟨Z625,(R (R Z7733 u28 28) u98 98),Z625,Z625⟩,Z2136,Z3823,(R Z5372 u102 102)⟩,⟨(R u84 Z904 84),Z2625,Z4098,(R Z5613 u117 117)⟩,⟨(R u71 Z1171 71),(R u121 Z3048 121),(R (R Z4769 u12 12) u76 76),Z6068⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6708,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1605 u79 79) u93 93),Z3505,(R Z5052 u117 117)⟩,⟨Z691,Z2308,Z3882,Z5433⟩,⟨(R u84 Z1007 84),(R u62 (R u54 Z2781 54) 62),Z4310,(R (R Z5733 u102 102) u112 112)⟩,⟨Z1235,(R u126 Z3195 126),(R (R (R Z4799 u12 12) u76 76) u93 93),Z6212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6244,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 Z1265 121),(R u126 Z3206 126),(R (R (R (R Z4815 u12 12) u76 76) u93 93) u102 102)⟩,⟨⟨(R u7 Z335 7),(R (R Z6839 u28 28) u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1631 u28 28) u64 64),Z3545,Z5209⟩,⟨Z703,Z2342,Z3939,Z5441⟩,⟨Z1023,Z2836,Z4350,(R (R Z5743 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6340,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1373,(R u126 (R u120 Z3301 120) 126),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z440,Z7038,Z440,Z440⟩,Z1876,Z3596,(R (R Z5264 u102 102) u117 117)⟩,⟨(R Z779 u12 12),Z2439,(R (R Z4012 u12 12) u76 76),(R Z5513 u93 93)⟩,⟨Z1088,(R u121 Z2954 121),Z4590,(R Z5833 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6460,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1443 u76 76),Z3357,Z4946⟩,⟨⟨Z519,Z7298,Z519,Z519⟩,(R u57 Z2086 57),Z3719,(R Z5323 u117 117)⟩,⟨(R u65 Z849 65),(R Z2556 u117 117),Z4056,(R (R Z5573 u93 93) u117 117)⟩,⟨(R u7 Z1143 7),(R u57 Z3019 57),(R (R Z4735 u12 12) u76 76),(R Z5988 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6580,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1560,Z3443,(R Z5011 u102 102)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z7751 u28 28) u99 99),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,Z2189,Z3858,(R Z5398 u112 112)⟩,⟨Z917,(R (R Z2663 u99 99) u116 116),Z4221,(R Z5639 u117 117)⟩,⟨(R Z1203 u20 20),(R u121 Z3059 121),(R (R (R Z4780 u12 12) u76 76) u117 117),Z6120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6260,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z3232 u61 61) u64 64),(R (R (R Z4820 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z340 7),Z6892,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1640,Z3550,Z5221⟩,⟨(R u7 Z713 7),(R u126 Z2380 126),(R (R Z3984 u12 12) u76 76),Z5468⟩,⟨Z1044,(R u120 Z2856 120),(R Z4372 u93 93),(R Z5752 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6368,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1390,Z3319,(R (R (R Z4872 u12 12) u76 76) u117 117)⟩,⟨⟨Z472,Z7062,Z472,Z472⟩,Z1894,Z3615,(R Z5281 u117 117)⟩,⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R (R Z2453 u79 79) u103 103),(R (R Z4020 u12 12) u76 76),(R Z5519 u93 93)⟩,⟨Z1108,(R u121 Z2958 121),Z4632,(R (R Z5849 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6492,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1470 u30 30) u61 61),Z3384,(R Z4955 u102 102)⟩,⟨⟨Z599,(R Z7421 u116 116),Z599,Z599⟩,(R u121 Z2112 121),Z3757,Z5346⟩,⟨Z882,(R (R (R Z2607 u98 98) u116 116) u118 118),Z4084,(R Z5580 u93 93)⟩,⟨(R u7 Z1149 7),(R u57 Z3030 57),(R (R Z4741 u12 12) u76 76),(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z6632 u99 99),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1586,Z3458,Z5035⟩,⟨⟨Z657,(R Z7852 u116 116),Z657,Z657⟩,(R Z2241 u99 99),Z3863,(R Z5414 u117 117)⟩,⟨(R u84 Z948 84),(R u54 Z2720 54),Z4252,(R Z5648 u117 117)⟩,⟨(R u84 Z1213 84),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z4788 u12 12) u76 76) u102 102),Z6172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6284,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1336,Z3256,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),Z6923,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1657,Z3569,(R (R Z5231 u93 93) u117 117)⟩,⟨(R u7 Z720 7),Z2402,(R (R Z3992 u12 12) u76 76),(R Z5488 u112 112)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u120 (R u104 Z2914 104) 120),(R (R Z4406 u93 93) u117 117),(R Z5792 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6408,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1421,Z3326,(R (R (R Z4888 u12 12) u76 76) u112 112)⟩,⟨⟨(R Z487 u76 76),(R Z7075 u99 99),(R Z487 u76 76),(R Z487 u76 76)⟩,(R (R Z1923 u103 103) u117 117),Z3620,Z5291⟩,⟨(R u1 Z814 1),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z4030 u12 12) u76 76),(R (R Z5540 u93 93) u102 102)⟩,⟨(R Z1126 u118 118),(R u121 Z2962 121),Z4686,(R Z5956 u68 68)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6512,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u126 Z1541 126),Z3412,Z4965⟩,⟨⟨Z618,(R Z7594 u28 28),Z618,Z618⟩,(R u121 Z2121 121),Z3762,(R Z5367 u102 102)⟩,⟨(R u84 Z901 84),Z2613,Z4091,(R (R Z5604 u102 102) u117 117)⟩,⟨(R u71 Z1165 71),(R u57 Z3034 57),(R (R (R Z4747 u12 12) u76 76) u117 117),Z6052⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6668 u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1602 u79 79) u93 93),Z3500,Z5045⟩,⟨Z680,(R u108 (R u100 Z2282 100) 108),Z3875,(R Z5426 u93 93)⟩,⟨(R u84 Z997 84),Z2735,Z4284,(R Z5715 u102 102)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z3119 u116 116),(R (R (R Z4795 u12 12) u76 76) u117 117),Z6192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6308,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1358,Z3260,(R (R (R Z4849 u12 12) u76 76) u102 102)⟩,⟨⟨(R u65 Z422 65),Z6937,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1704 65),Z3579,Z5246⟩,⟨Z758,Z2409,(R (R Z4000 u12 12) u76 76),Z5502⟩,⟨Z1077,(R u57 Z2947 57),(R Z4456 u117 117),(R (R Z5819 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6440,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1429 84),Z3341,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z492 u76 76),Z7224,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u7 Z1995 7),Z3708,(R Z5308 u117 117)⟩,⟨(R u65 Z840 65),(R u57 Z2518 57),(R (R Z4044 u12 12) u76 76),(R (R Z5562 u93 93) u117 117)⟩,⟨(R u7 Z1132 7),(R u126 (R u121 Z2996 121) 126),(R Z4714 u117 117),(R Z5972 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6536 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u126 Z1546 126),Z3425,Z4981⟩,⟨⟨Z632,(R (R Z7734 u28 28) u99 99),Z632,Z632⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3824,Z5380⟩,⟨(R u84 Z905 84),Z2629,(R Z4108 u117 117),Z5616⟩,⟨(R u71 Z1172 71),(R u121 Z3055 121),(R (R Z4771 u12 12) u76 76),Z6080⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6712 u116 116),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1606,Z3517,(R Z5197 u102 102)⟩,⟨Z699,Z2310,Z3883,Z5435⟩,⟨(R (R u84 Z1018 84) u116 116),(R u62 (R u54 Z2789 54) 62),(R Z4314 u93 93),(R (R (R Z5734 u102 102) u112 112) u117 117)⟩,⟨(R u57 Z1239 57),(R u126 Z3198 126),(R (R (R Z4806 u12 12) u76 76) u112 112),Z6224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6248,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1276 121),(R u126 Z3209 126),(R (R (R Z4816 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z336 7),(R (R Z6849 u68 68) u99 99),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3546,(R Z5211 u102 102)⟩,⟨Z704,Z2344,(R (R Z3974 u12 12) u76 76),(R (R Z5460 u102 102) u117 117)⟩,⟨Z1025,Z2840,(R Z4354 u117 117),(R Z5746 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6348,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1384,(R u126 Z3303 126),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z459,Z7056,Z459,Z459⟩,Z1879,Z3608,(R Z5266 u102 102)⟩,⟨(R Z780 u12 12),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z4014 u12 12) u76 76),(R Z5515 u93 93)⟩,⟨(R u54 Z1089 54),(R u121 Z2955 121),Z4603,(R Z5834 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6468 u99 99),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1458,Z3372,Z4950⟩,⟨⟨Z535,(R Z7300 u99 99),Z535,Z535⟩,(R u57 Z2089 57),Z3733,(R (R Z5329 u93 93) u102 102)⟩,⟨(R u65 Z854 65),(R u54 Z2566 54),Z4060,(R Z5575 u93 93)⟩,⟨(R u7 Z1145 7),(R u57 Z3020 57),(R (R Z4736 u12 12) u76 76),(R (R Z5992 u28 28) u68 68)⟩⟩,⟨⟨⟨Z247,Z6592,Z247,Z247⟩,Z1566,Z3445,Z5013⟩,⟨⟨Z652,(R (R Z7780 u99 99) u116 116),Z652,Z652⟩,Z2204,Z3859,(R Z5401 u112 112)⟩,⟨(R Z938 u20 20),(R (R Z2664 u99 99) u116 116),(R Z4240 u117 117),Z5641⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z3060 121),(R (R Z4784 u12 12) u76 76),Z6124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6264 u98 98),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z3233 u61 61) u64 64),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117)⟩,⟨⟨(R u7 Z342 7),(R Z6894 u99 99),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1653,Z3563,(R Z5222 u93 93)⟩,⟨(R u7 Z714 7),(R u126 Z2384 126),(R (R Z3986 u12 12) u76 76),Z5472⟩,⟨Z1046,(R u120 Z2858 120),(R Z4386 u93 93),Z5767⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6392,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1391,Z3320,(R (R (R Z4883 u12 12) u76 76) u112 112)⟩,⟨⟨Z473,Z7070,Z473,Z473⟩,Z1897,Z3616,Z5287⟩,⟨(R (R (R Z808 u72 72) u79 79) u112 112),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R Z4022 u12 12) u76 76) u112 112),(R (R Z5532 u93 93) u102 102)⟩,⟨Z1114,(R u121 Z2959 121),(R Z4636 u117 117),(R Z5859 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6496 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1471 u30 30) u61 61),Z3385,(R Z4959 u112 112)⟩,⟨⟨Z606,(R (R Z7446 u28 28) u99 99),Z606,Z606⟩,(R u121 Z2115 121),Z3758,(R Z5348 u117 117)⟩,⟨(R u84 Z891 84),(R (R Z2608 u116 116) u118 118),Z4086,(R (R Z5582 u93 93) u117 117)⟩,⟨(R u71 Z1158 71),(R u57 Z3031 57),(R (R Z4743 u12 12) u76 76),(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z6644 u99 99),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z1588,Z3471,(R Z5036 u112 112)⟩,⟨Z663,(R u108 (R u100 Z2270 100) 108),Z3864,Z5417⟩,⟨(R u84 Z950 84),(R u54 Z2722 54),Z4254,(R Z5649 u117 117)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4791 u12 12) u76 76),Z6176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6288 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1337,Z3257,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z6925 u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1658,Z3570,(R Z5234 u93 93)⟩,⟨(R u7 Z722 7),Z2403,(R (R (R Z3994 u12 12) u76 76) u93 93),Z5494⟩,⟨(R (R Z1074 u93 93) u117 117),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4418 u93 93),Z5795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6416,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1422 84),Z3333,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z7076,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u7 Z1990 7),Z3642,(R (R Z5294 u112 112) u117 117)⟩,⟨(R u1 Z817 1),Z2507,(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z5545 u93 93)⟩,⟨(R Z1127 u118 118),(R u121 Z2963 121),Z4690,(R Z5960 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6524,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 Z1542 126),Z3413,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨Z621,(R Z7615 u99 99),Z621,Z621⟩,(R u121 Z2125 121),Z3763,(R (R Z5369 u102 102) u117 117)⟩,⟨(R u84 Z902 84),Z2620,Z4092,(R Z5606 u102 102)⟩,⟨(R u71 Z1167 71),(R u121 Z3045 121),(R (R Z4750 u12 12) u76 76),Z6056⟩⟩,⟨⟨⟨(R u7 Z308 7),Z6672,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R Z1603 u79 79) u93 93),Z3501,Z5046⟩,⟨Z683,(R (R u108 (R Z2291 u76 76) 108) u112 112),Z3880,(R (R Z5427 u93 93) u117 117)⟩,⟨(R u84 Z998 84),(R u62 (R u54 Z2777 54) 62),Z4294,(R Z5716 u102 102)⟩,⟨(R u120 Z1223 120),(R u126 (R u121 Z3151 121) 126),(R (R Z4797 u12 12) u76 76),Z6200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6312 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1363 u28 28),(R u126 Z3291 126),(R (R (R Z4853 u12 12) u76 76) u102 102)⟩,⟨⟨(R u65 Z424 65),(R Z6939 u99 99),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1729,Z3589,(R Z5258 u102 102)⟩,⟨Z768,Z2413,(R (R (R Z4006 u12 12) u76 76) u102 102),(R Z5504 u117 117)⟩,⟨Z1079,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4468,Z5826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6448,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1431 84),Z3351,(R (R (R Z4900 u12 12) u76 76) u117 117)⟩,⟨⟨Z493,(R Z7248 u28 28),Z493,Z493⟩,(R u7 Z1996 7),Z3713,(R Z5309 u117 117)⟩,⟨(R u65 Z843 65),(R u121 Z2535 121),(R (R Z4046 u12 12) u76 76),(R Z5565 u93 93)⟩,⟨(R u7 Z1135 7),(R u126 (R u121 Z2997 121) 126),(R Z4718 u117 117),(R Z5976 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6560 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1553,Z3427,Z4990⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z7738 u28 28),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3833,Z5381⟩,⟨(R u84 Z906 84),Z2632,Z4194,Z5630⟩,⟨(R u71 Z1174 71),(R u121 Z3056 121),(R (R (R Z4773 u12 12) u76 76) u102 102),Z6092⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z6761 u68 68),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1614,Z3519,(R Z5204 u117 117)⟩,⟨Z700,(R (R Z2318 u46 46) u61 61),Z3885,Z5437⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R u62 (R u54 Z2790 54) 62),(R Z4316 u93 93),(R (R Z5736 u102 102) u112 112)⟩,⟨(R u57 Z1242 57),(R u126 Z3199 126),(R (R Z4807 u12 12) u76 76),Z6232⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15423 ok15423)
