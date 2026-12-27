import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080300043) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 125357211943012) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 1130512367516958732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507192058063) (lf 999900282413105174) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 126452897923174) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 105565331111990) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 1130496976098770982) (lf 132505178579089) (lf 132505178579089)) (node (lf 25233924214) (lf 936853188446388286) (lf 25233924214) (lf 25233924214))) (node (node (lf 1220629) (lf 100067102130230) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1035953271506518116) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 1130517869235929162) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178801) (lf 8191291226307494019142) (lf 3178801) (lf 3178801))) (node (node (lf 10404368998033136959498) (lf 125356406571108) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033746499) (lf 126450951569494) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764496) (lf 7969885227341442498568) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359091))) (node (node (node (lf 1597575) (lf 1008906381149601846) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 1008922876843917396) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849541) (lf 1130517865612050452) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124990160) (lf 8781650060673777647638) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 81605370723245044590002182) (lf 918833290231250968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 981884781439172662) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1130514568553513002) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 13289062470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516339626117) (lf 119858848301146) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 112157300277324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 16846274670) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260747)) (node (node (lf 1302559) (lf 125357211877476) (lf 1302559) (lf 1302559)) (node (lf 6778691653) (lf 9150612004428334268512) (lf 6778691653) (lf 6778691653)) (node (lf 195719848296484) (lf 7453160222693544607756) (lf 195719848296484) (lf 195719848296484)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 1080983769416859738) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 1130517865746268182) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 12349374500) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 1035933477612863512) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 954875284074168396) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406036) (lf 16845766704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 7969876249829001691198) (lf 3211529) (lf 3211529))) (node (node (lf 87421443301523) (lf 123158188490848) (lf 87421443301523) (lf 87421443301523)) (node (lf 136901614280857) (lf 9150666036628746534988) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 14966841503) (lf 11543756886) (lf 14966841503) (lf 14966841503)) (node (lf 6912860231) (lf 1117024657439916144) (lf 6912860231) (lf 6912860231)) (node (lf 131407143526599) (lf 118756651761676) (lf 131407143526599) (lf 131407143526599)) (lf 1080947482513244184))) (node (node (node (lf 1237127) (lf 1008926172627337306) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 131953475846250) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714443) (lf 1130525562596212762) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 12349423658) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 83571340132376) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 119859653066838) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 1130517868430622782) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 7674737355146901635140) (lf 3277079) (lf 3277079))) (node (node (lf 10268893321) (lf 123155772325984) (lf 10268893321) (lf 10268893321)) (node (lf 69823216672815) (lf 116556689129556) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 972878683709308936) (lf 1843297) (lf 1843297)) (lf 3506533)) (node (node (lf 1008893188419813520) (lf 105565331554358) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 5436383241) (lf 1130514566271811592) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545428901930) (lf 7674737328758622568468) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12081004555)))) (node (node (node (node (lf 286739) (lf 125356405981191) (lf 286739) (lf 286739)) (node (lf 160535408844834) (lf 136352328220792) (lf 160535408844834) (lf 160535408844834)) (node (lf 44535388921925) (lf 16442818572) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436039342) (lf 7969849206241004863510) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112710479126669) (lf 98966516727832) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 8855355989767643299894) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118928) (lf 1130512369261789222) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905708437720) (lf 1071961177267748926) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1243039678052057092) (lf 11544002646) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091751) (lf 126456722964582) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493337) (lf 1130534361910591562) (lf 123709622493337) (lf 123709622493337)) (node (lf 3424567) (lf 118760544075846) (lf 3424567) (lf 3424567))) (node (node (lf 711654513434574986) (lf 136351522848888) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 131949851967574) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 111059801817096) (lf 6778806339) (lf 6778806339)) (lf 3408249))) (node (node (node (lf 1335443) (lf 12886007894) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 1080980470881976404) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301381) (lf 1130534358286712852) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506990543024) (lf 891813891624452122) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1433745) (lf 1026919681288339480) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522516036) (lf 16443064362) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162371) (lf 972891881070067792) (lf 3162371) (lf 3162371))) (node (node (lf 6641530511650192507012) (lf 12080873578) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 981896877409255500) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675210) (lf 76974940848136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457357)) (node (node (lf 4228112407) (lf 136352328155256) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 9150666047623862812768) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260004) (lf 882806691430170636) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 98966247243783))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 1035951071677956192) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 16845553686) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 118758262374436) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 8043699234030272217112) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 1026932878112227404) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 138001998348358) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 8191246185913173721150) (lf 3195149) (lf 3195149))) (node (node (lf 711652314142883974) (lf 12886179966) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622809) (lf 1080980466318360660) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 84671522357256) (lf 69825498701915) (lf 69825498701915)) (lf 3490139)) (node (node (lf 12953313433) (lf 1080987067414872160) (lf 12953313433) (lf 12953313433)) (node (lf 113263053914246) (lf 1130485978969063432) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805726941351) (lf 891813891221798932) (lf 135805726941351) (lf 135805726941351)) (lf 83572212875288))) (node (node (node (lf 1677795333) (lf 1117012563684425818) (lf 1677795333) (lf 1677795333)) (node (lf 10994736874783047434250) (lf 131953475960944) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 1130494776941264932) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 8191327239711350259754) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422724115) (lf 981868288764755992) (lf 3422724115) (lf 3422724115)) (node (lf 819754100241744018) (lf 12885770326) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287348761) (lf 16845881406) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 7969903274725300846660) (lf 3195163) (lf 3195163))) (node (node (lf 14563877013) (lf 126454307209318) (lf 14563877013) (lf 14563877013)) (node (lf 106115691372703) (lf 1008926169741606998) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 7231979435594699227144) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359083)) (node (node (lf 1008911880117485712) (lf 981884786405228598) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1477229061658411016) (lf 1130525561388253192) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16175177901) (lf 7969930269934786052116) (lf 16175177901) (lf 16175177901)) (lf 11543863382)))) (node (node (node (node (lf 1106053) (lf 12080463883) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 981896881033134156) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920104516) (lf 1130496974890811412) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 7674728322658879438870) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552966797) (lf 1080949682677350424) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 8855392018564662329398) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 16443031590) (lf 5839167571) (lf 5839167571)) (node (lf 136905573990584) (lf 972885284000301124) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 99516339626131) (lf 131952939335792) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841255) (lf 12885934186) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866671256) (lf 1130534362313244752) (lf 123159866671256) (lf 123159866671256)) (node (lf 3277119) (lf 118760812511306) (lf 3277119) (lf 3277119))) (node (node (lf 981871590588432522) (lf 981884785868357686) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 9150593986731289870426) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 8191327221019652587528) (lf 15369789635) (lf 15369789635)) (lf 3506553))) (node (node (node (lf 872488965) (lf 126456723202150) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 125356405981270) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886822541) (lf 1130500273559961622) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 999900282681540634) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 1116991673835913240) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 8855473083357955145782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 1130507971886301232) (lf 119311307530437) (lf 119311307530437)) (node (lf 3252619) (lf 999917876880851032) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957683957892) (lf 105565331357750) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 1026932872340865100) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 7231790284410349322248) (lf 15101305051) (lf 15101305051)) (lf 3391829)) (node (node (lf 1302679) (lf 116559775973460) (lf 1302679) (lf 1302679)) (node (lf 125908377182341) (lf 125352782151780) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 12349177868) (lf 1892455) (lf 1892455)) (lf 105563317919768))) (node (node (node (lf 13221666949) (lf 119855827861590) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 123157382938720) (lf 12416589989) (lf 12416589989)) (node (lf 7449731143) (lf 1130496975293464602) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 104464745218086) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 954846691000483864) (lf 1187981) (lf 1187981)) (node (lf 132503030833297) (lf 112163071967308) (lf 132503030833297) (lf 132503030833297)) (node (lf 65426780905495) (lf 138003206307928) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 111063425695806) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 123155772080214) (lf 1253401) (lf 1253401)) (node (lf 352283) (lf 1026937270387376212) (lf 352283) (lf 352283)) (node (lf 105785658228184424664121374) (lf 91268592222216) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408225)) (node (node (lf 12953297049) (lf 1080990365949755494) (lf 12953297049) (lf 12953297049)) (node (lf 1035941177349128326) (lf 1130500272620437512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846502) (lf 12349243412) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100066028216374))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 95668988559498) (lf 105565330784310) (lf 95668988559498) (lf 95668988559498)) (node (lf 7584096337) (lf 1130507971080994852) (lf 7584096337) (lf 7584096337)) (node (lf 7986798647) (lf 7674728336952530599984) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 1026904285038542872) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1008926176184107098) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 16443277380) (lf 6510288981) (lf 6510288981)) (node (lf 3195173) (lf 114362363281476) (lf 3195173) (lf 3195173))) (node (node (lf 12416393353) (lf 131951865348208) (lf 12416393353) (lf 12416393353)) (node (lf 864796144030826654) (lf 1080983764853276758) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321437) (lf 104462731952136) (lf 15101321437) (lf 15101321437)) (lf 3506539)) (node (node (lf 3422855203) (lf 100067638591542) (lf 3422855203) (lf 3422855203)) (node (lf 99739700883462732043010058) (lf 1130485979237498892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 8781650059574266019860) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 136350985707640)))) (node (node (node (node (lf 1597573) (lf 136351522578552) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 112162266497100) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920055308) (lf 1103489670777962516) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192107217) (lf 7674755344256643710998) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7527046286980775231620) (lf 1008900884732313624) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1116992771199778870) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 138001058709546) (lf 5839151123) (lf 5839151123)) (node (lf 2007277) (lf 909835988728627270) (lf 2007277) (lf 2007277))) (node (node (lf 117108525703317) (lf 12886376604) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 954875278302806092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554264) (lf 1130534362850115672) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3457353) (lf 130856380121176) (lf 3457353) (lf 3457353))) (node (node (lf 10537312397) (lf 112163072344140) (lf 10537312397) (lf 10537312397)) (node (lf 5704818755) (lf 1080983764853407834) (lf 5704818755) (lf 5704818755)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 1035940071326973959) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 136351522422870) (lf 12282290339) (lf 12282290339)) (node (lf 8707854109071898132620) (lf 1103489670912180246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 108861986488346) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 954868684320047128) (lf 1433759) (lf 1433759)) (node (lf 1369155862660497424) (lf 100064014712886) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121510599237781) (lf 1130517867491098672) (lf 121510599237781) (lf 121510599237781)) (node (lf 3514795) (lf 1071978769453793374) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 1116992773615976502) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 9150621000632472748108) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 8191020976244990836744) (lf 15101305045) (lf 15101305045)) (lf 3359063)) (node (node (lf 12819095707) (lf 119858310889558) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 1080990362862747750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219142) (lf 104463000387596) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83572212547608))) (node (node (node (lf 188423) (lf 126450683002891) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 126455917658214) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966989007) (lf 1130511268944838682) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 108862791794726) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 1008889885857857560) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 116561118314580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215052822) (lf 138004682702958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178773) (lf 118760007204926) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 1035951070067343456) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 8855473099850629562452) (lf 1564735) (lf 1564735)) (node (lf 123160269373598) (lf 882806691161735176) (lf 123160269373598) (lf 123160269373598)) (lf 3375461)) (node (node (lf 15101075613) (lf 11543756906) (lf 15101075613) (lf 15101075613)) (node (lf 5973352519) (lf 1103489669972656136) (lf 5973352519) (lf 5973352519)) (node (lf 9076870067985174806694) (lf 7453367392674450538516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123155772080139))) (node (node (node (lf 1155211) (lf 1035953265466703883) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 1035933479626129462) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 1130517866685792292) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 118759067680816) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1116976278525526040) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 1026943873228505184) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385241) (lf 1130525565549002822) (lf 5973385241) (lf 5973385241)) (node (lf 3260711) (lf 130855037943876) (lf 3260711) (lf 3260711))) (node (node (lf 7969822186296669536392) (lf 112162267037772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575601) (lf 1080987063388209238) (lf 12953575601) (lf 12953575601)) (node (lf 123709890961617) (lf 7969876220142187741192) (lf 123709890961617) (lf 123709890961617)) (lf 3408241)) (node (node (lf 11476983971) (lf 116561118920788) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 1130500272888872972) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574823) (lf 882806692101259286) (lf 69826572574823) (lf 69826572574823)) (lf 12886376459))))) (node (node (node (node (node (lf 286725) (lf 119858847760395) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 126456723570790) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 1130514566540247052) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192058031) (lf 12349259798) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1206973497100812292) (lf 126452293746699) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062944631225090188) (lf 8043699250522946633782) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353681) (lf 1130500274633703462) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 972881985465417790) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46730922074131) (lf 12886311068) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503578662) (lf 125357211336804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901657) (lf 1130525565817438282) (lf 8120901657) (lf 8120901657)) (node (lf 3211569) (lf 114362497499206) (lf 3211569) (lf 3211569))) (node (node (lf 87421711769747) (lf 126455918198886) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 126452293746774) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 8191246156226359771144) (lf 1859683) (lf 1859683)) (lf 3391859))) (node (node (node (lf 1204363) (lf 1035927978913873974) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 1026937275353432148) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 1130525562193559572) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990128) (lf 130851950936086) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187979) (lf 954862087250280472) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 981884782781349942) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1130517867088445482) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 1071965575314260038) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108525670533) (lf 123157383184480) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 1117004865827684428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 7231754255613330292744) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375437)) (node (node (lf 2080595991) (lf 126456723505254) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1035951066711900256) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 7674521151578461880332) (lf 125909316706469) (lf 125909316706469)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 112159515197516) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1117012566435889242) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1130522263792844822) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7231979450987862016036) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 105563317682200) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 112163071639628) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 1130534360165761072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 107764890763326) (lf 3227913) (lf 3227913))) (node (node (lf 100615582834835) (lf 125357211746404) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 1008922871206690900) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 8191029983444245594120) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 10671595673) (lf 1008926174841929818) (lf 10671595673) (lf 10671595673)) (node (lf 6912925767) (lf 1130480481410842632) (lf 6912925767) (lf 6912925767)) (node (lf 131407143526567) (lf 828744804740546580) (lf 131407143526567) (lf 131407143526567)) (lf 1116976279532273688))) (node (node (node (lf 1368199) (lf 1035947770123173978) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 136351522422890) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972615) (lf 16442933274) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 7231979454286396899370) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 8265123213309972791320) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 123158187999318) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 1130522266477199422) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293463) (lf 7969885260326791331908) (lf 3293463) (lf 3293463))) (node (node (lf 14563877015) (lf 125354795417700) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672799) (lf 9150666041026793046100) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018385) (lf 999900281473581064) (lf 53332690018385) (lf 53332690018385)) (lf 3359079)) (node (node (lf 1008911880251736216) (lf 918834391621926966) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 5973254153) (lf 1130517864806744072) (lf 5973254153) (lf 5973254153)) (node (lf 1630361895557480490) (lf 7969885233938512265236) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12081004683)))) (node (node (node (node (lf 548883) (lf 125356405981195) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 12886376574) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 1130534357749841932) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 8191210135125922136086) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552868493) (lf 105563586494488) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 918834387998048310) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670224) (lf 1130514568285077542) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905708437688) (lf 891820490707484740) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321931657363) (lf 123156846313568) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091735) (lf 1080990367291932774) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026649) (lf 1130525566220091472) (lf 136903762026649) (lf 136903762026649)) (node (lf 3522871) (lf 122059079008326) (lf 3522871) (lf 3522871))) (node (node (lf 8043492070650799079562) (lf 12081004670) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 136347898544214) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 7969930263337716285448) (lf 7181492323) (lf 7181492323)) (lf 3424633))) (node (node (node (lf 1597587) (lf 119859653066759) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1117009267901005908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323589) (lf 1130488178931875862) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 909828290133966874) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 1035926880543096856) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1026920777712959542) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522515988) (lf 16845717546) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 999913478834339920) (lf 3187075) (lf 3187075))) (node (node (lf 7822122132367603810436) (lf 131953476206704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136901614297269) (lf 8486511192379956658252) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675162) (lf 5534689829625983565832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490125)) (node (node (lf 6375596055) (lf 12886311038) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1080987064327864416) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 909828289194442764) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 98966247243787))) (node (node (node (lf 11074117765) (lf 1035944469373550603) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 123157382774880) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 1130534358420930582) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 972878685722574886) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 918817893981454360) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1035940077366984780) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 138002266783818) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 108864402407486) (lf 3244301) (lf 3244301))) (node (node (lf 819738705199775878) (lf 112160655884364) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9150449853405433594008) (lf 1117009263874195540) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825498701911) (lf 7969732104954111623176) (lf 69825498701911) (lf 69825498701911)) (lf 3277151)) (node (node (lf 15100797081) (lf 123156846067808) (lf 15100797081) (lf 15100797081)) (node (lf 1035941177349128326) (lf 1130488177992351752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 936849887495585812) (lf 131407143297191) (lf 131407143297191)) (lf 11544002699))) (node (node (node (lf 9739988966106397196292) (lf 119855828156506) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 136351522472056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223437) (lf 1130496975964553252) (lf 6510223437) (lf 6510223437)) (node (lf 8523800663) (lf 118758665027626) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 8855419023669752184856) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 131954281152598) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901719) (lf 1130534361105285182) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 111063828348996) (lf 3277083) (lf 3277083))) (node (node (lf 101715094446217) (lf 136349911810154) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565935550638) (lf 1026940568519524438) (lf 105565935550638) (lf 105565935550638)) (node (lf 193520556769360) (lf 7305766411889671651336) (lf 193520556769360) (lf 193520556769360)) (lf 3391851)) (node (node (lf 1335331) (lf 1008906384169500726) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 16442785800) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 114359142055956) (lf 15906676941) (lf 15906676941)) (lf 126455380754443)))) (node (node (node (node (lf 1138821) (lf 12080734314) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1008918478797406284) (lf 125905692565667) (lf 125905692565667)) (node (lf 12248998395249496195084) (lf 1130500273425743892) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 202317723713616) (lf 107762206408726) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6346382602072256233604) (lf 98967590469656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1008906378532274230) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 16845684774) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 999906881764573252) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670547) (lf 136350985846904) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 131954281267312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454554264) (lf 1130525566756962392) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211591) (lf 118761215164496) (lf 3211591) (lf 3211591))) (node (node (lf 10537361557) (lf 100067101720630) (lf 10537361557) (lf 10537361557)) (node (lf 15235375299) (lf 1035947768177016922) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 118756383326216) (lf 15369789603) (lf 15369789603)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 126456722931723) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 126455917625430) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132676) (lf 134702523662358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 12349292570) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 98966248079384) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1035927978309894198) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1130512369932877872) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 14497022040) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309060) (lf 1008906382558887990) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 8855464088253328293964) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 7305577260705321746440) (lf 14832853205) (lf 14832853205)) (lf 3424597)) (node (node (lf 1564831) (lf 1008922876307046484) (lf 1564831) (lf 1564831)) (node (lf 1026937276964839618) (lf 1117018060370149476) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029808365607) (lf 7231979437793722482700) (lf 61029808365607) (lf 61029808365607)) (lf 918817895927611416))) (node (node (node (lf 13221798021) (lf 123154362794070) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 1035953270701211748) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 1130500273828397082) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7674728331454972461094) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 8855392002071987912728) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 116561118150740) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038939215151174) (lf 138003608961118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 7969930293024530235454) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 131951865233494) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228210715) (lf 8855464092651374805076) (lf 4228210715) (lf 4228210715)) (node (lf 105785658223678075989245982) (lf 93467615510536) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440993)) (node (node (lf 15100780697) (lf 1117019162968784998) (lf 15100780697) (lf 15100780697)) (node (lf 5436399685) (lf 134702523547656) (lf 5436399685) (lf 5436399685)) (node (lf 1071983720075411622) (lf 7305766418486741418004) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 10470088790))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 981890284097585206) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223377) (lf 1103489671851704356) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 7969876242132420296752) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 8855464059666025971736) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 1026940574693621850) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769429) (lf 1130514570432561222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 8191327254005001420868) (lf 3162407) (lf 3162407))) (node (node (lf 14563877001) (lf 136349911859320) (lf 14563877001) (lf 14563877001)) (node (lf 105015575691422) (lf 1117012562409111638) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025179345) (lf 7305793433487435923464) (lf 123710025179345) (lf 123710025179345)) (lf 3285391)) (node (node (lf 2886000675) (lf 1080963978207559734) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 1130488178260787212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 7969732112650693017622) (lf 1957999) (lf 1957999)) (lf 11543863422)))) (node (node (node (node (lf 1138823) (lf 12080627723) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 1080976072835465292) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 1103490770289606676) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107185) (lf 114359276273686) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 253969) (lf 1116987275789402136) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 100064014549046) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1130507971483648042) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 936857586492899398) (lf 2007261) (lf 2007261))) (node (node (lf 99516071190661) (lf 112162266906700) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 8855392030659290234956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 16846143582) (lf 1794139) (lf 1794139)) (node (lf 3490121) (lf 130856782774366) (lf 3490121) (lf 3490121))) (node (node (lf 14832345237) (lf 116561118855252) (lf 14832345237) (lf 14832345237)) (node (lf 6778560579) (lf 119855224012890) (lf 6778560579) (lf 6778560579)) (node (lf 195719848542276) (lf 7453151215494289850380) (lf 195719848542276) (lf 195719848542276)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1035940071326973963) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 12080627798) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 1130511268676403222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 114359544709146) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 105563317518360) (lf 1695903) (lf 1695903)) (node (lf 1369155862660497424) (lf 9150666024534118629430) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311307415701) (lf 1130522265537675312) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 15973417070) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 112163072213068) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184565) (lf 1035940072937799756) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 81372987424776) (lf 15101305037) (lf 15101305037)) (lf 3424599)) (node (node (lf 14966579355) (lf 126455380754518) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 1117019159881777254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219110) (lf 7674728317161321299980) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 1008889888475185176))) (node (node (node (lf 319495) (lf 136348502523990) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 1080990366486626406) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040730831) (lf 1130512368456482842) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 118758396592166) (lf 2007253) (lf 2007253))) (node (node (lf 14026940553) (lf 1026904284635775000) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1080980471687282772) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130511271360757822) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 8781623061066245931070) (lf 3195157) (lf 3195157))) (node (node (lf 1261056275853262868) (lf 123155772162144) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8523341879) (lf 9150621005030519259220) (lf 8523341879) (lf 8523341879)) (node (lf 1008928926708908190) (lf 891813890416492552) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391845)) (node (node (lf 15101075609) (lf 1117024660526923888) (lf 15101075609) (lf 15101075609)) (node (lf 5436399625) (lf 1130511267736879112) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 7674728321559367811092) (lf 61030076604459) (lf 61030076604459)) (lf 123155772432480))) (node (node (node (lf 1269899) (lf 126450951569419) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 105565330948150) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 1130525563267301412) (lf 132506252353743) (lf 132506252353743)) (node (lf 136356019617974) (lf 122057602613296) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013756563) (lf 9150666008041444212760) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 123158188081248) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865689) (lf 16443293766) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 7969903275824812474438) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 116560313548884) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 1117015860944044118) (lf 12953526449) (lf 12953526449)) (node (lf 15101305049) (lf 8191237149027105013768) (lf 15101305049) (lf 15101305049)) (lf 3441009)) (node (node (lf 12013854883) (lf 12886376534) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 138001058463756) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 891813891356016662) (lf 69826438324327) (lf 69826438324327)) (lf 112162266251275))))) (node (node (node (node (node (lf 548869) (lf 123157382692871) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 12886376554) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1130517865075179532) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957436235982) (lf 1071957876451164182) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9887797105876965343236) (lf 136348770959466) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062946280693858444) (lf 8486421108292781178934) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670284) (lf 138001058676774) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 25233924184) (lf 999903583229689918) (lf 25233924184) (lf 25233924184))) (node (node (lf 46730922074117) (lf 112161730035788) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544503578646) (lf 1080989267780304996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048137830297584173080) (lf 16443326538) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3309873) (lf 8781587036667273412678) (lf 3309873) (lf 3309873))) (node (node (lf 120407194837147) (lf 12081004650) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 136347495776342) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 108860778528776) (lf 6913040483) (lf 6913040483)) (lf 3252619))) (node (node (node (lf 1335435) (lf 1035927976698888203) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 1035944474608189524) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 16442884116) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919390896) (lf 828755800259641370) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1187975) (lf 98966247751704) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 1008906379203444790) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 1130522265135022122) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884563640382) (lf 936859785516154954) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136348821) (lf 125356406440036) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 8265123241897275113548) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224209946) (lf 7453115184498247565320) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391821)) (node (node (lf 4228112411) (lf 12886311018) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 8855473106447699329120) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 6272586616372495335436) (lf 130307497435301) (lf 130307497435301)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 116557292945492) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 119858848055386) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 1130525562327777302) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 104464611000356) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1116998270905679896) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 981896881838440524) (lf 16174686383) (lf 16174686383)) (node (lf 9003002017000365523092) (lf 138001461477438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 8781532989073698357310) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 12886179946) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 1026937269984608340) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 82472499068936) (lf 1826911) (lf 1826911)) (lf 3440987)) (node (node (lf 12953313437) (lf 1035947772606201946) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768159698950) (lf 1103463281693196296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 7010438369321756573716) (lf 127008828350631) (lf 127008828350631)) (lf 1116976279800709144))) (node (node (node (lf 1630343) (lf 1035947767908483083) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 12080627818) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 16845586458) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 7969849217236121141290) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 8412697165899917639704) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 125357211287638) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 1130525565012131902) (lf 6510288983) (lf 6510288983)) (node (lf 3424537) (lf 8191246189211708604484) (lf 3424537) (lf 3424537))) (node (node (lf 10268876937) (lf 126454307045478) (lf 10268876937) (lf 10268876937)) (node (lf 11732696719070564040734) (lf 1080980467258097748) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457315920) (lf 12349145096) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424615)) (node (node (lf 1008911880251736208) (lf 954863188640956470) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5973352457) (lf 1103500665089097736) (lf 5973352457) (lf 5973352457)) (node (lf 16175177957) (lf 108861583835156) (lf 16175177957) (lf 16175177957)) (lf 100067101990966)))) (node (node (node (node (lf 548899) (lf 125356406300772) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 954875283268862028) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 1130485979774369812) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 104463671476246) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 85772108218392) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 8412670160794827784246) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898653840) (lf 1130517866820010022) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1121531563521802424) (lf 909834889216999492) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516071190675) (lf 125355869569124) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 126456723128422) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930329) (lf 16443375696) (lf 136904298930329) (lf 136904298930329)) (node (lf 3391803) (lf 8781650087062056714310) (lf 3391803) (lf 3391803))) (node (node (lf 981871590655615114) (lf 105565331488822) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161600707) (lf 8486511200076538052698) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 8191291192222633558024) (lf 7181459523) (lf 7181459523)) (lf 3449251))) (node (node (node (lf 1597603) (lf 125357211287559) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 116560313172052) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1130494776001740822) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 936849887898239002) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 98966247915544) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 12544182333624451366932) (lf 1130534359763107882) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195139) (lf 13960151120) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957885309074) (lf 136351522717816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 1008918473831350348) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 828743704423596040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178833)) (node (node (lf 6375858207) (lf 981896880496263244) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1117015861346893920) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 936849886958714892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98966248185880))) (node (node (node (lf 13221601413) (lf 1117009264881107028) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 1080987067951743072) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 1130493676758532122) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 12349390886) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 954846689658306584) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 112163071803468) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 138002669437008) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 7674755366246876266558) (lf 3293453) (lf 3293453))) (node (node (lf 819742003801809030) (lf 1117004868243882060) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 516139) (lf 1008922871877861460) (lf 516139) (lf 516139)) (node (lf 69825364451415) (lf 90169080578056) (lf 69825364451415) (lf 69825364451415)) (lf 3318163)) (node (node (lf 15101075615) (lf 1117018063457157220) (lf 15101075615) (lf 15101075615)) (node (lf 126457193447558) (lf 1130494775062216712) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805189808295) (lf 972878684514615316) (lf 135805189808295) (lf 135805189808295)) (lf 12080873607))) (node (node (node (lf 684626317392527492) (lf 119856096591962) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95669055742090) (lf 918839889314283574) (lf 95669055742090) (lf 95669055742090)) (node (lf 7583965261) (lf 1130500274499485732) (lf 7583965261) (lf 7583965261)) (node (lf 8523800631) (lf 12349472816) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 9150593950447406153752) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 136352327729238) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 1103490773510832196) (lf 5973401625) (lf 5973401625)) (node (lf 3293467) (lf 7969930296323065118788) (lf 3293467) (lf 3293467))) (node (node (lf 119307280490633) (lf 10470015082) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935550622) (lf 1035947767908483158) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212121) (lf 7969849198544423469064) (lf 123710025212121) (lf 123710025212121)) (lf 3441003)) (node (node (lf 2617548835) (lf 1026920782679015478) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 16845438984) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 118757188632596) (lf 15906676909) (lf 15906676909)) (lf 126455381057638)))) (node (node (node (node (lf 1204357) (lf 136351522545784) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 1026932877306921036) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920104460) (lf 138001058529300) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723713584) (lf 7969885235038023893014) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7526974222789667537028) (lf 954857689203769368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1026920777310191670) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1130534359494672422) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 13154844740) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283283) (lf 11544002686) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 136352327778424) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354006204568) (lf 16443441240) (lf 136354006204568) (lf 136354006204568)) (node (lf 3227975) (lf 122059750096976) (lf 3227975) (lf 3227975))) (node (node (lf 10537361549) (lf 1080963977670688822) (lf 10537361549) (lf 10537361549)) (node (lf 8338874188302428700867) (lf 8855473103149164445786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 122054918258696) (lf 15504007363) (lf 15504007363)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 112159246434380) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 12080463958) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8117504253868195217548) (lf 138001058545686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1666396739890462770) (lf 7969849208440028119066) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 864791194214252568) (lf 1433735) (lf 1433735)) (node (lf 167129056133136) (lf 1080963973644107830) (lf 167129056133136) (lf 167129056133136)) (node (lf 117112149942421) (lf 1130514568956166192) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 1071975470918910040) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 100066027978806) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9150611993433217990732) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 7674512142180183867400) (lf 14832853197) (lf 14832853197)) (lf 3473749)) (node (node (lf 1826975) (lf 1026937274816561236) (lf 1826975) (lf 1826975)) (node (lf 954875284410613892) (lf 1117019159479009382) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65428391780391) (lf 7453340366678639755276) (lf 65428391780391) (lf 65428391780391)) (lf 954846692946640920))) (node (node (node (lf 1105927) (lf 125353386082390) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 1080989266974998628) (lf 12416491657) (lf 12416491657)) (node (lf 14027448523) (lf 138001058578458) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 7969876236634862157862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 9150539907251877609496) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 1008922877649223764) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 2007224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 114361960628286) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 136349911810134) (lf 48929945346069) (lf 48929945346069)) (node (lf 3422904347) (lf 9150611997831264501844) (lf 3422904347) (lf 3422904347)) (node (lf 123160269373646) (lf 96766150443016) (lf 123160269373646) (lf 123160269373646)) (lf 3490145)) (node (node (lf 12953297041) (lf 126455380951142) (lf 12953297041) (lf 12953297041)) (node (lf 5973270597) (lf 138001058430984) (lf 5973270597) (lf 5973270597)) (node (lf 1108012517094375590) (lf 7969849205141493235732) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 123155772080135))) (node (node (node (lf 352267) (lf 1117015862219309152) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 1008911881861857334) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 1130512369127571492) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 7969885249331675054128) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 9150611964845915668504) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 1035947773948379226) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332377) (lf 1130517868967493702) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 118760409858116) (lf 3211559) (lf 3211559))) (node (node (lf 14564139161) (lf 100067639132214) (lf 14564139161) (lf 14564139161)) (node (lf 106115691389105) (lf 119855223881814) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321433) (lf 7453367386077380771848) (lf 15101321433) (lf 15101321433)) (lf 3309935)) (node (node (lf 11208532131) (lf 100067638755382) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1130494775330652172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 8191120063133374562326) (lf 62129856929895) (lf 62129856929895)) (lf 100067638165515)))) (node (node (node (node (lf 1204359) (lf 954863185621057590) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 112162266660940) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323595) (lf 1130512368053829652) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507191877809) (lf 118757322850326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385055) (lf 819754098428919832) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8265123229802647207990) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1130511270018580522) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 972886383511928902) (lf 1941725) (lf 1941725))) (node (node (lf 117108257235077) (lf 116560313417812) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 9150539935839179931724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1130534363252768862) (lf 52232909840411) (lf 52232909840411)) (lf 3162443)) (node (node (lf 14832345229) (lf 12886310998) (lf 14832345229) (lf 14832345229)) (node (lf 5704884293) (lf 1080983765792981082) (lf 5704884293) (lf 5704884293)) (node (lf 195719848542244) (lf 7674512144379207122956) (lf 195719848542244) (lf 195719848542244)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 112159515033676) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 1026940573888315482) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898083468) (lf 1130512368188047382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 8191327230915257237530) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 981890282084319256) (lf 1695919) (lf 1695919)) (node (lf 1369155862660497424) (lf 1080963974583681078) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121510330671253) (lf 1130525564072607792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 7305793463174249873470) (lf 3383707) (lf 3383707))) (node (node (lf 84023517438318590189256710) (lf 116561118724180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622745) (lf 1080976068272013388) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 828744803935240200) (lf 15101304989) (lf 15101304989)) (lf 3490135)) (node (node (lf 12819095703) (lf 131952938975318) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839556) (lf 1117024657037197418) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400238163494748198) (lf 7969876222341210996748) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1035911486239457304))) (node (node (node (lf 581639) (lf 136348770959446) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 1117019163505655910) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198023) (lf 1130514567479771162) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 122056931524646) (lf 2007221) (lf 2007221))) (node (node (lf 1450129) (lf 83569997955096) (lf 1450129) (lf 1450129)) (node (lf 450611) (lf 1117009268706312276) (lf 450611) (lf 450611)) (node (lf 53332287348821) (lf 1130512370872401982) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 122058542137406) (lf 3162391) (lf 3162391))) (node (node (lf 1261056275853262856) (lf 1080987066341130336) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8523341871) (lf 1035944470984310868) (lf 8523341871) (lf 8523341871)) (node (lf 123160269275294) (lf 909828288926007304) (lf 123160269275294) (lf 123160269275294)) (lf 3424613)) (node (node (lf 15101075601) (lf 131952939090032) (lf 15101075601) (lf 15101075601)) (node (lf 5973270537) (lf 1103490769484300296) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098570) (lf 7969876226739257507860) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 126454307283046))) (node (node (node (lf 1400971) (lf 1080990361923141643) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1080969475899916342) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 16443015204) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 882809992917844030) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1116976278928293912) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1080987068757049440) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 16845946950) (lf 8120967257) (lf 8120967257)) (node (lf 3162411) (lf 111063962566726) (lf 3162411) (lf 3162411))) (node (node (lf 6107160603) (lf 119858848432218) (lf 6107160603) (lf 6107160603)) (node (lf 106115624272048) (lf 123153758814294) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305041) (lf 107761266884616) (lf 15101305041) (lf 15101305041)) (lf 3457393)) (node (node (lf 15235080355) (lf 119859653804122) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 1130507969470382092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833839) (lf 936849887629803542) (lf 61030076833839) (lf 61030076833839)) (lf 116560312827915))))) (node (node (node (node (node (lf 286727) (lf 123157382692875) (lf 286727) (lf 286727)) (node (lf 160531180961796) (lf 131954281709680) (lf 160531180961796) (lf 160531180961796)) (node (lf 1679437) (lf 1130525561656688652) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 7305766419586253045782) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9887797105876965343236) (lf 94568470216728) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 918834386655871030) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 1130507971215212582) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775325369) (lf 12752191550) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981044251920580612) (lf 116559776546900) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512780695877238806) (lf 125357211500644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 16845979722) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359031) (lf 8191327255104513048646) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 131953476337776) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 1117024657037197398) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7674755336560062316552) (lf 7181475939) (lf 7181475939)) (lf 3375481))) (node (node (node (lf 1597579) (lf 116561118134279) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 116560313008212) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 16845537300) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124760752) (lf 882806692369694746) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302673) (lf 1008905282778824728) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1008906380545622070) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1130525563669954602) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 972888582535184458) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117110136283269) (lf 126455918067814) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 981896876067078220) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 7674476113383164837896) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440973)) (node (node (lf 6375596059) (lf 131954281644144) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1035951068054077536) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260036) (lf 828755799320117260) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 83571943604235))) (node (node (node (lf 13221568645) (lf 116554004594699) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 1026943872423198816) (lf 12416508069) (lf 12416508069)) (node (lf 7449747535) (lf 16442900502) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7674728330355460833316) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 105563317846040) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 1008918479602712652) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834291348) (lf 134703463465030) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 7969885257028256448574) (lf 3178765) (lf 3178765))) (node (node (lf 6715326495144419672198) (lf 131954281513072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184537) (lf 116555346788436) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034775) (lf 828747002958528520) (lf 53332690034775) (lf 53332690034775)) (lf 3473755)) (node (node (lf 15100797085) (lf 119858311184474) (lf 15100797085) (lf 15100797085)) (node (lf 127007486173379) (lf 1130484879457419272) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 855785094202769428) (lf 135805726941383) (lf 135805726941383)) (lf 83571944439832))) (node (node (node (lf 1122313) (lf 1035947770391609434) (lf 1122313) (lf 1122313)) (node (lf 7181033515) (lf 1117024661063794800) (lf 7181033515) (lf 7181033515)) (node (lf 16040845519) (lf 1130534358689366042) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 104465013653546) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 8486484142194890063896) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 126456722931798) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 16443228222) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 108864805060676) (lf 3490073) (lf 3490073))) (node (node (lf 12416393365) (lf 1080990364876013670) (lf 12416393365) (lf 12416393365)) (node (lf 106115691372719) (lf 1117009264277127252) (lf 106115691372719) (lf 106115691372719)) (node (lf 193520556818520) (lf 1071957875511640072) (lf 193520556818520) (lf 193520556818520)) (lf 3457383)) (node (node (lf 1008911880251703440) (lf 100067638427702) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1477229061658427460) (lf 1130522262853320712) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16175177933) (lf 7674755343157132083220) (lf 16175177933) (lf 16175177933)) (lf 12886311051)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126455917625355) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 112162266333260) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 1130494775867523092) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7453367393773962166294) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 1026906487148806168) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 954863183674900534) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1130525563401519142) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 936856486981271620) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108257235091) (lf 11544002666) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 131954281152618) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 16846028880) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244351) (lf 114362765934666) (lf 3244351) (lf 3244351))) (node (node (lf 981870491076804746) (lf 100067101556790) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235342531) (lf 8855446081551400173658) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 114358336749576) (lf 15504023779) (lf 15504023779)) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 125357211287563) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 123157382692950) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793800333) (lf 1130496975025029142) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 972878684917268506) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 1080962876816883736) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1035927976967716918) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522401300) (lf 138001058758704) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3219847) (lf 1071971072872398928) (lf 3219847) (lf 3219847))) (node (node (lf 7822230218758660702340) (lf 12080873598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 9150593979034708475980) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224362949183415074970) (lf 7010429355525432049672) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375445)) (node (node (lf 1302683) (lf 112161729790028) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 9150621013826612281444) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 972878683977744396) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 819738704125280280))) (node (node (node (lf 11074183301) (lf 1117009265149542484) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 1117015864970772576) (lf 12416508041) (lf 12416508041)) (node (lf 6375989319) (lf 1130494776270176282) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7231979452087373643814) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 8412670144302153367576) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 1080976073640771660) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 134704671424600) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7969903271426765963326) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 116558702231636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516123) (lf 9150593983432754987092) (lf 516123) (lf 516123)) (node (lf 69825364418639) (lf 7969741112153366380552) (lf 69825364418639) (lf 69825364418639)) (lf 3375457)) (node (node (lf 10537345169) (lf 126455380787302) (lf 10537345169) (lf 10537345169)) (node (lf 126457663250566) (lf 1130496974085505032) (lf 126457663250566) (lf 126457663250566)) (node (lf 1108016365720846534) (lf 999900282278887444) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 12080873483))) (node (node (node (lf 1138699) (lf 1035951066443415563) (lf 1138699) (lf 1138699)) (node (lf 94569476931722) (lf 954868686333313078) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192781) (lf 138001058660388) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 104465416306736) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 1008889887871205400) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 12885934166) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 1103500669115629636) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178789) (lf 8191291225207982391364) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007061) (lf 1117024659453182064) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565935485086) (lf 119853881704534) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212113) (lf 8191210127429340741640) (lf 123710025212113) (lf 123710025212113)) (lf 3457387)) (node (node (lf 2885984291) (lf 1035927981933772854) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1130534357481406472) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 122055723565076) (lf 15906480301) (lf 15906480301)) (lf 11543863402)))) (node (node (node (node (lf 1335429) (lf 136351522422795) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 1035940076561678412) (lf 12148121765) (lf 12148121765)) (node (lf 1495237412451287052) (lf 1130507970007253012) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723467824) (lf 108861718052886) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7527046280383705464964) (lf 94568201240600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 100062672371766) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 1130500274902138922) (lf 5839151171) (lf 5839151171)) (node (lf 2056413) (lf 1071964475802632260) (lf 2056413) (lf 2056413))) (node (node (lf 99516339658901) (lf 100067639001142) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 8486457149184428113996) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007576) (lf 16846094424) (lf 136354476007576) (lf 136354476007576)) (node (lf 3408201) (lf 122060286967896) (lf 3408201) (lf 3408201))) (node (node (lf 86322065875085) (lf 100067101884470) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1035947769519194202) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 8781650052977196253192) (lf 15504007331) (lf 15504007331)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 981896878281670732) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 131953475846230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 1130507970141470742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 107762474844186) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 819738702179123224) (lf 1695879) (lf 1695879)) (node (lf 167133284016174) (lf 1116992771199942710) (lf 167133284016174) (lf 167133284016174)) (node (lf 121510599237829) (lf 1103496269726875696) (lf 121510599237829) (lf 121510599237829)) (node (lf 3482023) (lf 14899675230) (lf 3482023) (lf 3482023))) (node (node (lf 30238650343447) (lf 1080963976596946998) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 1035940071595622476) (lf 12953526453) (lf 12953526453)) (node (lf 14832853149) (lf 7969660047360073564168) (lf 14832853149) (lf 14832853149)) (lf 3490133)) (node (node (lf 10671579287) (lf 1117009267364134996) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878448541828) (lf 9150666050922397696102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 7674701295563557027852) (lf 61029808136231) (lf 61029808136231)) (lf 83571944112152))) (node (node (node (lf 73735) (lf 126452897726550) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 125356406194276) (lf 12416589961) (lf 12416589961)) (node (lf 14027448519) (lf 1130507970409906202) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 7969885243834116915238) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 981868287690981400) (lf 1187977) (lf 1187977)) (node (lf 132504104607889) (lf 1026937276158738516) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511405016791359471638) (lf 2056376) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293455) (lf 8191327250706466537534) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 1026943870812586080) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371210584090) (lf 1035944469642133588) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1008928926708908190) (lf 855785093397463048) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795)) (node (node (lf 15100780689) (lf 131952938975338) (lf 15100780689) (lf 15100780689)) (node (lf 4765294601) (lf 1130507969201946632) (lf 4765294601) (lf 4765294601)) (node (lf 1108016365720617126) (lf 7305793440084505690132) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 123155772399712))) (node (node (node (lf 614411) (lf 123154631475296) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 1026926280371372086) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573325) (lf 1130514568150859812) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 108863462883376) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 1035911485635477528) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 119859653361754) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901717) (lf 1103500669249847366) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 122058944790596) (lf 3227943) (lf 3227943))) (node (node (lf 119309428007049) (lf 12886376620) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575609) (lf 1035951066443415638) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 7674728314962298044424) (lf 15101321425) (lf 15101321425)) (lf 3375473)) (node (node (lf 11476967587) (lf 112163072409676) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 1130496974353940492) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574827) (lf 855785094336987158) (lf 69826572574827) (lf 69826572574827)) (lf 100067638861878)))) (node (node (node (node (lf 1335431) (lf 100064618528822) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 116560312844372) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 1130514567077117972) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 122055857782806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647215) (lf 105565197107224) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 8486484158687564480566) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1130512369530224682) (lf 14295916691) (lf 14295916691)) (node (lf 137455329968348) (lf 999907981276201030) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117110136316053) (lf 12080873558) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 981896874993303628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 16443621486) (lf 50033349713947) (lf 50033349713947)) (lf 3195211)) (node (node (lf 990878240020267148) (lf 123158188621920) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778626117) (lf 1117012562812010586) (lf 6778626117) (lf 6778626117)) (node (lf 1603336999258325028) (lf 7231799293808627335180) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1080976069815566412) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 119858847891546) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 118757591285786) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 1026926278358106136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 1116992771602710582) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 16443113520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 7674728344649111994430) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 12886179926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 112158642618444) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 7010438362724686807048) (lf 14832804045) (lf 14832804045)) (lf 3178841)) (node (node (lf 14966579351) (lf 136350985551958) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 136347898544234) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 108861046964236) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1035911484024225803))) (node (node (node (lf 1122439) (lf 9060728918) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 126455917822054) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966972619) (lf 1130517866014703642) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 972878685991010346) (lf 2023543) (lf 2023543))) (node (node (lf 1712273) (lf 1116976278525362200) (lf 1712273) (lf 1712273)) (node (lf 12282405043) (lf 116561118478420) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 1130514569895690302) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 130854635290686) (lf 3227927) (lf 3227927))) (node (node (lf 10268893333) (lf 1117015863360159840) (lf 10268893333) (lf 10268893333)) (node (lf 8523341855) (lf 1080980466318524500) (lf 8523341855) (lf 8523341855)) (node (lf 122610177917086) (lf 936849886690279432) (lf 122610177917086) (lf 122610177917086)) (lf 3457381)) (node (node (lf 864778000343957648) (lf 136350985601144) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 5973352517) (lf 1130512367248523272) (lf 5973352517) (lf 5973352517)) (node (lf 1630363545429098538) (lf 107762072190996) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 126454307012619))) (node (node (node (lf 1663115) (lf 1117019159478976523) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 1116998272918945846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 1130534359360454692) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 891817192172601406) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7748434236364146507923) (lf 12081004700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 123158188245088) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288921) (lf 1130534361642156102) (lf 6510288921) (lf 6510288921)) (node (lf 3195179) (lf 7969930297422576746566) (lf 3195179) (lf 3195179))) (node (node (lf 6107127827) (lf 123157383315552) (lf 6107127827) (lf 6107127827)) (node (lf 1597507) (lf 125351439925334) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 7674737322161552801800) (lf 15101272273) (lf 15101272273)) (lf 3482023)) (node (node (lf 12013887651) (lf 123158188687456) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1103490769752735756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361578709332299202606) (lf 972878684648833046) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 12080300039))))))
set_option maxRecDepth 524288 in
private def p29207 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c0678fdca093031415c504780f2010404950458bee25a2821c0611fba410634b80410086067a7edc4551fb540fe226845119e540f60de87f318a240640308373017e0bf422c8235194e1bdc0d3903b8d6240e636980a084f301e40de82a704da0dcc13c830b04b140de1538c98a06706f43f9837305fa0af438086ab0d9e1bcc0508235206540d602d805d191140ce0be8c4ea06308cc817c1eb04e140b60f982329fb701e43498fdaa0570e0426783c4a05300a4138502583b2156a7eaccb51eea32ca7b5c0431ed53f2e2ed83810a3a0fd23f9c07b1f951fb6349855e8d67348415586b31fee40943f981a106de0dcc1968313048232bc0d0809b052a01d4031869317f61fb415a87010e061aac35786fd0d923f547a380df203a02fc7f7819308aa020c001803904d2176c60f4fd58d2a18944eb89dd8c22343a4ebc9d113ba275a3f9cd21204a1acc7fb8fd50556018c0d98feb06de0dcc1898241195e2fec3498007087e111c22987ed017e037c0ee855b1a151fb63f987ef0bf61fb24eec5fb13b9001e03a80c5000d409e7ba8cf8a04b1acc7fb8fd5055632641848fc0a047038c0758fe718a1408662d8f7518b9407e035800102750aee15d80a0a037020c15a90138d92402e3cb87029ed3115405f46b3a016091c0d986b296273da40504b0b96262c3c2fd8b0aa0231b7c3c286d29ed31b547b4813a8d670aac068900b00f240240318d2106e602fc1898ffd20210aee36b82bb0d661c12808c6950d26406c8089013203a3d1c22f862518ca068c6208c3f0c22176c0be8b98a03b407463081ab185540760d181a71889406e6579019087e001c064824917d9001e1478693056a3f1c380800700b201743558c2f187a1bf47ba82690bb630fa80cc07300ea314280ac0cd01922f8a805c2ab00f240240318d210d2a1934325827f201606cc1b983090626034405f8ffd201e03fc64c8c35195e315414a81a32029405e2fd8982a02b01cc21f80790c96192402c8fc7019a03246668bd50082115422b80971ece10b41ca501398a6068c618501198a2068c617500f80f206647df46dd8f2a1b727e2c06b01423f1435f500d899e04fa805c2ab04723f02804c1f904e1401e1ba830906d5401617e8ffaa0073dc415a500185163ffe02d8fc69f871a4c7e18fc71a223ef47e94ffd832a3fba7fdc2b51ee208c27fcc7950de53fde34a8281050a01f41538ff29feb0a147f9c1f704e13fc622f855e8e4306cc150837906dd1bae37587730e413fbe349807b03193ee6326864100c2018c18f8fb89fdb1aac35f806a9fd706cc7f4c37706dd3f9e0dc8fb09fcb03b40a34fe3827601ac36e87950d7d1b6e3cb86da9fc31e743c04fd580fa3f527efc0411fbb05840364fdb883e10027ecc0bd0abd3d8e03f8f628ed71e643b54fd78df6028435986d69f971a4c7e54fd5854e09b27e9cf471a393f46185837706d53f3e0f982309f9b157c68e4fcb81ea06427e4c1d100d93f1e15a80a10e023f163ca86ce9f871a4c06682b50e021aac36780a10882110c7dd4fc183660dca7dfc04901253ef6349844f08963eee67f8f751a113ee605980b506e51df605380a906e51ade35b877c9f6f033c0364fb58cc21af43524fb3843e3dca7d8c6931f5f01ec0c84fad88c6157a796c6611e593eae330868086db192432085d086d70db405c836a9f530abc30680bb06dd1c2e34a836705a6188c314845b0c191aee27e84711ef907f635d870a83f707ec0fe86548d17195c1a2868a8f3712ac39b86830d731ae43c846bd8d7a1e6a7d3c08908793e96331867e9f3f19747cf46bd8d7a1e1c3414fa38cee195c198868a9f4319bc1e184d29f3f0b7c17a4f9d83820dbc7cdc0bd0ab93e6632b868a8d13195c3444f978cc21a0a7cac73309553e4e33686a68e0f1e743834f918aca3e3e39887990ea13c162fc83c31e093e3609c83049f17195c1a2868c8e671e343994f8981f61952373c6b90dcd1d063ce87408d6b1ad438483048e73134c39782d78f3a1ce2163c2d7058e02fa7c3c67309d23e1609c84d49f07192431d8f369f030a941354f7f8d46184c3cd879d0eed3df633f8565091b1e2c3c68752890b1214055848c9ef7137c7bcc49109513dde00a802b07693dd603f845d071610127b9c65d066e0bca7b8c6f30f2a1c027b7c0ab017607827b6c3d91b090f2603283c89ed7017c06b816500d93da63b986e09ecf02c405b802e9ecb019422e83c89ec7117c2024f6180be037c7ab4f5f8c4218a41518467017d129607984a49ebb14ec21c468f8cea1a3a7adc0d7036205840f04f5981ae017c7abc17300d93d5629d843c83d3029405981e483c707a405381e29ea717bc34f46918cae1a427a8c0dd05b13d3e2be869e9e9b15bc34f4f4b97c214745f44f498cba087c2d74f3f80fe0e1479f455980ca0e0c1e545558ab202ec2aa4f47836a3d162bb84590ab53d0e02f845707953d0602f80db00d93cfe20d845507f93cf622b83c89e7708a410a802e9e73192c31e8f378a861a7a79ac6810b3a3cce3c4875b8f321d6a798c53b0d3d3cbe3298645036e06e418e4f2d8d021a943c38f2b8f3a1e6a794c66509de1a0a793c49d093e00ba792c1f9054a090a791c547092a1482790c4e508d63c7278fc4eb09fa2b8a549c4eb09fa2a4a597c46d08e22cba78ec3c307cd) (q (ReplayFast.packedGroup 6 0xabc7e08bb119260acc7dc864d0c820c7c130825b01ae0584022806c9fc319243208fdf8baa18327dfc45b017d324e1598007055e324c0d983730e17090438586069eb701646538c9f204606ac8064f578702003a649c36b04823ea228fc44f0896147a185c1bd06160dca621c0ef1fcd30ee05380ad1f7d2ec65d882af1fd52ec61598006970305c41bb80d703bd2ad63498ca11eea327a4e9c7850ded27166178c11179e1d660a9813a8d8703240628bc28d631e1436146ab80b6409228fcc8b1eea3222105c0590142404409f41c18d261d62003c6b31a421a4c660828f0416147c0e08c8b185a274c03f8f7500b2322422880071762320403a86ab06d60bf40d98feb017a10140158fe7189e068c07580a10da61ac436f813f0eb3133c2af8c8e8d570704359851f19163484660820b06ee001e3498f7519121144616805913a60a3c3268641063e0dac0d98279017a0a9c7f28c81000e01d45fa80a11fb61b3c64686ab0c221d620e0c20b1a42330435986930c9a19040e08fb9063e1df413c80af017a0a9c4e28f75080a006401583851fce2ad461e8c3b07ae0f545e48f5718852ad680c86931eea016c1478c99199231540f984510b6e068c11980070dee2fec3588fdb0da633344ebc0cd014127160e0851f1995070628f8d2119821acc34a86490c82070431185d11a0e1a4c7ba89cf138a3fdc10b8fdb13ba296a0e0c1c10a3e082c3598d210d2a192432086230ba21a5455a8b81176209fc4eb85f513892ec603f8693054e09c4016840501763fa25c0c6951fba27147ef827e956b1a4c5d849d58192031480a8fdb178507061058c490d66324c3598d211982147c55a836b05fa082c0e0805900ea0a3c0f989d483833d6c7f08d210d2619243208f750bb207041538c81193e16dc58441c18d263dd403f836f01760704202802d04e22e046404f5b8d2630fc617807f054e09c41b7802d0176101255ac20b0d663d6c55a8f5b0a3e082c3598d210d2619243208fe11eea17648198fdf190140de05d8372a06719343208377063e40dc3498f7500fe0dcc05d81c1080a00b41388b81993e329c2db84cf17013f867ef8ca09eb7147c1bb8ccb0d660ddc6908cc1190a1a4c7ba828f199216dc652451f8a3e0ddc7ad8fe103e634842ed805b00ee3304147836b05fa27564ea8fcea017157c6534fe19956082c3598fde956b3f7c61746ff8dfe402c15c451f841630d4359820b04f202f40d986410c9a0c7c1b5851f034606ac3498c551fc2334a28fc6b3041609e415381b31eb63484226807719821a4c64c85db000e2fec7fe8c550a3e3d1c669851d200203245ea80411ec233442658b6e8a3f3484359820b04f20a9c64c85db1eb6113403b8cc1051e1a543128ccd019a184428f4aaf95722ad42fc8aaea04b00cc0354fe58d26068c0d58c4f191e3f868128fee9fbf0a9c13cc64d0c8206cc7f5831f06e5082e359820b04f13f7664585b719e509e613c8f5a9fa31e5c3644f5b8d66324a4e9c0cd018a32347ed8bf4856f3f6c312427984f20adc34989d317633dd468349d39a42273e2db8cfc8a3f016c3498b990a3e1aac3acc70105790ade0de87f318ca1acc15b8c928b6b1a4c0668f47191916ce8218f5a856f34844e781bd0fe6406413c82b71981147e367817d01410d567958758856f16cc2da81f30bb60a3c34a869304d21bf43558701056e17e44ec8b9b04fe086c28f8355040a2ec42ce86351fc21d624e7c1bd0fe6406413c8d2119821acc3498c8118a216dc64f8f750d5e274c6508ca7034e273a025c04b0125273e226900084f306f43f98d2119820a3c359869304f23dd435789cf041632046538c511942114c03b89d300b606f43578ca7034e3f1a4e9c061018203240628bcf1fbe2fda105c1bd00fa0a9c136827106e6082c185825a939f06f413c86af0fe63484660828f0d66273c2ed8ca5189e274c6474ca580ea016c0f9902d13ab09a437a87970dfd274e69086b3198209e44e785db0d261924320851d0ba22e4a4e7c075037a1abc3498f750fe6018462e8c8b1a06069c2299001018203240628be11fbe300a4ddc04100d9219e02d902c8d5f118c3f6427990ce09e403a86b3206a06f43f98d2119820a3c4dd8c4f03e640b437986f50d561abc38086ff04d2176c62e8fdb18be033430882b893770d4413c4867837a330469086931376219c223845308a233d47a38cf89377018406080c9018a2f0c0b0806d002a0522433cff704f201d435990350c8219242ec8d21198226ec054886693773fdc13c86b30c8219242ec8cc11a421a544dd8625138b273c4ea85f713ad26ee7e88075206a1a4c32086391e8e27144ea88671fca1a344e989bb0a9a13ac6894867851e1a4c4e289cf13aa17dc81942798d6640d432086490bb206f43f98d2119820a3c3498fdd04f232046288c9f179e1144064904d07b60f741eb8ca3194a327479f8ca101be3d1c7f2903d194e14744334fe5837a1fcc030869702c615fc0f381e106ce3f940cf504f8d9e1e54363504da09a3f743598279179e327c03c83db07ae328c64e80d5085a013404b504d99823f743598279179e03246908c9f08a2320481a828f1fee01e41ed83dd07ae328c6528c9d01aa10b481e80bd209715fc243427980fa0a9c13682791fed3f760308cab00fa0a9c13682711fee) (ReplayFast.packedGroup 6 0x6840d881b5185e329c26786a10a3a154a004c293001142160259059017602b434984010836421464ec3d7193942160d783d706a63162840d07f08a2113c0da8d1ca0ff114c05d80b90c121874815c3db1a1d31262028ca08e2b06d40d98ce488a733040d7804b20b240640d080bb017202b402b869308a618342d885cb20fe0a340d881b52102028436987850e2a421468d8c492056133c68383c506fe1012842c1af0096416462d908386a6327a840ccfd089e346a83fc1b319d13ef61a88c9a88a7012c82c86b31f863ef483f844d08a541fe0d7804b20b240643598fc3034241ee02b8fc69f7b06bc02590592032068402b81b51a3a3ef47e344538d26114c22881b50e2141be7ba8d02a07f133c1055027a07e33fc2248d08a04333940df8c36a0131b3c0504fd79fb6337a7e1d073051a326a025c1b1009531b680c8c5103e61c3a635c6930896113c8104c2b8d26112c2278cdf1eea33725f8c2cd04d92a0654082990536321a540cc95052e33aa388d0271a051b8e2e883ce8a9f1a4c64d8ca10d4214745cb43658b6e40b2025c1b5009606bc0d080b9015a015c6158c2d188a01cc1b2906f0a9e30bc138802d0dc6312c14c87110e1e03240618bf118611c4605d80b30b6216dc1e58c3c8dc7012c0d78c2b036a311405680bb0172153c6178c2d04da41bc1b280730342015c30686090b621b8c387828b059a30c2387cfd704651b8e06480cb18621874620454f809606bc1a88c2a86cb02e405681eb03e609c4617404b8c9a190409a907b20fe0d6419190850e22153c06181b506023f0c0758301052e02ec05c80ad00ae0d4c09f8235046216c40f581ed0c1a09c46368c6b195a2fdc350804b038a2a0209fc1a10d261bec37b874d0f0a1b8c387813f06ca152c2a68af7039a2a722a7c301210a03ac03982970342015c0da8fc3210607b411886fb0dee1d343c286d70dc61c3c050813f0a9e0d927e1d00919791c4683d907f0602421414b80570192420438881b51a3a01cc14b8fc3210f0d4c6534fc3834202ec05c80ad0d2609c401684051f8e1134681471180ae0a5c18080c92102421403981a11f861a842298710a10302ec05c860d0c1216c43079081046942160d78c64a10702e41a98c6d21060dec57b8a810a9224c40e38a74a10732641398c6ea0ff41fc67450819ee20af23c1c7990f0618d283fc135017209e2804c073052e02e4056805706a6329c138906503d6301c11880c30062020c80486faa0f706d4647851f017204d413c8c870c9a190419181af189e01cc0d080bb015a015c349907b192a1824307907f190209c4136802d080a322c28e8af7059e320c064828d05752bde3498a7306b62bda83fc0b9026a09e464381af06a6313a83dc0b9026a09e464381af189e41ec83ec353190141ee0da8c8f017204d413c8c870d420a6c28f81af189e01cc0d080bb015a015c3498271005a1014645851d15ee32141bd8c8301923f1a83cc057006a01aa83bccad04e631fa83ac0571f8941ce149828919613fb602b8feca03f02ec05c8449089a33e468e900f8b9618327f1c03100662fd48078c0e8a3f1a4c28f4009853632b2001c0570d8a1d3437d82310012000c7f146c580ae1b14371901ea0e3114c7de471181420d9436a87730e213fb67f686ce97e341945f8506f8d26112c2278c3f1eea30f2812ccb1060230c27f9c2a1204931b66368c9700fa3fca836d06b18cd09ce0fb8272a0d70d4c656506983ee0a02833c29d1901419603c827504d9418e82780a0a0c31b44050505f8546188282ecc9720b70d4c658505980fa0a92139c07d04e609ba82bc15318291ac635886ca8a4712542a38522a0ab06e4150836ea0a71a54142828320a30a74138470d8f321c32804c74d0d99012e03c80d304f6012a7f4c72118a50a960fc82a504e13c6e30e86088f37124c27d879a8d731ae439b4c71891a159a550c37506d51d0e3cc87428f171e343c549d998ae1fcc61b4993986a1fbe3f98c548e631cf43ab87a48dfb1e64398418d93b23fa40c68c6485731a5405f860901aa18a20c6c7ef031a1fcc61b805919621a4c0d781911ffa00a401580ef17fa305c03880c50072020c36486c70f2e1e5436887030dfa264c13880bd050e0aa420282b919d6337c308844d19c202847a381ab19c9264e5fe80711962326c144826903e607bc6438c71048e33120c6c7f30fde1a4c32486410d2a40244c9904306fa0cdc0d78191031a3ff401481d905020a141388247017a0aa42e8855b0c462994349835b15422a9455785491e3540263f7864d0c821a54191831d047a4024123832d04fe2692826c32d06f91fbe34a807d00f20a043f7503d83660dba7f4cfe913b31c84632864d0c821fcc81e824b064633a482182c9132727641ad8992a08729ec1ad8b10a07b1fcc3268641063a410c16489d9207a264a821c64d0c820c7453d8b11207b0d6c6624fe9a01a3fa47f58c549fd340340dc870b1fd232ba819c66b0a961a9a812c1b906e5408e0d78ffc8fe706dc3f9500f80f61a4c807501580f61a4c018803317fa305c807c0ef032e063a806c2af1fef0a84003470b83721fcc32686410566001c1578fe906e60dbc385831e9fcf03448074fe598a2176c62e4f4b9e962f2a4d7c69313b2271c4e089af099e0fb46794c938c5218225d8c2b3000e))) (q (q (ReplayFast.packedGroup 6 0x15c02586930b6e157c05e827103d61c3a14cc05705313d1602586931e8a3f6e7d68c9e9e8b012c34983db1e8a328a68cc01b06ca34627adc6af204d346602586931a323eb467f4d1980961a4c1ee83db1a32344422c85730ab53d5e36987850dee1b3c3ca86bf195a01f41528c9506b22a04025805720ee0a740f6907904e208c40a8801f00520bf418081471895336e180800298930efc2248443194204d46804b6f851a0a5c64149698d2a0aa4304817d0c511c5602b8c89193e01f4154903086cb1a4c025836488a71a4c1b2c4670abd0a662db870e8037006c68d4295853a419200dc01b05320d941a982950186032c84d8714852b0a6400d8c4906ca0d4c690829500fe41c40d3807300ae1a4c05086cf0f2a1b1c4b486b320420f6c67084530e2925a614c8c4906ca0d4c025829f061625a43498f7507b63d5a4b4cce1200e3332229c455212225b21b2c01b18920a641b2835300fe1a4c05e8405070a3fdc229902086cb31244b483650192030c06587150e423f6a1b2c299003625a43498c491eea2dbc66d907100e6069c690829500ae028436987850dee0d940038c8699b7001c66e4b6f803641c403981a7053225a4690829500ae028436987850dee1a4c6248f7500960c2c66d8b6e9eaf1c8466e4cdb8d263dd402583db193333741b7837519912dbe5b78cf4861701fc349830a96df0a540258057191a33840f985b706e60bf411b496986a60a624b2c38501a610f2185c45501c23d5c202429980360d3c14c90592136326a14cc34f189201fc349830b053202f4153840521324082229c3d719b50a66185801b1a423124025845312ca2a04147829906de320c1ba8c8492cb1a4c03f8271005a100c203840508aa09b43208f750c92176483881a700e6015c34a80a10d9e1e54363872d12da427c2129065012218944b4854912ca259c23a8c8d0b6e33d24b2c5f70bf22592185c34f0d2631247ba801b20e2069c0398057195a320464d829916de114c81d830a96df312403f8693017a10141c28b6e86171b7c025837305fa3d6c617830b19313f6e5fc8fdb197125a634b869512d210f2229c07f0096030406480c30196114c138801f017e115465c9065180925b6018808692d30244312897112da17d44b4509f980a0f6c600509d81be02fa84dc7210d653dc603f84610d261014010817f82fe1822669c605193b183c15d4c7b857a3dc47e74bf98192030c5fc4b6f8a3a327455a428787b633820bec07d04e2007c0be417f8d2601fc847840082fb1a5403e826d04e202fc0fb909a803705f40bf8287003602d41578c7b19c9006e00d8ce51fd6334a15cc60f0579006e1a98c7b194e007c00d8270850f05f4039805716de0ae4234909d050e0abc38a8c2b018600c48318082a13b0ae422d804b0d261824624807f080210142408f57804202fa624c51d1a0d0ae65b786970d261a54624807f08c210042028385087a020415c82af0e2a0f6c81042b98d2a312403f869308c2100434b8405070a10f4010804b017e034c15c4c4996de147466f82af1fd6332a5b7c51d0d260d4c5b7801f0036008405a80b704e2312263dc07300961a541a98ca700fa0a94154826d212a09c46478d0303d607dc14b8c7b006a3d5c685845b21393d5e02b80cb08821c3c05085b10da218343cb84650d5a3d5c67c508f890202fa80fc0d1017d2dbe28e817d00e6012c34a8353203e2dbc03e82a5055209b413881eb03ee4254679908f08ae427630480bf0c3a426e06a8284a12b01f41548271005a1a4c2308404a11f015c6798d01191611940658445052e4216306907f8b621c3a80fc3530a3a05f4039804b00ae1a4c1df844f203e11a406f845b026a3284229807f0802030c01880bf080e02141439062a03f147402586970d261a5480f807f08c210042028385087a03441ed80bf0552328a80fc3db1a0104d622d86490c8201f415282a91fbd012e05c80bb035e04d406480c30196012c6298bf318be3f6c78d908ea0330d4c672404b8366012c7ebc35319d1012e0258ceba0b232aa61bcd1d099e312a38acce519c22ff428e8fd688a7329c5fb8ca30a3a3f6c65041a18196343a09ac04b035e02ec05c8693026a068462d8f75201e423a0d0c13508a606bc02590592032068405d80b900ae41fc0d881b3036a33ac80f80a10da21e5c3748181186e1c52840cc9f06a6337261bc18101d60d4c61b507f826a012c82c81b3036a40841a98b6e99d741fc149829519ba403c675507fa0b2326c64f900f00113f2e0048fcaa03f02ec05c869320fe41c467c901f20dd41fe304900f0c3a33e42228cf49f771a4c7dd50218d2633746728f750a3a337a5b7cab50a3a329a09ac13521291c560758c2e826b04d4842907f0096416434981b30e2a326c675909b186e133c66f85db0a3a2dba7e5cc9b052a33aa09ad085210241fc0d7804b20b240640d08057026a06f48108c9b19d60a5405086d10f2e1c7c84d8fcb19bd426e84280bb015a1a4c202909987ae0e1466d5085a10a4254025905906a6425e1ed8ca2a12b41fc0d780bb015a1a4c847840521270f5c1c28c58a123101c200508982a604f2842d07f210a423c1a99088a11f012c82c81af211b06347f28c66a117176c1fa5089a10a06bc0259059203242040d0805720fe002405086d50ee61d2c6568c511942) (ReplayFast.packedGroup 6 0x33fc3ba8cc899ff1c5467c905900360f6c23480050d2a189414d906b173133e62ff804b0d263c6c67c45ff853611a400286950e2a18941ed801b0bfe41641a78b998d26348466e8c9b0c223dd45cc45ff853611a400286950e2a18941ed801b0bfe118c2a98cf98e2a0a6c540807300ae348430882ba98f301cc83d47758d2618443508b9c8bff19243208cff0bb241ba14dc469000a1a5438a862507b6006c3498cb11966330c82e8cf91a3232f43508c79034a01cc02b829b01421b5c3a687750daa1dcc3a5801b0d42154423885fe99f3001403e82a519060a6c0d2801b00e6015c34980bd08c609c465e81eb0d421c3c63ccb9b0bea2e7238ac3db08d200140258715055e0dcc67c9031061231e267cc005193a31a4039846708ca322467c81a720013276659846518d11c561ed8469000a1c5482c903108ca420238ac46907b641fc02586930e2a3c6c1ed846920fe1c5400280730096015c64e8c8712d20a2c64d81f319a7401c6694c9d88d2001434a86291939420e0258968993b0d4c1ed846920fe1c5430482a919551c560398057017a119c23285531912337414b80a10da61e1437b87150b62327430347159912015c8168714a0ff0014039804b0d2a32c465981a508ca25a48078c9719062dbc0f990070c521812837c6111729419e1df86410c9217643498cb11906330c65e86a10b6e2e5a818c69520612e6666f85db173140be65e84cf18612e563498b9d173217ec5ca50218d5e1b8a7fbcfbd1a22115c67f4fdf9946115c64f4fbd88b6119467a4f4588ce116c6854f1b8abe154a664c55f210d20de2058836800b1c840024c7988ca3322002c00515eb41641a78fbc8aa706940d38ce4800b1c84002400b85463c6a002cce9000a006c0258693001610fc2af85528dc71a4c7fb4553887e1a4c2a990711a3a1144226906f2145154e21f86931fb20a8c3048f750c3a342c2258d008017002c0028d1900361a4c3248641016202f422c846308ce117c63a9085191a34042ec85b717262e5c2ed85f71e8a2bd45ca82cf04d9002e0d28005003601cc02586930016154c3718c8f191a325435080e110d621b405f835320cd1b8e0d2807300ae00140058553150202843718c789803342c65380e118011b8e0328073034a154c32486410dc531e600d804b0d26192432085d92146426c2db886317262e5c1a986a10bee329c8508b948aa7012c7ec82a30c12019430e908b191a328c14b81f31fbd002e0d2800500e6015c05880bd00162a0405086cf0f2a1bbc2a98bf108ae0d4c6518c0504e609c40188c7903d6081a2a9c1a500e6015c05086d50ee61d2c00d86930c9219041df85d92042323c64a86a10aa60f0c5cb5021834a01cc02b80a10da61e1437b80bd0162006c34990210b6e2e5c1a9835b0d42329c8178236a0430694039805721360282005c00508b6343a002c0050016012c349855f08c61c7e1ed8cdc8e271c4c3cb871e800b002c0258005087e110c223844120423eea002c00b00961a4c002855e980301f414e80be87e701fc20040058016119c5408073034a015c05086d10f2e1c7c36787950d8e117c231801b07b63f6c679908307e60fc42ed80051801002e1ed800d001633a2006c693088a1104388400b80160f6c00d804b0d26427c54090a300ca00346478c950d4221b41a98c811eaf0a74594c0dd017d00363498f7500e6069402b80a1001a0d4c36a87730e961b443cb871f034a006c0398b291ead00360328073034a015c1bf800d20fe0f2a851c6930c92190467c8cff0bb21a845cb8b9b10d617d41a98b9d193e428614e908aa13f012c7ec82a30c12019484583531955422e03e826d05a202fa603c0dd03c1002e1ed801b00e6015c349843f069e339466e81a71eea119466f8a811a42028436887970dd21c7c603800b0301301e84583f11936102c14a8bfc965311a434b86930d2a301c350855108d60fc45948ab5052a10e2603cd03194e0fc414a840b180d426e1a98f568aa71a842a94bf1817a02c400d86930c92190467c8cff0bb21a845cd8b9706a617d464f8bf11739300664f8295010e3002841c40b18020a548414bf599020a545fa509997fa0a5464d50978d263d1a649c0a1202204f2634c695055e324a00dc01b0d26012c634855ea1231a4c7a38ce09f731a4c666c07f080932667dc80be98d331a400d846308ce333466e8007009602f4634801b08c63264666cc690036119c22c83db19c2001c02580bd18d2006c22c83db19c20dbc1ba8ccca10b11642318cf498d3006c63480c30196032483b835320c941e6031829f017d41de3498f47197141963498f47180b301414a8ca2a07732b414a8c0a9fb319243208fd8a0630ab4649500f855a403a810c6490c820a8c30686af0ba9401e02b907e9fbf015c8424fdb88c6119c67f4c6986a631a27ecc2a31fbd31d622c84671a2131a600d8c7518d13d6e34983eb156a110c7a38ca298eb1a4c0258ff098d3006c02583651eb6006c025869318d241647ed8c751a33012c3f64c75a0b2116484b4c699a32006c7a28c6900360694039829b00ae028402586931fb231d27fbcf4719e931d603e804b0d2609c40f581f71f5a1b3c3ca86ef200e31d2634c29b034a01cc02b80a100961a4c7fb8fd900fa1b3c3ca86ef04e207ac0fb8c69200f00d41034ff780fa)) (q (ReplayFast.packedGroup 6 0x2f4002804b052a0c2c6888c5f191a342c2db87f30d423104152c4cf17050a56002801b001a2a0405e80b1031a012c349864d0c820a543f98191064600a407180ef04e2210c061829906da176c7fe8c028533190432483bf0bb2329c16382b8852b10fc05e80b1000a06346338c4f18ba3f9403b829504e22fcc0f580c3053109ce05e80b701620034002804b0d26192432083db054a006c5899059001209cc3f98191005221ac5948f750b9d2ca682c8005031a32ac69085db1a0d2c4e00283db054a006c0068a8116250a9605e80b1000a06340258fdb0d5e117c15285db19e52c4e065843f017a02c402580570d2609cc3f981910052038c077827110860fac7ba8ab5191230f460e80750602054c5894843887e00140c68057108601d405086d30f0a1b7c4e285db191630fc38f8c1e938b015c6258c290e3e3252421c43f017a02c402b80670536320461780770602028480889c484e7032c21f8005031a015c3498c5b18ce3dd47f28c5d04e60a5403b8c4d17e6028401a840b209e021a41bc1a9189630fc3acc5db185d1c7e180875886db3ff460542c7995a16dc64042b9995a320461786a106022aca006c00500961a4c151800b0e3e002c151800500961a4c1b6884306da0ae40058005009620dc5ba8b291fb20b1c357800c96530a8c5948608858f0a8c1b686090c1a16c415c800b0342001402580570c9a19047ec80650d5e422c163801b15ee0c8c3f98c4f052e31b25bac2a30c120efc5948fd8906f1a5c349869500f601e403f8bf3087220dc62e4b2980960b5483c436d8572002c0d0800500961a4c058843f08c2119c00d836d07b6317c7a28d010fe6064403b8c4101c6133c5ba835d16510db600284670036119421f80b1001606841518057054a01d414980a10d9e1e5435f836c96530d6c1054af5899e4222435c64d0c82090c125831c90c70a5c64042b980160a8c002804b0d260ae438fcc5719c201ec0c8801d1652119438f42b980160684151800500961a4c43182b91087317c1b2c07b0322007459442b980160684431800500960f6c15c900f18b601ec1b242b98546002c0d088630c1a16c415c829304ca00140c680570d2e1a4c34a8fd91eea21ac03d8079189e317421c844107da210c1af8c6c90d7002c0d088631fb20194151804b1651218e00284670036119421f80b105720a4c03a800b0096015c34980a10d9e1b4c3ca87850d7e1b7c1b683db18be3d143f981911882038c07786f3899e4224610436d800a012c02b869318b61fcc0c88c3d01de30741a8c03302a601aa15cc00b0546001402582b920b2328c628807b06a20d9606e907886a30014628807b08ca0f6c152400b88b6002a09ac00500961a4c62b8c9b00f604d215cc2a300960ae47ec860900ca422c65542b9854602c4232902b054b0014025869318b604d464f429b800a012c3498c5d194204d68148190803706a40d68c450fe63182002c04b000a030406480cb003604d45fc8cb900f2001c0bec2af08b63fac64c41358e42006e1a8801a813f321c69086930c9219042ec8cdd0b6e2e4a00dc01b000a032406180cb013e04d4349817d17f241dc6588cc3192e01e465e82a50d42419c4358cb308ae0f3c00280c902fa027c5fc8079192e0a941b6417d800a030c84c8ceb000a030c5fa80cb20ca027c81d804b0036030434986490c8205f414d90a300ca30043508b9b10da02fc1628b9d0bea17445cb429b8d26192432083bf0b6e17644318b970d4230020bec01b000a032406180cb013e04d434986490c82115c2ec8bf10b6e2e5c3508d1a826b32e467083531809027e04f845b00160014064804b0196416c0be409f834200160028365000e0d9409a843f0536001402582af06e6183430482fd0c1e0ae43798f710482027c84b8af51732147c6474b9980ae31ea57accb5089632f2379c005026a0d9421f8c6885730abc21f804b02fa1bcc15c8f711942112c84b8ca686cb04d421f804b0d260d9461586e38abe33921b2c353026a0a6c025836520e21b8c38a8451089a4084388c6930e211c563498fd28dc704d4838829b0d2634446858451089a1b8c7ba8d0086cb04d4002804b0de61c5455a844b06ca329a38ac44f18923d6c65346f3887e25a20beccb9192e0aa40be4135800a04d437980068573328c15382b88de704d438a829b000a012c157837315ea0a243798b9908b618341208135055e001414d804b06e61c5457a82890de62e6422d86090c1e01cc02b9097191e069c15d4b9985fa01cc6468313206231047de8f4501d6068c81f46f38e2a2bd4144804b026a0abc1b982fd053601cc02b8fcf0df61bcc3a687950dae1c0405082bd034e183c7a2860895eb012c09a82af0e2a0a6c00282b908b62e6465542b980960dcc17e8057194601f41528271191a07ac1458ffa826b2bd414d813505722a0463c8714826b3f5c14d82b9026a3ef4002908319550ae60d290910aa504d609a8cc9000a41cc38a807300ae028415c8353190d0ae636987850dee1b3c3ca870108b6015c81685b105721812664c29b1a1d04d61df8cc9026a32aa664c715053632346708297034a31e25ccc2a702f91c560028cc085370a6c2218447088200341b28fba8bff1a4c7ea429b800a1c540038469000a1a5438a862507b6006c0258693053617fc67c90591732) (ReplayFast.packedGroup 6 0xf6c62086f31a150ae61ed8cb8838300143f981c082ff018c23082ad02fe40c2001c693001200140258003050f3fc400d4003801a2dbc34980091eea01fc1f5800500960a1c2ff8c5b191203243f9819101de000a143c00903421a4c03f804b0c9a190413987f303220c8c015840507b6115422f8c41191a344468583010d42133c54d4273800a07060e090931f710706002845507b6317a0d0c6931eea001402584611f7200ac1c28fb118b20f5c62d4009800a06340d081c120b20a543f988370342070482c82950d2601ec025819101de003418587f30012015c1398c3f183e3284019815300ea3fb4050843f20e2157c68142738342070482c82950d2601ec025819101de003418587f30012015c03b8273014210fc225844d1f9909ce002818d20b20a9402b86cf0f2a1afc13985db06a23042139c6cf0f2a1afc02b8351185107060e081a1001a00140258693150209cc3f982870352006c7d68c3c850f00340d081c1150209cc349807b00960644077830b0fe610040d08a81001a070413982870896113422087151a210a1e03b869300f6012c0c880ef01c60c2c3f9805701421b4c3c286df050e01dc83d428780ae30c4609871f190509ce002804b18ce314c62e8c5b00ee113413986af003509ce064907a838306840068005031a070482c82950fe60c2c41b8009050e1a4c02582730abd0a1e14a869300f6012c0c880ef01c61fcc1df9027000a063402b828700ee028436987850dbe0a9415c85db186e422461442b980ae304457a8ca6854b1d64625428780ae328461f8c1f1a0601d40a984cf1925070600281c1003609cc1b241c1801a068454082a50d2601ec025819101de038c01487f306160a1c2af81a115020034152807b0fe60c2c349804b032200a407180ef050e0efc813805706da028436987850dbe07040d0800d15020a943f9836d0d2601ec025819101c60c2c1df902720f60ae21b6c641077e19242ec80771a1230fc6818fdd099e216215cccb5204a30c4817807704150a1e05e8271108509ce1ed82b883430034002804b034209cc143806320620ab48078c5b00f64272143c1a106ca068402586930abe00340d0828700f61fcc025830b0d26064400e80ef0df20aa45b7805706da32047f18c2d181e323c03a81530a3e3f121b6c00d034209cc143807b0fe6012c18586930322007407786f9055200ac5b786f700060f2c1b681f300ea015c2d89007205a112c37d8c4518461d3418081530d891be602586950c1202fc06f8628800730f40018c1c8def30440018c2e850f2dbc002804b0d263174627855f000a012c4b48c5103e601dc62980c900ae006c6308c6b19a509ce0d0800d00961a4c152807b032200741399031055a4272139c1a1054a1fcc1b2800d06161a4c03d804b032203bc5b7827305520a1c200cc8b06db30fc60f80038602054c0014365800a012c349855f00350c2e0258ffd17f10a1e1c0844900ee2dbc349807b0096064407780e30fe6015c05086cf0da21b4c3ca87970f0a1afc35686df0dee0a1c18581c1985a303c0e0908886171a4c03d804b032203bc07187f300ae07cc0078033181a0c047e742878d2601ec025819101de1fcc6088c2f050e3202152c00518c909ce1df8fe083430034002804b00ae1a4c05880bd087e116c23384650342006c13987f3032200a4077827105320a946798c3d183a01dc01981531f890a9622d902a853341cc7e18c96850f054c3554273800a08de22d846518be0f6c62d400d800a06340258693001a08dc62b8d2100f6064401582730bb6337c7ba840519ba11541434273846e04d414e8c9a846f003402586970d261a54139823720b20a7c1b2830b052a11a403f8401080a259483c423784e600140258693053208dc03f8f75080a316c0158190846f0a640068a8104e6012c349864d0c820a943f983650646157c14e869300f6012c0c880ef01c61fcc002818d00ae006c1b68881156a1c446458c3f183e07cc350830102a604ec37089970ee60b0437c8abd0bea08da440c69300f6012c0c880ef01c61fcc002818d00ae01dc22685db190230446178153060204ec37087730daa0284061886b9ffa2fda1b6c00500361a4c03d804b032203bc07187f300ae32b468e89c500ea41c437087730daa0db405042a5800a012c62d829500ca01f47ab429984e6012c349855f04e600140258693053201fc202802b070a3ec41eb8c58853319040068649077e17645408273000a0634025864d204e0f6c43587f306ca0c8c14e829900ea22042ed8fdd1a0630fc35082a491031a4c03d804b0322038c3f980050036312c61b8c950602082c1b6c0c306d921ae3208649077e1764002804b18be319c6278c61052a038435085b700fa0a7444080be86cb1a4c1b24295800a4232139c005031a012c34980bd04e60a5482c886b1fee3f7c2ed8b7519e6115c680486b817a02dc006905906161fcc34980b100960644014886b0c9219041df85ce861700140c6804b18be319c1858fe4852b001413982b9003602f4058800d031a012c3498a81052a3fdc58987f3032200a407180ef04e23f7c2ed8b2916eb3dd41858cf49653210c0d0845719e52c4e62f845718b50ae605e80b1000a0634025869308b231d422f8c5f1a0206442ed802904e2328a14ac641001a19241df85d904e6)))) (q (q (q (ReplayFast.packedGroup 6 0x32042ed8c94813b0fb4536404b86023212006c05900b630b2000c003000200345e5824f18a900360008003001a0d4c6758000801b2f5c1278cc4800331940008ce8800b011c7a0400180e6001434981a516de00040068f470096322c65a8d091a02016c22380cd0c22028436787950e020af465a404b800a0004349800d1e8e1a54312804b036a027466086490c8217444ee8b0a813b33640018bef01ae017c0b881df208201b2025c6950d263d1c31281b516de069403986490c820df40258cc10ba2277404e85b5191a0af4382874d0dae08cc11b409d836a0cb404e8bb90d5e273a04ec35b156217ec557404b8d263d1c6618d110882033411a400d9a0e00340008005013a2dbc0d28073000619343208bef192a347402f805b0a3a082c57b817104aa0bf41918c7f036207b411886fb0e9a1bb40c080e302910036683800506fa0004006804b013b192432086950c46174404e8d1a826b03147e3409d8d2614743508b95173617d45cb404b80962dbc0d2807300062fbc68e817120e202746058041000609cc5f7409d818a08d2025c07d00062f4406b817104aa012c00b804120a609ba025c00303822f42006c04b001a41f2025c00506fa000432686410d2a029c0d881c5064609e409a825504fe411a006c005000241b422682b10c9a1904025807901a20a1c191813500be07ac05f8457013a0032143c44d0096034403c8001000a0ac403080bf06a600360018bcf001a115c0f5404b80b60014143800116de0694039800304f20d4c5fb8bcf001a031406b81eb08ae012c050428786a6325a11acfff192908ce3579034827f016c11940eb80fa1a547fa826c8003001434a800100fa0aa41368271003e07dc14280d1027e1a54002800100fa0aa4138802d003e192432080bb0c1a03ac304413f817e026e232845b0c92190434a8629013503ae3148f3d0ba9000600080bb01721834002864d0c8206c41918353036a06c42d88b6f1902329c617805b01d60c0409f823484f300141a986950502193432083230d2632046538c2f0a3a0c044c8400180020d4c650427381ae070602f806c800300140e0835301be1a4c7a38b6f034a000c5e78c971902329c02f805b089614741058171137601cc5fb80c501421b3c36887950f2e1b1c37480c500e606040008082838300140e0845303d508de22089d683d707ac1a9804101ae017c653851d041605c403641eb8d2e1a5421c835303d5082e326864106360df457b41eb8d2a0a043498bf7194e328c28e840b135907060018353179d04d60018693179a2f245f78f4b17d20c0409a400d801a329a002c1c1000600120e0c34f19d106860708457017d05860b0814682ff133c063820a810f418c043409f813e2f5a09ac6a11545027e12b8cc4813b406428e8353013e176c690409b8baa181a025c6930daa1dcc3a5900b00062f3c6508cad089a314464d86a10a3a15442b085b2801b32b43248641193e1764163854e801300241498291190d00264318c9a800b2f2c12b8c548007000c390813500060024385800500060a1c359804b001201ec15580631fde0dbc1b981d5017e119c189800d186206ac65e40098006001402582ab06e60c4c82c800d0d26407414a872104e500160d080050012000c00380030fe60abc13c40058012003404d809d000600140258057189e314c0bf807d054e09c41b981eb200905fe002800d01360274001804b052a3144157837305fa2e6430782370c110036001804b001a0704143817f0d65070600681a1801204d600181a1000d0036001800d026a1c84185400d8006003402582ab06de41640e0829b00f63fbc14386b303aa05f438580030572327214dc003000a31441448fe88383000c006804b05560dbc03180570d26070403d8fef0322310c07181d5017e10fc15080a100ea01dc14d42a18006012c155837306120bf402b86d30f0a1b7c150905702750a86001804b05560dcc184800513250a1e39080028383000c006804b05560dcc184800518a90036001864d0c82003409a87f3061641547f98375063d04d60648003000a3fa2006c003001a40343f9827900050036004800518a63174627800d08961104630909718bd00360028c5d00ee4002004c003000a012c326864105420dbc1b983750fde0c7a001c0050096015c349800d0006315c4ec807b0fe6064418580290056038c077800919be3dd42028cdd017a10fc230845508be04d41388fcb19ca01d40d5835101410026002800313b2315c349807b009606440778c1702a600341859015031a01dc0048c8720b2326c14c85db1a42070483a81ab19ca09ce2338f472061070621f8449201e3372004c077000a000c4ec8c570d2601ec025819101de305c0a9800d0616405435586c10f2e1b2400481ab19ca42447fe8bfd08160212004c00d000632c400289d918ae1a4c03d804b032203bc60b815306161aac35f87950d9e0a2c03b8057014210fc22586e280070034002804b0d2600240019059053205fc14386931eea01fc1f580050096015c34a81c11f7617fc62d8ab50192064403a802b080a100c21f845508be101c0508cf50c4a1c4436786110eea1a843ca8b890e5a151c23a41c18d2601fc0258057038209cc0c8830b0056038c0778405087e115422f8351014201d4038886a86a3015c36987850dbe) (ReplayFast.packedGroup 6 0x164c2c8802e93bb13cc254839713b310f4234856a93af21ac43c49cf83b220ca4e2c07700ea17824ddc52710c926e60eb81c7017d26be440869e935b049417c4997823213024c9c21f05e5264603b807108da10524b6c07300ee14c429c896990ca25963ce884a910317a43f547f380ee01c43f9486b90f61fbe03b80750fdd218e2f787ea90871e2c3b6483785920df23f9c46f08291fbe2c385e286af0b741ad83568f3b124c293479980f2407a3cbc535098d1e5602680948f1b0fcc66683851ea9010602080948f0b17bc21d426983de09a23c0c1b303cd1dfe0de81488eeb15e434f45c788b215722e0c5c10b8e19523b9c53f0edf196c34f47698a821a7a3b3c1b303bd1d961c7838d0ca91d8e29d84328df31be41da475f833a1a7a3aec2df05e51d6635f84450d851d5e1c1852c8eab15dc0f3474d880e021230fc61f0d3d1d2e061803100d51d2605e84868e7b037424384890c3e3d3a39dc5e70d3d1cde06c81c08e5b04ac09980f105e51cae076814e8e531be41dc472588c60f3a38fc0ed02911c761dc85eb1eb91c6e22b84868e330e0c1e4471587060ed2388c6570d3d1c3e29f869e8e1711942ac4045808a070237fc457014109a614486ff04d11c2601480f705ea08aa382c0d5085a025a380c38307711bee06f81e083cb14ec0f246f987120e1c32a46f78d5e1592379c28b018a00ec37446f181be121a376c0c5051600ec0f682310dea3f44041432193a608c218cc3190c8e0c82004c05b00111ba6038901a810f01c404346e580b61c3a371c043038105f60d9817c813702f404d41a180ca0682370c07112d91b7e1488ca48daf000c7a546d587ca3db2035c05700d508c602d823084d301d4134418180e60602041c07101050f1602e83c4827b016409e43f180ee0fc2042c07101090fd603b83f48da71e343b246d18f1a1cea367c78d0e111b363c686e48d931e343ae46c58f321c92361c7952011169e3ca85a68d671e5438e46af8eae1d52356c7570e911aae3ab873c8d531d5c39b468f8eae1caa346c7570e3518e63bf876e8c6b1dfc3b345ff8efe1ca22dac77f0e3116ce3bf875e8b531e742d445af8f3a1da22d6c79d0ec5003e3cb800e8b571e5c37845a98f0218d2007c6ad001d169e354800e854f0a9c138455183662e022a7c07d1f0114be32b868e8a5b019479e43fd80fe0ff204cc0790131025e03c80968a5719642d442f78cba0bda17cc65d05f10ffe03f83fe880701fc201424380c6090a138c07d04e109ae03e826a84db01f4136426f80fa09ba260c65b098114a6349852a8a3f1a4c29644c78d2614ba262c6930a51051e0308146829f01840a7409580f20252049c079012505260308148898719642d344bf8cb216ba23ac6590b55114e32c85ac889b196c26344418cb6130a202c65b097d100632d84c485eb197417a42fb8cba0bea179c65d05e50fbe32b868c831701ec0c5418980f606220c7c07b031d0f3603283cc879f01941e743d187d6002a1e5c6750d110dd61c58f6486db011c7ac436580c63c921a8c00317dd0d3e0018be88627000c5f3430b80062f8a163c00317c10af60018bde8573000c5ed42a580062f42150c00317990a6e0018bc88533000c5e3429580062f2a143c00317ad09e60018bec84e717ac34f423781da052e030814a8417032435541eb8d3e17ac19b822a829b06c4030814c82c301840d88160834b17bc13f41918bde10ca0c6c04100be3eda0bfc57f03c504ee2bd869e814301941e8409d836a157a036c0df0915012e2ba803d836a157200dcf6f0ab900362a589b880171c84000c06d0002332a004d0031f9d0006000806d1989000600081af1fde064c7fe807702f6193432087f300da0c740c6800906fa002c57b83ef07da003482c8299186a01640d4801b049231bc60a8bfb007a0314043401b801201b4657400d800205ec32686410fe601b418e818d00120df457b83ef00161a4c03d81af0322038c00a8fef1ffa01dc34b86390d2a00340258b6f013a10e421d8f471ec2001400d868d02a2074c61a813b0dc21dcc36a80a102fe03145fd417f997a32ec2658a93153101b600480010fe6000c0368be119be32d461f824f04aa2dbc02c8c8b18ee0c040f682310df61d3436681af1ffa300c04fc071018a00ec041406d80f61a4c04f805f035e035c0b88191002a01b204fc00317ae002e03b81af1fde064c7fe87f300061a4c5e88bc90d862f0c5e3828d00b206a401c80830d921e5c368823701422f8c2258f4717d100260018009049609345ea400980021fcc03d80030d2619343208323035e064401490510012027c03d8693035e06440149051005600547f7819301ba3ff40bd818d0fe61a5c31c86490c821a54325817f0466012c12990530b52082c00585d103d63d1c7b08f43098208d421d81a51a1230fc68186a1135d08d60158015077107ae34b8695087207aa105c7f302f606340d78ffd00f61a4c0c8802920a205fc7f78233002a007406e8fc882ff0dec12b820a80171a4c03d819101c600740bd818d0fe61a5c34a82a3001602fc21c843f08ce119400d809d194230fc6808c031a0633cc03a817e813b027457b404b809630d2119c00317a9082e57b80030d2e1a545e68be117922f3c18083ed0bb629b45f7800b087107ae66581a595ee0a941f68a6d0602)) (q (ReplayFast.packedGroup 6 0x1f2e2fd8e048e271c4c0ec87ca8e3b01fc03c802700261c7421a47138e261fa243bc46d0c2521861b9837c8e271f2c389854510c21f9603f807b0a6e147a3e4c7c91b4610246cf47c98816103470847138f961f943fb8713016202bc05683730aba07443e4486d8cea3e623e4c07d00f638c4742835b06a61f2409c8df490c321dc430854b10d921de2a3854d10ed204e29d881297ab3cac3524bd18d5212a25e7c5e50d3d2f2e16986289033087c3288f728fef0d1440c87f7066e1f8a409c5e717951fde164807900fa0a0413e85ed040a0cdc3fb86810f121d6c4098bb910191fde33387f6978701e403e82cf17852f361ad8f2c979701fc03c847d08712f2624984aa978f19cc7c64819866e20625e1c5e905012ee62c3859c8f27085c14146b58d6a1e820fec30503fa1e4a391c48b08711c4e01180ad029d0806026809683ff07fc100865487eb151c39143c588920e041e2871307e91b0e03b844b0d852e6e14b81ad20712e6619c811b82360bea5cac409081e36d25c9c6690d492e060d980be9617037457ac1b5017d2ac623283ce955f161c79a49d79e661a024e7c5870b3d26be1b2825c9323102c2048d989107210c2ef487f8c2a21f635b878e84d318442ed826890f7013c09740838d62020a3a6c0c3006215dc3a6848690f3165433c86548e8f06dc07a814e88271174209432b8cee0cac1f746ad8d5a1e943a386390bee177431586a290df3cac351484b868e212a432c5850b39212e28686909077159c419c6af0f4920961a286908fe7045c17a47eb842e0bca3efc117067a0bd23dfc11f06720bd23cdc5390d3d1cce29c84048e4f19843cd413381de0622096c133002a04b220ac5f70d490ef63ef83bd082a2194441807300ee136c4e7886f0a921494391c7430ea2159a20ac7f310fe195c34985370d3e105443e888300ee01d43f585ef10f620ec2f087710d1e264220ac5370d261fcc43f8657135d104e1c580a0877b220c039807700e2104c43783bd0e66212c29f85331076105443243bd877a1fcc43f8723109610143228f8b10651c8e209886f0fd60ef43f9887f0cae1c8c27888650d261a7c2f785ed0bd220ec242887910fa0e7c2368eec88271fac41283bd0fe621fc32b841310f217b434f87270c9610144254413904a1fcc43f865700ee01c43df869f0bde17a441d887d10f60e7c20948258a721ccc42547bf8fe62abc43f43bd877a209442587bf097a1fac2f78ab08edb166c364876c904b0ef43f585ef0e4f1ccc3f9887f0cae1c8c43286930d3d1c8e0398077104a1e722d7c5e50c51104e2368412877b20ec393839700ee01c420b87230b5e0ef41d489d6877b0e5c41d87bf0e4e12f402883b7077a2ac63f9887f0cae1a7c557c6410d111c9e41d839700ee01c4393884a877b01dc0388b0b15ea105a1d9c3b300320ef2209c41315ea1fba4ddc6490d3d25b606a809690c701342128859870a0ed23dfc7bf10961ccc3f9887f0cae01cc03b88590f3a219434988630d3d2596328845290c71efc425807700e2218c41d839d0e4f1c9c20b48598f7e212c412c7470c721fcc43f8859072e0e8443c8b0b104921664dd87448e672594437896d0a761d1441d8733073a21624b2c07300ee01c44b2879d10ca14d441d846b073a104c393c72713771ccc42ccf7b10b1259603b80710e8e17fc4b288650a6a20ec235839d082525963a2873309e21a743f9887f092612a41cb83a110f2209626186430d111efe441807300ee01c443588650f7e14fc29c883b10de105623585250e8e17fc20a47bf90d6219444184c1091e26ec42c87450cd615343688aaf09aa19143f9887f07de1fcc43f89650f7e04e419a882492cb1fcc4b2887e955f19143f9887f09da1efc1f78965868e20ca435c533093613023f9c7f30f122ac23f9c7f310f21dac435480f8dfa1d6c2cd862f09511fce4078ab10f121d0c3f9886f12da2abc41d89650ed62c2c4b4c6590d3d259603980770d2625a443283ab12c92dbe24d8400955f2ac43c4876b155e2c2e441807700ea1794585887c955f2ac43c487430fe621bc4b686c50cb2203c03b8071082e0e5c4b4869e93b3089417c496980e601dc3258693080225a23f9cab10f121d0c362880f16de212c55787f3073a20ea3f9caaf072e01dc55887890e8601cc40786c516de212c3ce88650fe613cc3c886af0a6a1fac3ef809113b12dd619c82fa955f01dc55887890e86203c3628b6f109613cc3b586fd00ea2abc2544b6f910601cc03b807113761494432853308020e5c1d5883b08d6104a589c2d30c451fce441807700ea17ac2f2883b10fa21ec3f98af50bc12ad610f82fa9563220c3308ab10d050e1e327852b0986014c1c383b4956313ac42c48818756114a407c7df101e22044328101024a045c42587bf09f62ad2440cab11626220443e4ab1956221bc2988693101e2ca632e869e96272ac443785311106198403b807510f617dc2f0876d0c721dac3c587a30ef21a8c2a286130cfe11a426d8580961721ec2f0c5f70bc12bd62d78722891b12343414ab19562212c3ef8125101d2af62c9802e8a4b152429249bb80e601dc247849b13752ad603980770f3a124c7ca87449563040427988830cc22a8c03b80750dfa1dac2558aaf8c5e178c43d4aa38f121a0a54cc65904e52a4e09184009503) (ReplayFast.packedGroup 6 0x12e62f58f36820f1b6c25c81070ab619c402f8c5f1ac9156e338806507b631a46214107897231e408380b70166214c2ae885e8973041c338887100ca12e442484f718de3c2225ccc6d0db61f5c25c865b1832156a63fc0651e05156e2ad80651dce0f8463f4c6d8db61f5c338806500be317c6ad47d780ca1f5a60cc1070ce221c460c884909ee143c6364c198db6019425d87d79e12041c33888710db6140c3dd81190fad205678183e51e111b6e2eb805f053202dc05286db07b60f5c1ee8c191bda37ac6ef8def0ae6320a36dc05f1a721b6c40a8671187e145c69b481580be2052411c5a90f0d20562ba85770e1f34dc1ec8d348db7017c69c80611a5634b408381751a6e0f642668d350aee214a083c05f0ac21b6c08388231a71041e2b08671102a041c36d8c81191e324c2ad867100be1c3c28c84b91b1e156c418876e8e1f02dc052805f003a362c5f28d4b090e20c4178870f10f5324e64786710db6017c28b8d60991f1b6c02f8d650db6017c0b788231b21323634287c299031b6c6404c858b1e14aa640cc85106202dc0528487040a018c02f825f0ab6017c6408beb0d3d320600e80110a7e150c6408c8b803a0044097812b1913197479b4c878d1a1e42642c05f020e363a379c16f016602940318e5318c207841bd81991ce21bcc6dd481589fa13c427f884d0f86047c40a4c7987ba208c78b4c698ab619c4634816f0a32196c25c8c8507ae31e47784c858ce2146432d80650ab631fe7818c7990621a7a636c0b7016601942ae8f068db731fc36d810718da31e2641c487106230a2640c33d026131e63388c7900ca3c0c4188cfb0ab619c4784816f10ae1462636cc7f0db6041c2ad8671016e02941eb83dd18da3bd46788ef102de121c418870f0a3131b61ee86710db631fc63480b7014a041c7898487085220c468a8c6c98ff041c05b80a50bae0f5c60c8deb1bbe121c418842918d9175e0328de48ba7175c32185d298c302cc0528c6098330084008865b0cb20ee460c4c7780623f1236dcdd118ee05a436d4c77820e156c05b80a500ca31dc6678e9d1d520f5c243883118523a4263bc67118f1319675983dd1d411b6e33880650db61462621c50f0db712ec2abce9507ae3a82239c3d71d1d041e338806500be31942ab8d5b07ca30f474e81071b9212ec28741078aae0194632805f1ab60f9474e80611bf611cc33881530066039462186c10db6041c253850e9887017c0328d5b006601846fd815300d51ed6218869e8aaf319463b855702ea0f9435cc0651e11155e63f8c7707c20f946328671016e02cc03280610a2e310c70a8de30aae054c43587c30f6e1ed434286b91ef531fe63b83e518ca19c403281670a2e3c2241fc6590d3e17ac2f2883e98f719843514c778ce231dc63cc4fd09ca216a63bcc6500be01946c0817500ca319402f8d810ce2145a63ac5ef012210f2637c6710a1d31961ed867100be31946b24c6d8ab61a7a635c0210022179c2f283b698d305bc25d851898cb017c1ed83d91b2605d428b4c6182ea079a62fc16f0a2d3166059801d1e6e062a62bc5330d3d156e05b80b300be1a4c2ad834e98ab179c1ff4c53987a356a626c05f1ac9312e02f8d3a90df0cd461a46718166312c052886f0ce11ec6030805f1a8919c633883490f62312e1a286709893179426147c189223e823d9c7bb0f8211ac2f387b2987b0f6c1f08e8a8ce319c402f8823187a31161ed8d949887019402f8d9107b63c1a3e0c7bb08e21f02620c4f109be214a61fcc3f09da13fc4294c3f8f7613943db485f80ca018402f8d911a8613346c146718ce20d1442f486f82a2079a42fc671016602941a481e68ce3017c4118d630ce2208c0328eb107ba3a7a338c671104702dc059855c903b054c6fe46718ce2054405980a5103a208a42bc4b90d3d208e411805f069e195c05b80a51d56121c3878831816e029424585e7090d208e33881510a2120761a281e68f5f358c70081531b9d19c63d783490ce11f76437874e8ce3142c26d8c3510da19c440e88228ce321b405980b70aba136c61e87dd106219c41e188568fbb02cc05b855d187a136c7cc865f0cea215c1e181d10fb9215e05980b70aba018c42f885310ae15943a78f2b0d4616dc72e4c3d80ca3a7a618cc370d4d1ebe26d80b701661eec3e38c31186a1ebc2ae8c3f06b230f261fc35b1d0930f67c98c378dee1e9261ac6771f3130c63438c30985f30bc34f4c318d161ec2617c011003e17ac2f7822a985b179c3874c2b816602940f34c2198420ee2614c4290d3d308e29b869e8f7b1ef41e187b6904317b4112896505e5207e1a48f98903b208440f8c1d103930860328063183f163c2ea4c1d89223e842b282d70e9d305e05580a90c1930561c98654982701441db4c1181f2053a607c197026530362db85db0dbd302e32e8f52980b1e243ad859a980312741db4bfd87422fee2c3859a97f30ca47cf4bf5873e166a5f9c3a1101d216629584c300a621623b6c5f70b0e1db42ee4bf185c6045417c4bef805e3c9c2608113021e077a5f6c5490a412fa62fa858b0bb92f9e2f7809105012f8e02680988ef73a5c6b383d71d451b26364877a8fef1c4c3fb80af015a0b244304bdf97be1c4a5f0c07900fa17b4112828297bf01e403e82c917b7085c13e4bd7842e0bea3f4c50b07dd))) (q (q (ReplayFast.packedGroup 6 0x15fc1e98c68803b151405b80b300c2017c010801d0d260a6c7dc8fb1099e1b5c428476f80be0074008865d0cb62f140b7812e8af321f4309419b8336000c0f4806510ae212442f85790ede331c34f476f8af2000c032876f18361a7a3b7c00302de1dba42fc84910ae066c14c81e900ca155c0328de5016e0294243800302de31bc379484990920f840cd8c7e90af21241f0819b03d20194781884d8afe20c2424c19b0532019477346f390ae322a35cc5e50b1e130a1e8c78f0d09066e1ed83d705323bc40f4857f0d7205441e883db07ae000c14c81e91092377c637884d0de6391c0cd82f1185d2136637883103361a7a424c0650aad1ae614c80650aae07a414c83d70d7205bc6ef46b9820e0a641eb86b91053133c3db46b980c2384a1e8c3db07ae0a640f480b7014a412c778429983d202dc052802100221ae414c83b509760f441ed904b1bd50f460108011076a12ec62543c1896e0f4214cc3c103d2008400e8011053212ec641816f077204bc178852b02de192454c42999052017c14c8c431bd6326c61448298d72017c1ed8d3a8d73019435c8de48faf07b411846b980ca017c15e83c103d2008400888488ac717e42dc444b990e0f9a1e0cc430782112c64d805f0ab708cc34f444b83d2019402f844b097634b46e483db1b95112e1e0805f0466156a1e8cc430d3d0f0602f823303d2019425b844b07820f446e4444b80be08cc25b8d2d07a305a43eb43c180be08cc34e8021002207a425b83b5188614d462c84210852041c03083db1bfa3a9471684cf0a3a21420f4c0b7014a008400883c107a207a4225856308520ed429c84868ac7019402f85631ab60f8c745456387ba0f546ac444b83d20f441e0806500be37346b08e9d10be0f5c74841e98782008400e801103d214ec29e8539076a158c22586b88ae719943414563803a00442b1813102560d04426884509ee216a2b1c06500be158c69983e31bad158e1ee83d51a6107a61e883c1016e029424384290a7e150c2b986b9187e158c1a381e88d73019402f8d371bc60f5c6ee457383360f022b1cc41109a21121e8c3c10ae60f442b1819b816602940cd816703c1158e00e80110a7a14e4225c16702550f0608383c108962f64032805f0a8a01846bf8d811a82158c265858110a5112e64f8c968783041c1e08c810006323c22586b907ae0f746518c991de91ae603280611c2e041c1e08c81191e112c00180650d72055c67b8ca51e9d1ae60838c8f0d72132c3db83431051329664d87ec8897329405b80a5090e101c031806100aa112c2b78e791cb6387420d842d01920a2c0d58f111b821b0c01886c70109112e65280b7014a121c245860f00ca018c03080551cea385472b87ed019206ac145841b1df601dc22582ba994b01941ee8c3f02ce3792647cc8f190132865f283130d3d320602f8d9300be32046218c9b04f21a7a5e9c06500be0af434f470f816e02d40108fb90baf3fac00043c180be0f0469d83c10bae0f746f643d180ca0f443878de307ca3782387c3dd07b637a21e8c06500be1c3c69943c187a202dc052806500be0f042b98c8f1ab635845e983d50c3e35642458c9999363d3a647c06518c915ce0328573191e0f741ed8ea8991f3a741f28e9a97b3017c64f8c8e87830f0408347ed9dce0f8c78443c180ca0f046218bd90db715bc67b83e319d915be1eb83dd1de90f062a283c08adb133c42943c187a21a7c05b80b5016602940b3837b03ce160439e861f0bde0b62083c6db020e15b41e08c9907b60f5c1ee8ca10fda3bcc2b78eec99430f0464c856d07ae0f746518ca1193d328e6218cee99430f741eb80030d3e326c77a4c9f87ba0f6c7894c998ada0f0403288150ada019464c8f0890cf0a444334c9d8006327264cc3c107c6041c64c856f000601947738cfb193b1a7c64dc0b7014a10ac6358488909b13ac26f884c993301947854c9780ca205264ac1a919b50f062b6806500be0f046c2805f191f364c02f83d91b1d1f5e01080110fad1fb60108011097a14ec1da457380ca017c6ad8d6107b2357a1e0c1070ada15cc1e08c8f0fda3202649c5ab0e051fb63f68c43014a02dc2448c6b1e992f765ee8d84991f017c6c94c6d8bd21a7a1e0c56d00be31b46c94087851607b4043808507821b2c4e9813e98db31b4640c06500be361402f8bdd87aa35f25ecc06500be2f945ee83d517b131b608385730fda10ac6218f4c8fdb02dc05987ec98870084008865b0cb20ee242fc021002210a425e83b48ae7017c6ca456d820e017c42f856d0ae6365254cc4bb191d15b642f86db00be00840088c430ada0d3c6c68d6307a605bc54c8d7a8adb1b6c083885f1886017c2b68c6d07a632040b7850904662f4c6ac88710d3d323e6418c8a9903017c6408d7d190712ec4384c8180be09e43b74c6f803a004432e8c6e8edf2ca400e80110ede04ba637c65b025d0f4605b805f00423ee4163c3d1058d31b642f8c6980be363a62fcd87081a349a621c85f1833017c0328d8490bf041c42f83d707c2019460c85731e15306603285751e01217e36d81070aea217a438c02100220ee42f583b490bf000c010801110be0f6c4388169153312ec3ebc3b90fae0ed2438c57f1ddd217e032802100223b9474f884989760ee41da816f0faf17ac645455b804200441dc8a990769) (ReplayFast.packedGroup 6 0x1a4c03b8c5d1eea316c03a8c5120b2313c84a8c670c9219042ec401d8166017c03282bd0d2602dc00e855f069d19c608b8bf88c630fcc1ff849b070a10022ecc5b70bb20ef2303c4710ad518163f0807700e217b42f788110ff6202c3f787710d1e0e7c20b456d8cea1a2a2a7c6510ba9151630b887d0d0913461d189ce8847138424884d6884314e426043c18cde19943358bba86830f6c42f432f8642363c36a8d928643327c40a40cf96b60e8c59c406b806201aa020c0cf00810a6e24d852883f3165c017408383f2153a035c0c3010601aa135c3411f31082e29e8c6c83d707d412141e58c0a02f430341818bf21a943d086cf0da60c0c31885ba8277138c27484ef169d041e02381c08067198c2c28c050d010046411868080070184105800300221ec41ee8e1c8023000c019820b0f620f5c083806100be0a6c42b8010820f01846218c3880430fc43758180802301841ed8e1a8007082c01083d707b60044778802100060cbc0f2803310ae031e2bf865b0cae1462052c53f08010086105803303ca0cbc00885450041021e0ca80948043145c387805f0cae215c428401f892612a2008c01f03ca00cc083801102a61c3c621805f10ae363a008c32f03ca082c04380110a0e031a008c03303ca021c343832f0416008400880a4810f0cbc0f280870a2904de320869e810f0cbc3e1801f03ca136c04387bb09723232063c8290ce1029661087bc810f0cbc0f284db0416019403186bf0f7a133c26885d30be61f1c02ac6bd0d45007e10583db065e0794019801f00aa310c05980a500be0084008870f03c2021c1da83b7096e1a7c2f680971a51021e3878c4300be150c34f84311a51015600f820b07b6310c19781e50066017c38780551a521e9c21881d9027501560f2803304160f6c621832f00be008400883b71a521c3c05280110f4e025c0ec85ed027500e637a813e803f082c19781e5020e03940198039084204dc0438575003e0f6c02f8d89188a102c2678834803f15d4063808100e2110c1ed8469016a018c02f8055003e3d742f7826b1aa236246a98c4507020a4414c81ab20c1021e25b8c430042004400f870f18c20dec34f87b306420edc20385ef03d6031c1ed806300be01546a88d55010e3532190c0c707b6018c02f80550b4a35446c48d551a9a102c0434137826e008405b8fb903ca0cbc1e08420826f02dc010842307fd021e0f6828b010a021c3658137064110866218871004202dc040856d1f72004421083b48adb21c40108011076a11a405980a50ada3d742a181e08adb008400883b510e210e2197c1e502ea00ca0f2c20b17b20cbc0f2856f04150cbe197857d041607941ee83d719463272197c10703ca054c10580330ada1b0c267832e8d871bcc105456d84161b0c2b686f398f20792361c20b03ca0f741ed868509731e44357856a865f216c1a487b683cb041c0f281550416133401987b70d86214c27e834910b507961058bd90972017c5f280631a9e0c4c019820b0e7607941bb8d6d0de60c0419781d10fa1079602f820b014a12e439d80b7090e07944188ca08e77017c2bb8d91099e1edc361c1d30fa512e602f8be5062600cc1058107020202cc05281510d8635e41e98d8b0e76079c0ef857d0aee11346c884cf108a0e741d088350972215239dc7cd0de702dc05980a5090e20c479b81e08d87082c5ec805f17ca0c4c64d8f4f193602dc05286c28067041c02f80330de61cec0a981551ac11cee379820b00c2017c69e83dd1bfd1bce083803300be08cc10580610e7634f461983d707b637e4379881c8e7700cc083815318991bce05b80a5109a15fc361cc29090d1086210869e8d7f14243db45578a12077a019c05f1aca082c05b80a500ca0f6c01980c30aae31947568db1085a412a019c107006601ac10583db020e00cc05b80a500ca1b047e8855718ca3ab42bf8487080e10b40428db0841701947508c19020e01943b78e770eb21bcc62181071832082c032805f057a02dc052873b102a21247a7848684172a640a980c9020202dc052806500c6015440a8dbf0f6a396477e828b04161afc3608fd10e9a1b0c78547b58042004420d8f3f10d60ed2361c1ab0d851d663798c43020e3064032805f057a215c3ac47a78166029400881e1012a15ec3da475982ea1dbc54c81530f4e2f141bb8c610aea054c032806300aa39647818e771e160a2c065820b03561d625e2ca9900ca018c72c8f031cee3b2c14580cb19292a6603280611c2d1bce60c806500be0af437987ed10ae217a3e6c1d9066e1f3242bc0b7016602940ba884d0afe078479b84868edf215c379876e90af0dec0328849109a215c42fcee707c23c0a42bc0b5014a00840088c6b05b217bc2f683b69093019465288148edf019408080b7014a0084008876f109220543f68487076a0edc2be84c10c9e0944295484986f631842bd8bd28edf0dec5e981e5816602942a181e48e77205421687ec827704ec63046f380ca33ea14cc07503e6003a0f4c53b0e75066e261816f8c9e1002083c0b7014a019402f810703d2066c4248299090e20c442b876f10be34cc032805f02de0af4379485f803a1dbc05b80a5090e20c402f8d3b02de1bca42bc19b18990a6614c819b00ca017c6c288519afa0f4c6c7484983360a640f4854580ca017c6c2805f1afa)) (q (ReplayFast.packedGroup 6 0xe742788eec9a7714f434f4add95ba13e426f88ba95bb2b4c27688b88f1b1e3456e4aed95da138457684fb117534e61ac841495db2b4c27788b8918b34ec27c8d3887ef0fdc7ae478d95da138c46243f78f1a0fdc7b14d4d89ee233628188cc825f008c0974d4b9a96138427d88969a9726c427788949a8713ac5694d4189be13e44524d3b969613b446a4d3989be237a69bc9b7137e138c44d4d3594f6230c09c8ae89a67161c5fa4d3184ca0fac2f143718152029c1b84d2b87060f32694c5870bb9349e130804504b52c8e1f68b229a2315346884d21993e19fa68ec1391bfd346e36382f29a3317dc43f8f969a2312547c2412f802604bc64547b18bea1ec23f6c75b0fd911fe3548f7888ef11fc23b80be9a1f15042604d0b8a062262684c5f708e23dfa683c49d18cd07e62ca81f89967165c659472791321c9c4d94b7d89d62df2398c3a50801135639884d487a30f442ce4d03851a03347e34d018a2e1302363c20d043a00ba268c3a316b61342359c6b30d8d0f462d983d099ff087417c42bb819a184414782ba99eb19fc7998bb897ab1d6c37e8bb919ea12aa5d3c5f10d3d1dde5ea87768f8f1f1c5d38baa99df1504677468d8d1a1d8241dc83b0d4d33be347864519dd33e62a18c5c99ef049417a4cf58202081417c47dd8fba159a679c5490a962dc2006c549001933be08c850b09811d363a68ceb8b0e177a674c46116ee33325a2c101095d2a362788c28919f2a344678139168933962a3856699c30e747768ee9081636f266fc0bb090d31866308f2299bb117c1f94cdb843e11d266cc5f718d5334e1f583970865332e090822905f133261ce846b09e23e4400f4cc78a961fa2662c5f70f65330e026819e997b12542a38f869977191c7cc4ba78bea2e9a65cc45f07fd32d61ce8f7a996708ec2ea4cb18b1e11d25f6c5e5190917fe2f284be8ad315242b48bec8953124c1f684f1073a11ac25484110bfe1cd204bc19f01a2025a657c46f195b17dc3094cab844212fa653c3a708a5220e4418680994b11c463441818cda0602651c4fd15a928ae6518a4f09e228aa651c4fd09ee2882650c45907f210ca391c07900fe028c058872296872d0c27884fd194104ee5a184f109fa235409d8b4a96872d0c27b8ca296872d0c2758b4e9843037c6104ca389be2dea606ceb51d3a392c72f8c0d1d4d32862728b4a993f19843338663156532762c9820f08a508062a08119039e08040cf4c9b892a3e1a64cc58b0bea177a64bc5d50b9e08fc3044c9589fe1394452457988da15e2290c3ed0a41323e05180ad03cd323628184eb11b1322e03d8079033d321e333866514e131662a08c590809320e0cf80d103cd216e42d843a979f19645e74c81870a0ffa63fc5f718f531e61238f988d4730dc3514c758af23e5a637c6790482163c2e84c6d8a9a31ea635c87f1f5531a62fc861298cf17542e886ad88ca0f22290c4950a9a1ab4290452782f6149a632c139068a3802630c6d10e8931762f387108127034c0494c5b8a9a15245bd4c598802046428b4c518382098a627c46b0ac9313608c819a98973ccc33f4c13870a304a622c593041e14aa621c58b0d05155e2ab85809883115461fc4610c4d20762f2881c98730d14169825a986717943104c2f8bca207420149d793ae2fea614c3a117fa2f465e887609843150c7d34c1988aa306260dc3a3101d306623e83f2982b18dc31d85ce908b14ec4224b5b96b61d82602c54b0d451a0e1e184eb180a1a0a2d6c5ad0f0d30163c786350b712fe62c286631e692f962c585fb0f612af625f852b075e2af25ecc2d306f91eee82f86288d571abc35586a90cd612442a587ba97a702e40ef4bc585a618925d2d01713152e6e3318680972711a42f9862496ef0e4460a4b5f859a27725aec27f050218a410c80d501292d6e35484ae96b3098c02082848f6f11543db4b3988aa0ffa55ac2cd0c512a661d18f789527118430649dd843609fa4e7c4eb0cfd21f622a848a90e3192c34f485f8cfe3e5c33286671535216e666845508791236246856690af14fc1d68a9290ab0cb418c485381de04a2428c029005609c405e8ccc902b02e405d8814837306e41b7484d80560064097482989e620a434248498cb23cda2a2c6bd056611a42a2484588fa160241fc2cd050920d60e180be90630e4c66648298a861e243c886fd0d5e2772008c58b0cc60042411c6a90ec120761c9838509852056138802d19991cee3f4873b0f4120462fc8fb48ff71dac3f6c7790c251bce16486f28fd319a42fc86a28fa705cc0f047cd8f9a2d7a3e8c6750b9d1f362fc8b568f8f17dc2fd8ba48f8717dc2fd8b588f7b17dc2fd8a5a8f7712a426983d30ac91d062a68b768ad315a43a0874e8f6f118431247b58172079a3d9c5f516b91ec61e185b88f4f152c2b3477187423dea3b7c2c905091d662fb8fb48bc317842fb874d8c721e8c3524227875e089c229473b8f163eaa38ec5f917251c3e0d780be8e13198479a46f384360a12375c2cb05091ba615486088dc3198433389f48dab03b438446d3818a1ba22b1c6690ac5007600e883e8d97016c5cd46c381b61b8a211c66508450d062348340810b00ec042429980b60a622b7c56f0fd91afe29d871c82fb037c0be46bd8a8631d2347c3470fd1176619b8ab48abf030c370405f80e6) (ReplayFast.packedGroup 6 0x504287898b0aaa0dac2f284c30b22216c03c84bf0d72311413789a9193e3e5c3c38f2b041e10cc23c80bf058a0ac42f980551b7629ca158ce47048e0ac2107c5e50986190c3288649097e19642018ce904a2391a100c5e5098616442a1819510b5070e2a1810b053a061c07f84c702820fe42ae406b80c201ac32485e5109101ae03085e50a8614ac100807900fe10e4056807b00fe3b9403c802302a221ec0e18f6b02ce01e4515806a840301840be85e5188a0e9c017810b0a86080425181870f2e218c0cf420180c205f42f28c45074e00bc085852b04de04bc2a186590a1e2d0c10782010666050c0c28179079a09246c18c0c841f042c4318403033e094c12880f502f108062a1836b00021a7a0bec5e5075e32aa097c5430bca19641698b131f061a7c31484c308360eac00081d1025e05f2030c5e50cb2018410d82cd190a0e1c29541858cf2090463340b78b220ea426140b3897e14ac2c883b480c3179432c80b300c2061405b82010c4618a43008603090639a40e981c11a76175c11942018bca01847928976816f01842f28201016e1794314847b0cb2378c69d881d1f7108062f280611c7906162f283b1195502de0ec8f2480c317940308c8504a6094411980b30a8225a2030c5e505a60b140c280b700c2179432c8d3b0d2630bc00540b7897e130c12282511b9d01860c2826d05aa02cc1d483b1016e02842438061023212ec0e0832e816f0ec41d482c505a6179405880b70176018c1b78201016e0ea41d880b11ece36bc28b83330286025e18c82450a561944321831c80c30ec41d4826d05aa0b4c2a08f0710b20ccc0308063012e08062c9820f0472080a04bc5410762025c0d78f070752179432c8bef06da156a0c2c5e50cb206141298251046634ec0c2820f04420b4c05985410bca000c10084c30c9e16442008113023230fe647802e84030614169800304a2083c11082d501660ea41008c3f09b6323c6d74c3f8a82216425d8eb290b3025c0d781e68403196405982d3030a0884107825304a208cc00183a90b4619ec7838201005e3c9c7c44185858a0b5416980b30bca12fc29583b10c9e164c12181850df30d2c0e0825e830b150408c84c11b320db412f40b38bca061435c80b30cb2130c1c3c6491a7638f2059c5e5030a32ac16984c30b22192464e83870cb234ec00180b31c6238547b3802f015a15720c2c5e50cb2061442c8c410c4618a423d8c3f0df2394c0008d3a987f06142f288590c5211ec3118c411eee0e1c32c8c3f000a07641b5834b0002098413181f5055a168c174860d1aab172432a4c3f83a6061242cc1850bca196461f85a304a621641638d3a987f06142f286590a56192469d4185830a3cf42f28e3d0df31794642858f04823d0c1108714830b17941c38f3d1e4a1be42d18859030a30fc05946f98cb217947928c850a56192432886430b261be4023826304ba0d2c12181cf017a0ab46aa4f3d9e7a0944515850f1d653cf679e85e5137719644dd852a9e8719e42ea4f418a1e2d0c7594f3d8bca3ccc29b80b38166262a799c2d31e4b07546ea40b5876202d278dc49b093e3eba783c5411916046464742138b26084c2954dcf8ca2190c6e74f0181521ed26ebc1af1f5d316e23c908e9723316c6eb8b909df70fcc0004d55890e189a1e0c3c11aa90b061418285058209c2708c2291c2121e616f88789a8713dc6a14ef397620a92777c3a9093a1002774ce7d1d261a8474b4e7580fe39d2620c403103a32e461fc5e5070e361c6208e68880720742018ccd08f230fa772c5c70a3d3a4608b81e69af70dd42e9429d830e35ea136c29d04d939de2ae851e9cd320741ff4cdf814e337a71ecdd5182e188a5b9c1f704dd06de76b8e3d06a639a20a3c1b701ea051a591cb7316462e1273ac385005d04f6072813c9ce30b3c1424e5d9f72000272cc401089a1914329849f1e4e14240fa8e57863e1dfc18d4e53855e1832539ca730a9229d2718c5371c61391e7418eb10d423ad2718c4a3030e385465c84c69c2b14dc6c3852907fe061c7b34deb8f6e0fca6eac6291bd6188a0fec66103fa3e5a6d1cda31ba9384679d82e702220bd2700c38305cd323627e8c8c9bf30c7c6fac0f90ca9378605480a706dd3706295865105e5272e29586510b22164c17c89c7822200ba173c2e105c600ba05ac3a91bc1018e17282e680c3018c05a80608e0b013438249c19396271c2a389c09b07370430680bb1ece050c6c14dc1816a0abc6e0802e9bdf3c6476c86a11e2d37ae22d848685cf0b9c0174de988b2121a6f2c60d0c4d378e69d86231f5200020c2c5550a6e131c0c2855d08ce116431340558cc201526f0c1251b95377e1ad8a7e9bbb11ac2b54dd78a962dca6e7c31b063e06f41b74dcb97e20be4170802e9b83050c18c4dbf824a0bea3c6caed0f1936ee1ad86a49b5f1504793802f022613020e1c19f03863eba035cd6100d636ba6dac11705f5328e27b8ca29b4738240a98d6c91c3151c47040f386b629ba078c0f101e619526cfc0ab0176079a6ccc54102ea13026c8c2e7063520d60e7883490f7067c43d8169033d36362a187849b0f14dc2624d4f99f21c4429b83fc999311ac6a740b393fe27f44fb89f90a923322030c0610166360e1b783189af7128c2944d558cc62e0a6a9c35b13c135462358a1a9a9f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175e19f821f0b7f32ec179459385ce00bc08682f48ab704947cf44fb8d2614dc38844a5894a22642798894894b140427d89b2886f352c69b44038cba21e21b1c46d073e0d8630986c90b35070e4a08403038616fc1b0895f086e0d8c4ae4437868a0b4c5ec869104c606cc06b87d286c725641b182c912150d8e1a2837d06b21c743d1843712ae3e6434882630c860db423a43618b7e25644a084030b2625742fc87d90faa12941968f2d173624cc1b183610ab512962c984a512b916fe2018593128216fc19b89228b93102430945bf92ba15b44af84a58cc23eac3c38f2b12160b241be8d3912b5070e4a08205094a255c0e189590ada257c3308aaf12b5070e0e1895d0b2717a448541c38b0a19a42fc886506aa1d6c1ac8f350ef2257c30a8345038512962f6890a888b11140d68d028897112c33f44378bf216142d986350d6e166c2b183d30c25100e4a084030f1e1e1c31a86b71e5610dc2b6834512b219a42c989570b0a17242df895d0bf21c7425286148b7f15b44ac82d31872188c11685f30b7e0f0c4a845c988061e242c989570ada25643ad820510c9164e1a28f990c8e3ecc4914437886e255c4a0895f0b263cb42eb84350b9225722ebc21f1245164e21b895712820d6c4998593124517262fb895a8b27087c1b74437886e242a252c359038510de4a0843712ba100c3c782c9094a256a2adc7871e561e3c35b861318f60d4c30a44a58bee083a21bc2d312be198420187871e56188c2f986a506b20b4c1be832d179a24ca201c403121510d61698bed0c52188c25f845b0c1a305c156825b04ba0d0c0834403859210dc4ab8435040a100c3ed80030ada0d144ac837d06b206cc1aa895d0c52188c157812e86ab1c741aa8864886b0b2421a44378592086c21ac27f075e100e7d5895e875f15b41a28fa306ca096a1c3c3251f3d0dbe192875c86a703342228fc6841f161c2d98639041e1672194c7fb0bb90c8e0298e74861b16dc75042db835e01ec06f8f68835706bc0c4413d8356132c09e429b8a660a6a162c6fd0e2d0ac633586b5206508be11785ba853b15044cb429387ae3bc2133c5f91d71089e279848c84270b6c2d4420f99d60814132827e840317a4167862283870acc1be41bf8bda05bc22941b983fe09c20dbc32905e9069e0488d8c830f17bc11341858bd62202042c0c50109060e29b829c82fb17b4109400984ce00220a7c4370d3a10d20a2c65b0a2a333a0a1c14f02830b8c17a412f81be3efa07cc0f914f5042e2f2852a81f7142421040f983b224d207ac2a31615038e27b84fd1699025e6e68d6102a637fa044c0a901561822030c0b901761822006c6590bca003410f8dc10a560cdc19e86490ca234ec6658c8f003b000c4e5400d8bca01840068091043620fa006c0610a86101c307800d012e00741d58088812f179423e87bb0c421ae45498432811317940308543001a11f4409862905aa02240e98514811316040e38f5e801b01840be85430bca311400683ab016e130c32784010226008402ac003005d008603c807f0875003602a8061025e30ac02a851900c204bc0be85430bca311400684bf0986193c32886430b2200845a18089005e0a74650855d037e03047ce80fc811301ec03f84c6804317940308543001a1ae426185910042015442d8519031a2d0c035c56f1b25008620986ff0865003602a8061025e05f42a185e5188a19641d38c3f00d6193c2c785a3001a0a740c384c707f200f2006c08904de1944324864f187e0f3407a80970aaa2d0c0718519080e003474e8eb11d4e38bc22783810a3a069c010400d8a860034076810a801b150c07f800d1bc20c240e0825d0c3e1464197400d820215545a18519036e27045c8800d0e4e270a07ac6430ca2008c0c180f5012e03e41918de103720704162825c81f308f462d8543032a10e204bcd9f106102261a5808901520b1462840898696090c37c82d504b501ae2f28c4500aa01ac13780610a861794622817d025e0e9c61f84a3030e131c1fc841b053a02240c280968113179429580970aba3e7405c81450c1a022431340978a320d2c1b58a2b01f101ae51585e5188a09bc04b8061025e01541d3851900d606141a5836b01f338bc72f83531d0501ae2f28c45012e01840be812f00aa0e9c61f85190a86196407d80f901da03dc035810b828a320a07dc061074e179462280970a5605f40978055187e008c28c85430182018c07d8645094a03f481e80b9190503f618e8247064503ee2f2852b0a32196407d8de1008a0c4c32a830d1d6503ee4c580fb01fa305c3da40fd81f6367c30640fb8aaa14646f740c186963aca04bca2b0bca3114030817d025e01541d38c3f01fa03ec07a8183004614644c585550bca31141378659012e16c40c2834b06d6397c7418dff1d6233447238075052606a432a86ad0c0617243008e9d1c9602fc22781f301821b9204bc5550bca3114137852b0cb201ac08580971bc206e415582c5201a349c1868654812f179404480968217305c0f340978c4e0ac462d408984a2025a035c34b0cf6334432a405580c2150c2f280550756313202ac00300c205f42f28c4500d6130c32786510b2201540e1802f1ece02b42ae87e480ab179403584c30b2219443278c4500c204bc0be854310b601e4044802f02162d0c10080ff0286) (ReplayFast.packedGroup 6 0x2f044c285e909f6298c6f08a27146a089c5254e4b946a1a8c5e089851496151c725856508d236ba725ca351782292c1ac874f1e5640cc5324e479ea62612113c665044d1a8e5e084e51495116651a8e47115a11645308a051782292c27486a314c9116651a8bc11496391c22c86bb14c511665e08a4b08e229940da855d08ce118c22c8f0514b215b46cf401b836a006a158c35b05ba0ac237bcbc1149611c41a386f70f4a331c4368a588def2f0452584e50ded391e49481d114091a8e4c282011b5e17cc23486a298230b745e3472b98221cac2604e3d8a120a7243fc87f0d0116e61e985b8968b0e5c5a2485584822152718c56d14b138be09483b69b0317e433487769a3b116c30e4cfd89de347263bc50710492f0650281d9125116e62c285b8977f195c67e869e977b360477f49dd8bda0b244ee4bb787660ee40268f5c976b2ed45db85fb17792ed62fb85f917692eee5dd8bc10bea2efa061c07100ae030c63b485983da00ec42c4e2188b62f6406f861c9c2b0cfc6e747ed8bee1fb45fd47778eee184a1b0c5f906c135362758d4c81eb03d43144e0f8a7e1012426c4bb109907ce1558242807307cc01c4e0185e6191c1f74df98a0e1a426fac2dd0f0526c627884e513612c6e1d0839f1635186e30d869e80cb019470041898312063c0dd84c49aeb35dc2058d749be31f24707484d80a221341dc4def8eca0f225e9c0a917a5379e02887289bc7103c2068ecc99d717dc67542f7867a14e408f84c10ca6127424f82f69bc317a444a4ddf950208942294dcb844a372a0c5c0ef0315376e06880490129373e65d82f499cb1b443a98ce492cb1d941e644bd844a1a7425e896505f11f762a487dc9b9b2e445d64c4b989616826e3c16d0d85370e19e8db49b8311bc3094dbb8a7e31726d7c5e9059e18a269ec2e705f102961d680a48dcf0dbc027838682b71a140ad86e70f211d7610b875c95eb17bc142412980560064094441f88aa107c1f9445f80fe117c57a4d2d9e2a184473d4b898a8e2e225b6cb6d0a962e325cecb8f19e62e7218cc319049a0df204bc0971a5a370c0ac8d3c9a5b055c0aa8d2c863b1914329831c9b2f38846cb81531be13696167837c9b0335841f08d8086c316141b044bd87520ec425e8dca9b3b17d430944538bda114a6cdc39707d6069a0fec35b05ba04e427781fc826f18dc09b4d998446049c17c4b81805e3c9c1d2883e96731944321831a916b17b410d8c848c3b0abc5c042d9916a0d6c46342a38546187416c496d883e25b400c8b388603058c0a44231860208c26aacccd07fe14d429445c58b8a173432a45c38b8635526c6c0190381362e34e86289b0714e420040f781ee37d238ec41b0e3935866b08d7907b63bb26b0c3d307ae362a095c2f31f3e013c0954aaf8bd20b345574d3986b629da4d5c98d06b626aa69bc1eb04c52c566ef8b149a070d6c53a4ce98b0a16f265bc5cb156126464c88dda975f2ebc6f3840d1b392ebe20784091b35033e0678bae8b6f347c67d85b7192132ae026899689a7125426942f78d8e0bda650c3db07a635f264ecead07a63a52641c017005a0ee263dc2d304c5316e0928c5a98f309041304c5b8a82322a62bc11719153146237856a8957124427084aa989b17ac626479380f201f43c94bed843e2fb2626c53f07560082379c5ed0de502b605880ad00fe01ec73b4c45859a188a620c5ef1e6d30fe19f886c9873092c13e4c2f8c8e19442e74c2b82a6371a60bc0ad0146077a606c7750c511c8e2f5872297df163c33a85d518f232122a7c6470a9d2af62f58abc97d300b401582e8969b17ac2614b4b831a0a12586c2171b691e5e2f4871082df14fc1d5816f03091c5e01584a10f2e1c5c2624b0b98962fea3b6c43d08720e5c1f5876c92d317b44b440d381a60252557c21704fd2a8e1d18bfa81972fac0658d0c8d631ac42af4a9387d634a2539c0d7008925861ed83e112c1270632b865b0a2a076c287496194e633ea065c3db19f5032606580c9196d25763ad85a0919b23344e084f712b923364e086570cb623345a546ed997e31f460486ed1921070e0e1896094e733c4029899694570f8c67849cb851604fa4e1c42d0f2927064e081db0cae197451c865b1a850cce1998cd49383195c32d8b42932f196432d870092bb195c32e84f9116103d607a86209107162c2fa888292b706bc6034959866e2f624abc345106d17262fa85c917d12546159820e8ed3196c3b441bd86360c7c0de8df9029124ce4078aa29217086c2f6852a9133035c0f040f588ce03d244ac65b0d26315a353c54918f5135633584d50d4d220672e8385000121ee5fe84f7189521e602884048e733de4248873890c717dc2ef48598dea16ac10348498bd612fa41fc54108011d76193875c8ec711f43b1412f80fa0aa40974831961a0d6c53c481d855209c23fdc457079d1f9619686cf8482096a182c6cf0da20c14319c63309ad1f6e28386888fb30abc304479b8cb61e6a3eac027076d1f4e28d818a8f770a2415a477981c21222393c0a70176122238ec45519011bfe00a86fe8e2f06ec0c4429180ea01cc6d24039852200e237fc02b076d1be645388a50a9622ca372c1b119051b2606b81e6853317945894039853200e235ac18d04b11ab62f4827e8cf70d0c5ec4639823e0bea307c0530455)) (q (ReplayFast.packedGroup 6 0x3a82206c0ab0176077a205c54110d6130424f8ce888131034207840b081236a2207ce8d081e36aa62fcd2318be10242078d24881b36b4752840d1d1d33a66eb819e8d1f150443584c1089a127c24e8dd70d1d30062a081251a9a33a4210805318011a3e34783b68dcb097c39b825a828f051c37244a397d237ba001c003094501ee001807a8317000c0c5402f800600ba07fc00301fd31c60018c708def000c37b4a618006298207ac00301e91d4e001875285ef000c17b4dc58006372a25ec003097934f60018d3c9b4b000c6ef445f8006117a0fcc00303f10c8e00183228c3b000c30e4b8180062e02540c003150104be001812e85b7000c16d45938006164a41ac003106936860018e74946b000c51a4d8580063842173c00305cd02d600180b488ef000c23b40638006018a55ec00315791e6600187989373000c4dc4d7f80063cea05fc003017d2f460018f268e37174c38d8626952717cc54947118bde1c42346c65d05be37ba293c3a30d1a18ac3168bd10b350fae04881a7033e0fac2934d7783b214426bac5ef01220a0a4a8c6b712a21852622c5e918892f8e10b82c9066e0bec7b5826281333bdc775851d1c6d012604c8be30092100268dc0031a3535ce0d7819303bd35861d28e0e938f000c09089c68af315e433f40f781ee0522691cd751a451ec62c587b09a9f12446fa4d119a220be24d6c125135a194c41f4d4d824a26b432984c0907719b41ad883a9a73179c5944d37824a20fa5b7c53316dd34763ed85070c8a10821fec51b07f934463298400930b085c4d644ef89de2612661c12519d121fe33185f510fd12862508e0a8d47139c3514af581222bd2625c125107e2dd632982f4920b17a459447bf8a721602363c4a11c111a3e0288cc281f71efc5ba868f05c603ec00186c681f70d0c5eb81d101f6142c489834317ae3e7c482898f8cca199c4c7490596ea0d0c5eb87bf0ca61cc40e880fb09b608146258905073e2432625cc4b12190a4e1a08d8f05263c0a246c54b091932865da8ede8d1f047c19c8f9f17bd03ee08f87bf0ca60a7407d86470d1e32840e1833909fa3aca650c33917ae244a1a0c341194236120cdc5eb075614fc0cd4ce98a8211322eec5dd0c25331e76f8ed10bb6399a387d05904fd01ee03d870e942b288c1ce8a149983196c5a18d14953717ac64244cf9dea3c241e98f12831701ec797802f031513363328a9a899714e422644a39e4e1002250c4a1099e132c76344a19d92133476b402f8d26195425184a1005d100e1c8840281ff193c07f47c98f9237c46d0840f1c31326e0da85809107198c4414c2b9856355a061c15301850ffe23083fe9933029c05d848a8bbb10242ee48439f4a210c64c49b189ee26c25ddcf990a290c3675d830d1c9926ce070848a936326c44d94bb5976a2eea638c653093a127c36389ac899313242658e0698ab191c32885d090b702442f7885a97eb16145fa4085810a404c8244c5389e62f22618c45b09151f5600987d4985b086c16685ff0b5e03541424c239a5e055c6e24c0580f209f24a4cc0512910ba60fd85c504820ba2602c35b126103fe07f81f88dbf394436f8e66978311f43144bbda0b209f25d8c1ed10b208c25cfcd39160d2d7e323863f0c9a194c0dc41ff8ca2191c326865303fe416440e85d0961b06242634a9b8cce198454d4a658cb630b2531cb91173d298606f8d1c8d57137c3554231852e08c23ddc66b18091c5e1fd8716818b03143dd4a598cc633a23aac1b50ea910d62f284348e8f18ec3a3416d82da1b8a151c0e105450c060d883008e6314fc3984a4b867a2c323b1c5e70ec51ab616786ac827b055409e43c18cfa0f0251fc5e91ce106660cc8dda852301c414849c38c8219240f285d508ca1a4c7ba87d900011c863908bb11981035606a89c2946b14e472c42c18bd20b02223cc551a9d0aee22382ba944f19ac68846d5802a1b521e0c661078123166a688c4943317b45af493387060e3420048ad86ea1d5c21c47959a6e0982068c0d10f29021e068808682d705ac3614425809a0e1421283b68f171e2c6b083dd07b20f546bb478b8f1622b41f183df1afd22b677083e51ae51e2e5de8ee28ed3314c74d474f8a72141c2c047478c86194432489648def048c08981f88d1b0e8c27989328ad31a4c61144d58be631ba113c227140911663468f2084cf17a43b442279782292c51a822709ce13a453186f71159089e1138a6114ca099c5318bc1149628d42a5866b0d75099e5328a35044e29845e08a4b0a96099c50c846f0aca1d3c7958cc71c61099e37b88ad146a1d1c51f849504ce0cc426a89f084cf28d437b88ad0e8e28fc24a8bc114962994335854b044e2984133867507de1444238856918620fac1ac80010f15099e51a8bc114962994335854b08b2089c5308a5903ca099a37bca3514ca2f04525854b044e1bdc53047478e8e3e8c4f847478a6a28d4532866b1782292c2a5845905fa04e426a848f0a521d1c70f44d5946a04e45e08a4b14ca152c1ad84d4930b04e40ad478b8cb614fc7234753840238846d742b182720ac2351cc710ae5089e5e08a4b130a17a451a86a3044e369449481d1115a289c2b387530f161b442b98a63066213ec4f88c9b147d289e5e08a271495089e4948a351782292c7258a3f044e289e2a58a64844f) (ReplayFast.packedGroup 6 0x22d410b8a4b0c72251449e8943011f21ec3168c28801f023c0078903134a1bd422584db1a963c1c0928c711a1d003e0478c8d0eba321c10b88b5011e16c433e867f0f121e1c37e82d70816144c387849915f22b9445f8a77105e20b414b8b0315ae04e465e8101020a040c16e8af3001e14dc0a38df28933023c2d888b50eba102c643867f0f121dac3ad87870efe1e345fd8bb90fde161c109803f14de22e441384988f1b321c33f878917e62b623bfc75d190e19fc3c48bf315a5084e2c382128e1f16c404788b50eba102c643867f0f12250c5f9893c881719f407281250a2e102a072cc870cfe1e1c16b87890ed61d6c4a1894517f62ee43f78587072e00fc49f8941111624c465e84ef1d3620aa047c08f1206269437a80e508951bd633c82df04820c9c7cf831b063e04443bf444b9206321c33f87890dfa112c4d0858f043e336c1cb80b513363de44ce40b598b602d2225cc870cfe1e244c68903161633d42c38397040a26b44cd8d4f1339084e248821317a90efe28188ba82b717ac295408f842e1c3c04740e58cfa136c2258da90f19023e3ae88b502b62bb41df80e5011d0efe266867f0f0e3cac1df86f50cfe1e243ad8bf3117b34cc56043bf899a19fc3c387070f121bf446583bf17e632d45bf43bf96c22344547415b82b61d742668217116a36fc4c28da918b626b445e84db072e1a043c38f2b077e275c37ac6f516090efe26686810f0e1c1c45a8b0f11960efc5cf88f116fe304455548cb967e232c59081fd150d056e3ae84cd116a250c4a3815b10f624f20adc2170e1e056c46e88ce928f230c5888ae903fa29ea0adc15b089713ac49f415b928e14e445a89430eba133410b815b05f234441cb8b0b077e2b320adc75d099a19fc3c4875b020239ac0ad43bf8cfe1e3c35b839f10ee11b422585f3077e30ba735c947116a250c3ae8d3315a22f1c5364ded8bd21e6a0adc8c31a6a056a375c23f057e0962045c5ef01161baa047c5ef042e2f5c3f582e11a0e1cb404788db850a236c1414d079aea2bd446dc2bf04e1233e2f787eb0c9a1dca45ec65305da22f21ccc7eb042e09640c681c117b602a45af41a582763aca072c1a501c908c67d589510f1d03963ae88b50cfa085c46285151c92396c0f683991dea039401f82f9040e08dc3778e1d1ff208c41b58ed8873319f428a875d116a0e5c46d40e5807e197417181ff05da052c7358ded1c3a01d40f780e500b2081c37785a707320e6c46747758a7e1dd42198b4b86ea0a4a46ec1a50bde1e4c29f82170e1e1d7433e8bf10cba0dac46e8d11024e0bb40fc8b4b1c1e19146834b4b8a7e12cc28b8b4b1af600043ba8432834b085c82c824b03492d2e04481c104f21dd42e0829291bb17bc3c982170eba22d41cb83a5075a34f425d88db899a2d2c28184eb11b6275c46e4b4b86d63b645cf8b0b20851c3e2f482cd16961c3a2aec2170aba2f6a753c26303fe01045ed4e3d918a379e28a8eb28b873dbc0f080d701be170c1304cff97b20b4c71e48bb89d622ea079c0f315bd1ca632e8de719fe1ca2136c26d04b52d1e33e81db168523465a388d09d3b122c0a74e69843a014417d4ae18ca622f63988dca9057199c57088bd1056126616e8df50932003a691cc5b1a45372e1708ddb014a0b9a5e3c35b0eb12d1e5a3886b86b63042319c1390c662f1a37acb9f1b95163619e82e71cd1125e19b8653093e127468d4307872e21aa14bcae509562b5a09fc5ef1d39003e3838139178e0c1c0f68297027e1bd4007858d092e16a2734c5930052346a114c125135a20fc1148e689d3b0cdc32e821705921fac0ff827e973308745cc49af808226ba74dc10116dd3a3e322864f192d055e6fb81571aad39ee22d860896db013c226470f8e1e09723a0cb6d0a921d0273bc2d304c609840f582ab06f9348e0928d22938f048410e820d138d048617982fb02420b9a4e3c9c705ce0bd273ac3a315a139c62f48aaf042e0b341b2828504ba096c19e818c985b17a46164e69842a2f426bfc541024a3bbc6a684c1093e35fa733c5ef0ee5397e2c78e309cb3087c6e14e538bb23ecc725c3a905c2376a723c21f0c7124164828aaf212a0002586c34b0abb063413141bb8376157254dc21f153514c62988b0c8c07180c4ac4b33873a2cca71ec373167302a411f8d268c070dac0ed81c906e602f43018b128b4707e42e844818cb2168c24040f7967203da5a6c3a7169938de023832e983f0904658858f183e0e0c633430984c60c2412e4e3187562d32710ce3d18b106de16f811f036d30c60448c309b8b376c6e245578a7202ec2338556858f0b1c0004e1f88b61bc2240c4b10ca911e62408479017d16be16985ae885310a45e74e198ce2240a2cfc8230b3d3846298869e81df126c2998b0d01de131a163c2c71de5170e2e186269c170e5c7bc45c3a062170c704c6990c51376e0938dda976f179c23e8bb70ec521e643c84c09be319842a48f7c9bbf0c942ad4ddb822a01526ebc3690291372e5818415160d2c4e1698b130c4e179c3784bc18bce2f026d6cc5b18e136a60928c5b18e21082692c5e71911348e63884c08d1f0b2435a876e88171a3c048840a92a317dc4a84c9d8a76302a435c54307d50bde28482f681f7047c07d42238802344424f849d0446084402a42cb857e0b2c05f440f993a))) (q (q (ReplayFast.packedGroup 6 0x3c54b8033151e22dc49a8f290f1212445558c1b150e263404885ef105203e45524209801e2ba4019800f0cfa145410488c2802312443338010803b2f842f6852b0ca20072117cbd30f31057e019815e844733d42c38b0b01d308141cb805881830a7c121403f8bca3d22007cc87006619f433f87890eb6145401f8a6f17fa24c453b800f14e2321c33f878f0c6a19f453c80e9001a29f201fc0330cfa145401f800f801e030201fc0330cfa321c33f87890a2a1e3c35b86350eb6088c5698ae717fa2b94117821f056a2bac01f8e48856b39c44ce422f8cfa0302111c033190e19fc3c382d70f1e18d411188b911821244008c58b00220f0c2de82ff0845088e019867d0a2a082609c814d1c390076665801c807f00fc441887f1b3a07bc06682b51926082205bc65d1a7501766d68d36807f162c2fe822e80670174019803f193e19fc3c786350cfa088c1a5845d091e12f453880e9078629f42f280b7079a3a8225ec9750b16327c33f87890ed61d6c4f68bb917f634cc102839700b2278a247c05d044627c222ec05d044600fc4f742238066150401f8c9f0cfe1e243ad867d1b5a049405a883f09820e5c28b80f917f629da02ec05d006600fc64f84d712ee19fc3c4875b1b5a049405a883f072e2fec5808ae50b161a0c2fd8b06816b087c05a405d8066150401f8c9f0cfe1e243ad87870cb619f426b8223069611742f482cd001a280c2c5848f07861a0c02e85fb118d123e5728bb91a66081457a8ac288bb19f401f8c9f0cfe00cc26b82230f1e18d422e42238a821e3c31a87890eb6316c0928217091e088c05a839717f612f226bcc9f0cfe1e1c16b8707118634d45748b09078618cc26b84d90c5e1a0c3508b1080bb0b5c383867d0272135c319849515ee34ec28b805d19f9123e2a08dad024a0644680445d93f6280c0748a06856f2a4c3124033920600fc33e80330bd20b3415b821b050a39c458642b783c619f401982b7069600fc64f892908ba081467a8a0088bb0b342f482850f36063411942b7806600fc73841918bd2085c16682850a721e6c1b58001120a0ada019c67d03220d2c019803f193e24a4495821b0cfe1e3c31a89270b16220c2fa887f04ca16ec159827d045a1ad20c8c03304360642082cbf1020a114c3288d9883232f842f680b702fa12fc1d88dc4806700fc64f867f0f1e18d401984bd12c500ce33e803f00660d2c64f867f0f1e18d43c4875b12522ee41028191124e2bac1e18a591d4208b41e680190dc9064633f87890eb62fec3c786b70c6a06444934033807e327c33f878f0c6a00cc247845d03c5123e5568aa9155603a454a445d8a72085c64f867f0f1e1adc31a87890eb603e45fd8d33072e3444093848f011611740e0873300d612741e6448f95120644542403383c6085c5f8814b007e327c33f87890eb614e427780331d6638742a2858717f60e5c202848f093a1e0c1e682ff00d6093c72d454597e2052c69a8e1c8a4f0f341c6840489df327c33f878f0c6a2c0c25ecb01160a03a45724033842e00fc64f867f0f1e18d43c4875b00662fec699839708ba2b0c56780e91595117629c82171a22049c32d808b0bde070413c8774832317d42dc8d9c806714e45f8814b193e19fc3c4875b15d22c2469a83c300662fd470b8397159a0f3c22e87fb032112663298dca889713cc29341ff8c7e07fa14bc297157902d605a822998b608a2223cc5b1afd0e6e2a08d4c863f14d438b430581be1d5214bc591169907f624e873083e31a5446d412b85be04aa0a3c673060904867dc844682132f8425e410597c23692074c66f0f6103966c2812080bb08dc0a3403f8cb600fc072867d020a0d2c759851719ae082c4bb403f820a1b8401f8e5f116a0c7c4fb8a070af217dc4c5403f863e041407286850dc2017401f8a0080bb01744f688a909de28c202ec6850f121dac3ad858717f62ee46998397040a25dc0fe8059141e13bc45040599aea34c40d3403f82021e1c16b87890ed61d6c253858717f62ee43f78297072e00fc41f848f0b5207c407481090db2169c02c805d09ae1ffa0fec9f303fa278a18fc105044d0a5e1cd85890b3507f62a28af481cb0414072815f8cfa0d2c6f340e5820a23fc082867d069616c445a892901ca1a143c4875b0f1e22d40af85e919ae1e6a0afc92b128634cc48d85ef12a224ba082c00f066e04fc082867905be09047cf815f063d0416082800f027e03ec5a34105827e003c0e8813f001e2e645ef858d0b2a03ec082898f121e241c33f808f0f12243437e8cdb168a1762082c105001d03ee19b8e4701f504fe09f82df0cf2003c19b80ed84820c7c7cf80ed1bae0c6a09fc00f03fa136c09f833702820a5c205c1d9191907f6007833703fa19f46f341fd83fa003c33e812518b6150424b84c10733076428b41fd827e003c0fe829d121a241c047890e853b0cdc2c7821f19b61764028872c828308dc0a0814a852f24044848cfd110d07f600781fd066e19e416f82411f3e0c6c18f81151bad07f609f89011212221c0fe8914827f2f8c007410585920cdc3f582170cba04fc7534103866e2f5c09382c9073241642ae400f801e040c26d810512061f7c329829d09ee266a082c33d042e292c31c84f71279040e00781031206269472c86711b8626844c682050cce33d2081c00f067a) (ReplayFast.packedGroup 6 0x11ce29c80fb03ba14241198b2902060fe41ba854508e6053c2f8881919b5151607d810307060f2405884630f7e12ec26c85d90be1142602281c1024e0bea277c5f70eed11ce29c8079092e3f9c20043f78ed20fdc2398d5e89b312ec114c3a5045112f607d84bd09af135c27f84e511bd135e47684ed16f5122e2428499014602c424544998a7e125c70784c1074a045424c8d1a897b0cdc07d84ab8a2e3aca0f6c1ed10b2272a22ec5eb0ee5050678c8e790c223c4a07ec0fd0a0e0c1a07ec33b0d22050407e43f99aca3ab41ed8ea0828315b40f280fb06763e8c0a0856d1ede0f3c7cc864705e60bd410e84bb1eb2135a14ec3f908b903f607d8103137a03ec081856d067612ac1be8f6f01ba0f3c0f081b1053a0dbc16f867701f912ae07d81030ada0cec7d180fb02820fac1e7829d853a2242247c65107290f466ed82f4853b265409c8dfb07862742104c3d10412136c18388c484130cdc247851504120a7425580ed85be19e407644ab828237fc25584bd11a912ae49c813912a9123e255848e89af1dec70185f50bee2e0c47b8139156512f644684911852223a255c33b0ada175c5f184bd0956242225ec1e5198a3aea255c49118522432247c9531f46123c19d8141095624dc09c856d12e207943e58966895712442eb8c2911e5123e5a48b6511a60cec0a08a91027215b40f287c31c090f460ed833907a2123c4b7850f168612ac5a78b7b175a12442fb8c291d6a2e846188ea915362cba255c96f0a1e2d0c2388ea9090a30c475a85f715362d9c5c58bb309222a32247c3390a1e2d0c10443d186720f44348448d8bea411222ecb79175615345ce43f999e62e245ce43f7987a0f4c6ac43eb817a40da1e8c33902d2373a1dfc0bd06e508265da820885a30b444a243b19ede01b2183c33b0d210b465f1890e8583140c27587b8856f16b434042138a76211423e876319363fc20c3c75b0ed62fec6698d28823b11f41fb884480231994621400f801e004449a81198232003c0088a97154a139c332848d1571025616880950581003e0c38011001e074c498410f989a05bc0c2810f023a2a020c3c307056e00440078213131a061c08b893084270c1c008898d07d6084c53784f314e9084e34287870f1229bc53b8c87042629c215bc01112620c1c1df82b6860f00444f042b7802229b453b8a7514e2321c273839f1615004600882b712890bde279856a856f00440078ae903a6004457d8b110cce139c24642259792007c0808306844701f403c8282830f08942f782f9030e19446534187844a2f8417c8d3d0ca2061a074c58713ae03a45dc41cf8bda19642b441098b4a1e6a082c4810981039e27e84eb145d00e60738038811f19f40064011802204240478223020a003c33386810f12350c481833d039d047e2fb8876820b003c08f81050fce0bda047c08f0022250a047c0111206199c34087890ed61e3c4eb83b10212023c2f782b710f60f4456d42b7872e0ada1e8c95115bd0ec61d881090022003c284811f0a721134333839713ae250a1d8c3b10022199c34087890eb6250c5fe89f8856f17bc166876308fa0ada1d8c109001e004447f86670d021e243ad85390a12250c4eb8d33072e246c20285ef0c961e6a0e7c6fd044a208417d8397020212bc49e41098022240c008893f039e088c00886670212089478f867f0f121bf41d889d90ca224f4705845287633c7c33f87890dfa0404255893c8213003c08f8903020b04245f08225020a276477783b105cd073e3338f1f07a219fc3c4875b039e2b945fe8ad2839f00441e882230cce3c7c1fc8af9039e1a8a1fcc67f0f0e1e24109893c87a3199c1118011001e047c78f83d112850fae007811f07d50f4633f87890eb6161c4eb83d1072e0814688853f1a6624ea1f5c33d17ad088e0088918839f152c5834011802204660e9800e811f350c04740118232328c333800f0cfe1e2437e87430446004456a8ae3196a2b1c248867d001a3de425583970202267c2a183eb0d7a069c0e78af107f2122a008c2230cce0464651867f0f221abc33e848f002217ac006845d012220a4248860715d5117622e800e8023003c1118e590cce0464651867f0f221abc111848f12ee27ec333867f0f0e0b5c3c786350f121bf465a8011116a2b2a247c67d001a181c56d445d9cb225da1dfce59001d088e333811919460efc111867f0f12023e37e808f15ae2b9465a8ac8811f1d6c04788bc877f199c651867f0f122b545718af90922161c6fa4223994619fc3c38789044625dc4d0899b04262672111c67f0f121dac11180910bde2b5c57284911051046678f81188453126417a4119801e199c33e83bf023208a40068ac715fa15e42fb8afe84530eac11489fe8233046457c43bf8a82196c007867d08ba00341df83ab0bd621c4710445d801e199c33f87910d5e046457287a7160d0efe333867f0f221abc6ee8607159d0466333867f0f121d6c2a081190cfa33d44eb8d33040a0e5c71089ad16de12744bb885b13ed003e1df800e888b13ac44644238a82348a091c12302262a021a5c58b1be90b462f480a905a22d7c13f42ff8bee34643ac8c7f088a184a15acb5717ea2c6214fc46d083108260f28eb482bf146466740f98bea3702019c6c307ae3592007c00f02be082449a8033131a087c00e40338412)) (q (ReplayFast.packedGroup 6 0x10146b0806503c21bac20680d103721cf4197419984d62f5c3f582e30c9a194c02782e70a72141c25d840d0afe06ac2ba85291816066400783f304510b9e02781e285a3036c10642c18cea145a155c65d041a063406c80a903710a5e36a814a84d7013c48141e183c21b92056c31f0a6a02b402a42298812253210acb911b9a298c2a38b8a841b01140e0804305f506e60dc827c840730ac6fb41f596662d4a0f9cb51073a2cc20e4c6970d261a5400088810b51050e03c807f014602c474e413f87660a4a08ec51d1b110446197871501f501ae2ae806a813b02746a240fd975e26446ec40fb827e03ec1f183df1b1d03ee6be83e51de1039653981c8809f03ec19b80e5009e0bec0e88a7281f73dac072c04f03b2013c07d81d10676039428880fd189503ee072804f03b2143c07d851681cb0c1c08e804f028607cc2a1833703b204441d3872301c904460a1811100a6013c0f9833704060ee41c181d103b20ce418981f48407316c09282288223013c0f98543023a0cdc0ec82fb0222080c39182968407050c19b8e69009e0e6c0e888c5062607cc1dc838303eb0cbc2158c8883e7050c02781bd088e047419b81d91cd20ed20f0c0c104c506f60bc8d230765050e02781d9009e330c0e888c5027e013c66181d1118a0474036845700d504fe77a8f1307c2364a08ec13f009e074408e81431aee0cec07e411d860e04720bcc5410a860eca08ec13f009e05e400681bd024a0e6c08e84c0837b013c006813f03a223141d983131a7105e609f804f0a82150c00683b2827f04fc02781d102860cec6258d7682870e64027413f828604fc02781d1060e0cdc62588c506262ca40ec84bd08ae18645894143809e0cdc0e88307189609aa09fc04f0a7a150c34e8f32809f0cdc027411d8c9612740298a65076d04362cb85d304060aa473d409d9c360f84709404f809e03ec04e80d70a11040e7e0837c81fb3e64348864709760bd204ec04f020603f429c809d06de0bcc17d87130c9a0b840938b29077e04341d28e4b18f617c2086c04f01fa027417985390c9a2ca417d81270ca2040c086826305a611d4049410d809e03f404e82f30ca603b62bf8732813b013c07e80fb013a03b4169810d04c104560a98dfa821b07344ac820d19fe07ca076c09d009e03f429c81030cba0e1c37382df1fce03b425a84bb021a04541db895905a60e247798655062a098208ac279179d04362f38895023903b607e8387009e045416f86e701f61974076873306561914325864f037a07d40a1849681db027407e804f01f60b4c076857f0c4e2ac4149409d8206013c0868053013a1c4c10a8103013a1c4c02780fd021a014c0bc8539041a12641df85f1070a2ca400083791de50276086804f01fa14e404e85a5027d0276027810d070e12d408a810301fa014c0bc8539041a0c8c2988279165217c421583a50f7e3d9c04e41798a7212ec1c382f50e26193417384d916520ea42f8410d809e03f4081810d0e6605e4389849682f31ccc32283ef0c9e192c29c837305de045409380fb0cba06f40fa8bd10287163403582c108e5043602780fd0a720dcc0818fe7021a087c29c829306ea053c2f8813f84f22ca2086c57f01fb040c02780fb02860dbc17982fb0c9a0b843898127077e03f4532810d09760e0c09f832e821b050c179864d009e03f4532865301f619740bc84050d3a2f2c66f810c82f3013c07d81790a2d050e02780fb01fa050c28b83390626299410e820d12b23dbc0d986f103c2028c1df85bd009e03f407d89590366078405184970286145c19c831314ca3dbc37882d306160bbc2e183cf0f15050e0a180fc827f3dbc37840fd809e03ec09f82d101fa0ce424583d11b2634ac19040939696024a09fc04f01f60b442978339027e0aaa10ac21507520efa081c04f01f6040a168c04f01f6145c07ec04f01fa0b421e8c3390bb10efe17383d086e72dd42004339991a135a185cb7508810abe29f843a85570c2c168426b918a01aa0d0c4890e4e068422d85d282572cbc5a08b6319922ea2027c04f02560cdc0e4cf6b05f505e619d85be809f013c539812b866e0724027817912b20b4c13082ab0256189c65b832e825706cc06f81e108f602fc1b980230255072602781790a2a0cec0a1c86d1f4639da086cf4f0df5013e0bc8339009e16b419c825302ca076c1be8f9f03922f7c0868627055e0dca086ca61077e2c4a027c33902f231ec0bc8143021a0ce402782ef1f66076c33d82d3041a05a41308ef30d222d0c135856f062a1624394806a84d70ce41698c790c05050e19c82f50c8e09ac0e481db0a1e050a2fecbc30ea5050e7cf814284130fac1e7417997c608244874143828605e22d4c43d07e50826104867d0b52231428a83371d65176677a8d9300d60f843fd8f12876b0ed424285bd87060cba2dcc0a9017207822d6c16505f516a619c82090cfa076c7a045a788ae26ca2c6c7651ece37ba2c4c2df0cba1a343b28f668adf09840f9837c8abb15bc5ee4545913613b44df44738f8a13b442e430b841203f419b8472812717c4049814e857b0bc420089330c8a193c1e6824718cd0ae618582b907a60af225ecead1aca0f8474a4473897a14e407d81dd0a1208cc59484730a8a1574296849d0afe10122aec57f00d5151607d8103085612242f880b11ca5) (ReplayFast.packedGroup 6 0x9201fc2e30296008c61f803b0a7a013c06080b51266231428a803f01ca025a060c019004e008c01d82ef016a0f1c372823f137102d6617854f055a00ec61f8e7b011208340278119162a0dac04a403f86d60b6476c402d963607d2012c07f00fa0dac4428b15198d008e01d804f0046271c0dd81190a8614dc78380b5110a21a442088750952213a011c02500461fac55781ff1ce1008e027803b004a033c0118119162a00b41b5826f007e0e141c1838901a6030476f40d38056174c61785cf05e61fcc160824909ae052c0ab82e711f1033e7cc80b50c8e33da01fc04f02320dac625803f016a2c544e68b430a1e033c76040b58d223e6405a8510819f0e844db40c1934626942fd89de8097367c02540258046009401d802d01a6030408b804f06d6033c74440d181a21f0c3e64117809e00ec012802d1356034e10b8d068183008c01d804f02320dac61f8b1501820e0c6258b430a1e3b62060cc2f0fe6135c28b8ed8816b191c3f94025816a00941c7838319b600ec625804f06d6045c000838d005a008c069812b0fd6085c52580c082570dac1378ec31dbe331c0f983a10f9a0342069c04f13562f5c525810101a502d601283830076312c027836b090a046461f8b430a1e02d2069c0f305b213e40b440cf934e26942fa89a2816b2c540958ed280d703cc08d82d909c606f2012c04f06d601ac000803b0232008c01280cf02f202d42eb8e59162a2ed406941798076013c1b5806b0002009432e8178819f197461789930fd607ba012c06b004600ec0278c4b03561fac17982f5040a087c0808025019e06e41f786450c860e520dcc4db037100962ca87d10049033e0278119176a2c541b581ab1d8a1fac17980cf13b62734102835513bd05e60bc83b3024a2f5c5d341ab8ca6123a069c51902763b6a035c023072601ac3e8803b070a0e44016804f01a61fac10b8a4b0c9a030632382ab0181034e242836b1356034a0b4cb9f01e620c41d08b5b035501ae1c2803b1896121428780ac804b143c10340238076013c03589c7004a004c01181bb0d3a1e4c08c8169187e1fc20ddcc57191d01ae03581bb08ca30fc1e741bb807601ac1c18c4b071a045c027836b02322c540dd8214822f01fc1c589c680d7013c1b5803b00d608740008d25022e30fc0f24117809e0dac10e8001007601ac2a18c89023207940448061162a090c21881e70fe6045c32986470ca20b8c6748d8708ce325a0f3c04f03cd090e01d82430fe6045c329865119160e544e342438076312c2898312843b01ac01d821d048633e43208f98848700ec03f89c7005a2074035821d155e013c08c838518960dac58a82431cb226dc12f83a11d85090e01d804f00d601fc4e38119070a312c58a821d0bce0dac28c813b19c6322210ec03b009e01fc4e383fb00561184304808900c20ab410e89c3191108762a184271d2233a2035c04f007601ac2eb86911f32136c32387eb05e60bd41028101024a06e20ddc5371b0e131c23381ba837b2e7c0798831023612442c2859f095905a64e38f67015e18320b2c0a90156182a035c04f06d600ec0358e5902322c540b281bd04390596027803b00d605940b48119162a0dac02787f305c2046472c80010cba08743ea81790c3605cc13082ad0486180441a421d98960c7c7614207890a06f40564169809e00ec0358db5149639643f9836b02ca000432e816903df05e45d3416983ca312c0f7406b8076145c0b48423001a0ecc03582d1015905a628b8485065e02241064165807605940b481171c2905a601d807f138e0e142308169007601fc4e383851896143a0f7c485064204fa0dcc9a11336269426889988237046c5774165807601fc4e38165070a11840b4c0ad090e036c0354165807601fc4e383851896144208dc35b14e1034e76a830b1d9503465b287b316c102b626780ad1de20f6477340ad87be0f54781403b84d61fac328890b007502566b88ed507b63b2a01dc26b0fd6191c7cc826b012a1fac3268c9d04d6085c01d82cd0bd22d6201dc26b17ae040406882170c72013c1b583b302d2003c18f803b176a079477c403b8fd60b84323864d0ca62f5c10b811b02a219742d880ad0076390a056c0d3015a06e2069c1650dd500ee15f80d304e236cc731803b03de081c37785ab1ff21b04433874b1c9e09346b440ad8082098a04ac26b0fd6025402780d102360b8405682170c722f5c080836b02d2003c10ac50f1686155410a8ed682d32e7c58a80f3043a0e8425787350d5216cc3c8867f0c56166a04ac0d104d6085c31c87eb05c22f5c027836b0236003c04a8b15076612140b4831f86560cdc5aa41699d7e05a4095425f801e273210ecb1509ee03ca08dc21d0235030613180c104bd02b6056831f0046164a19dcec1065626d419bc39d07422cd2195c39f07422c720abc1571d050c86124854e862704ec741430b87a63b0a114cabb02722e1a068c0d1041a036c055804f06e206340e480a901b2197413587eb042e194c32381b881a303440278c1681a3013c1b580d1045209ac10b8e01060e23147414307801e2c5217dc00f12250b9e7678e650bb63b6a114c0d104d61fac3238bba83c31a4c70841ab8b0a166c5fa83a11581066658a8bb51d11034602782e70cba14e413587eb042e2f5c329864d0c8e0b840938ddb0332)))) (q (q (q (ReplayFast.packedGroup 6 0x38c1138883053e285a071c22714d21ef45e64023824e00c408c81410bda045c333801d116a277421a876f04ca020434087890ed603f401184530b06089c44188630bc6038c1f68b96804722d41cb87890dfa1b140a5802281fb199c3408789116a007407e82268297220c071841708320fb42378b8c81c70ef43c38f2b0f1e1adc41c8b3b16562c5c27982fe8047038c14f80231631049e0938141822e199c340878f0d6e00c408c8435003a261c0a0898a81f3089c4bf897901f2260a0a0c22712fe32bc4bc412b803a25da003c2c9000d049e0e78030824b00744c34117806204360ec811881ff15042298123037d03f65148a4114b6124c1a5409393d627cc4f189ef044e024c4f440d981b20a12018c0c1006217b43b789dd116a0b244d74031818210d401880c1003a0394076c1db0a061112018c911003a03b4658839710be13343c4878f0d8a16d435b8031123503be17f822681db0074690878f0d6e1e243b58c9f123603b411385c9124d03b633f878f0d6e16d43c486c5006315e423683e90c2e1064018828f0da5039627e892281c31ac43a540d582360f0c41840c1803a246205bcac518da2b0a04ec7410bf20a7204bc4f7003d024e2c585f507da11bc194408b8ca203fa044c5391ddd0176685850109ce225a011c01f164d0076011833f186a0072011c023009e017400e40339d423a54019840e80bb1d744d44023809e008c3ae800e8047008c02e819880c3144c0d2402380c2008c33e8e3c80cb09143114021804e0ee4010405d80460172030c199009e386202ec55b04d500fe23481868047013c193800e803b013c011833f001e26a401f801d17da39c201fc023067e013c183801d007e013c1b58023067a197402e8217059a17a4142819100c2063449e894311160a1c1d084f903d20ecc6068ec080bb013c011833f00b9018632e80b70ad200041438c1904ae18a2012cd0315fd00760278025043e008c19f8061003a0172030c04f06d6008c19f800f162a01840f28ca080c30094011833f009e22d417d405d801e26a201dc0fd18be054c3e4402580460cfc02780250075010e22b8778804b00fc011833d067e013c012825704aa093c02e811900860be40eb86470ca2070400c8c6680870634021816b024a070404485d31af61c044628515029e05045a08ce116c501760278023067a009412a824f00ba0be462a80610112077a02ecf6b004b00fc011833f009e009429e805d0116085c0498c8b05f20dac323865102322c540ff809700ca30bc64b845b0129025e00c808d1872319a045c05d007e009429e8023067e013c32e80931916025c6d6811906d62c54143808b013a091c1758b73012a0a1c2d885c106ea04aa04ec2870cba0be45708ba6812f00940278023067e046458a836b067a025a049c02500460cf419f804f024a1454462811906d62c5476c408b81823d3a02ec025009e046402e8023067a0cfc1b58b15012d0096011802501260354045821701c202740ff82f8813b008c012809301aa022c070821705da1d5c04e40e1842e0a0c5ed842b0496038415f87d50341027682c825d021a09dc46d408b804a05e401f808b013a15fc21040c1885617c204ec093004a06640bc875700460cfc38e804f067a0bc425d8169047608fc73d836b162a052c4b54093804a00fc0bc80ed01171914327849d0a5a3a3c22d85ce804b013c011833d007e05e40498217004a022c17c86470ca206ac6178c970112155a045c2170a720cf4027812709760cbc1c183b701160302012c1790126085c01f85391a22049c01182ed067a08dc5f88199067e013c32e80fb052612cc1ba836b162a03bc00085c10b8a00942d1825d0cbe0274663896a813b0a4c1ba826504ea1e1404e811702ae0394591813914fd024e0cc8023067a0cfc027809306d62c540d580948127008c01f81790a720a4c15e8d1102f200fc027802305260dd41b580010a720af407d865d05da049c25985c504ba024c34f41ab870610341e44199809e003a0bcc04f00460cfc19e836b1292025a0b4c25d0546174a0abc11701ca08a42f08ab702722e12072c8f901ca1d3447a41179716045c47e414b84de1514173411782722afa072c8f911f617dc47e403f80460cfc19e803f01ca045a095ccc70dbd045e0278023067a078a01fc023067e013c19e836b03c6046458a803e81cb145c21140d3808a094c2418628819f06c439540c19936077a01dc1e5001e0dac01d40b586b629b2035c87d087500fe28c813b1db100ee58a8ca0804700ec02780230cba00fc0e9836b00d6179c0f4881303c219043268001138e3e6417a8385024a1454109406b809e008c01d80c1043e085c0e98297019e02d46fc8f990c8e0bd4102810100d502d61b581190169033e060821f042e008c01d81d3052e013c1b58119187e02d658a80b5024a312c600836d0406226a060c04f06d600ec011853d0cba00fc08c81d305e636fc3268647041607a45e78f99162a02d61d98515118a0cea01fc0230076074c05a8dcf016a175c027803f0076040409280c105e60814035c06b06d63a1a060ccbb016b00fc0f2803b009e04641b5819880d703cc5cf83a100d500fe0278c3f0076046458a803f05ea04943f9836b012f231428a8ed8807f008c01d81d3187e00ec027803f138e02c405781190c12) (ReplayFast.packedGroup 6 0x24bc495881106b20522030c5e5086a0b4c069826080670cb402480f7043e07fc030822103b2042451a81290065018629c865900c5000e07b8003049209047d1832d031a38f43798fa300622622001c0031f460cb4044812d03b20182044cfa3065a08a40ec832d01ee3e8c1208049045208340418003047a00c4122808901da082a018c03101870eac42440899aca015c73081cd1cda1c7c09982891c0638cc0d18fe70269018e1398030809303dc196820d040d000e7d1832d1c7a090411c80f7065a087c0448539079a0834082816f044209145e8800300c6066c2608481062e0c542ba81d90092030a0b7c16f0061041619680f7043e14e412082391f4606b48268311062a098c1108bd1020a000a0d6c2d303ca2ed475d4149906e23fa09ace6d052204d46d840c39d0e39b46b28ea11d6e36c47018dd1051a113c0d680c281ef03dc0a48241043e0cb41bc81dd1a4d052607b821f065a07741bc8d27043e07747d1832d02923dac0e0804700320f3411b84cb118a3aca11bc32d02a715fc2074149847203dc10f837903b23e8c19681491d6623141318539047608647338152829303dc18a8311043e0cb42bf89c112ca0fe207bc21f065a073407b8679048221546c8814881ef087c0e681dd065a03dc0e0801502920c6207bc21f039a03dc19688371f46413475988c519aa14e434f82c305a608dc23b85f084773acc46282630456183c5b6420b887e0f3c3058ea108a23aea07bcfa30a2a196c10f81dd065a07342bf820b047619e412080f710a9082e7b581c106da0054105423b865a08de6b28ead07b63a8469584bc84530ce4255421f9f460ce428b832d1d650876495892f0bf2249a10bc665139d08562388c1c84272bd4011420d8bda086c4ee90590d1d082e180831d1b05081e4378988821f043c01141ff8b1e31bc1208f4308ca07fc161860883ff09042c78c6f1e8611943ec837c83eb15240f441f38a9607a20f7c7471a56130a0f4c56510661fa20f3cda10871075e1fa8522839f1fb46cd832880d701ac24241bf85161b4a094c129079906f609481fc83770d741af835283730e8450641b1873e11645fa413f978204fa0d5c49109be30a20d2c4f10cd206861e1854b0e7106661ba88ad087505a6285852e80fb1ef4113407980fa01e41404157854e416418d415397a2052a010c013004103be03e8c04805300a417282391cad024e007805d803a017201fc5f7082a13bc01f879e80bb055c049805d02a607640774153859e2f9c0e2812e81df05a43c480ef072e1d6c5fd822681df055c049805d034e054c35e405d81de055c049867d03b207440ea805d0bce299479c885718b20704119837706f600043db888082a71154036405d82ae07640e8805d02a6089a077c1570126066407785ef01221dbc10281690317062c3c441699f561a14340866702d1062e3ad81799772089a097cdaf025e0802077c19902ae074411384a501de054e4c58987178e25d2077c157012606642f385430cfa07444d885191a2e345434f4093833203bc04980ef143a05e40cc80ef0d0a1e443578a5118a229a2077c0ef02a605e450d8fab0f1203bc3c886af0f1e16d40c540ef8332039c0cc81791f561e1c795878f0d6e2934402880701dd05e60bc815705a606846f085e904ce37ac000900d1f8106864c58fab0f0e1c1c3308157033207541698975179a0d6c16e85f3060608b438d8bcd174a089a0bcc19902ae05e40ea82cf0bd237520bcc15703a20b4c0cc81d502f219f409d86611f5625d43c487870e0e2f3416e835b0be60684181822d0e3506863ad8bf3130617ec15a419983b2055a0b4c4fd154d055e00e8919003a24bc00e816901fa3eac3c781570bde254449585ef059e083c2f9820082d30074494415389fa11c425c8faa812f0e8404b40418f121d6c1cf85a0802f007448c802302d2005c02080fc802f007400b8153124614044444153803a054c342404186860b24131825b00822ef20c8c5870bee0d8a0c5c6c50eb6038a0bcca51145a112c50e401783b605e400b817906de23fa00bc32d059220dc0ee8263059201040e0827d002e0a9a0c3c2d30fc905e6011815702d300744924157803a1b8434081538f121d6c1138d331235052e26088791c5e10120a0c6530315049e00e82e88247195c66041178d4e2e4c6f840f98bee1772071cbf509fa313c235839f1a6615242a58411078a0f9a060c3a30b4102de5f48b768047008c0718031822e00c400e80c1141600740188a0707821a043c38f2b0f1e1adc018801d140a17dc43b80b6818303040e780f8823314f44b44117811e030207cc031025503b62f2879a818300c406040e58c9e048c41f403181ca00c40e8840a81cb00c40728c8d01da00c2072c031003a076c072409389fa2df2018c0310592008c071867d01f2024a071c679183d024e01882c901f900c6011809300621b3a049c02301c6024c071867d01f3076407c40e38046038c07ec01d11fd024e2f6827f050a0cb40e8818d012503e6006801d0d0a1e3c35b80f9130d038e2f6827f050a01041968093a0b20962018c32d0047008c018801d022e03f407181cf116a024a07fc265110503f6047803081c7008c00e8974804700c400e867d0cce05042f681190046003434087890d8a22d44ee876f0fee099404080ff072e)) (q (ReplayFast.packedGroup 6 0x1c0c7e8809f1c8100ce041803280d7024403586bc84e741a414240d9831a03640e0425184e60df207dc32f1a5603ea0e9c42b090902967b580d7014a07020dbc27d20b20972073c0e704a2076c14180e704a2003c0db84eb03a6247a141c4eb050613dc4a7428381ce074c12840e7803a039a138c1d912ed094600e8503002108ee2f48ab4845f11c427280f8842f1f1c5d1410b821606542064213859a2f02105c54b09ba159a0f7c47103e5042e0d7810a83d31a4c10941ab81be09c20d2c0e914cd050631e8140824f1734093419b843608ec011417d82fa311440e8a18832308ec1008e1f1b5d00fe07f8a4f13fe00fc526897f0336291c0da805c81ff27fc01f8a4d02b625fa01fc22714a217dc01f8a470b0e03fc1b18a1281ff25fc528803f034a291a01fc97f116a292401f89ff12fe27747d182651106293a01fc9ff12fe00fc5238191149e22d44ee80ff149106464bf803f148e27fc16489dd04360eba01fc9eb145e06ac5288673007e0644509403f92fe17bc29f8a5106b600fa0d5ca2f035607aa0e7c57f00d906d619685fc835b02846958591189106960e78922830b17e4635411f97d6044667d83d719e1042e0ca822e81f317dc0dd40f598c232f205dc185004502ce00e8010808b0074449401181ea22bc4598011114e229437c866b1a12089a008c011034a0112008c045116603d445788b101f222a40598e5f115622942fc8011044d011608588b301ea22bc02288a10176224a085c8b1008a03d405988ae808b042c45880f911520114444410b914a228c6a0810b11520e84088847f0ec1044608588a911462ff4113410b9166047c452828911560f0c2f5853b03de2efa07ac8b301ea042c0d68111115106b608f80f9050e22c2085c0f5114622cc45081111152042c45588a50ee2208c5fa41118016047a07ac0f50222228207ac88901ea229c64a86f90bce06b46dd84fb0c96155442b8d131eb20d3a0d6c8b1001a03e445440f58bce1eb4005847d115203e445880f50e9d044608888a7001622a407c88b1034b141c412889e8223101c459846b022222a464a8889001a229414481bb115605a62fd8226823f047c45188a5035a1be445385110d561e440b48f97116105a635587a50f7617cc1e588ab034a30741d084690505047e45188a5035a19ac37c88a7115e11c435d81e911620a2445541119142166408588ab03622292085c8a901f20a2445840f9913e19f4049810b1156089c2c380f9115e22cc3848205030d03e644988b3044e161c3308fab0462275c3c4878f0bde1dac35b80f91141042e44f88b311622e6c3c786b70f121dac11385870cc63cd410287ab0f52224c2fd85df04ca1ab40b488ae817711b444f856d12ae22ac1ac8d80816702ec3c786b7016502ee10b88a481672284113811f116501161108892800b001402284be80cb21bc032407f843623fa005c5e5001615fc31480b30af60944129810a8017179432c80bb0aee15c407a86290c4201fc005861a8177179408885e50cb23d3c39080ba82230444310409586d6046c04a410b84662f3a059c5e50cb2042c3248f4f0bca007461980b3137502ee32c85e503c211f423d857d041502be05780b10c1902ce2bd85710165029e05d80a7017206d403d8d54839f17dc2a185ef039d039671883ab189a0392122c221048903a614b80e90046086c4c34297925603a4110898681d3295451b80e9145213842b987890dfa1dc2074c92b140e03a452a816f130d03a651b80e914360e7c332829193ae089a074c92b14d23eac3c4876b0eb61984113829114aa03a409242919f561e3c31a8661044e28dc5f28e5f14b50a362fb8c74850f0a1c437889c850f22cc17e8bc1051a19047cc835b04ae2a84143428d8a763172144c56d113d0a0e61988a8844b124c11242778cc60adc2dd4273836622620f5c01d144101960f582ad00c909c62bb8de884df1acc1f8426d8a363332135c51b1e7d097e6138c250d3d073e2c380910eda11a40e741ff865a07fa12dc56d02b6255c0f2800684b3007451142458436008a121c5d10baa1194374423d8cea145211dc6590bda087c10d884902fa1a7c21788da846f137c3e0422982a20382030c21f00c1088604885ed02fa086c46d421f8c92242a109c8151f61082e77d869e840f007452e41d789d2075a088c01d0167160434e853d108a02cc00b82070f7e082c0298110841721142c0869d0a7a02cc00b820701f502ce059820b0b021a7431482510d21081e1298628815702ac36340b38b021a743df8845040e17fc0598c850e1638da103c7bf108a0ecc103820b0d22095c07d420b8b0214f449642079b1616020fbc4ed1f4106ee2a58c370f7506b627184dd114d068e28d8554833730b40b7c2c90436084a0b4c73b0bf2184c79681bb18d5056e1a285fc82b320940b98e7682ab163c0ad8022829305241a48168829319143ed81e30a82127c24d8ce8826b0a2c3eb41338dee20fa096cde3172a36da094cd5d1ac614746a3410983ee0074115410586ea1fec695843281db128c1e440618cb20182069cd9f02ca1ed430540ab89921282054cd9f0de102266d18c2302b2055469f406d9b3e01b2031c0a90e9101862f58f3080930f3c1e680ab1b1900ce5b9826c80070cb400180f71f46012410f806103fe00cc46281d9124e) (ReplayFast.packedGroup 6 0x11c02b8711009e25f202bc0270c96215c039855503ca07041a7809d06a1011e345864119f1010e016802719de00dc5418b2511922c7c1588072807300b400288e311ae23ac464846f01f223a201bc86f005b007401689fc806b150c0ea806a805b00740168a3d004e076400e897d015e03fc3c886af0f1e16d43c486c50eb600740398027059200fc01b820515ea00d201bc01d015e062c07f403581c62842016c0af004e05bc00e897c804f00744904021803a295a00fc027006a007c32c86570cb6335401080470e02305412780e70b6e081a010ccd5003e008401380350c7618dc67883d519f600dc3fd402199aa00d400f863b0c6e00b40108037849e1742016c02719f60f646864021806e00d401086990c4a1a6c32c865b0826347c65f8d0d19e210cc308802c804f345400f86570cb6009a01ac03519aa007c01086570d3219740b88255031a0a144c4403599aa007c01086990cba05c412a8035031a0a144c540358be6335401a8fb5003e09540b880d70382063400a824f007205846048c7d19222ec4623403980420bf4376403589d6233200fc01f0cb2196c01a8beb0072010c36d83b308fa048a021c03917d6010c5158d1480871d5c01a4039807200d600f80211c11007e5f5801f1a1a258401a802104b900de32d865907661a6c34c8cab033100d600f8d0d008600dc0108beb006a019c1b28309061e008400f8057197e339c62381a9021e06b468f4067806e008400f8beb019200d465f8c7d1952032c0d684131a3e09a46824043806e0084131403792c22faa01ac035003e2fac01b85cb1a1a347c0218c7d048e3352021c611051e196432d83e119e20ecc6558407010a302201bc01f019500d60108cbe803f007c01c8beb1a2a00d401b40398cae196c05140378042196432b865b0d320f8c1ee8ced076610b4203828517fe03840a88436806b115c38c8a2a803f335401b82470c6e18ec02989970baa195c00f820703ca16da00fccd5006e091c31b863b00a6265c2ea8035072e196432d81e519f634145f58d1f08920e0406884f701fe0ecc3c48407085a1bf4604801f04de157a01bccd517d628ac68a8175018d00d632c865b070a106c1dd402181622fac34d863b0c6e1a640338037020a00d4010824b0ba1008602183e300ce1a6c34c8037033232ac1ba8081004210cc22b82cb059a169c0e58110806b019c34c83750d3600dc0cc8cab086614b4015863d0102069c13a818904f600d432d80190cba04c41bf81050b62172c648825f18c600e4654408180ce1a641ba869b006e066465584330102047a021c0670d361a6401b8199195633c201bc6590cb60ecc03380370086033201bc0370cae197416981b9141103360668d0c8223195c0a2406780ce196432b865b02220ecc2038cfb01960f742168d15181208a428a411f823e1d5c32b865b1456028c68a40378cae196c46285151a2900d601b803518e5047e0588c090e0a047a058c25719a9028e2bf850e804f05cc28a4021804219743f140218162009c1e4865b0cb21a6434d802101460b34111848904a6032a0dcc333001d06b66868beb01961c2c066c3e119e100260668008833b03d401f405f83a2017a0cbc01d1401064600e89f6828313dc0a041878a8e08520becf111e2e147471f40db803a2602032c45d0045001600282d302f9001600585e50c52019406d80051baa207c320864308523122032c0650bca18a4311845b0eae1ae40d640658bca2fbc032834502f90196130806504c505f60be812a830b0074519415f868a000a09ac47103d504262fc858505fa03fc13b873b030a2fe4796878f026a18d435b89d30ac631a422180cd0211050627e81ea80ab015417f410f80aa0aea084c0550d95040e02a8fc681eb11c46a84013831a0674119875f0f2e004a078cb071cea2b7a062c39f037102be00e8a4280ef00744fe40758436043a039c01d148901c62428dfc80bf007407b4055818a03fc02a80710f12007402f880a80e3007432c80c50cfa06940058789007e18143a1807300ee206c29280af100501be005819080ab01543c4870d003a01cc03a87f506ae206a02fc76b0fde089a02ac0f50f12040c3b587ef02121d6c113805f00de01cc03b80710cba1b9c19282df06de0e1c108820510ca16741de85830cf2195402a8e2b1b56065c0a040558cf21974078840300a904262cc807300e201d43f086e7064a0dbc1c381091b4e389460781971875040e00e87890206089c3b580c500ea220c4e284d50779040e00e880a81ff039c34240c5818a03d600e87f880bf01dc03880750d26017c07a8bf701fe300a07ad02300bd031606281d901e903fe42881e881eb013c3e740c581fe0314081801d02be200c03980770022200424a85470a4603d43a287f50da20cc40fb818682bf200c412850b068e057c3a286d110021ff42a38237030f21b41de415f80e601dc3ce8f23108d03fe439801d01fd040e00e8816818b007440b801d0cae1814057c5690f9d027e00e89fa810700745064033803a27e2009c65b1686057a001c1510006004c0198a73030d00ce00182d302a22ce4081401380060b4c1308c79047e040a001c5fd05a600cc1318e7704c208e40018013015e0a641154003806639dc0a88233000500ce0a88a7302a206342fe803305a639b46d88e61018a))) (q (q (ReplayFast.packedGroup 6 0xecc02b82cf1ce6013c0018a3f1b7a09541238d791caa01a40df4009809e0102000c1b500d6378402782cf0bd200246f681db0166000c1bb80011bd61edc0de8e5c80130024005c3430bf90026059806b1bc2009c004800b09fe005c2a4883a801300244af40598012282202ac009063d0106004892c805f00242824029801228e2010c00914d5005e0048972801b00244c4400b92720026006800b003a00244a1819b11fd004e0c18026801f126c013400d801a0914005812a801b00bc005c0090016004c06d400b8016005c00780ff0f1e1adc009867d001a07fc00e8054802f0764007c01301f9002e007800a8027002c00780170026007400481d11249005e009801d0012039c00b8219101a0cb400e80f719a23d641194017865a0b2400e80ef01ee1a54320864d04fe00a40ab4013865a002c03a820c8017002c009801d00122492009c19b01fa002e00e800b002609144c5400b8026091400e897b0016004c122801d04e1002e00e800b01d200fc279822708e20a32009c01d001209640108017002600fa017c009032d005e00e8009005d002e00e8009002e002c017c1d91401005e00e803f0012023c12c8021002713cc7cb87910d5e082c518400980b200242cc802f002e024c02f80ff0f121d6c00e80131a662812017c013040a010407f4013802600242cc802f00ba03fc3c4875b00f2377c043805f8592001c077805e80f3007402c891a805b04cc016406b800e099a009c013012500be02c8190802701ac00980ff0f0e3cac3c4876b00b200bc03c866101062b345678415069a33aa041c3a3003a0a4203cc02f162200bc02c80ff0f121d6c2cc80f117f500be02c806b005e03fc3c4875b00f22ee4551820506de287203cc0ff0f121d6c0418b3f040a0302017c059002601ac07f87890eb601e4041820502f203041c381010012084437382df01fe1e243ad82050b3a160c37e8b3d107a042459b8679005e009c6298b2d03b2252a041c36f044d01e603580ff0f121d6c5fe406b80d60164041406b803a01ac00980ff0f1e1adc4fc8a2903b207ac5168caf044d01ae00e891c8027007407f87890eb601ac1028bb900262812035c01301fe1e2437e806b004e025c019406b8012016403580168027002407f878900b200740098205018a2572009c2cf0bd2005c142832d03a20764009405980f2007407f87890eb605e4102876b044e00242c38bfb072e016448c4079803a03fc3c4875b00120b2403c8af5010f08140bc4079803a089c0498009003a03fc3c7807901d217bc118892e80f317bc1648079065a00745ec836906ce11e45e285f3041e089a004c009010b007411340098256017407f87890eb62ee4102836f00120cb400188ff03a202ca004c009024902062628026801304ac02e832d003a262c084898304823934113805d01fe1e3c35b87890ed60bf46568ceb0012336202dc29b004d00d617e80b515a1001e0e880070d2a0b24142808d01b2001c34a82c904fe4164142808d15ea0a9411982a100b60a2c3498377010e000414a83f319ba27542a98080800f1a5401a8253049201e412a837d03aa001c04d861c806b08cc349821b06ee00047ba8035083e109415c40358592071400086930d2a0764139828101d6214405e832307e604bc01a4081887e040a03fc5e7006101ae2f4806a80ef3a4c746851d1c4d014e1d98053046a14ec2f781e680e7009c3498064803f007c05b4071803e03b2035c01f0ad100be00f802e80cf007c0934065803e310202bc01f0ebd010e00f81fa8073007c30f4031803e1a7a016c01f0ca9008e00e803e801f003c011801d00fe00b2007c02d048a003c0e88039003a003c02182270022140c4c586850f1e1adc018801d195a07640ce40438062049201cc0e50059008e0168023018600b40118039044200c400e810d008501564c5897f130e32944c1404382821a144bd87910d5e25fc4c3847105ed00e60168039017619240324039805a0554018803901fe1e3c35b80d10046007407488ff00c204d43094039805a00c400e867d034a055464f84f70cfe1e3c35b800f004623fc03089dd04ca089c27b8843091a184c2388a48806f14d40134031805a002c01881410d0a1e44357800f0cfa00342d784690ad6070a018c02d006e22d410d8030806f00b433e800d01f900b6049819700ba013c40489ed14ae199c0168a55006e19fc3c787870d6e3cac02a8226805b013c02e8981009e017452b8fab0f0e3cac01c803f006e295c01689248073007c027805d14ae3eac3c382d7006e17a44f681db03c200440138a27146100de28184fd0022076c01f402d803e0b3c2f481170ad2009e03b8037004e05440168057029a010c0278039153a2da409c806708da057c5c74067804e015c0218407005a013c1a2815f00e100e603980570aaa009c0218407009e00b4235803900ce152c1a2815f090a3aaa033c02d00ae010c2038b6b000a12141a28eac8073010c2358073004e00b4027839f007215b40af818506c22dc201cc043005a01cc02b8555006e152c0d880390ada2a7a01cc037004e0544016814d18c9009e01381d111ae010c02b88e3080e00b441284db0ada239c0d888e5007201ca021c04300af07640134047826e1a2a021c043005a209401381d10a21010e016802719de1504021856d03aa) (ReplayFast.packedGroup 6 0xf4c75040c39cfa0f4c73f40b1813a01bc062805d0185009e01380e501623a12087ce8b020e356a067c0af019d01863be8060816b0dd4392808080ab01540434035806a02d454540338a8e1534019410d803a03da074c0a51965038607083a101d1042e23180a1815e02842ac849d080900060008948806b000401a40d580020352054c001015104260008766820b00040bf410380023c02080c001039d03fe000810a812b000404a4007800e00040a4406d800201b2069c00101a503f60008c8e804b000401240f98002046a05ac001016903de000897681eb000420640f380023d42078c0011ae503be68e800681db00045e940eb90de001a074c001173d039e000883081cb000416c40e3800226aa070c00101e5036e3ed800681b3000418240d180021b22066c0011b3d032e09080068193000456e40c78796001a062c50d000d02e63448006816f1a1c00340a58cea001a04fc001013d028e00089f6812f00040ef40938002078a046c0011401021e0008a0a810b00044f040799f32001a03bc50b000d01be283800680cf0d24003404b8002012a031c001017101860008780809f007402740558002354a027c00700023ab402783351aa5013e76a800700023ab419a836a808f00041b540418002280a01bcc35000d00ce00e8a50803702bc6958526802f1c641ba83c900320e347ac80410101002e19a8006800b000401940038cd219ac0c24001803a006c00081d1123d0006003801d0036212c01f8001001603d42b68017104a136c0018005141a019c50b400b8016001a002c007003a006c425803f000615b400b882509b600145148a5b0cde0f0c39c854b14d10016003801b1096007401f846b00060014003856d003a006c425803f002e013c5164005800e007400d884b007e000c2b68017104a136c2a581f30aca025c5124003800e15b400e801b109600fc00b8001104a136c001800501ea089c01b839d144a28a40f98a2c806f001c00e803f0002209426d8a1b01f22872001c001003a005c0628a148003006c0e880070ada001c41284db003a03f403180010006087c0308711007e00dc0238a3b016e0612023c007104a136c00e8187124d000e0038001008e209426d801d1462294c52b81ef000600fa000c0fd008e007402a800114a9015600380fd104a136c00e8005043e018451b8a5b14d21c4401f866f0a9600dc67280a2809f001c41284db003a28ec5348a5f08e2019a023c007008e006c005c86f0015006e003801700362092023c007003a011c008884b007e013c02a8063803a005c48e4055800e11c441284db0742203c3a8856a809f001c00e804700220d1c425803f002e28a41d08007002e00745148a37104a136c4368f9914d2296c32f81a0808f001c00b882502a2006e0018510802f001c1a28007104a011c0608d2b096e12ec00b850b18ee013c000805500c6399c4b486ff106e3dbc1b6801b036618c403587d3010d018e12d800680ab001c412850b002e31dc1d8404f802e013c47f4047800e1a2c32283450ada005c412850b18ee3dbc1e78047180e0b4c64c83f70b723dbc305801b12b6016c6038c99079e1cdc12680a500320ff4042830d00de259c2388216808f001c412850b002e31dc2dc856d068a3e8c128879480830dd41e480390056015200bc007068a005a01cc07501320f8403c4017800e00e42a080471f321914200882518ee3dac00b81a3011900e6003854100823e8c63b807718ba00e40318cdf10c101de003886d104a1fec2a080471f3219142008dc7026e31dc2428c99083a171c035819300ed021674b8eaf07a63a8a03bc08500ed02361fb8375032602340494041800e011c2a088250a16192c20081d50081011e0038541008e001c1a280c6808707f45c081f90086319a063c00718ee20947d1886d0a1607540838e7703a6030e69583f8818321b400340bf9a561fec73e83e11d0102c605888e111dd02c62a680b0817b00dc01040bb817602f46b583e31d8d02f61ea83d71ad902ee7608d6907ba3af205cc19303c502de23881f4810b04a41eb80848163152446c40af800e15043488007104a14e41a481e2813b1a440034017801e005c0c981d500b6008404e845e800f007400340a38786134a035c00f00d5027605c8f9a81370e747bc40979f1e3de2033cf79058a3c72016c83f005a044c617806718a9024e259819300de01aa047c3db022a3722046c07707c204a2043c06f02520f6c042ce9f1c52147474c405f80be3592041c0211972009a03cce3b1e2a1474787406f80de3a92020c6e30465000e0ec801d03b601041a280790006004203cc1d9003a01044378917125e0d6c0ec801d03b601042b68927125624bc10e866910de245c1a281dd0d4a1e8c35b8615056606041168d2680eb365408e8d4880df3aac28e8e2c80d7005c0404069801e005c260405f87b63ab202ec515047a3e6202cc51b1f5d015628d818e804f14a401340298a3e009a010c4c7004d005e2998026801b1a4c013400b8686002a001c01d000500060ad8000801715b40ac40078016001c0d2400b8042010402c81d9007e02141178028801305b4200850f0a2205dc7cc400780b20034000c5e9000207645e182cf1b5e08045e08b5d08f6120c15481cd017d0006000806f0bd2002c059851902760024003806500aa)) (q (ReplayFast.packedGroup 6 0xdc0088005010e0004109809f0192028c04d872f0e0e21aa003c4690476000601b80b3003a002c000800309f213b450f400182a2001c17e814d0002002452f8a3b02720f0c70682091c2d0026003800100fa000c33680010d4a1e7c3d086fd0d9a002451281850272051c7bc83d702b900260a882fd029a027c09c8008800f001c075815113e627d401f847100da013a003c007001e003407589e6801f03ac4fa400d8006003407589e4801b089c335800d082a03ac4f9400d89c61e7c37e800f002603ac4f989e30a422a64006811913d9004e04d891a801f1e7c00780eb122d003e3a186fd044a01ca005c0eb00a900262d880130786388c5588e16800f03ac4ba400381d6011c00185610002001c01b80cd020600f41e780491dba152c2a4805b00d606bc16d80d10129001e000800301f2039c33780490026001c03b800900d213943ee40078002039c0248013000603e42a5866f0ac2007406680930206039401e84e90fba0034025805b00d6002c03d8375003e032c06a81651e19000e0008003004a01bc00d80b901de191400387328007011c00b80190002129c29c806f019e006c00a80df0aee000c034844d084209ac0118027001e022401040279d9e3b5c28e8e34804706bc78d4021805e1cfc36e802107ba3b24703813d1ba500866b78d3f027a34ba001c0010036001c0014019804e005e00b8023008e0062001c0030175006603780010aee033c05584570141005e011801580de000429c8581021603bc00380ac801f003c0834013803a05a2001c16b0005003e0b88002801702dc001400982ce000a003c051003a002c00383ab07523dac25a8001001e03ec0d5826b0011003e05780828017000c0b3819310a5001e0008f6b01f6000c0038f6b096a059c05780df083610ac06c80f1017a1b5c018400780063dac00e84b502ce02bc609814b0326008400381ab001305f403a83dd0071001e7b580fb0003000c0638175000e024c08280a501b6017400083b30d7e08d41b680f50af615d400b80e9001604fc64b8009009a07e2004c01d0012014c307400b800602940638175000e024c06d805d00020ecc08280f50af615d400b80ed049603742e985d5012e18243278595014e2eda004c01d036e23fa000c003018e05d40038093020a03d42bd8575002e002c2d8802b0526093c12b82550aa2000401440078006031c0ba80a5000e15fc004800f0d7a08ec009818d1ed6093c12b82551eb209f400c82430c9e00541ba83ff0ba500560018175031a15ec0cf8f59002a15d40e38059010100a67288db91c8a07b473740138006031c0ba80070aea15fc2bd80090016053414983750052064c0ca804700663b0c76a83e11ae1003e00180c702ea001c2ba857f0af60024005814d003a011c007802d0052064c0ca8033029e004c7614033829e039401d8034805b000c00780070012071c06381750afe15ec2ba80a501b601740c6824f1eb2053c00a801918ce193c04080590132000c0058047003a0384009c12d12f1003e00180070016011c00480c70afe029406d805d06ea003c0708ed507a63b2a007c04701c63b0a004c007018e15fc05280db00ba043464183b300ca024402981f0800f000c0638175001e02a42888541019a002c02e8061007a001c1b68c810dfe1c642588081012a00cc00481af00b100260208f14800f000c06381750a220334005801d014a00ac0e4807105263dac06b80070011003e00180c702ea14442a080cd0206029400785e7007a004c610807b00b600b4048818d0056015c4b682c6805b000c005801d087a0abc13681fd003e1b0c13c40138006031c0ba80cd001e002c03085110a82220403f400f8006031c0ba81010a2215040668103001602940308609007a004c0a1802b0392010c007802c8057000c0ba80ff031a00ac14940438006002c00e81c9029e007c13640138006031c0ba80cd007a040c304800b00c20404288814d014a12ec1b688810e3212c41d680fd00ca325c04a804301e6022c009817b006601140eb8d971a5a272202ec8b50219012e034806300b500de0338002804f00745174003806e000c04e8163004d010603a83db00733bf4785851d1c7100ae1ba8719005300e40144027829a000e001802704360432013c003004e14ac3218078804f000c00e85ed01ed000e01380c10092000c015809f013a136c00e803f008202342a583c307421ce2013c005018202740158077019a0f3c049854100c201740138ead00960db407280c28097027403b805d0056024c2a08027018203341e783f8804f00ac03080cd013a012c08180df00f201ec322802680bb027403b8049018200ac00e80cd00c20f3c02e805f109a3dac1fb405f9d5a027403b80cd079e024c0258103011e017c06980b106da044477440b18f5e080c3508d6680bf02741e7807700f2379432282d5107e0e5c083805f021d017604e80770056024c2a080a900da179c09b807880930074043402b80ba02c404e80c5005601241e783eb017e355a015c01d005602c405a802b013a031473f877d021102d649383c3123d02c600e802b125e0d6c48b402b813a044c015857f016100ae089809d0afe3ab40e3857500ba14f403c83410c8a0dd41e680b50056016401c4113813a0db404e80c500ba01240a9405d813a01bc062805c8223) (ReplayFast.packedGroup 1 0x7407b80010006001401b8011001200fc27a8007188a021c2f981bb013d002600180eb010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29207 : (runProg 6 (evenMask 217) (s29207,get4 s29207 0) p29207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h36 h52 h64 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u29 Z1504 29) 30) 62)
  have u26 := (R u62 (R u30 (R u29 Z1507 29) 30) 62)
  have u22 := (R u62 (R u30 (R u29 Z1509 29) 30) 62)
  have u14 := (R u62 (R u30 (R u29 Z1510 29) 30) 62)
  have good : Claims4 f s29207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4279 u26 26) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z5346 u26 26) u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),Z6076,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2857,(R Z7254 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z247,(R Z4706 u127 127),Z247,Z247⟩,⟨(R Z1126 u94 94),(R (R Z5442 u32 32) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,Z6404,Z2072,Z2072⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7736 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4922 u14 14) u22 22),Z440,Z440⟩,⟨Z1358,(R Z5638 u32 32),Z1358,Z1358⟩,⟨Z2261,Z6656,Z2261,Z2261⟩,⟨Z3545,Z7824,Z3545,Z3545⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5202 u22 22) u26 26),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z5807 u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u128 128),Z6865,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4342,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R Z5375 u26 26),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1955,Z6152,Z1955,Z1955⟩,⟨(R (R Z2925 u116 116) u128 128),Z7291,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4788 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5484 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6472,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z483,(R (R Z4944 u14 14) u26 26),Z483,Z483⟩,⟨Z1392,(R (R Z5721 u107 107) u117 117),Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6712 u52 52) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3666⟩,⟨⟨Z705,(R (R Z5241 u22 22) u32 32),Z705,Z705⟩,⟨(R u36 Z1726 36),Z5841,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6911,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z5394 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),Z6216,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R Z4833 u32 32),Z334,Z334⟩,⟨Z1212,(R Z5598 u32 32),Z1212,Z1212⟩,⟨Z2185,(R (R Z6528 u52 52) u116 116),Z2185,Z2185⟩,⟨Z3352,Z7772,Z3352,Z3352⟩⟩,⟨⟨Z520,(R (R Z4984 u14 14) u32 32),Z520,Z520⟩,⟨Z1436,Z5750,Z1436,Z1436⟩,⟨(R u126 Z2393 126),Z6757,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3733⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5284 u22 22) u107 107) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1771 36),(R Z5872 u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2651,(R (R Z7032 u52 52) u116 116),Z2651,Z2651⟩,Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4624,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5412 u26 26) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6284,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4875 u107 107) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R (R Z5617 u32 32) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z6584,Z2245,Z2245⟩,⟨Z3427,Z7798,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z5041 u14 14) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1571,(R (R Z5785 u117 117) u127 127),Z1571,Z1571⟩,⟨Z2454,(R Z6844 u28 28),Z2454,Z2454⟩,Z3782⟩,⟨⟨(R u80 Z806 80),(R (R Z5314 u26 26) u32 32),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u36 Z1831 36),Z6008,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7153,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4191 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4289 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5350 u26 26) u32 32),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1925,(R (R Z6094 u52 52) u116 116),Z1925,Z1925⟩,⟨(R (R Z2875 u117 117) u127 127),Z7261,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z288,(R (R Z4735 u14 14) u26 26),Z288,Z288⟩,⟨(R u7 Z1132 7),Z5461,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u100 100),Z6424,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7740 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R (R Z4928 u14 14) u22 22) u107 107),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1372,(R (R Z5643 u32 32) u117 117),Z1372,Z1372⟩,⟨Z2281,Z6672,Z2281,Z2281⟩,⟨Z3575,(R (R Z7828 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5206 u22 22) u26 26),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R (R Z5815 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),(R (R Z6872 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4434 u32 32) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R Z5379 u26 26),Z910,Z910⟩,⟨Z1961,Z6168,Z1961,Z1961⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7355 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4793 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6486 u52 52) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3317,(R Z7759 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z487,(R (R (R Z4948 u14 14) u26 26) u117 117),Z487,Z487⟩,⟨Z1423,(R Z5731 u127 127),Z1423,Z1423⟩,⟨Z2342,(R (R Z6729 u52 52) u116 116),Z2342,Z2342⟩,Z3675⟩,⟨⟨(R u7 Z722 7),(R (R Z5245 u22 22) u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5850,Z1746,Z1746⟩,⟨(R Z2608 u116 116),(R Z6993 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z3985 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R Z5398 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),(R (R Z6228 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R (R Z7562 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4851,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R Z5602 u32 32),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2194,(R Z6544 u28 28),Z2194,Z2194⟩,⟨Z3373,Z7779,Z3373,Z3373⟩⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4990 u14 14) u32 32) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1440 84),(R Z5758 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2404,(R (R Z6777 u52 52) u116 116),Z2404,Z2404⟩,Z3739⟩,⟨⟨(R u80 Z790 80),(R Z5295 u22 22),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5964,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2657,(R Z7130 u28 28),Z2657,Z2657⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4644,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1046 u22 22),(R (R Z5416 u26 26) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2030,Z6352,Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z7682,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4879 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1282 u93 93),(R (R (R Z5621 u32 32) u107 107) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2249,(R (R Z6596 u52 52) u116 116),Z2249,Z2249⟩,⟨Z3443,Z7804,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z585 80),(R (R Z5050 u14 14) u127 127),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1585,(R Z5789 u107 107),Z1585,Z1585⟩,⟨(R (R Z2479 u16 16) u64 64),Z6848,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3801⟩,⟨⟨(R u80 Z810 80),(R Z5319 u26 26),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6020,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2813 126),Z7163,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4220 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4299 u26 26) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5365 u26 26),Z895,Z895⟩,⟨(R (R Z1945 u46 46) u54 54),Z6124,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,Z7267,Z2888,Z2888⟩⟩,⟨⟨Z293,(R Z4748 u14 14),Z293,Z293⟩,⟨(R u7 Z1141 7),Z5470,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R (R Z6442 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7744 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4934 u14 14) u22 22),Z472,Z472⟩,⟨Z1378,(R (R (R Z5649 u32 32) u117 117) u127 127),Z1378,Z1378⟩,⟨(R (R Z2290 u100 100) u107 107),Z6688,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3610,(R (R Z7838 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z651 u93 93),(R Z5214 u22 22),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),Z5821,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6878,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4450 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R (R Z5384 u26 26) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1969,Z6192,Z1969,Z1969⟩,⟨(R u57 Z2946 57),(R Z7359 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4797 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5500,Z1177,Z1177⟩,⟨Z2164,Z6500,Z2164,Z2164⟩,⟨Z3322,(R Z7763 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z491,(R (R Z4953 u14 14) u32 32),Z491,Z491⟩,⟨Z1427,(R Z5739 u117 117),Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z6740,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3708⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5268 u22 22) u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1758,(R (R Z5859 u117 117) u127 127),Z1758,Z1758⟩,⟨Z2613,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2613,Z2613⟩,(R Z3998 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4590 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R (R Z5402 u26 26) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1996 7),Z6248,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R (R Z7603 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4864 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1224,(R (R Z5607 u32 32) u127 127),Z1224,Z1224⟩,⟨Z2209,(R Z6556 u28 28),Z2209,Z2209⟩,⟨Z3384,(R (R Z7785 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z546,(R (R Z5022 u14 14) u107 107),Z546,Z546⟩,⟨(R u30 (R u29 Z1455 29) 30),(R Z5775 u117 117),(R u30 (R u29 Z1455 29) 30),(R u30 (R u29 Z1455 29) 30)⟩,⟨Z2425,(R (R Z6816 u52 52) u116 116),Z2425,Z2425⟩,Z3759⟩,⟨⟨(R u80 Z796 80),(R Z5304 u22 22),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1817 u107 107),Z5988,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2661 u116 116),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5434 u32 32) u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u36 Z2047 36),Z6368,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3033 57),Z7707,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4890 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z5625 u32 32),Z1328,Z1328⟩,⟨(R u36 Z2253 36),(R (R Z6622 u52 52) u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3489,(R (R Z7810 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z5055 u14 14) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1604 u127 127),(R Z5793 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2484 80),(R (R Z6854 u52 52) u116 116),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3808⟩,⟨⟨(R u1 Z819 1),(R (R Z5323 u26 26) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1893,Z6036,Z1893,Z1893⟩,⟨(R Z2821 u117 117),Z7171,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4308 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R (R Z5369 u26 26) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6138,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2907,Z7278,Z2907,Z2907⟩⟩,⟨⟨Z298,(R Z4777 u22 22),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5479 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),(R Z6456 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3204 126),(R Z7748 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z479,(R (R (R Z4939 u14 14) u26 26) u32 32),Z479,Z479⟩,⟨Z1388,(R Z5713 u117 117),Z1388,Z1388⟩,⟨(R Z2294 u100 100),Z6700,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3656,(R (R Z7851 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5236 u22 22) u32 32),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u36 Z1714 36),(R Z5832 u117 117),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4533,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R (R Z5388 u26 26) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1974,Z6202,Z1974,Z1974⟩,⟨(R u121 Z2950 121),(R (R Z7381 u52 52) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4828 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5505 u117 117) u127 127),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2175,Z6516,Z2175,Z2175⟩,⟨Z3337,(R Z7767 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z503,(R Z4964 u14 14),Z503,Z503⟩,⟨Z1432,Z5745,Z1432,Z1432⟩,⟨(R u126 Z2386 126),Z6745,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R (R Z5277 u22 22) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1762 u100 100),(R Z5867 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2634 u52 52),(R (R Z7007 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4016 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5408 u26 26) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2012 71),Z6264,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7616 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4869 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,(R (R Z5613 u32 32) u117 117),Z1232,Z1232⟩,⟨Z2214,(R Z6568 u28 28),Z2214,Z2214⟩,⟨Z3412,(R (R Z7792 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z561,(R Z5037 u14 14),Z561,Z561⟩,⟨Z1553,Z5780,Z1553,Z1553⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6840 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3775⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1823 36),Z5998,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2665,Z7146,Z2665,Z2665⟩,(R Z4095 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4675,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5438 u32 32),Z1108,Z1108⟩,⟨Z2059,Z6384,Z2059,Z2059⟩,⟨(R u121 Z3059 121),(R (R Z7728 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4899 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R Z5632 u32 32),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2257 36),Z6644,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3503,(R (R Z7817 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z596,(R (R Z5197 u22 22) u26 26),Z596,Z596⟩,⟨(R u80 Z1640 80),(R Z5799 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2491,Z6859,Z2491,Z2491⟩,Z3827⟩,⟨⟨(R u65 Z849 65),(R (R Z5342 u26 26) u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z6060,Z1899,Z1899⟩,⟨Z2830,(R Z7249 u28 28),Z2830,Z2830⟩,(R (R Z4263 u26 26) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4283 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R Z5347 u26 26) u32 32),Z859,Z859⟩,⟨(R Z1922 u117 117),Z6080,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2858,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4707 u127 127),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1127 u94 94),Z5456,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2076,Z6408,Z2076,Z2076⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7737 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z444,(R (R (R Z4924 u14 14) u22 22) u32 32),Z444,Z444⟩,⟨(R Z1363 u28 28),(R (R Z5639 u32 32) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u36 Z2262 36),Z6664,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3546,(R (R Z7825 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z626,(R (R Z5203 u22 22) u26 26),Z626,Z626⟩,⟨(R u65 Z1689 65),(R (R Z5810 u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6866,Z2507,Z2507⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R Z5376 u26 26),Z907,Z907⟩,⟨Z1956,Z6160,Z1956,Z1956⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7292 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4789 u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5487 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6476,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7753 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4945 u14 14) u26 26),Z484,Z484⟩,⟨Z1393,(R Z5723 u107 107),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z6723,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3671⟩,⟨⟨(R u7 Z716 7),(R (R Z5242 u22 22) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5843 u117 117),Z1729,Z1729⟩,⟨Z2596,Z6912,Z2596,Z2596⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4552 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5395 u26 26),Z969,Z969⟩,⟨(R u7 Z1984 7),Z6220,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7531,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4834 u32 32) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),(R (R Z5599 u32 32) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2186,Z6532,Z2186,Z2186⟩,⟨Z3353,(R (R Z7774 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z522,(R (R Z4985 u14 14) u32 32),Z522,Z522⟩,⟨(R u84 Z1437 84),(R Z5754 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2394 126),Z6761,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3735⟩,⟨⟨(R u80 Z785 80),(R Z5285 u22 22),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u36 Z1773 36),Z5956,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2652,(R Z7043 u28 28),Z2652,Z2652⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4630,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5413 u26 26) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2021 71),(R (R Z6286 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7652,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,Z4876,Z387,Z387⟩,⟨(R u121 Z1271 121),(R (R Z5618 u32 32) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z6588,Z2246,Z2246⟩,⟨Z3428,Z7799,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z5043 u14 14) u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1572,Z5786,Z1572,Z1572⟩,⟨Z2459,(R Z6845 u28 28),Z2459,Z2459⟩,Z3784⟩,⟨⟨(R u80 Z807 80),(R Z5316 u26 26),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u36 Z1833 36),Z6012,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7154,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4192 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4291 u26 26),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R (R Z5351 u26 26) u32 32) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z6100,Z1928,Z1928⟩,⟨(R Z2876 u127 127),Z7262,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z289,(R (R Z4738 u14 14) u32 32),Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5463 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u100 100),Z6428,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7741 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z467,(R (R Z4930 u14 14) u22 22),Z467,Z467⟩,⟨Z1373,(R Z5644 u32 32),Z1373,Z1373⟩,⟨Z2284,Z6680,Z2284,Z2284⟩,⟨Z3579,(R (R Z7830 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z647,(R (R (R Z5207 u22 22) u26 26) u127 127),Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R Z5816 u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6874,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4437 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R Z5380 u26 26),Z915,Z915⟩,⟨Z1962,Z6172,Z1962,Z1962⟩,⟨(R u57 Z2939 57),(R Z7356 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4794 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5495 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6488 u52 52) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,(R Z7760 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z488,(R (R Z4949 u14 14) u26 26),Z488,Z488⟩,⟨Z1424,Z5733,Z1424,Z1424⟩,⟨Z2344,Z6731,Z2344,Z2344⟩,Z3677⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z5851 u127 127),Z1755,Z1755⟩,⟨(R Z2610 u116 116),(R Z6995 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z3987 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4571,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R (R Z5399 u26 26) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),Z6232,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z7593 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4855 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),(R Z5603 u32 32),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2196,(R Z6548 u28 28),Z2196,Z2196⟩,⟨Z3375,(R (R Z7780 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z5008 u14 14) u117 117),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1443,(R Z5759 u107 107),Z1443,Z1443⟩,⟨Z2407,Z6802,Z2407,Z2407⟩,Z3754⟩,⟨⟨(R u80 Z791 80),(R (R Z5297 u22 22) u127 127),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R Z1814 u100 100),Z5968,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R Z7132 u28 28),Z2658,Z2658⟩,(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4646 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),(R (R Z5417 u26 26) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2041 36),Z6356,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3030 57),(R (R Z7683 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4880,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R Z5622 u32 32) u107 107),Z1316,Z1316⟩,⟨(R u36 Z2250 36),Z6600,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3446,(R (R Z7806 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z586,(R (R Z5052 u14 14) u117 117),Z586,Z586⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5790 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6849,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3803⟩,⟨⟨Z811,(R Z5320 u26 26),Z811,Z811⟩,⟨Z1871,(R (R Z6022 u52 52) u116 116),Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R (R Z7165 u52 52) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4300 u26 26) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5366 u26 26),Z897,Z897⟩,⟨(R Z1946 u46 46),Z6128,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7270 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4768 u22 22) u26 26),Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5474 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R (R Z6444 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7745 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z473,(R (R Z4935 u14 14) u22 22),Z473,Z473⟩,⟨Z1384,(R (R Z5651 u32 32) u127 127),Z1384,Z1384⟩,⟨(R Z2291 u107 107),Z6692,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3644,(R (R Z7844 u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5218 u22 22) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1704 65),(R Z5828 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4451 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z5385 u26 26) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1971,(R Z6194 u28 28),Z1971,Z1971⟩,⟨(R u57 Z2947 57),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4798 u26 26) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5502 u127 127),Z1182,Z1182⟩,⟨Z2166,Z6508,Z2166,Z2166⟩,⟨Z3326,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z492,(R Z4959 u14 14),Z492,Z492⟩,⟨(R u84 Z1428 84),Z5740,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2380 126),Z6741,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3710⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5270 u22 22),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1759 u100 100),(R Z5862 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2626,Z7001,Z2626,Z2626⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4594 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z5403 u26 26),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),Z6252,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7607,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4865,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R (R Z5608 u32 32) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2210,(R Z6560 u28 28),Z2210,Z2210⟩,⟨Z3385,Z7787,Z3385,Z3385⟩⟩,⟨⟨Z548,(R (R Z5026 u14 14) u107 107),Z548,Z548⟩,⟨(R u29 Z1461 29),Z5776,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2427,(R (R Z6827 u52 52) u116 116),Z2427,Z2427⟩,Z3760⟩,⟨⟨(R u80 Z797 80),(R Z5305 u22 22),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u36 Z1819 36),(R Z5990 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2662 u116 116),Z7138,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5435 u32 32),Z1103,Z1103⟩,⟨(R u36 Z2048 36),Z6370,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3034 57),Z7708,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4891,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),(R Z5626 u32 32),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2254,Z6632,Z2254,Z2254⟩,⟨Z3498,Z7812,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z5056 u14 14) u127 127),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5794 u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2485,Z6856,Z2485,Z2485⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5324 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z6040,Z1895,Z1895⟩,⟨Z2825,Z7211,Z2825,Z2825⟩,(R (R Z4252 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4311 u26 26) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z903 84),(R Z5370 u26 26),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1951,Z6142,Z1951,Z1951⟩,⟨Z2908,(R (R Z7285 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z304 7),(R Z4782 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R Z5480 u107 107) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z6460,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),(R Z7749 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z480,(R (R Z4941 u14 14) u26 26),Z480,Z480⟩,⟨Z1389,Z5714,Z1389,Z1389⟩,⟨Z2295,(R (R Z6704 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3658,(R (R Z7852 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z5237 u22 22) u32 32),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u36 Z1715 36),(R (R Z5834 u117 117) u127 127),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6895,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4535,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5389 u26 26) u107 107) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1975,Z6204,Z1975,Z1975⟩,⟨(R u121 Z2951 121),(R (R Z7390 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4829 u32 32) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1206 u22 22) u32 32),Z5506,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2177,Z6520,Z2177,Z2177⟩,⟨Z3339,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z514,(R (R Z4980 u14 14) u32 32),Z514,Z514⟩,⟨Z1433,(R Z5746 u127 127),Z1433,Z1433⟩,⟨(R u126 Z2388 126),(R (R Z6746 u52 52) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3719⟩,⟨⟨(R u71 Z746 71),(R (R Z5280 u22 22) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R Z5868 u127 127),Z1763,Z1763⟩,⟨(R Z2635 u52 52),Z7011,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5409 u26 26),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2013 71),Z6268,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7628 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4870 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5614 u32 32),Z1235,Z1235⟩,⟨Z2242,Z6572,Z2242,Z2242⟩,⟨Z3413,Z7793,Z3413,Z3413⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5038 u14 14) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u29 Z1566 29),Z5781,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2451 u127 127),(R Z6841 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3776⟩,⟨⟨(R u80 Z803 80),(R Z5310 u22 22),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u36 Z1825 36),Z6000,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,Z7147,Z2735,Z2735⟩,(R Z4096 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5439 u32 32) u117 117),Z1114,Z1114⟩,⟨Z2064,Z6392,Z2064,Z2064⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7730 u52 52) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4901,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u94 94),(R (R Z5634 u32 32) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2258,(R (R Z6646 u52 52) u116 116),Z2258,Z2258⟩,⟨Z3505,Z7819,Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R Z5198 u22 22) u26 26),Z599,Z599⟩,⟨(R u80 Z1649 80),(R Z5800 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2493 80),Z6860,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3828⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5343 u26 26) u32 32) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z6064 u28 28),Z1902,Z1902⟩,⟨Z2836,(R Z7250 u28 28),Z2836,Z2836⟩,(R Z4271 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4285 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R (R Z5348 u26 26) u32 32) u117 117),Z864,Z864⟩,⟨(R Z1923 u117 117),Z6084,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7256 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4716 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1128 u94 94),Z5459,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2077 u100 100),(R Z6412 u28 28),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7738 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4926 u14 14) u22 22),Z455,Z455⟩,⟨(R Z1364 u28 28),(R Z5640 u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2265,(R (R Z6666 u52 52) u116 116),Z2265,Z2265⟩,⟨Z3550,Z7826,Z3550,Z3550⟩⟩,⟨⟨Z629,(R (R (R Z5204 u22 22) u26 26) u117 117),Z629,Z629⟩,⟨(R u65 Z1692 65),(R (R Z5812 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R (R Z6867 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R Z5377 u26 26),Z908,Z908⟩,⟨Z1957,(R (R Z6162 u52 52) u116 116),Z1957,Z1957⟩,⟨(R Z2928 u128 128),(R Z7333 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4790 u26 26) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5490 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),Z6480,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7754 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4946 u14 14) u26 26),Z485,Z485⟩,⟨Z1421,Z5725,Z1421,Z1421⟩,⟨(R (R Z2319 u46 46) u61 61),Z6725,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3672⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5844,Z1743,Z1743⟩,⟨Z2605,Z6920,Z2605,Z2605⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4554 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R (R Z5396 u26 26) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),Z6224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R (R Z7537 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4836 u32 32),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),(R Z5600 u32 32),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2187,(R Z6536 u28 28),Z2187,Z2187⟩,⟨Z3357,Z7775,Z3357,Z3357⟩⟩,⟨⟨Z531,(R (R (R Z4987 u14 14) u32 32) u117 117),Z531,Z531⟩,⟨(R u84 Z1438 84),(R Z5755 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,(R (R Z6762 u52 52) u116 116),Z2401,Z2401⟩,Z3737⟩,⟨⟨(R u80 Z787 80),(R Z5287 u22 22),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1791,Z5958,Z1791,Z1791⟩,⟨Z2655,Z7044,Z2655,Z2655⟩,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4631,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R (R Z5414 u26 26) u117 117) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z6288 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z7656,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5619 u32 32) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2247 36),Z6592,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3434,Z7800,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z5047 u14 14) u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1578 u32 32),(R Z5787 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3787⟩,⟨⟨(R u80 Z808 80),(R Z5317 u26 26),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1836 36),Z6014,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2809 126),(R (R Z7156 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4292 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R Z5363 u26 26),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,Z6104,Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7263 u52 52) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4742 u14 14) u107 107),Z290,Z290⟩,⟨(R u7 Z1137 7),Z5467,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u100 100),Z6432,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z3120 u128 128),(R Z7742 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z469,(R (R Z4931 u14 14) u22 22),Z469,Z469⟩,⟨Z1374,(R (R Z5646 u32 32) u127 127),Z1374,Z1374⟩,⟨Z2287,(R (R Z6682 u52 52) u116 116),Z2287,Z2287⟩,⟨Z3591,Z7831,Z3591,Z3591⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5209 u22 22) u32 32),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1700 65),Z5818,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),Z6875,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4445 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5381 u26 26) u127 127),Z917,Z917⟩,⟨Z1963,Z6184,Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z7357 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4795 u26 26) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2160 u58 58),Z6492,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3319,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z489,(R (R Z4950 u14 14) u26 26),Z489,Z489⟩,⟨(R u84 Z1425 84),(R Z5734 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2345,(R Z6738 u28 28),Z2345,Z2345⟩,Z3689⟩,⟨⟨(R u7 Z725 7),(R Z5260 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5852 u127 127),Z1756,Z1756⟩,⟨Z2611,(R Z6996 u28 28),Z2611,Z2611⟩,(R Z3988 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z5400 u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z6240,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4859 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),(R (R Z5604 u32 32) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2198,(R Z6552 u28 28),Z2198,Z2198⟩,⟨Z3378,Z7782,Z3378,Z3378⟩⟩,⟨⟨(R Z544 u107 107),(R Z5010 u14 14),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u30 (R u29 Z1449 29) 30),(R Z5770 u117 117),(R u30 (R u29 Z1449 29) 30),(R u30 (R u29 Z1449 29) 30)⟩,⟨Z2413,(R (R Z6804 u52 52) u116 116),Z2413,Z2413⟩,Z3756⟩,⟨⟨(R u80 Z794 80),(R Z5301 u22 22),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5980,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2659,(R Z7133 u28 28),Z2659,Z2659⟩,(R (R Z4058 u14 14) u26 26)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4648 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5432 u32 32),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u36 Z2042 36),Z6360,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3031 57),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4887,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R (R Z5623 u32 32) u107 107),Z1317,Z1317⟩,⟨(R u36 Z2251 36),Z6602,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3447,Z7808,Z3447,Z3447⟩⟩,⟨⟨Z587,(R (R (R Z5053 u14 14) u117 117) u127 127),Z587,Z587⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5791 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2481,Z6852,Z2481,Z2481⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R Z5321 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R (R Z6024 u52 52) u116 116),Z1879,Z1879⟩,⟨(R u126 Z2816 126),(R (R Z7168 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4236 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4306 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z5367 u26 26),Z899,Z899⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6132 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7274,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z295,(R Z4774 u22 22),Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5475 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6448,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z476,(R (R (R Z4936 u14 14) u22 22) u127 127),Z476,Z476⟩,⟨Z1385,(R (R Z5652 u32 32) u127 127),Z1385,Z1385⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z6694 u52 52) u116 116),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3645,(R (R Z7846 u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z680 80),(R Z5219 u22 22),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1706,Z5829,Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R (R Z6881 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4518 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5386 u26 26) u107 107) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1972,(R Z6196 u28 28),Z1972,Z1972⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7366,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4800 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R Z5503 u117 117),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2171,Z6512,Z2171,Z2171⟩,⟨Z3333,(R Z7765 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z493,(R (R Z4962 u14 14) u117 117),Z493,Z493⟩,⟨(R u84 Z1429 84),Z5741,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2382 126),Z6743,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3712⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5271 u22 22),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1760 u100 100),(R Z5864 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2631,Z7003,Z2631,Z2631⟩,Z4010⟩⟩,⟨⟨⟨Z88,(R Z4598 u107 107),Z88,Z88⟩,⟨(R u84 Z1010 84),(R Z5405 u26 26),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2007 71),(R Z6256 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),Z7608,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4866,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),(R Z5610 u32 32),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2212,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2212,Z2212⟩,⟨Z3386,(R (R Z7789 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z550,(R (R Z5027 u14 14) u107 107),Z550,Z550⟩,⟨(R u29 Z1464 29),Z5777,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6837 u52 52) u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3762⟩,⟨⟨(R u80 Z798 80),(R (R Z5306 u22 22) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1820 36),(R Z5992 u28 28),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2663 u116 116),Z7141,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4093 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4668,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5436 u32 32),Z1105,Z1105⟩,⟨Z2054,Z6376,Z2054,Z2054⟩,⟨(R u121 Z3046 121),Z7714,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4892,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),(R Z5627 u32 32),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2255,Z6636,Z2255,Z2255⟩,⟨Z3500,(R (R Z7813 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z591 80),(R (R Z5193 u22 22) u26 26),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1637,(R (R Z5795 u107 107) u127 127),Z1637,Z1637⟩,⟨(R u80 Z2487 80),Z6857,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3824⟩,⟨⟨(R u65 Z840 65),(R (R Z5326 u26 26) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6052,Z1897,Z1897⟩,⟨Z2826,Z7235,Z2826,Z2826⟩,(R Z4255 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4330,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R (R Z5372 u26 26) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1953,Z6144,Z1953,Z1953⟩,⟨Z2914,(R (R Z7288 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z314 7),(R Z4784 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5481,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6464,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z7750 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z481,(R (R Z4942 u14 14) u26 26),Z481,Z481⟩,⟨Z1390,Z5715,Z1390,Z1390⟩,⟨Z2310,Z6708,Z2310,Z2310⟩,Z3661⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u36 Z1723 36),(R Z5836 u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6896,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4540 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R Z5391 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1976,Z6208,Z1976,Z1976⟩,⟨(R u121 Z2952 121),Z7392,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4830 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5507 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2180,Z6524,Z2180,Z2180⟩,⟨Z3341,Z7769,Z3341,Z3341⟩⟩,⟨⟨Z515,(R (R Z4981 u14 14) u32 32),Z515,Z515⟩,⟨(R u84 Z1434 84),(R Z5747 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2390 126),(R Z6754 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3722⟩,⟨⟨(R u71 Z748 71),(R (R Z5282 u22 22) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u100 100),(R Z5869 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2637 u52 52),Z7012,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4616 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5410 u26 26),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2016 71),Z6272,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7630 u52 52) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4872 u107 107) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5615 u32 32),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2243,Z6576,Z2243,Z2243⟩,⟨Z3422,(R (R Z7794 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5039 u14 14),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u29 Z1568 29),(R Z5782 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6842 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3778⟩,⟨⟨(R u80 Z804 80),(R (R Z5311 u22 22) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1827 36),Z6002,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7148,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4699,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5440 u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,(R (R Z6394 u52 52) u116 116),Z2070,Z2070⟩,⟨Z3071,(R Z7733 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R Z4903 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5635 u32 32),Z1341,Z1341⟩,⟨(R u36 Z2259 36),(R (R Z6648 u52 52) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3517,(R (R Z7821 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z5200 u22 22) u26 26),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5801 u107 107) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u80 Z2495 80),(R (R Z6861 u52 52) u116 116),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3829⟩,⟨⟨(R u65 Z853 65),(R (R Z5344 u26 26) u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z6068,Z1919,Z1919⟩,⟨Z2838,(R Z7252 u28 28),Z2838,Z2838⟩,(R Z4275 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4287 u26 26),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5349 u26 26) u32 32),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨(R (R Z2873 u117 117) u127 127),Z7258,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4734 u14 14) u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1129,(R Z5460 u117 117),Z1129,Z1129⟩,⟨(R Z2078 u100 100),Z6416,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3107,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4927 u14 14) u22 22),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1365 u28 28),(R (R Z5642 u32 32) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,(R (R Z6668 u52 52) u116 116),Z2280,Z2280⟩,⟨Z3572,Z7827,Z3572,Z3572⟩⟩,⟨⟨Z632,(R (R Z5205 u22 22) u26 26),Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z5814 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6869,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4429 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R Z5378 u26 26) u117 117),Z909,Z909⟩,⟨Z1960,(R (R Z6164 u52 52) u116 116),Z1960,Z1960⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7354 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4792 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5493 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6484,Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7755 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4947 u14 14) u26 26),Z486,Z486⟩,⟨(R u84 Z1422 84),(R Z5728 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6726,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3674⟩,⟨⟨(R u7 Z720 7),(R (R Z5244 u22 22) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5846 u127 127),Z1744,Z1744⟩,⟨(R Z2607 u116 116),(R Z6972 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4555 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R Z5397 u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1987 7),(R (R Z6226 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7541,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4837 u32 32) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,(R Z5601 u32 32),Z1217,Z1217⟩,⟨Z2188,(R Z6542 u28 28),Z2188,Z2188⟩,⟨Z3372,Z7778,Z3372,Z3372⟩⟩,⟨⟨Z540,(R (R Z4988 u14 14) u32 32),Z540,Z540⟩,⟨Z1439,(R (R Z5757 u107 107) u117 117),Z1439,Z1439⟩,⟨Z2402,(R Z6769 u28 28),Z2402,Z2402⟩,Z3738⟩,⟨⟨(R u80 Z788 80),(R (R Z5291 u22 22) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1803,Z5960,Z1803,Z1803⟩,⟨Z2656,(R Z7128 u28 28),Z2656,Z2656⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨Z141,Z4632,Z141,Z141⟩,⟨(R u29 Z1038 29),(R Z5415 u26 26),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2023 71),Z6292,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R (R Z7658 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5620 u32 32) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R (R Z6594 u52 52) u116 116),Z2248,Z2248⟩,⟨Z3437,(R (R Z7801 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z584 80),(R Z5048 u14 14),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1584,(R Z5788 u127 127),Z1584,Z1584⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6847 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3789⟩,⟨⟨(R u80 Z809 80),(R (R Z5318 u26 26) u107 107),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6016,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u126 Z2812 126),Z7158,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4204 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4295 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R (R Z5364 u26 26) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨Z2878,Z7266,Z2878,Z2878⟩⟩,⟨⟨Z292,(R Z4745 u14 14),Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z5469 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R Z3121 u116 116),(R Z7743 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z470,(R (R (R Z4933 u14 14) u22 22) u117 117),Z470,Z470⟩,⟨Z1375,(R (R Z5647 u32 32) u117 117),Z1375,Z1375⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z6684 u52 52) u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3609,(R (R Z7835 u52 52) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5213 u22 22) u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1701 65),Z5820,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R (R Z6876 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4447 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R Z5383 u26 26) u107 107),Z935,Z935⟩,⟨Z1968,Z6188,Z1968,Z1968⟩,⟨(R u57 Z2945 57),(R Z7358 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4796 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5499 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6496 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3320,(R Z7762 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z490,(R (R (R Z4951 u14 14) u26 26) u127 127),Z490,Z490⟩,⟨Z1426,Z5736,Z1426,Z1426⟩,⟨Z2346,Z6739,Z2346,Z2346⟩,Z3707⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5267 u22 22) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1757,Z5855,Z1757,Z1757⟩,⟨(R Z2612 u116 116),(R Z6997 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4584,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R Z5401 u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1995 7),Z6244,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7597,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4862,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,(R Z5605 u32 32),Z1223,Z1223⟩,⟨Z2207,(R Z6554 u28 28),Z2207,Z2207⟩,⟨Z3382,Z7783,Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5012 u14 14) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u30 (R u29 Z1450 29) 30),Z5772,(R u30 (R u29 Z1450 29) 30),(R u30 (R u29 Z1450 29) 30)⟩,⟨Z2418,Z6814,Z2418,Z2418⟩,Z3758⟩,⟨⟨(R u80 Z795 80),(R (R Z5303 u22 22) u117 117),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5984,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2660 u116 116),(R Z7134 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4059 u14 14) u26 26)⟩⟩,⟨⟨⟨Z194,Z4655,Z194,Z194⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5433 u32 32),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2044,(R Z6364 u28 28),Z2044,Z2044⟩,⟨(R u57 Z3032 57),(R (R Z7703 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4888 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R (R (R Z5624 u32 32) u107 107) u127 127),Z1322,Z1322⟩,⟨Z2252,Z6614,Z2252,Z2252⟩,⟨Z3488,Z7809,Z3488,Z3488⟩⟩,⟨⟨Z588,(R Z5054 u14 14),Z588,Z588⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5792 u107 107) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2482,Z6853,Z2482,Z2482⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5322 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z6028,Z1885,Z1885⟩,⟨(R u126 Z2818 126),(R (R Z7170 u52 52) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4307 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R Z5368 u26 26),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6136,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7276 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4775 u22 22) u107 107),Z296,Z296⟩,⟨(R u7 Z1146 7),(R (R Z5477 u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z6452,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3198 126),(R Z7747 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z478,(R (R Z4937 u14 14) u26 26),Z478,Z478⟩,⟨Z1387,Z5712,Z1387,Z1387⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z6696 u52 52) u116 116),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3653,(R (R Z7849 u52 52) u116 116),Z3653,Z3653⟩⟩,⟨⟨Z683,(R (R Z5221 u22 22) u127 127),Z683,Z683⟩,⟨Z1712,(R Z5831 u127 127),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6882,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R (R Z5387 u26 26) u107 107),Z943,Z943⟩,⟨Z1973,Z6200,Z1973,Z1973⟩,⟨(R u121 Z2949 121),(R (R Z7375 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4809 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u32 32),(R Z5504 u117 117),(R (R (R Z1204 u20 20) u22 22) u32 32),(R (R (R Z1204 u20 20) u22 22) u32 32)⟩,⟨Z2173,Z6514,Z2173,Z2173⟩,⟨Z3335,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z499,(R Z4963 u14 14),Z499,Z499⟩,⟨(R u84 Z1431 84),(R Z5743 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2384 126),Z6744,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R Z5275 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1761 u100 100),Z5866,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z7004,Z2632,Z2632⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5407 u26 26) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2010 71),Z6260,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7614,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4868 u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1228,(R Z5611 u32 32),Z1228,Z1228⟩,⟨Z2213,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2213,Z2213⟩,⟨Z3388,Z7791,Z3388,Z3388⟩⟩,⟨⟨Z555,(R Z5036 u14 14),Z555,Z555⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5779 u117 117),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R Z2449 u107 107),(R Z6839 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3763⟩,⟨⟨(R u80 Z799 80),(R (R Z5307 u22 22) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u36 Z1822 36),Z5996,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2664 u116 116),Z7145,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4094 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z5437 u32 32),Z1106,Z1106⟩,⟨Z2058,Z6380,Z2058,Z2058⟩,⟨(R u121 Z3048 121),(R (R Z7716 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4897 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z5631 u32 32) u127 127),Z1338,Z1338⟩,⟨(R u36 Z2256 36),Z6638,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3501,(R (R Z7815 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z592,(R (R (R Z5195 u22 22) u26 26) u32 32),Z592,Z592⟩,⟨(R u80 Z1638 80),(R Z5797 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2489 80),Z6858,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3826⟩,⟨⟨(R u65 Z843 65),(R (R Z5341 u26 26) u32 32),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z6056,Z1898,Z1898⟩,⟨Z2827,(R Z7248 u28 28),Z2827,Z2827⟩,(R Z4256 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4334 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),(R (R Z5373 u26 26) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1954,Z6148,Z1954,Z1954⟩,⟨Z2920,(R (R Z7290 u52 52) u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4786 u26 26) u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5483,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6468,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7751 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z482,(R (R (R Z4943 u14 14) u26 26) u107 107),Z482,Z482⟩,⟨Z1391,(R Z5717 u107 107),Z1391,Z1391⟩,⟨Z2313,(R (R Z6710 u52 52) u116 116),Z2313,Z2313⟩,Z3663⟩,⟨⟨(R Z703 u94 94),(R (R Z5240 u22 22) u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1724 36),(R Z5837 u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6909,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4542,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R (R Z5393 u26 26) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4832 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1209 84),(R Z5508 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2183,(R (R Z6526 u52 52) u116 116),Z2183,Z2183⟩,⟨Z3351,Z7771,Z3351,Z3351⟩⟩,⟨⟨Z519,(R (R (R Z4982 u14 14) u32 32) u107 107),Z519,Z519⟩,⟨(R u84 Z1435 84),(R (R Z5749 u117 117) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),Z6755,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3725⟩,⟨⟨(R u71 Z749 71),(R (R Z5283 u22 22) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z5871 u117 117) u127 127),Z1765,Z1765⟩,⟨Z2639,(R (R Z7020 u52 52) u116 116),Z2639,Z2639⟩,Z4031⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4618 u107 107) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5411 u26 26) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2018 71),Z6276,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z7648 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4874 u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1265 121),(R (R Z5616 u32 32) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2244 36),Z6580,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3425,(R (R Z7796 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z573 80),(R Z5040 u14 14),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u29 Z1569 29),(R Z5783 u117 117),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6843 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3780⟩,⟨⟨(R u80 Z805 80),(R (R Z5312 u22 22) u127 127),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u36 Z1829 36),Z6004,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7150 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4703,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5441 u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,Z6400,Z2071,Z2071⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7734 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4921 u14 14) u22 22) u26 26),Z436,Z436⟩,⟨Z1355,(R (R Z5637 u32 32) u127 127),Z1355,Z1355⟩,⟨(R u36 Z2260 36),Z6652,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3519,Z7823,Z3519,Z3519⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z5201 u22 22) u26 26),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1659,(R (R Z5803 u107 107) u117 117),Z1659,Z1659⟩,⟨(R u80 Z2498 80),Z6864,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R (R Z5345 u26 26) u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z6074,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2850,(R Z7253 u28 28),Z2850,Z2850⟩,(R (R Z4277 u26 26) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29207 ok29207)
