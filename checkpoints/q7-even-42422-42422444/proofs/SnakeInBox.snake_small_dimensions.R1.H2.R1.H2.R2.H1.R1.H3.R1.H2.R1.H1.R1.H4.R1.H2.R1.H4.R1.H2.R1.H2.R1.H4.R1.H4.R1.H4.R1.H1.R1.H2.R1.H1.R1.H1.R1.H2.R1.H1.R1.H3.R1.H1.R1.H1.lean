import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 7305631303900850290696) (lf 90117)) (node (lf 87046201075363972919787536) (lf 85768618295324) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 1080962874132430900) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 1053968763756265572) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83572548509830) (lf 3187075) (lf 6272613637970259607564) (lf 83572548509830)) (node (lf 7046766601) (lf 6711328808) (lf 7046766601) (lf 7046766601)) (node (lf 14027448523) (lf 1053968763756265526) (lf 14027448523) (lf 14027448523)) (node (lf 925803) (lf 1130525561656688652) (lf 925803) (lf 925803))) (node (node (lf 12013723795) (lf 117656804573256) (lf 7674593220167616217120) (lf 12013723795)) (node (lf 837768498751226002) (lf 131949449314344) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 918839885153534016) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 1130531060557086752) (lf 2023635) (lf 2023635))) (node (node (lf 119307280507017) (lf 837753098406936600) (lf 8560289168072744091736) (lf 119307280507017)) (node (lf 140200551866543) (lf 1053936878858616876) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832803997) (lf 954875279242330188) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 1103496271203270726) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3391829) (lf 8781397851398063046664) (lf 1204359)) (node (lf 2885984291) (lf 85769960620060) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 102262634922038) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266394278) (lf 1130480481410842632) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 85770967646236) (lf 5903633724897170210836) (lf 112711552835717)) (node (lf 1053944578930204834) (lf 963875879145439272) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192777) (lf 918836583665827898) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324327) (lf 1130534358286712852) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339658901) (lf 126451891093515) (lf 7453367402570055188518) (lf 99516339658901)) (node (lf 8120623157) (lf 864785690750533676) (lf 8120623157) (lf 8120623157)) (node (lf 135804653068439) (lf 954875276826345544) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 1130531060825522212) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 8855355973274968883224) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 98964100005940) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 963886875201421396) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195163) (lf 1130522267685158992) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 8560199052099731406856) (lf 9463472261)) (node (lf 55528894275589) (lf 1080949680529866780) (lf 55528894275589) (lf 55528894275589)) (node (lf 128656552321218) (lf 117653516124214) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129454227529) (lf 1103489669972656136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433745) (lf 139647037456424) (lf 7305658333195195957270) (lf 1433745)) (node (lf 1433771) (lf 128649974579240) (lf 1433771) (lf 1433771)) (node (lf 1080978823360118928) (lf 963872580879171642) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203907735727) (lf 1130517865746268182) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517438318590189256710) (lf 918817891967893528) (lf 8560262121186212380714) (lf 84023517438318590189256710)) (node (lf 8120508441) (lf 8265006130714777223212) (lf 8120508441) (lf 8120508441)) (node (lf 66526426882121) (lf 117653784674376) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007261) (lf 1130511270018580522) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305635348) (lf 8855446045267516456984) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747289283) (lf 864790092555223092) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 8855446079352376918102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 5903588682303826657288) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3260783) (lf 7305577262904345001996) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 98962086723624) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990906280989769924) (lf 117654455762998) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16108036326) (lf 1103466580496564236) (lf 16108036326) (lf 16108036326))) (node (node (lf 14026940557) (lf 123154362794038) (lf 8560226081394077073430) (lf 14026940557)) (node (lf 16174817425) (lf 126450683035688) (lf 16174817425) (lf 16174817425)) (node (lf 1531272257522401300) (lf 8855473085556978401338) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16175194345) (lf 1130514567479771162) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677910025) (lf 810731501850624024) (lf 8191264204709729747014) (lf 1677910025)) (node (lf 1126002723126591642) (lf 954857685714108460) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622509721) (lf 123153356161096) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 1130517868430622782) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 85769960357916) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 9371900851529957670964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 128650914381914) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 6051207670890045292552) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3457353) (lf 8560009900915381501960) (lf 548871)) (node (lf 106113677893777) (lf 837755297430192156) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852101) (lf 1053941276905127988) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777063) (lf 1080992560946430052) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 3383707) (lf 7674593209172499939340) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8053506088) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 128650914381878) (lf 13893198023) (lf 13893198023)) (node (lf 925797) (lf 1130485979774369812) (lf 925797) (lf 925797))) (node (node (lf 7748434236364146507923) (lf 963886877550231636) (lf 7674728328156437577760) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 6862999537914772619308) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 1035933474257322048) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 1103486373316771876) (lf 2056371) (lf 2056371))) (node (node (lf 720660063086346376) (lf 918817891968155672) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139650863194286) (lf 837768490630168628) (lf 139650863194286) (lf 139650863194286)) (node (lf 53332690034775) (lf 1144026463994593356) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 1130525565549002822) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3539285) (lf 7969849198544423469064) (lf 1597587)) (node (lf 12013838499) (lf 954848890963263516) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 954868679756480566) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 1103466580228128776) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 105562176487464) (lf 6125039689778361270292) (lf 918828891648401540)) (node (lf 11611234469) (lf 1035933474257109032) (lf 11611234469) (lf 11611234469)) (node (lf 101553901283135817486237712) (lf 1035930175722291258) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110620845065368920025317422) (lf 1103472078725873686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 131950456012912) (lf 7674737338654227218470) (lf 117110136316053)) (node (lf 3691323417) (lf 963864884029079596) (lf 3691323417) (lf 3691323417)) (node (lf 9076798002144061571222) (lf 112156897542216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 8634031073187070640152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 8264979113515059462196) (lf 15235342531) (lf 15235342531)) (node (lf 139653010940118) (lf 116556286345300) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326235) (lf 1130534362313244752) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 8560262102494514708488) (lf 10000375941)) (node (lf 99517413499013) (lf 94562832187432) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436448843) (lf 131948912115766) (lf 5436448843) (lf 5436448843)) (node (lf 57731139051561) (lf 1130514566271811592) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695919) (lf 98965106638900) (lf 8560036930209727168534) (lf 1695919)) (node (lf 11745452199) (lf 954875276826345512) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1008908577555562554) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485231) (lf 1130531059885998102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118207768879251) (lf 1053925882802274328) (lf 8560262132181328658494) (lf 118207768879251)) (node (lf 1531963) (lf 954857684640268332) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 117655797940296) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640414) (lf 1103496269324222506) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 86322065875085) (lf 83570937593880) (lf 86322065875085) (lf 86322065875085)) (node (lf 112163408068740) (lf 963869282075738164) (lf 112163408068740) (lf 112163408068740)) (node (lf 123709890961569) (lf 9371981935014948159574) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162411) (lf 7453115184498247565320) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 8191020978444014092300) (lf 22541666230281)) (node (lf 126455045701766) (lf 1053941275965161512) (lf 126455045701766) (lf 126455045701766)) (node (lf 990906280989720716) (lf 6711623734) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449960491) (lf 1103472078054785036) (lf 7449960491) (lf 7449960491))) (node (node (lf 1319057) (lf 128649974431751) (lf 7969714100451206758426) (lf 1319057)) (node (lf 1080969475363537040) (lf 1053965465221333032) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 121510599237829) (lf 9371999934020294885434) (lf 121510599237829) (lf 121510599237829)) (node (lf 974931) (lf 1130534358689366042) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 810731503863889944) (lf 8560262136579375169606) (lf 2214797333)) (node (lf 69823350956091) (lf 963864886311043116) (lf 69823350956091) (lf 69823350956091)) (node (lf 119311374647448) (lf 131948912345160) (lf 119311374647448) (lf 119311374647448)) (node (lf 3318163) (lf 1103512763341062206) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 810733698457960476) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 8634040095779488186420) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772442787) (lf 1053965465221365856) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 7453160220494521352200) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 8560027915313891016712) (lf 286739)) (node (lf 123708011454617) (lf 8855274910680699322396) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166948361) (lf 864793387331960886) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 1144046255204073572) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 3506559) (lf 7674611223571009454092) (lf 42334217805837)) (node (lf 129204361732267) (lf 102260621656104) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 139646433427510) (lf 16040714439) (lf 16040714439)) (node (lf 827437) (lf 1130494775867523092) (lf 827437) (lf 827437))) (node (node (lf 46732801155093) (lf 1008923973335646294) (lf 8560262115688654241824) (lf 46732801155093)) (node (lf 134152566636692) (lf 7822230229749414133804) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804653084887) (lf 1008911877701107776) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 1130512369127571492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972865490711134344) (lf 1008889885857742872) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12953575585) (lf 954862082686631988) (lf 12953575585) (lf 12953575585)) (node (lf 69825498701855) (lf 1053954470105088076) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178773) (lf 1130534361642156102) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3490135) (lf 7969876220142187741192) (lf 872488965)) (node (lf 15235080355) (lf 1144000075715526684) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 105559827677238) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273498697) (lf 1103472077786349576) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647185) (lf 117656804573224) (lf 8560226080294565445652) (lf 647185)) (node (lf 95119165653132) (lf 1144019866924613672) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178595533) (lf 1144016568389795898) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090855) (lf 1130496975025029142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6641530511650192507012) (lf 702645111464624152) (lf 7969930279830390702118) (lf 6641530511650192507012)) (node (lf 4362510361) (lf 1053936877918666796) (lf 4362510361) (lf 4362510361)) (node (lf 1777753) (lf 112158239719496) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1130522264866586662) (lf 16577781975) (lf 16577781975))) (node (node (lf 12483526811) (lf 8634040080386325397528) (lf 12483526811) (lf 12483526811)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1053958868151599188) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 1103509466953613406) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 5534689831825006821388) (lf 13221666949)) (node (lf 810742502000967812) (lf 94566053412904) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 112158239719478) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 1103503963624030216) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2214731789) (lf 98965107179572) (lf 7305793441184017317910) (lf 2214731789)) (node (lf 16040452263) (lf 1053954470104891432) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 102262635184186) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 1103472078994309146) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117657878806662) (lf 774702703623634968) (lf 8781541999571487998020) (lf 117657878806662)) (node (lf 1414164371814629402) (lf 94564711465004) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865689) (lf 126450683035720) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310388927) (lf 1103509463463952426) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506572181645) (lf 1080947481506611224) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1035926877187407924) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 1053965465221333082) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309867) (lf 5534689829625983565832) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760533807327459983364) (lf 3506547) (lf 7453160222693544607756) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 102258474139688) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 123152013983798) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962027) (lf 1103486371706159116) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 139647037456438) (lf 7674593216869081333786) (lf 1543675923)) (node (lf 3691421747) (lf 128649974808616) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 918839882200711232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1666396739890462770) (lf 1130507970812559392) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233353) (lf 83567715991576) (lf 8191291228506517274698) (lf 48930482233353)) (node (lf 69823216705567) (lf 1008900881242652716) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909840411) (lf 1080990361923141704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 1103496271069052996) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777241) (lf 810733701544968220) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035945575865442438) (lf 98962758123572) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892455) (lf 8855473106447699329120) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 8559964864919107715080) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 7453232278088559411208) (lf 1106053)) (node (lf 1008911880453062800) (lf 85767947354140) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729796874249) (lf 102260621656118) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 1144040757646000230) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017453136398098442) (lf 83567715745803) (lf 8781559983183671934988) (lf 81000834017453136398098442)) (node (lf 129205167022243) (lf 1144016568389681192) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750395977) (lf 8486367067296275890234) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 1130514567077117972) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516071190675) (lf 139647037456474) (lf 8560054953404329705510) (lf 99516071190675)) (node (lf 34638307581975) (lf 8633886968994110799916) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1053947873974894656) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 1103500666968145956) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029859676187) (lf 83570937364504) (lf 50029859676187) (lf 50029859676187)) (node (lf 5033730115) (lf 98962757828660) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664121374) (lf 1053954471044661324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 1103509465611436106) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 8560181037701221892104) (lf 2483134469)) (node (lf 29140078370853) (lf 8634112140179386712092) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576194228418) (lf 105561169854518) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500755017) (lf 1103475376321282056) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647199) (lf 126452897726504) (lf 7969714098252183502870) (lf 647199)) (node (lf 7449468971) (lf 6040387624) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579089) (lf 8633995063081749282874) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735783) (lf 1103490770423824406) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 810731499300388888) (lf 8560289140584953397286) (lf 1237015)) (node (lf 8120606745) (lf 837764093523214380) (lf 8120606745) (lf 8120606745)) (node (lf 48934106603545) (lf 116554944118856) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089211) (lf 1130534359494672422) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236565) (lf 83569595334680) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 8265006135112823734324) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315920) (lf 1035945568885227606) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 1130534363923857512) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3506533) (lf 6124985642184786214924) (lf 319495)) (node (lf 56628540203047) (lf 98960878764072) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 116554944118838) (lf 121509793849541) (lf 121509793849541)) (node (lf 16108036326) (lf 1103512759717183496) (lf 16108036326) (lf 16108036326))) (node (node (lf 5436088337) (lf 9060286518) (lf 8560172038198548529174) (lf 5436088337)) (node (lf 16174817455) (lf 1008922871206674472) (lf 16174817455) (lf 16174817455)) (node (lf 48933972254741) (lf 1080966172667314234) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 1103486372645683226) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346069) (lf 7084360455804573614104) (lf 8191327254005001420868) (lf 48929945346069)) (node (lf 105015911211163) (lf 8633995055385167888428) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426767385) (lf 139646433181768) (lf 66526426767385) (lf 66526426767385)) (node (lf 1148555360443547838) (lf 1130512370872401982) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 990879889489035404) (lf 864776894657396764) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98530627489893313900199942) (lf 918833288083767348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 1053968763756265562) (lf 1859683) (lf 1859683)) (node (lf 3178809) (lf 7969660047360073564168) (lf 3178809) (lf 3178809)))) (node (node (node (lf 684626317392527492) (lf 3408249) (lf 6272586616372495335436) (lf 684626317392527492)) (node (lf 57727112241161) (lf 116553870131240) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 128649974808630) (lf 7449731147) (lf 7449731147)) (node (lf 1126030764498763946) (lf 1130512367516958732) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 10403094675) (lf 1053944576446644282) (lf 8781650062872800903194) (lf 10403094675)) (node (lf 12148170915) (lf 126451891093544) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 105559827742784) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007251) (lf 1103500666699710496) (lf 2007251) (lf 2007251))) (node (node (lf 84122774184073) (lf 1053925882802389016) (lf 8191327260602071187536) (lf 84122774184073)) (node (lf 96114251522628260181950494) (lf 1080958476085919788) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305045) (lf 128650914381896) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 1130525565414785092) (lf 3326217) (lf 3326217))) (node (node (lf 53328528744465) (lf 864776894657511452) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729259987013) (lf 1008905280631341108) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808365607) (lf 9371999954911015813216) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195205) (lf 7969687068957837836296) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7674566185375712411656) (lf 155653)) (node (lf 88521223381137) (lf 1053928081825644572) (lf 88521223381137) (lf 88521223381137)) (node (lf 57730333745223) (lf 98964100382772) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608643239) (lf 1080990361923141732) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 83572548509828) (lf 3219847) (lf 7969714092754625363980) (lf 83572548509828)) (node (lf 1400875) (lf 126450682740776) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 126451891093558) (lf 14027448519) (lf 14027448519)) (node (lf 876645) (lf 1103509461450686476) (lf 876645) (lf 876645))) (node (node (lf 14161207443) (lf 123151745351691) (lf 8560036935707285307424) (lf 14161207443)) (node (lf 1482805) (lf 1144046255204073512) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 8265096213702441074752) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 1130534359092019232) (lf 2023603) (lf 2023603))) (node (node (lf 88520954912905) (lf 837753099614896152) (lf 8781695132953935151192) (lf 88520954912905)) (node (lf 105565935583406) (lf 9371999926323713490988) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832738461) (lf 963882476483821644) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 1130517868967493702) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3424597) (lf 7969759126551875895304) (lf 1335431)) (node (lf 2886000675) (lf 918820092602056732) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 1144016568389681206) (lf 50032947060803) (lf 50032947060803)) (node (lf 8781695141208057757862) (lf 1130484879457419272) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 98965106622504) (lf 7969669061156398088212) (lf 112711552966797)) (node (lf 1053944579064422562) (lf 105559156588584) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750363153) (lf 954865381221662778) (lf 53331750363153) (lf 53331750363153)) (node (lf 61030076833871) (lf 1130488178931875862) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117108525703317) (lf 1144040758250029158) (lf 7674728331454972461094) (lf 117108525703317)) (node (lf 4362526761) (lf 94562832269356) (lf 4362526761) (lf 4362526761)) (node (lf 135804116066455) (lf 963882476215304264) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1130534359360454692) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 7896161310237346398232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 1144013269854765108) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862863) (lf 8634040113371674230868) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 1130525566220091472) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 7969930263337716285448) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1144000075715772444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128656686538946) (lf 123151745351734) (lf 128656686538946) (lf 128656686538946)) (node (lf 62129454227497) (lf 1130511267736879112) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695889) (lf 810742499986800684) (lf 7453232285785140805654) (lf 1695889)) (node (lf 1433767) (lf 131948912115752) (lf 1433767) (lf 1433767)) (node (lf 1080987069898670224) (lf 8265105217603160948794) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773485287) (lf 1130522263792844822) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 84023517546404981246148614) (lf 954846689523728408) (lf 8560289142783976652842) (lf 84023517546404981246148614)) (node (lf 11511056562061215858712) (lf 864785693166534700) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 48934106505241) (lf 1008923970718318664) (lf 48934106505241) (lf 48934106505241)) (node (lf 16779215068) (lf 1103490771766001706) (lf 16779215068) (lf 16779215068))) (node (node (lf 1279039888305586188) (lf 1008889887468552216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179297) (lf 1008923972329013334) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 6124949611188743929864) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3285391) (lf 7453151215494289850380) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 1008905279020367912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936861435992506508) (lf 1035945568885194806) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1966313) (lf 1130488178260787212) (lf 1966313) (lf 1966313))) (node (node (lf 10805715081) (lf 9060515894) (lf 8560262110191096102934) (lf 10805715081)) (node (lf 105564794618000) (lf 128649974726696) (lf 105564794618000) (lf 105564794618000)) (node (lf 119311307530437) (lf 9371981919621785370682) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194321) (lf 1130517866014703642) (lf 16175194321) (lf 16175194321))) (node (node (lf 48929945346057) (lf 8264952076524132401176) (lf 8560199086184591867974) (lf 48929945346057)) (node (lf 9224227823600260169882) (lf 8634031084182186917932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622493337) (lf 1144037459110920264) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227907) (lf 1130522266477199422) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 774704901438930972) (lf 2080595991) (lf 2080595991)) (node (lf 118211393151171) (lf 963869282344288308) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007363) (lf 1144042956669141082) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 6124994647185017716744) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8781370829800298774536) (lf 155659)) (node (lf 123708011454621) (lf 837755298638151708) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874309) (lf 9371999930721760002100) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288199) (lf 128650914381924) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 3408255) (lf 8560036924712169029644) (lf 614411)) (node (lf 90068884478223274941366282) (lf 139646432886824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1144042956669141046) (lf 14966972619) (lf 14966972619)) (node (lf 925773) (lf 1130488178797658132) (lf 925773) (lf 925773))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 8560172043696106668064) (lf 1220629)) (node (lf 134152566751396) (lf 7084360466799689891884) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441748167) (lf 105561170067520) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 1130507971080994852) (lf 1859795) (lf 1859795))) (node (node (lf 7969714099905612644488) (lf 954846689523990552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139650796044462) (lf 864790088797044788) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690034767) (lf 1008918473428697164) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 1103509465343000646) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3359063) (lf 7305793433487435923464) (lf 1597603)) (node (lf 15235063971) (lf 963856090218020892) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 963875879145439286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 1130488177992351752) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453732493) (lf 9060286504) (lf 7969714097152671875092) (lf 918828892453732493)) (node (lf 11611234445) (lf 1053947873035026472) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461298487312) (lf 1053944574500208698) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110621361578709332567638062) (lf 1130493676490096662) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516339626117) (lf 702645107438092312) (lf 7969885243834116915238) (lf 99516339626117)) (node (lf 8120623145) (lf 94564040228908) (lf 8120623145) (lf 8120623145)) (node (lf 9076770979996205891734) (lf 1035940071326974024) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 1130512369261789222) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558611) (lf 954846691940007960) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 8633913994989921583156) (lf 14161633475) (lf 14161633475)) (node (lf 139653010940110) (lf 8634085149367948017748) (lf 139653010940110) (lf 139653010940110)) (node (lf 3440925) (lf 1130525566756962392) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 8781623031379431981064) (lf 11074117765)) (node (lf 98967590576290) (lf 918828887084204072) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535388921869) (lf 8053653558) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642313) (lf 1130517864806744072) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113261375783046) (lf 864790093561856052) (lf 8781397859094644441110) (lf 113261375783046)) (node (lf 12819226795) (lf 963882476215304232) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1035930175722438714) (lf 6107619411) (lf 6107619411)) (node (lf 140203773452495) (lf 1130534358420930582) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83573018345606) (lf 1080947480969150488) (lf 7674737355146901635140) (lf 83573018345606)) (node (lf 34638576115739) (lf 963864884029227052) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332377) (lf 1144031961552699464) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563640382) (lf 1130517867088445482) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506572230805) (lf 1143997876692353048) (lf 121506572230805) (lf 121506572230805)) (node (lf 116561454579844) (lf 98962086887476) (lf 116561454579844) (lf 116561454579844)) (node (lf 123709890896033) (lf 1080981566367072342) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 7674476113383164837896) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926016521) (lf 3359091) (lf 8559955859918876213260) (lf 40134926016521)) (node (lf 126455515504774) (lf 1080962874132037672) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 128649974726710) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 1130493675819008012) (lf 7181262891) (lf 7181262891))) (node (node (lf 14027071633) (lf 128651921014838) (lf 8560009910810986151962) (lf 14027071633)) (node (lf 131954281660560) (lf 1080987063388209192) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510599237781) (lf 1080966173204283450) (lf 121510599237781) (lf 121510599237781)) (node (lf 974899) (lf 1103472079396962336) (lf 974899) (lf 974899))) (node (node (lf 1677893641) (lf 9371756720948718764056) (lf 8781623065464292442182) (lf 1677893641)) (node (lf 69823350956087) (lf 1008900880974168108) (lf 69823350956087) (lf 69823350956087)) (node (lf 123159866687640) (lf 8053882952) (lf 123159866687640) (lf 123159866687640)) (node (lf 3350935) (lf 1130534361105285182) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 810733699665920028) (lf 6375596055) (lf 6375596055)) (node (lf 963883583311200390) (lf 8855401024664405458996) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6778806341) (lf 1080987063388242016) (lf 6778806341) (lf 6778806341)) (node (lf 3211583) (lf 7674521149379438624776) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548883) (lf 3293515) (lf 6272640657369000624136) (lf 548883)) (node (lf 123708011454609) (lf 9371783744745506291740) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259970569) (lf 102259413696566) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526567) (lf 1053968764695822438) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 83571943735320) (lf 7674728317161321299980) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 1008908577555300392) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 864793387868880954) (lf 16040845519) (lf 16040845519)) (node (lf 630829) (lf 1130496974890811412) (lf 630829) (lf 630829))) (node (node (lf 46731190509573) (lf 1035945571099918422) (lf 7674593222366639472676) (lf 46731190509573)) (node (lf 4228309031) (lf 810742496966901804) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881943) (lf 1053947873035321408) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007253) (lf 1130514568150859812) (lf 2007253) (lf 2007253))) (node (node (lf 972865490711117960) (lf 83569595187224) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953567392) (lf 963869282075590708) (lf 12953567392) (lf 12953567392)) (node (lf 69825364451415) (lf 1080976068271964236) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 1130517869235929162) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 8560172030501967134728) (lf 1409359877)) (node (lf 12013887651) (lf 1008892086491807772) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1035933474257109046) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498665) (lf 1130493675550572552) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385035) (lf 9060433960) (lf 6125012669280108625942) (lf 385035)) (node (lf 1433647) (lf 112155286896680) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 918836584605384762) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 1103486372377247766) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822122132367603810436) (lf 8633778871607937433624) (lf 8560226090190170095654) (lf 7822122132367603810436)) (node (lf 8120705077) (lf 1080958476085542956) (lf 8120705077) (lf 8120705077)) (node (lf 53332287348821) (lf 1144026463994478664) (lf 53332287348821) (lf 53332287348821)) (node (lf 139654554501334) (lf 1130525563401519142) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 102265051635858) (lf 963853891194765336) (lf 102265051635858) (lf 102265051635858)) (node (lf 46734143692867) (lf 7822284277342989189172) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332690018385) (lf 116556286427220) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 1130531064717836382) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 5682263784414951669772) (lf 13221798021)) (node (lf 98967590576260) (lf 98959670804520) (lf 98967590576260) (lf 98967590576260)) (node (lf 114912724082885) (lf 1144026463994478646) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 1130525561388253192) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 102258474139655) (lf 7453367393773962166294) (lf 5435957261)) (node (lf 16040583343) (lf 1080976068271767592) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1144016568389943354) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762365821102) (lf 1130493676758532122) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1253401) (lf 8633850929201975492632) (lf 8560199085085080240196) (lf 1253401)) (node (lf 1414162721943142426) (lf 1053936877918814252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 128649974726728) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773386943) (lf 1130531061228175402) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990879889489084564) (lf 1143997876692516888) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47833655337027) (lf 1080962874132201524) (lf 47833655337027) (lf 47833655337027)) (node (lf 1013431976714698912) (lf 1144037459110920282) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326251) (lf 5682263782215928414216) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 7674521151578461880332) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 105557411676200) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 1053965465221333046) (lf 7449747535) (lf 7449747535)) (node (lf 131407411765419) (lf 1130507969470382092) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 1008908577555300359) (lf 8560036932408750424090) (lf 1812111379)) (node (lf 3959857203) (lf 131948912345128) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 954868679756546112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023669) (lf 1130512368859136032) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 918817891968008216) (lf 8781587038866296668234) (lf 5972959257)) (node (lf 96111964126363120197550110) (lf 8634085127377715462188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224275530) (lf 126451891093576) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 1130517868833275972) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777233) (lf 810733702887145500) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466157489704943750) (lf 98964100300852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616135) (lf 9371981940512506298464) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 5903651732698609958920) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 7674593206973476683784) (lf 1204357)) (node (lf 1008911880453030032) (lf 1008892084880998428) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57730333745161) (lf 1008908577555300406) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143297191) (lf 1080992561483350122) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 83571944390680) (lf 8560226075896518934540) (lf 112710479126669)) (node (lf 837765199746654370) (lf 105557948629032) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62127843418185) (lf 8633941019886220738618) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929839) (lf 1130517865612050452) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108257235091) (lf 123154362990688) (lf 7969849215037097885734) (lf 117108257235091)) (node (lf 4362526773) (lf 8855247897879028072492) (lf 4362526773) (lf 4362526773)) (node (lf 118211661586583) (lf 9371999937318829768768) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 1103503965503078436) (lf 8121147495) (lf 8121147495))) (node (node (lf 50029725442067) (lf 1143997876692123672) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 1035926877187260468) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 1080976068808933452) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 1130531063375659082) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8781541966586139164680) (lf 4630618117)) (node (lf 55528357437477) (lf 1035913684256079900) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263389532354) (lf 1144019866924613686) (lf 113263389532354) (lf 113263389532354)) (node (lf 66527500754985) (lf 1130496974085505032) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647215) (lf 126450682626059) (lf 8191075027137100775446) (lf 647215)) (node (lf 4228243495) (lf 123151745351720) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 8855355991966666555450) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192058063) (lf 1130512368188047382) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 47832447000599) (lf 83566507917336) (lf 8781695105466144456742) (lf 47832447000599)) (node (lf 4362412057) (lf 837764096744439852) (lf 4362412057) (lf 4362412057)) (node (lf 53332287348809) (lf 1053958868151468104) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 1103486373719425066) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236557) (lf 1143997876692271128) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 864790091213045812) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315872) (lf 1053959967663145046) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195173) (lf 5460866824533992112136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3457383) (lf 6272559594774731063308) (lf 581639)) (node (lf 88858040197222780681601030) (lf 918833285130780712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1053958868151468086) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108036326) (lf 1130534357481406472) (lf 16108036326) (lf 16108036326))) (node (node (lf 9731940489) (lf 116557292929078) (lf 7674737329858134196246) (lf 9731940489)) (node (lf 12953428113) (lf 116554944118824) (lf 12953428113) (lf 12953428113)) (node (lf 1531272257522516036) (lf 102262635266106) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 62129856913489) (lf 1130507970409906202) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619768329) (lf 810731500642664472) (lf 8560262135479863541828) (lf 18143619768329)) (node (lf 1126004372998078634) (lf 8855355984270085161004) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 103972048137830297584074776) (lf 123152013983816) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1148555359906676926) (lf 1103492972131467326) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2214846491) (lf 85766739132444) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 7896161325630509187124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 1080990361923141722) (lf 6913040483) (lf 6913040483)) (node (lf 3227961) (lf 8559955857719852957704) (lf 3227961) (lf 3227961)))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 7969687071156861091852) (lf 684626317392527492)) (node (lf 2751766537) (lf 117653515976744) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 131948912345142) (lf 6375989319) (lf 6375989319)) (node (lf 1126030764498567338) (lf 1130514566540247052) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12013707411) (lf 1144016568994218042) (lf 6272640670563140157472) (lf 12013707411)) (node (lf 12148170899) (lf 1080992560946429992) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1053947873035092032) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 1130522264463933472) (lf 2007219) (lf 2007219))) (node (node (lf 119307280507029) (lf 1080947480969265176) (lf 8560262142076933308496) (lf 119307280507029)) (node (lf 106115691405487) (lf 94566053871660) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 1144042956669141064) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 1103509465208782916) (lf 3178765) (lf 3178765))) (node (node (lf 87045020344130017658339344) (lf 85766739247132) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 40136939708425) (lf 9371954894725486215220) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1080987063925211232) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 8559982879317617229832) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 7969714090555602108424) (lf 286725)) (node (lf 106113677893785) (lf 85769960472604) (lf 106113677893785) (lf 106113677893785)) (node (lf 48933166964745) (lf 8855473082258443518004) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726957799) (lf 126451891093604) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 106507) (lf 3416479) (lf 8560009903114404757516) (lf 106507)) (node (lf 58827831877675) (lf 128649974431784) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 1144040757645852726) (lf 14966989007) (lf 14966989007)) (node (lf 876621) (lf 1130531059214909452) (lf 876621) (lf 876621))) (node (node (lf 12013756563) (lf 9060679752) (lf 8781397864592202580000) (lf 12013756563)) (node (lf 3557072917) (lf 139646433427496) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151174) (lf 954868682172563520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 1130494776941264932) (lf 2056419) (lf 2056419))) (node (node (lf 119307817394325) (lf 7822284261949826400280) (lf 8781695136252470034526) (lf 119307817394325)) (node (lf 139650863194298) (lf 1080958476622889004) (lf 139650863194298) (lf 139650863194298)) (node (lf 1008927826794610844) (lf 963882478497087564) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162383) (lf 1103500669249847366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3473749) (lf 8560054936911655288840) (lf 1597575)) (node (lf 11208532131) (lf 8633995046589074866204) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 105557948629046) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 1103464381204840456) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 774704907479523460) (lf 9060139048) (lf 6125012668180596998164) (lf 774704907479523460)) (node (lf 1417261) (lf 1008911876090232872) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 102260621770810) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324303) (lf 1103469879702585366) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516071190661) (lf 1144040757645852683) (lf 7969876236634862157862) (lf 99516071190661)) (node (lf 4362526745) (lf 918828887084285996) (lf 4362526745) (lf 4362526745)) (node (lf 9076798002144061571270) (lf 112156226453576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 1130496976098770982) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 8265096191712208519192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 7896044232040197341236) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 8855401042256591503444) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277083) (lf 1103509466014089296) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3293535) (lf 8560226073697495678984) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 810742494416699432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 6711476278) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 1103490769484300296) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433735) (lf 94567060504620) (lf 7674593214670058078230) (lf 1433735)) (node (lf 1564847) (lf 8053653544) (lf 1564847) (lf 1564847)) (node (lf 1080987069898653840) (lf 963872582892437562) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 131407411994799) (lf 1130525562327777302) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279848181766) (lf 963853888912687128) (lf 8781695107665167712298) (lf 84023517546408279848181766)) (node (lf 11511308763640348606488) (lf 864785694508711980) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 66526426882073) (lf 117654455763016) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 1130512369530224682) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397525) (lf 9371954879332323426328) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924366530) (lf 918833285130944564) (lf 116561924366530) (lf 116561924366530)) (node (lf 123710025113761) (lf 117655798054998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 7231754255613330292744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3309935) (lf 7674512144379207122956) (lf 1122313)) (node (lf 95668720124038) (lf 98962757812264) (lf 95668720124038) (lf 95668720124038)) (node (lf 990906280989769868) (lf 1053959967663112246) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1925227) (lf 1103469879031496716) (lf 1925227) (lf 1925227))) (node (node (lf 1187977) (lf 126452897726518) (lf 6125039693076896153626) (lf 1187977)) (node (lf 131954281660588) (lf 8053801000) (lf 131954281660588) (lf 131954281660588)) (node (lf 121510330785989) (lf 8855491099955487916090) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175145169) (lf 1130525562596212762) (lf 16175145169) (lf 16175145169))) (node (node (lf 5972893719) (lf 810731502521712664) (lf 7969930297422576746566) (lf 5972893719)) (node (lf 1564735) (lf 954857687056285740) (lf 1564735) (lf 1564735)) (node (lf 123159866687700) (lf 126450683117640) (lf 123159866687700) (lf 123159866687700)) (node (lf 3252619) (lf 1130525565012131902) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 774704902646890524) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 8265105214304626065460) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007331) (lf 131949449314394) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 7231799291609604079624) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 6125057697579801018376) (lf 286731)) (node (lf 106113677861009) (lf 8264979100320919928860) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 1080962874669400116) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288167) (lf 1144042956669141092) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3441023) (lf 7231889365801174908940) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 864793387331960872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 131949449314358) (lf 16040714443) (lf 16040714443)) (node (lf 925741) (lf 1130491477332590612) (lf 925741) (lf 925741))) (node (node (lf 29139004497941) (lf 1035944471588290644) (lf 8560181050895361425440) (lf 29139004497941)) (node (lf 134152566751380) (lf 810742495758942252) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748119) (lf 1144019866924826688) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 1103489671851704356) (lf 1859763) (lf 1859763))) (node (node (lf 972865490711134356) (lf 963853888912949272) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1581121) (lf 98960878780468) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 8855446073854818779212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 1130531063107223622) (lf 3293455) (lf 3293455)))) (node (node (node (lf 873787397950718084) (lf 3408215) (lf 7453367386077380771848) (lf 873787397950718084)) (node (lf 11476983971) (lf 1053928081825939484) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 105559156588598) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 1103469878763061256) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 253969) (lf 112159246352424) (lf 8560181044298291658772) (lf 253969)) (node (lf 95119232770189) (lf 1080969471201902632) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 1080966172667084858) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110621361578709332299202606) (lf 1103473178237517846) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136348821) (lf 6346382606463792283672) (lf 8560181054193896308774) (lf 117110136348821)) (node (lf 8120623129) (lf 1008900880973873196) (lf 8120623129) (lf 8120623129)) (node (lf 9076798002144061472918) (lf 1053954470104891464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 1130514568285077542) (lf 17114783975) (lf 17114783975))) (node (node (lf 102265051635858) (lf 963853889181499416) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235375299) (lf 837768494790950964) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621446862) (lf 8855446078252865290324) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3490077) (lf 1103509466550960216) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 8560289124092278980616) (lf 13221601413)) (node (lf 94569074278532) (lf 94564711235624) (lf 94569074278532) (lf 94569074278532)) (node (lf 5167996997) (lf 963882476215304246) (lf 5167996997) (lf 5167996997)) (node (lf 66528037642281) (lf 1103500665089097736) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 963869285364187188) (lf 7969849206241004863510) (lf 1187857)) (node (lf 16040452267) (lf 1008918473160097832) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1053944574500356154) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 1103469879971020826) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 963853893275631750) (lf 83570937102360) (lf 7969885260326791331908) (lf 963853893275631750)) (node (lf 34638576050203) (lf 94564040376364) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 123151745499208) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563509310) (lf 1130522265135022122) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223348365) (lf 1053925883742339096) (lf 88521223348365) (lf 88521223348365)) (node (lf 954875284410613892) (lf 1008905279020531764) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709622460577) (lf 1144031961552978006) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244331) (lf 7969624018563054534664) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 8781316788803793485836) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 98964099989544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 8053801014) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 1130494775330652172) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1712273) (lf 128649974431755) (lf 7231871359099246788634) (lf 1712273)) (node (lf 131954281644176) (lf 123153356161064) (lf 131954281644176) (lf 131954281644176)) (node (lf 119311307415701) (lf 9372026955618059157562) (lf 119311307415701) (lf 119311307415701)) (node (lf 811091) (lf 1130494776672829472) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 837753097467379736) (lf 8560289158177139441734) (lf 5972893717)) (node (lf 69823216705591) (lf 1035922479141044268) (lf 69823216705591) (lf 69823216705591)) (node (lf 123159866671256) (lf 139646433263688) (lf 123159866671256) (lf 123159866671256)) (node (lf 3514795) (lf 1103490773510832196) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 7527082315773431414812) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 963869284357554228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731139018789) (lf 123153356193888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 7969669054559328321544) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 7231871349203642138632) (lf 548899)) (node (lf 864779649611399312) (lf 864776898415689756) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 57730333810761) (lf 918836583665713206) (lf 57730333810761) (lf 57730333810761)) (node (lf 127008828350631) (lf 9371999958209550696550) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 810731504870522904) (lf 8560172032700990390284) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 1053944574500093992) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 864793389076840506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 1130507970007253012) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 126452897726554) (lf 8560036937906308562980) (lf 46732801187861)) (node (lf 4228309015) (lf 8264952087519248678956) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415303) (lf 105561170149440) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007221) (lf 1103496268921569316) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 1053925882802536472) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 98962086740020) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 112158239916108) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 1130522267282505802) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 7674737322161552801800) (lf 2483101701)) (node (lf 15235113123) (lf 1053928081826021404) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 1053947873035026486) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 1103473177297993736) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385031) (lf 123154362794024) (lf 6125039690877872898070) (lf 385031)) (node (lf 3154468903) (lf 116553870278696) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 918836585276473402) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 1130507970141470742) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230220957885309074) (lf 8855139800492854706200) (lf 8191327237512327004198) (lf 7822230220957885309074)) (node (lf 3557105689) (lf 94566053494828) (lf 3557105689) (lf 3557105689)) (node (lf 48934106603593) (lf 963886874261880904) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121032793) (lf 1103509463195516966) (lf 8121032793) (lf 8121032793))) (node (node (lf 12483518610) (lf 9371909843336049639448) (lf 12483518610) (lf 12483518610)) (node (lf 46734412161093) (lf 7896071253637961613364) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 1035944470581657684) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 1130534363252768862) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3375461) (lf 5903624713299868942348) (lf 73735)) (node (lf 56627600613411) (lf 837768490630152232) (lf 56627600613411) (lf 56627600613411)) (node (lf 121510062301387) (lf 963886874261880886) (lf 121510062301387) (lf 121510062301387)) (node (lf 108807751456828358694338600) (lf 1103509461182251016) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731785) (lf 102263641554998) (lf 7674728322658879438870) (lf 2214731785)) (node (lf 12953444525) (lf 112158239719464) (lf 12953444525) (lf 12953444525)) (node (lf 14430134419) (lf 1008908579166224442) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 1130494776270176282) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13745439023113) (lf 774702706844860440) (lf 7969930296323065118788) (lf 13745439023113)) (node (lf 105015911276715) (lf 94566053642284) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287234073) (lf 131948912263240) (lf 53332287234073) (lf 53332287234073)) (node (lf 1148555360443678942) (lf 1130534359763107882) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 990879889489084556) (lf 810733698323644444) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630687899719) (lf 98964100153396) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976446263456) (lf 128649974808666) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506485) (lf 5903624711100845686792) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 8559964867118130970636) (lf 79791760605869319544422404)) (node (lf 2751782921) (lf 4832280616) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 123153356161078) (lf 5302214727) (lf 5302214727)) (node (lf 129207851638955) (lf 1103489670241091596) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 1035930177937129530) (lf 8560172040397571784730) (lf 1812127763)) (node (lf 3959873587) (lf 8053882920) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 963875879145504832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056437) (lf 1130514567882424352) (lf 2056437) (lf 2056437))) (node (node (lf 5972893705) (lf 83568923951128) (lf 8560262138778398425162) (lf 5972893705)) (node (lf 96114251527134608856825886) (lf 1008900882584829996) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1558297154224275482) (lf 1144040757645852744) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 1103500669115629636) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293661) (lf 9371756723147742019612) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 1008905279289163828) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 8855491120846208843872) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 6125012661583527231496) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 7969741112153366380552) (lf 1335429)) (node (lf 1335331) (lf 85768618442780) (lf 1335331) (lf 1335331)) (node (lf 99135754527527676485877828) (lf 1035930175722176566) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805189808295) (lf 1144042956669255786) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 85770966990876) (lf 8781587004781436207116) (lf 112711552868493)) (node (lf 1053937981860438178) (lf 918839882200645672) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 44535388905489) (lf 864793391090106426) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574823) (lf 1103500665894404116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339626131) (lf 126452897726564) (lf 8191210143922015158310) (lf 99516339626131)) (node (lf 3691421737) (lf 810742498980167724) (lf 3691421737) (lf 3691421737)) (node (lf 135804653068487) (lf 1080969471739166784) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 1130525563267301412) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 8265060162915189489688) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1053941275965177908) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 1144026463994839116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 1130534361910591562) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 7674755336560062316552) (lf 2483200005)) (node (lf 55528894308389) (lf 8855491083462813499420) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053955576194228418) (lf 112155286896694) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 57731273269289) (lf 1103486371437723656) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 81605370723245044590002182) (lf 128651921014824) (lf 8560009908611962896406) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 6711476264) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670284) (lf 9371864826031473524794) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192058031) (lf 1130514567211335702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836371475) (lf 864774695634141208) (lf 8560172049193664806954) (lf 47830836371475)) (node (lf 8120705065) (lf 864785691287486508) (lf 8120705065) (lf 8120705065)) (node (lf 66526963769431) (lf 1080980466318344264) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 1130507971483648042) (lf 2056379) (lf 2056379))) (node (node (lf 15944730714125) (lf 1008889886126374936) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 8486367063997741006900) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025212121) (lf 117655797973078) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 5534653800828964536328) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3309929) (lf 7010429357724455305228) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 954862082686615592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 116556286296118) (lf 121510062301381) (lf 121510062301381)) (node (lf 16108036326) (lf 1103463281961631756) (lf 16108036326) (lf 16108036326))) (node (node (lf 10805715085) (lf 117656804573238) (lf 7674755344256643710998) (lf 10805715085)) (node (lf 16174817453) (lf 116556286296104) (lf 16174817453) (lf 16174817453)) (node (lf 1531272257522515988) (lf 1144016568390025274) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7584161873) (lf 1130511268944838682) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214797335) (lf 7822230218754297856024) (lf 8781695121958818873412) (lf 2214797335)) (node (lf 1126004372998078618) (lf 918828890037256236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709622509781) (lf 1053965465221333064) (lf 123709622509781) (lf 123709622509781)) (node (lf 9408965512754617893054) (lf 1130514569895690302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214846487) (lf 1008892084880736284) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 8265096207105371308084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181475939) (lf 1144040757645852762) (lf 7181475939) (lf 7181475939)) (node (lf 3277113) (lf 5682272789415183171592) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 8559982881516640485388) (lf 79174032212100)) (node (lf 7046766629) (lf 6040240168) (lf 7046766629) (lf 7046766629)) (node (lf 7449731143) (lf 8053882934) (lf 7449731143) (lf 7449731143)) (node (lf 1126029114627145898) (lf 1103496267310956556) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 14161191059) (lf 105562176946240) (lf 7231871362397781671968) (lf 14161191059)) (node (lf 12550824099) (lf 128650914381864) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1080969471201968192) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 1130525562998865952) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929289) (lf 83570937217048) (lf 8560289163674697580624) (lf 88520954929289)) (node (lf 140200686117051) (lf 1035922480349102124) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101304989) (lf 131949449314376) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 1130534361507938372) (lf 3195149) (lf 3195149))) (node (node (lf 87046200935750735069642768) (lf 918820090991263772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852103) (lf 1035926877187637300) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798918) (lf 9372026976508780085344) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 6125039683181291503624) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 8191075019440519381000) (lf 548869)) (node (lf 123705863938201) (lf 7084387479601361141788) (lf 123705863938201) (lf 123705863938201)) (node (lf 57729259986953) (lf 1035926878395613236) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777095) (lf 1144040757645852772) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3359103) (lf 7231871351402665394188) (lf 221195)) (node (lf 58827831894059) (lf 131948911968296) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 1080992560946430006) (lf 16040730831) (lf 16040730831)) (node (lf 876589) (lf 1130534357749841932) (lf 876589) (lf 876589))) (node (node (lf 14161240211) (lf 112159246712908) (lf 7305793446681575456800) (lf 14161240211)) (node (lf 1387137825643986964) (lf 810742494550982700) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 963875881427320896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 1130496975964553252) (lf 2056403) (lf 2056403))) (node (node (lf 119307817394313) (lf 864774699392434200) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019871287689390) (lf 1144008871808794668) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1826911) (lf 1008918473160212556) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1130522267014070342) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3490133) (lf 8781415865796572561416) (lf 1335443)) (node (lf 11476967587) (lf 918820093944234012) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 918839882200645686) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 1130485978969063432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095555379332) (lf 102263641554984) (lf 7969687075554907602964) (lf 918820095555379332)) (node (lf 24741897609229) (lf 105559827677224) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 102261292859450) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438291535) (lf 1130491477466808342) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235077) (lf 1144042957273284714) (lf 8560172046994641551398) (lf 117108257235077)) (node (lf 8120705079) (lf 954857684640120876) (lf 8120705079) (lf 8120705079)) (node (lf 8191327264458147414166) (lf 1008918473160097864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 1103486373450989606) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897477251082) (lf 954846690597830680) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 837768492777685044) (lf 14161600707) (lf 14161600707)) (node (lf 123160269340878) (lf 963886876543598676) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293467) (lf 1130531063778312272) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 8191327221019652587528) (lf 13221568645)) (node (lf 99517413499043) (lf 94561624227880) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921925) (lf 128649974579254) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738601) (lf 1130512367248523272) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695879) (lf 94567060668460) (lf 7969741119849947774998) (lf 1695879)) (node (lf 1958063) (lf 139646433034280) (lf 1958063) (lf 1958063)) (node (lf 5839167571) (lf 9371909862027747311674) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485263) (lf 1103509462121775126) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84023517546408279781031942) (lf 83569594925080) (lf 8560172060188781084734) (lf 84023517546408279781031942)) (node (lf 11511308769137906745368) (lf 918828887084433452) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 53332287332425) (lf 1053959967663112264) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 1130514568553513002) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397517) (lf 1053925882802765848) (lf 88521223397517) (lf 88521223397517)) (node (lf 954875284410613892) (lf 954862082686779444) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709890961617) (lf 1035945570093285462) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326247) (lf 7305541231908302716936) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666164741) (lf 3342703) (lf 7969660049559096819724) (lf 22541666164741)) (node (lf 1035923583015338118) (lf 1035926877187244072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 117655797940278) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960523) (lf 1130491476795719692) (lf 7449960523) (lf 7449960523))) (node (node (lf 14026940553) (lf 126450682740747) (lf 7674566195271317061658) (lf 14026940553)) (node (lf 131953073684624) (lf 139646433181736) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510330785941) (lf 1053944575440011322) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507124957392) (lf 1130531060154433562) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 18143619751945) (lf 8855247886883911794712) (lf 8560226107782356140102) (lf 18143619751945)) (node (lf 35738356244535) (lf 8634040091381441675308) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008925627905638552) (lf 128649974808648) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260675) (lf 1130531062570352702) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 774704905868115996) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 963869283015376948) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442819) (lf 1144046255204073562) (lf 15772442819) (lf 15772442819)) (node (lf 3506491) (lf 7305586267904576503816) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 7674584199774221926408) (lf 548875)) (node (lf 123705863905425) (lf 8633913981795782049820) (lf 123705863905425) (lf 123705863905425)) (node (lf 57730333745221) (lf 1144013269855305780) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608413863) (lf 131949449314404) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740152582149) (lf 3473791) (lf 7453250294686092181516) (lf 24740152582149)) (node (lf 90068884532267569981440010) (lf 102259413696552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 1144046255204073526) (lf 14966972615) (lf 14966972615)) (node (lf 827469) (lf 1130493676355878932) (lf 827469) (lf 827469))) (node (node (lf 46731190542357) (lf 116557293224020) (lf 8560226086891635212320) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 7527082324569524437036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 1008911876358930496) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 1103490771363348516) (lf 1728691) (lf 1728691))) (node (node (lf 972861642219094152) (lf 83568924098584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592289) (lf 918833285130797108) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701911) (lf 1008918474770874444) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 1103512763877933126) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3424599) (lf 7674728314962298044424) (lf 1089541)) (node (lf 12013854883) (lf 85769960767516) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1008911876090232886) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755045) (lf 1130491476527284232) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 116557292929064) (lf 7674755343157132083220) (lf 385041)) (node (lf 11611185293) (lf 105561169854504) (lf 11611185293) (lf 11611185293)) (node (lf 123709085573325) (lf 102262635036730) (lf 123709085573325) (lf 123709085573325)) (node (lf 110621361574202983892762670) (lf 1130494776001740822) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136283269) (lf 702645109585575960) (lf 8560199068592405823526) (lf 117110136283269)) (node (lf 4362510377) (lf 94564711317548) (lf 4362510377) (lf 4362510377)) (node (lf 9076798001593970114710) (lf 1080976068271767624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 1130517866820010022) (lf 17114783959) (lf 17114783959))) (node (node (lf 10470252690) (lf 8265105198911463276568) (lf 10470252690) (lf 10470252690)) (node (lf 8338874188302428700867) (lf 864790089333997620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139652943757518) (lf 1008922872817385556) (lf 139652943757518) (lf 139652943757518)) (node (lf 3178785) (lf 1130534362850115672) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 8781695088973470040072) (lf 11074183301)) (node (lf 98967120789636) (lf 1053936877918584872) (lf 98967120789636) (lf 98967120789636)) (node (lf 42336231399437) (lf 1053954470104891446) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 1130522262853320712) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1140957193) (lf 98965107015732) (lf 8191210135125922136086) (lf 1140957193)) (node (lf 12819226791) (lf 112156897542184) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1080966172667232314) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762366017710) (lf 1130491477735243802) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117657945956486) (lf 774702702415675416) (lf 8560181070686570725444) (lf 117657945956486)) (node (lf 1414164371814629418) (lf 1008900880974020652) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48933972287513) (lf 6711623752) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310388959) (lf 1130525563669954602) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506840682645) (lf 9371999915328597213208) (lf 121506840682645) (lf 121506840682645)) (node (lf 116561924366468) (lf 98962757976116) (lf 116561924366468) (lf 116561924366468)) (node (lf 1013431976714764496) (lf 1035951066443415642) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260715) (lf 8559919828922833928200) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79790579942186610048679940) (lf 3424627) (lf 7231799293808627335180) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 1144013269854748712) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 139646433181750) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962059) (lf 1130496974353940492) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 9060679734) (lf 7453232287984164061210) (lf 1204243)) (node (lf 1466419) (lf 126450683117608) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1144016568390189114) (lf 121510330671253) (lf 121510330671253)) (node (lf 679987) (lf 1130496975696117792) (lf 679987) (lf 679987))) (node (node (lf 2214797321) (lf 864774695634255896) (lf 8781695123058330501190) (lf 2214797321)) (node (lf 69823216705583) (lf 1053936877918961708) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909905947) (lf 1053968763756265544) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 1130512371275055172) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 7896017197248293535772) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 9371909858729212428340) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13134550210374361710628) (lf 8634112177562782056544) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277119) (lf 8191029983444245594120) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 7305658325498614562824) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 918820090991411228) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 48933703852041) (lf 963872580610506806) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 1080990362460094566) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 83571943850008) (lf 7674755338759085572108) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 102262634922024) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 8265006138411358617658) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 1130512368053829652) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83417800140907063963435012) (lf 128649974726663) (lf 8560262117887677497380) (lf 83417800140907063963435012)) (node (lf 3691307031) (lf 810742497637990444) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 1035933475465379904) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1130517866685792292) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 1080947480969412632) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 1008905279020384308) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 8855491109851092566092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 1130525565817438282) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 7969885227341442498568) (lf 4630585349)) (node (lf 1351717) (lf 85769960849436) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 1080969471201902646) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243881) (lf 1130494775062216712) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 385055) (lf 9060515880) (lf 7305631311597431685142) (lf 385055)) (node (lf 4228243499) (lf 117653516124200) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 8486421110491804434490) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090799) (lf 1103489670912180246) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957885309060) (lf 702645112806801432) (lf 8560262118987189125158) (lf 7822230220957885309060)) (node (lf 8120606761) (lf 1144008871808253996) (lf 8120606761) (lf 8120606761)) (node (lf 66526426882133) (lf 1008922871206674504) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264484952) (lf 1130531060959739942) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1286173) (lf 1008889885857890328) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 864790090541957172) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 1080980466855444564) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326241) (lf 1103512766159634536) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3391845) (lf 6051198665889813790732) (lf 188423)) (node (lf 56628540153895) (lf 864790088797028392) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 1008922871206674486) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487591464) (lf 1130531058946473992) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957257) (lf 105562176487478) (lf 7969876227838769135638) (lf 5435957257)) (node (lf 16174669997) (lf 963886874261880872) (lf 16174669997) (lf 16174669997)) (node (lf 963886882651390098) (lf 9371954898024021098554) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9372022478413690945710) (lf 1130496975293464602) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677910037) (lf 810731499434704920) (lf 8560226106682844512324) (lf 1677910037)) (node (lf 105015911276699) (lf 918828888695078956) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 8053801032) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148555360443678910) (lf 1130511271360757822) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 990878240020267148) (lf 85765531172892) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687883331) (lf 1144013269854912564) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013430876934635680) (lf 8053882970) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522869) (lf 6124985639985762959368) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869320014209030) (lf 3375481) (lf 6125012663782550487052) (lf 79791760605869320014209030)) (node (lf 7046766631) (lf 112155286749224) (lf 7046766631) (lf 7046766631)) (node (lf 6375989323) (lf 126450683117622) (lf 6375989323) (lf 6375989323)) (node (lf 1126030764498763978) (lf 1103490769752735756) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 10134659219) (lf 1053944574500093959) (lf 8560262112390119358490) (lf 10134659219)) (node (lf 12550840499) (lf 1080990361923141672) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 1008911876090298432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 1130517866417356832) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929301) (lf 83569595039768) (lf 8560289160376162697290) (lf 88520954929301)) (node (lf 96114251527134608588390430) (lf 1053936877919043628) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558295504352788506) (lf 1080992560946430024) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 1130522266879852612) (lf 3293449) (lf 3293449))) (node (node (lf 35736342700049) (lf 837755296490635292) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933166964805) (lf 8634085131775761973300) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 1053965466160939104) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 6272586614173472079880) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 8560036922513145774088) (lf 1597573)) (node (lf 2617548835) (lf 1053928081825792028) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1053944574500094006) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 1144046255204139120) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479093893) (lf 85770967105564) (lf 8560262104693537964044) (lf 112710479093893)) (node (lf 1053944579064430763) (lf 954868679756480552) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62128917192781) (lf 9371810782835944980538) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 1130525562193559572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 9060679780) (lf 7305793449980110340134) (lf 117110136283283)) (node (lf 3691421721) (lf 837764092583657516) (lf 3691421721) (lf 3691421721)) (node (lf 122609976533143) (lf 1144019866925072448) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 1103509463061299236) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 8633995044390051610648) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1080962874132054068) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 8265105231896812109908) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162395) (lf 1103500669920936016) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3162463) (lf 7969903241739952013320) (lf 4630814725)) (node (lf 55528894341157) (lf 1053928082765594652) (lf 55528894341157) (lf 55528894341157)) (node (lf 128656686547147) (lf 116553870278710) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642341) (lf 1130507969201946632) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 9060679720) (lf 6272640665065582018582) (lf 1187975)) (node (lf 7449600047) (lf 126450682888232) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 954865383637680186) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203907735759) (lf 1103496267982045206) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84022336846697872777953286) (lf 83567715876888) (lf 8560181056392919564330) (lf 84022336846697872777953286)) (node (lf 8120705049) (lf 7527136367765052981292) (lf 8120705049) (lf 8120705049)) (node (lf 53332287348761) (lf 116556286296136) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056413) (lf 1103489672254357546) (lf 2056413) (lf 2056413))) (node (node (lf 18143888187405) (lf 8634085116382599184408) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 8855301945472603127860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 1144031961552732246) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 5682227753418909384712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3342697) (lf 7231790286609372577804) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 963869282075574312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 117653784674358) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908966) (lf 1130484879725854732) (lf 1908966) (lf 1908966))) (node (node (lf 1187981) (lf 9060433974) (lf 7969930271034297679894) (lf 1187981)) (node (lf 16174653585) (lf 117655797940264) (lf 16174653585) (lf 16174653585)) (node (lf 1531270608053633044) (lf 8634112156672061128762) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192074449) (lf 1130512368456482842) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48930482233367) (lf 7896017195049270280216) (lf 7674755370644922777670) (lf 48930482233367)) (node (lf 1126004372998013082) (lf 8265096202707324796972) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 119311441764505) (lf 1080987063388209224) (lf 119311441764505) (lf 119311441764505)) (node (lf 3187075) (lf 1103496270666399806) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 1053928081825529884) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 954862085102796852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181492323) (lf 1080992560946430042) (lf 7181492323) (lf 7181492323)) (node (lf 3309881) (lf 5903633718300100444168) (lf 3309881) (lf 3309881)))) (node (node (node (lf 83572078723204) (lf 3506553) (lf 6125039685380314759180) (lf 83572078723204)) (node (lf 57727112224777) (lf 123151745204264) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 139646433263670) (lf 7449862223) (lf 7449862223)) (node (lf 9224444022773874507946) (lf 1130517865075179532) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10403111059) (lf 116557292929096) (lf 7453232291282698944544) (lf 10403111059)) (node (lf 12550824083) (lf 1144042956669141032) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 105561169920064) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 1103509462792863776) (lf 2023651) (lf 2023651))) (node (node (lf 119307817394327) (lf 1143997876691976216) (lf 8781695128555888640080) (lf 119307817394327)) (node (lf 140200686117039) (lf 8855491092258906521644) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832804045) (lf 1144046255204073544) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 1130514570432561222) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919820304) (lf 963856087936057372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874311) (lf 1053941275965554740) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777123) (lf 1144037459111116896) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 7231844327605877866504) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c3368ee0a4df038c937532182fa01fa8dcd1b91c554c7e24380caa63b124c2d5531b8736005a98cc04300fd4b6e06d92daa62f03e49245315a62a4c5c72f81b91cc54c5e0df81bb1d154c567468ecf037a399a951ceef03b6077476b92611d611a9e95180590f161f0c05e86a704c54a1605e92850f951f2644087c8a627036c03c5311808a01fa987c73b1e8e48147a2530d8e7610fc22b844500620252985c2230bf6098a984c8750f814c1e7588e931c764c160aa813ea6071ecc980c8750ee54bfe3368f2ca5fb1cec23c847d1e5a481479552fb80ae02f495481468fc322243f052f98bea17ec7c652f7862e320222bc73b240a10fc73c84571f054bd679685fb1efd4bce441877ca5e33cbc9368e6ca5df1cec76a8ee10bf6481476f52eda5ae476a42acdc110a94bae7c192bd1f454ba634e86971bc54b9e02580a4a5cb220c3e552a7a54e1f02971c05925854af624792bca5c3076c0dd80bd012a4b7e3c288810ef54b7602680a8a5b7010405252d98e7a1cec39c8ce30d32337a96bc05f0e7e4b5403d817d02f2074a96ac73f0082010c0eb475f80621da4039825d0ede00543af87fd07b549b6240926ca54311e423e8f7e8f7b201c3b5c0bd0ed61e3a3b4c7bd0f8a1d7c3b4876f100a4a82969c78901791d9605e87850f121d7c3b2876f10024a869508072a5a30e5c967c0bd07b61e24966c87510014b2e7a987351e994b263e2884710094b1e02c805b1e554b1610e82a2a587088c12e526d8e7649b2960c39b0a060f8295ec73925794afe01382a2a57b147c2d752bba40a3e2295cc0f525494ade02291b0a56b01bc001813ea56701148e352b18902032a957d2a901794a9695280bca55b21d43cb52ab80c201f2954c797254f21d43c452a58f164a8e8fa813ea543001c1ed529f8cda3af294ec08701123b5a94dc1cd24b54a664408794a52f015c01a80d502b64a5603780bd24bf497c3b747a590c61e923d8c7b10f794a4e0f1813e838f071c93d529191021ef2947c05d00f14a3644187a0a38b111439d8739240a116c22b8f911efa3ea402d846f072e0fd49448fb5091616ac2d785b109f64712945c8810ff94a26237805b03ce02f43c287890ebe1d9440b8801094e16241ec5287817a1e84942c8830f0d49ae935878ca5071cf439c838701960e3423581fb250302f493fd25f0f5d49f6020807ca4f71cf40d85279858a0e2a93bc0f7029549d63cc88630f8549ce09f806f24e31e543d8c8810edd1e4e0fd81170f62220c3c9526f82fa01ea936c457087d49ae12d92698ed21f12933c7c5017a1da43c652618e7a4982129c2cb053d092e125801d04a5499639e8739058a0e441c352638446096a930c0ff0369497e4408784a4bb06dc0dc81bb1d423a1c92dc0490149496639d847b08ee495e7c892051f39495639e8739018a0e2a929c061059e49461128264a49f011c03e524d8e321d2c8cdd19b0e6d492e02391b0a4931cf40da5247858a491639e87390715490e35c8756a42b154c250864b242908c611782310e21026e2c1809a8edb1db443f52418e261d0a91fc71b0c721cda0e0c19d038148f638c874ca4771c9c1ea8504a47347bc01652379046137291ac7250e9948ce38984cd0abe160409184f2a4631c4c17b8129061948be26484dca45b14ec1ea916a90df21bc37847ab8f56208e43e88228fcf20ec42987e6a457207c41ac889106948a641a888910ed489e2ba92258de220e443e886ea447207c415c8891055488639e835d06be0bf414e521f85c20b64065409b8412026c0ea521d8e5614fc09d8506a4371c1437b91a2a4330b2c14d521785920a7290ac7370b72131643d887d109d12f625e80c30989484e29a9211898e136a907c01b00520f1a906c229044e0d82905c35d06c2089c165829ca4130df41ae52078a3e1464084407f80ba01fa296c3a50a59481624483a50885480e38a830aa403480482183ff206d48068fd9045080640d21b0c73d06c147fe39c8742a3fb030c10b51fb882a0ff481c51f980c60fb439883eaa3ef200c8fac8630f3118061f686010c161c428f9c2f7061547c6063802ca3df08a41158710a3db018c24483eaa3d7122c22151e981c605f410a51e78dce0b1c8f2c4930195478e07e84d6a3c315ec23251df8dfe1c2c29451dd88da12aa8edc0e302fa085a8ecc0e300ba061c03d51d7830a15b28eac17723a703dc09951d18af611a28e7c4850985473639c873b0e7a33a28e5c05d2393039403e51c780ba01f28e2c3d9094e470e3fe91c19102205a8dfc119048e00b28dec72d0cb146ee16386d48a5b122421d45278a5a1c0429345cb8b961d0a8dcce490ae2394a2dfc2170b7e1d0a8dbc5290a4e1cc48da51ab873e46aa8dac4832367018c1ce83eca3630174073807c8b8b171424285aaa35f017424183eca35b0174073807aa357114c8d4c4810875469e24183eaa34b1c1c37c91a38b061d0a8d0c2cd053d467e116829a90af221442b519d8af61d0a8cdc8771b8322244434dad820e06ba6d2cda51b5a14dc6e04da58a7a15246d25199899e1344016519785ea0d9c1a75195845a0b2413651938b12132c2b951918a7a1504621518fa31a0c9c19e8a7f0a7a29ea8c6d18d065630ac29e8c2ea31b2a8429e8aa4a3170c9c19e8a86a313341c688853b19fd461e24d84a11b1d) (ReplayFast.packedGroup 6 0x3bbc0dc8e92a78f111425353c582aa05029e1c05502b605029e0c01d04cd4efe0ac93231dd14ef6336843094631ce43a3857114614df615b937ca7771e2443a8801072a00ac02a83fb26ea0f6a9dcc73b1036207443a87f310021e3c1ed80bd072a0e6c15b93b788863d1a9dad29d1dae3b8c15b91c18b6a47029d9d301103528260dd8a08a7630a34349842ca7031ce439d9380a75f0adc1a68013002a06a4214828e8ecb01543b253ada40a3e5a9d5c50325f54cee0ad933aa5434a847c884751f394ea63c280bca74f49b47ae53a5880212b29d1c34d19914e869028f5893bb06ec2da89dca73f4e7c15e82bf1e514e7e79c82bb1ed54aee95d8f96a73b3d2c1f884c30dca18829cdc7391e7a3d1c3a385711bb94dde2fd9376a72719b49c953998e721cec39e8747069a19a467453978cda33329cad26704b94e4e1458693085d221613a825c90db221443686f0a7230da4538538f84460d341528288a71b1b9417553738e721cf49b9836706d6334a9c5c7390e7a30b4686836d19294e2602a8271006a01ba9c3c34d06e54e1627d85b10b514e0e7aa93551e454e0630d86d6a6ff19b47cb537d857e3d529bdc3151eb94de618a8f3ca6ef0fec1ed53758be2099a95ac5b5095949ce02a92b5108e1f1412d8011000a49ca95ac0550eee1e6c95a525988fe4962953d2a704c13c0678086e11e054dce39c873d18de0da460c537190c61fba93fc0bd24fe08029b7c2a505c51a8e0ee927b0e7a06d407c873f03de076406f80ef036e0ad41118089027e1e543cc888110c61ebc3c587c303fa02f413185b10e7a06d4010873908d61a8c06585ab058e49647da536d908e1f429b5c6e10d9d4d9e9b38ee8a6ab089c9aa536980be144c0a65367869a3d523d3c1e5010e1e9a3fdc8750ff54d961608f24a6c71fcc40353618dc20baa9afc73b0e7a0aac14f47a786e6068c3f888470f4d4d7696f80bca6b7220c9acc7870179470605e84ad23821e129abc2c70dcd4d5639d873d05520a82981d30303f53b0e77d8ec2a6a74c043bf535181ea04fa9a7c34d05114d3626585890ae94d2e0309250a6931aec38286fd269106c639f873d05860b8c06f81b1249203e40ec53498c3e120c373534185820a8a605c73b0e7a302a3f1c8850fc54cee02a80d503ba07ec09f8e8da55a1eca744c73d03621cfc92480f903b202349308e8d1d12059c753531780ba010c8e452e7903a1e0e3f98782a4bf00c401a8e631d173b4c06f82af05c5322e06f82af25cd1dae3b5881c981708b416482a2939f1bd4384830c924f07bc1c943719d8a1d1c7654209858609920acc371262e08241b6934102b21bd438487390e760c3418e8c0a91db1bf438388e98a5e05fc2924371a6824c5c1048d1b26761ce439d873d11d2322c4768c6b06de0dc49a48927139e054c1028211036231cc745858d00663b942d585c508d6123c7718edf01ae1004747c0bd24be01c24e7c9272682082498b89cf1d1e3a2c93081611d113a3e1049317139e05ac493c92704124c5c9a08d1b26761cf47158e2324c2389c0d8820502ae273a493c73b26824c5c1048d1b2676056439f86f50e121cf438380e3124e08140c38a0303620c342798e8b173a045462d4927924e1cfc37a87090e761c1c4e78079008a011c18784f718f22e7462d823d02223a3a9a4d349041106ce00d804103b206ca9a0c2090e7a4d0407c81b3038a4d2277dcefb1d4e05c47134efb82c6057c7174ec39d863bec0ad8e4ea693346c99d836507254d0610483651a364cec9a093491c564c5c493815904ea09ec9a549278e721cec493836d11d54d2e76992511da94d260c18392a6834c5c10493311d46273c0b093191c55273e39c873b12f20db44e7533180be49da98bc2091a364cec1b2873b0e7a23e499893171d464d0407b814b268f05dc1c953458dc61b4a98bd31726831cf439d86f50e124d041868baaa6831cec39e8c1f063a0562998c73b0e7a307c18a82088edb1db4413525185864942997c4c50b750826923873b265e082461a81590e7a3b6c9988393066a25e410281b0a65f1bd4384873d248e3b6c9979340a687183c135534182b21cec195831d181147362ba88bd911620de44288368413056439d833d064632220acc6f50e121cec39e8159155608240da80f9150a0c6c1868a6884131ce439d8aff0e7a2a540ac8aab06d208220acd34302b208269a08eda82b34d0c9a291cd03de1cec571873915fe22f439e81b50362006c07c8205041608244a48ae900f216349a385bb02c6056471153478b1a2134428888510a620dc44885750dd21d329a1c73b0e7a2a5439c934315fd21ee43e887aa68b1cec39e8a950e722bfc9a0933d26870db45425341a4ca473299fc78d01794cf676d92611d69473692391cc9043221441051cd8e7647341c98aaaa6730bcc1a851cd8e762a141938afc9a370e3439d873d1a364ce48e6533b8e761cf464d8d1b8e721cec99d836706da346a99dc7390e76322c1b48c34a6730dac60f53378e46163c3a653359eba11e47b55333804e4922998c6f50e121cec39e8b9d265f0c3407c81b4a65b0b0414f532b86263b520e4c73d006200cc7398e9501f207240d9532985ea0db41a8529b81ba4a6a746c15b02aa3a340e38e5ea64f1fa43fa883d0ae9221e444888724794c963418a4ca647)) (q (ReplayFast.packedGroup 6 0x1ce439d873d18160a8c7968027043a089c15e8f13017a09c401a87850f12220443a876f0f8201bc12d815302960e2c9ed83191eb9068639d92e103424814246843f08863e242228395073e3de41fd94171f465066163940f891a1cec22180250e72503c3695417858e11bc06b87390e761b4c36b86d90be212a48e1942683430b1c9db82c725c23e8c0d094231e9e50640f281db282e3d92a0cc73925c23e5c39e941d283150a613c9394a84b11b402a839b2849507639c873b0dae17c423680d7010e015415b80bd0f0e1e2444188750f421f2c40087c1275e509c7c493810c0e3ccca0e8fb2a84f0154a12c40107b5508e39d87390da61cf414f82a300464b7616f80ca83434b847cb8fa3034249147b241a1a5c212447c484010736030c23680d70342021c02a87390e7607949fd8f4f056e02f43c287870f1222044418875102e1f2c40083db0be21b3c36c84a9088a1094223844b051a3de474082a525b94fee02a873b0e7a302c1518f33044e0aec9fd8f1ca5c30b1c97053f9a7f202f2a09c1e7010e015406b8471280a02f47b78785081a2204a08c81709515036343828ea5c31ce439d941325c14ffe39d940ca5c31cfc39d941127fe1ce439d94110da64b842b8873d1eba50861c39255243d50469708571091a5042a0ac2dd053d4b8639c873b28264b82a06c443004a503a970c73f0e764b8424693ffa82a10fa970d2e1056e50342b881e70342021c02a87390e764f6c7c980f501ae11c405e87850f0e1e24440888310ea205c3d087cb10021f040d193ff0da61b5c36c85f128363dfc9c08f2d0632088c13153ff9f2611c406b80c7018612447bf840126ea4ffc14452e18ae2079c043873b25124b8424680250885503639c873b28265032a07c73b281e10faa06c05f03421cfc39d92e1056e5034246843f0886032ca0fc39f01be11a2a06c57103ce021c02a87390e763e4c06b8471017a1e143c4888110ea205c40087c1281a1b4c36b86d90be2506c7bf93810c0e3cb47cd941d84f24b0aa0dc47101ae015420084ad0b120f7aa06c0870ae23e4c06b81e700aa11c405e878910ea20043c388830f961e843c28881102e1dbc02f80c309223dfc200937505124ffc0d180ef0026000c1ec8071281713ec0a9814ca6eb015410e801504460f6c9ba8f2ca7ff06dc39f82a527fe0294055804d08c14ffe7c984710e7e1ce439e84651cf6024465e858d094d496e0db80c3037206ec74c925b1cf54b862b881e7010e4a24a06930f27fe4b82944c73b0e7a3e4c7a3847118160a8c9fe821d044e502a0d0c19f03424a24a0d82d326363d92a0dc7390e7a4c6ca0cc38b1ec9505e9328efca5130b1c9445403804a032a944d289276f121c39c873b26894a269db80870e7e1ceca01848d087e110c2228395073e11a4046941705660b4c9d39289279d505e39d9403091a10fc39f941588860e7c23480252801500e9db857128214ede2b8873b0e7a0d34a018023004a031406382a3276d4c6e04387390e761cf41a68f4f18160b34a0682a31e663e5c10e822705763c7413880352636504c7d1531b80aa1ce439d80d708da4e5405e85f10f0e1b5c44184910ec24c6c7c45413890e4d12a08c7390e7a3d74169838aa4d749ac05e540f8972032aa01c571033e021c39c873b0e7a0d34a0193cd18160b34151821d044e50347bf940b09064d12a06c73d0e760b34151802b091a110aa05c0550e721cec7bf8f931e5a3c4c24880d708e20aec13886d70be24e52a01c34d0ae206740cf808700aa1cec1e8847b25c24ffc24b80eb090e50247a393ed087e033c01880cb088a0254159935ca7ff11ec2b880870e7e1cec9fe848d087e110c2228395073e11a4a0180dd280a032c1668f4aa7fb015439d873d1e8e3e4c60582cd01ae4ff2970c47b07a215c404380550e721cec9ff8497090e50247a38eef27da10fc06a8031088a4b8415993eb0da5502624387050dfa1ce439d8c0b059a1b4c36b86df0c494ffe23d8571010e1cfc39d873d27fe123421f8443088a00ac1ca839f08d20234a01940527da501e16682a2a80b021c944c0d708024a22a01c2b32803037c06553ff80aa1cec39e8ef51e8e3e4c06a8c0b059a4ff615184011e5a089c15d8f1327f702f4138803527f31e249808072a7ef1ce439d86d327021b8c7c153f59f6a140c76553f38e0e1bf41e8852f0e723cf47588f4f1eaa140c3a38dbea7e33a049368fa2a7df3a1c9368fa8a74f3d947b08e730ae24e9a9f6cf4f1cde3d2c2b8926d1e8d4fae3718f4aa7cf3b2c9f38f6aa7d31d1c3338de2a7cf03d49f2c34d03514f8e7c88ef3254211cc0dd8456a7c33ad475e93af27794f7e3c5886310861e1c441880d1e7a4c3c7778f4f1eaa10ac3a384450b3216c42da84bf1e954dfe3a3937ea68f1ce479e8eef27923d3c7aa87470b3207d40f88d0d268e26ea3c7c78f01794f761a693b18cda4ebc9d853db9d8a15c475e53d99f6a15c492b53d79d9611e475e53d5a7aa0adc15c8f5927023daa9eacc0b1e7a3d149c0937ca7a74c3c23c8f54a7974df49e553d18e721cec36993810dc63e242388f82a4af1cec92b53cf8e763d647b292050ae23d729e6d30f0ae23d3a9e5cf3d05723daa9ddc44327760e7c7ab4371a53a1ce439e93cb19a606a407a8370a7974d9c1a68eb11e9e1d1c281859ca793) (q (ReplayFast.packedGroup 6 0x1cf42c694411ec20e1ca02838d03fd1fbe0f38087069a0b0c3f780cf01ae4fbc3a387390e7a2a640358cb08fdf0adc14187ee99db509c1ef83950b124f1c22047efa4b2015405e878d108e21943c588630fde0184676874706ea0e3497880610d5a1b6417580df24a20ac41724ced9e46496402a80bd0f16218c3f7878910ea20043c28881102e018439d92051f223ea470a8375071a33b4978c5f104d533b602a80bd0f1221d440087851102205c39d942728360e5436c844319c7030c17548fb93ba4b840d088fb19c633b406780d7058a4e9a676c1a125c2277447d8ce30e760324221839f072a0acc92c81e7010e015405e878910ea200416281a11ed601549e78f2926ee3d5a671c73b0192110c1cf8395087e111415986fd240a1c14314925903ce021c02a87390e7a0d3467680bd019e035c22b93ef0e8e338c2fd92f099db0acc37e87050c52079c39c873b0e7a1e2c43187ef26861d1c1bc8ce319d21a5c67694131532095c7958f2f0be61b9479b53438f16218c3f7878910ea200492c80551e723e447be934307f6164c1ec48fba5c223eca0180d5019e035c9d394059e46499477b54038342496404381e713ba23ec7b582b900aa02f43c4887510021e1444088170f5e1bf439d92e1240a1c14314873f0e721cf47919403288250146718ce90d2e510c66bcf5924ca3bcc2e98cd6a88710042fd92b51e5249947765405810e079c15c8055017a1e1444087af033a5014a1954418e76481439c873d0b1a38547ac838724ca0e34779816f040150163c288810f5e5014663cf59198e49942da8ef2a8671ce439e8f29070e49941c68eed03f705bc0fd54058f1a211c43282b90bf650c2791c73b1e45500e39c873d27ff0e2c7b04cc78e721cf47ac838724ca0e340ff8ef291f7068437e873b25c24814382862913ba079c04387390e7a0d3415b94030e8e338c674869719da331c47d80d7280923ee3a3925900aa02f43c2878b1102218c40b87ef06f20dd41c688fa998f12049ff48fb8e8e1ce439e873b19d21bf490287050c52338c34b8ced11f61cfc663843f0886032c9ff941e998f1d1c39c873d0e761bf490287050c52338c92c80c3090250cc2fd8cc71e5d50ce1898f2a998f1ce439d873d19d21a5c2fd8401095a4ad42d885891dda086c4768cc6a807500c06780d727dd500e79c82b724b2015405e87850f121e2c440887510c6205c40087ef0e7648147c89259268638547d48f23890203b4782d4030885385602a84010e76164c2c683d9094e0e54222844093bb1ce439e8e1513ba302c79e82cf0715277679182c11e46068470a8f6b25c2065439f873b0e7a50e4151802b044e110c2409433273e0af47828f2f26be499473685d303aa3bb413d89dca8671cec39e82a30056110422284430902089c14f82a5240a49640f3808700aa02f43c288810ef650caa02cf2f0bf63e0a9f6c73b0d321a7496c819d14713dae9238f6a9e47385479e92451c2a0b1479e4e159e460b0c79182c125c21cec79180c908860e5421f8445056606849e68f55280a385406793ec9e474b840d09439287a3c8aa1fc73d0e7232c2a1ecc0b24b2021c0f3805526fa02f43c6884710ca3d543a394310be250ee030826aa86350c435754398e761cf406680cf01ae4fb41518023019612049af8e7e9e4706841b2939f0e764b84902925903ce021c02a873d017a1e14440877b1e46385414f82a3054a00ac1138443088212042229433a6be50cca1bc031012d50ce73f8e6d1cf239ac20085fb04e21d9270ac7470342496404381e706ca4e7c02a80bd0f1a211c43286fd0e764b8490287050c521ce49e68f250bf63854a18c6810d593c8e043873b0e7a3d5414f82a3054a00ac11384411e4611148e28035012e3a1a970c57125c250c497082c3034215c47ce874728663d1c1a68f2d06261ce439e8c22a8670b04970534386260de2970d343034215c47ce87390e7a4b84a19942d1e8e1ce439e834d0e8e23eca1ac0ed019550ce0d085711f3a4b847a382b9268649640f3808700aa1ce439e80c3286602f406a80cf1dea39ec9328f5d069a1d1ca1a82e715320abc13d8f12a86b120c7bf87390e7a1b949a48f9b0be6338aa19c1a10ae24b847a393430e721cf4a16942b8f1a211c432878b10c61fbc7ce82b924b2079c1a6874706ea0e342418f7f01863e7417586d90dca1ab42f98f9aa83b3e7438286fd0e721cf4a1552e1834215c47ce925903ce021ca0e92e128455076067935f1cf54d0e0d0857124b2079c04380551f26035c9a182b3017a1e2c43187ef05823d1ca0e9431858a3d72a0ec2c30ae250747ce542b8c524bd467153438ae23e4c06b81a11f3a49640f3808700aa1ce439e934328463d1c15c80bd0f0e220c3e5942b00c250b47ce834d0e8e032c074942f9f261cfc39c873d0ba63bd466bc5b519ad50ae39c873d285650b61c58f5ca8573cb411182b9010e0d34a06d40d0511508e02a873b0e7a302c1518f2d004600ac10e8227057a3c4c13893950be20fb497a53438ae23e4c06b81a11f3a49640f3808700aa1ce439e80c7018612541e892e11e8e0ae405e878b10c61fbc9a1838b279d4d0e2b88f9d0572079c1a6874706ea0e34a0e82eb26861b9aa0ec34d03ce0ae43a383790ae2505e1898f2ca5c3031c0d085711f3a49640f3808700aa) (ReplayFast.packedGroup 6 0x220c40687cb0f424ec479692f5044609d49ca53b1869a0adc0f2808727614e964ee82b7010e079402a80bd0f0a220440b81a10e721cec9e982c327823e7424986d3276e16ac36c8f930b624e929e0c06113ba0adc04381e500aa02f43c4887510021e1c44187cb0f421e144408817069a068439c93af278e1004a128ce507b217c42228425089613ec9e0828d0b5e0a94061849301523a1a9e9c3d103421c1437e87390e764f4c7ce849327fb0b1c36986d727e31b8431253d393ba0adc04381e500aa02f43c4887510021e1c44187cb0f421e144408817069a068439c93af27a6346c9e385af0b560b1c27d8fa907b217049eec4051f5d4f4e02a8739080233941ec842509f60a3c2d7822309263ce29e3c0550e721cec68d85af0b5613ec1ec83e1080a17c436b8fa90b823eba68dc48509263ea2672c0550e7210041ec9385094d27760f281a1010e1cec39e89dd0916110c0158ce52682107c987847d08de3d54a0c8f4a99cb122c39d844300561cf49a08739091616ac2d8873b08860e7c1ca843f088a107c02a930f1e8233941fd87fd1002220443a88170f12129c05e8f4b0566503c9be49dd8342277468d93c708fa4a849e98063058239aa9e3cd1b057e07940d0808700aa1ce405e878910ea20043cb93c718163d1c9788f45257a123c75885af01ea13ec287814102c63d32978cc0b07364bc4672c0550e7216bc2d584fb07b210142008ce4a5e30b0c6058061090a3d2c9789424a78f346c15f81e50342108c9af53a780aa1ce479592bd091e3abc2d780f509f6143c0a081631e611fbe79885c11e5d108e0438055017a068439d873d05824d5466b829f05460a94011821d0fde39ac2118f7e9cd71cfc39c848f0b5e16ac065850f01da03a42eb44238f0e220c3b0878511021dec04380551e2239e401a84228fdf021c02a80bd0f0e220c3b0878511021dec735803527063cb4736839b0fdd4e0e02a85fb04e24e52735c78711061d843c288810ef6021c02a8f131cd60e6c01887ef8fde024a9afc2bf010e079402a80bd0f1221d440087391e8e3c949bb8f45257a123c9af8eb0a6ef015439c839b0bf60f84a1284fb1e964cee24285ae9a3706844ee87390e761cf47aa8f9d18163ce49bb92a108da109c95e8fa91d96171468d80f506323c0c60f819d26754dde7aa8c0b06ca4e7c0f2808700aa3de405e535f8b5e03d418c84fb25f53de63c488750f821e14440876f1eaa302c79c8365273e015439d873d27060b04138821f27120a8c12d81530046009c18c814b1d9527760f280870e721cec24985ab0b62277460582d127021b4c36b8f4525861b643048f791ea61ff42038881102e12b49f552c3a5863dfc7a2846d28123e0a961c3d108ea11bc7a394091f253de639c84930b5e13ec2d580550e76331c1cd83e107b217c420284010dae0b34672cf4b0b823d32663c3d11e8e50249fe49dd8e72124c2d785ab0e7e1c1437e873b058e1b4c36b86e30dc21894031850f0bae23ee07480ca8f9b03d40fdc31925f506860d081fb0f9a23ec66388f593ba021c0f2834d11e9277606780d727e123d639d920519ca3ed47c4847d0572015405e878511021dbc3c4887510021f0447a80610f0e220c3e5881705863c8c7d189dd1e3b4bc4a1349dd85721cec1ca801508820a3c222943f0d3212a247acfb505723e2423e80550e0a1bf439e8f330c52088c2fd826311ea0f6c1ef8319000e13ec762807102a6053a47dc1a103f63ed439d87cd240a3e2423e80871e9e3c744ee8f6503ca23ea78ec1fb1e9e1f34160943899cb1cec9028f8907f610047bc91ab1f4523ee39d92051f120b049fd8f2308023e8a3e6c1a103f63ed404387050dfa1cec39e8f9711f6033406a80cf01ae3bf47408fa324ca3d9466b8f4f0cda0d3447c87cd0586032c2418f8919ca187c7d985f319bd3396161873b0e7a1b9454a82e704f60abc78e47cd8e721cec39e8ce9019e3a0466b8f4f01ae3e8c0578fb51e66088c14787cd10ea1f04961869d0bea33949a1c6e51f654b0e05780550e761cf4961806b19554b867998fb50e0a1bf439d873d1f1238563148ced8bf6337a66bc2c126bd23ee0fd8f9711f6331e9238f6493bb1ce439e82cb071523ee0d081fb1f6a11e4043805503ca0afc05e878711061e843e5880d11f6302c9ee8f4e91f706840fd8fb508f2021c0f28055057e02f43c388830f963ccc47d8f4f0cda0d34111828e91f707ec0d08fb508f2021c0f28055057e02f43c388830ec21e14440877b03f6021c02a873b0e7a0b049af829f05463a04152821d0062108ea1b809308461fbe0cd801683f7068497089dd11f61fbc0fd80d5019e035c9d382cf280907ee0d09259010e079c4ee92e111f61fbc7b582b900aa02f43c4887510021e1444088170f5e1ce439e82c31e4607ec9ff8f230e76481439f87390e7a51046748cd70f1b015439d840103fe1a5c70a41ff8802015439d8cec83f70b0c791808703ce0ae402a80bd0f0a22043d787390e7a06740ff8f61070e50141c681fa83ff0b0c02a80bd0f0a22043d7873b240a331c02a80bd0f0a22043d788170f1221d440082c303fe1cec200878d1962385625684a90b1211141ec8395088132c639c873b15331a5c6bd478d80aa02f43c288810f5e205c3c48875100207fc3c6884710ca50c20ffcf230e72)))) (q (q (ReplayFast.packedGroup 6 0xf4439d87850f12220443a88171002129c1ec83df088a0e5421c92f4996310040cd83d1070e28447b5847d0dfa1c1431481a10e7216ac2d885af09f6021c02a839b07b21ff4400888110ea1ebc40b8789095a129c2128cb1033e067405e8cb785660af4a194cb18db21ce439d873d19d21a743be4afb95ee2bec3508b02870f1ce4064873d03360684247838713bb0e2c7ac43878e72032439e819b034212141c393fe8eff112425443878336068424580c90e721cf4a1689dd033606842498f6b070e10043bf49dd8342122c064819b0e721cf4a16846b010e066c0d084931ed60e1c15c8055033e02f43c4887510021e14440881708021ce41cd942507b213ec2d485b1095a1a74658477f8e761cf43368caa8efb1cf496c8ce0870f03240cd87390e7a0e1c605842387163cf21c3c19b0342124c7b5848b091e121423580c9010e015438286fd0c521df41c3877f0846335c79e8f2524ca0af49bb92a30f79108e0cd8e73084649940ed8e668eff1cfc046844b08ca1dfa1c3c7390e761cf47a392f51eba0a7c96c838705ba33823bfc7390e761cf465c8cbd0d4232da3bec19b0342124c7b5846b01860324063808700aa067c0ce877d08ae108c66b8f3d1e4a499415e8eef02de4a0a211c19b0342124c7b5848b08d639bc2118e6c8efb066c0d084931ed6122c2358f471e5a108e15e842288af00c41cd844b012a1dfc3be88751106200440c8ce48337068439c873b0e7a066c06680d5019e035c9d8834d13ba4fbca07845727fa171477a8ef31dda018c95e94291d4e3c0ca18c3190cda307a9fed3ef0b0e1cec39e8f831f264bac7978063063250a460f866d1f514fbe242848f1f0527760d0819b01aa033c06b93fd27620d3406687050dfa1ce439d873d07a227742d5940f14224fb49f7862924da10fc77b8f2f08b6170c2fd8a091951503e030943893bb068424589dca7fb1ce473f85c51ccd4fb61e887050dfa1ce439d873d142218a49db85c51dea3c0c776866d19d94ede7c98fa90cda10829d8c739238a17147778cd71ccd471673f8cd71e9538567aa8cd71d0d284638286fd0e721cec9fe49dd8336035c06781a10e761cf42428d1b1f2639fc66b8f4b069a19b4655873b0e7a01ac54a48f98f421f2c40693b088430f4438286fd0e761cf470a8f2e8337068439c89dd069a108424585ab033623e492d873b0342122c22187390b560094a148a109eef1a1c1444a118e76122c21f9205083e065439f87050dfa1ce439e92570c5211cc22b8f83011a171425a93e303aa28449f68a1291f3066c0d087390842122c2d589dd069a0adc23e846f11f2496c39d848b08860094a144a09880a0fec7bb48f98e7606842458443073e1ce421f8087032a1cfc39e8f7d238a4fbc7d483fb0b8a3c0c0ea8a088337068439c8421091616ac2d784fb0e76110c1cf8395087e11144ee82b703ca021c02a80bd0f0a1e244408875102e20043cb88f90336496c9d3530d881a129a92dc73b08860e7c012843f05863c8c06580df23a1066e210873b0342122c221839f240a1ce42d5843f088a0e542d784fb13ba0adc04381e500aa02f43c28881102e1e2443a880111f23dbc01b878711061d843bd85b104461f3400b8ebb0336144c9868f87082e129a47cc05519ca0f6420283fb1eee17047b9442193ba0d340f281a1010e015439c925b08d616bc27d93b708423dfc03192bd0a1e3af47ca80f502c605043cc88630f9e23e41618e6aa7030b449c048f99d7a11ac15b87390e7a3cb41118319051e308c35294291f3910860d089dd24b64edc39c846b0b560d3439d873d08f211b42108427197223e4a0794311f5212dca1cc2c3019550c616893f6a81f1cec39e88f908d650a4a078f390632307aa14c7050dfa1ce439d82c70da61b5c73593f0a76f0f4423a846f25423e4c9d2c2c7276d496e4ee82b703ca068404380550e7202f43c38789110621d43d087cb101a1e5c92d93a527623dfc95e848f1d7a16bc07a84fb0a1e05040b18f94a74b496c4ee82b7010e079402a80bd0f1221d43cb87851102205c0d0873926ea16bc27d941328324e9c9d287cd1efe4af475e54198e7216ac2d88f8ca8271ce49ba85af09f601547c8940f0a1e03d40a081631f5d3e3616187390e764fdc9c086d30db21b8425684191f194e960d0873926ea16bc27d89dd056e021c0f28055017a1e2443a87970f0e220c3e5834d274e088c14784250f9a4e94a0752eba5d63b029d2c2c72749503e7c892bd1d951f360f280870f994e969ba8055017a1e144408817274a500c7c8940980c639aaa01c0550e721cec36986d70dc61b842f894291f4d4e9639c93750b5616c42d7873b23ba129c36c84170da63ebc2878f90a6eb123c2498f90a4b7277415b808703ca015405e878910ea20043c38883101a1f2c3d0834d03421ce49d293b124b616bc2d584fb27824dd41ec53c1880a10047ca85c11f254dd63e58087002a19a4147525b93ba0adc04381e500aa02f43c388830f421f2c40693a527624f04030878910ea20041a681a1019212147c9840126ea0a2415284010192018404381e500aa02f43c4887510021e1c44187a10f0a220440b876f1e3a030c064808700aa001c00980710346054c0db925b05ce3bd436c91fd27a716c425653c1a74a0f444ee82b7010e079402a80bd0f0e) (q (ReplayFast.packedGroup 6 0x15438286fd0e721cec1e8846f08020684508939f0c520dc47b28f291ed6079c2fd80bd1bba37643c287890d32220443a8817100212b42c7880686e30f440d08a11273e10042378199010e065402a873b03ca02f43c387890f16220c43a88630f422004421880709f632c40748dcf0886009401480cb058205441b84dcf8f1221d440087871106203437e83d10e0a18a42378199010e373ca138eab25ea17ec2158f31a77a112c736cf2519ae39b2755c19908021cf47bc8e91869a32926e7c73907360f5c7cb8f9d19c31d1c6ee4cb180aa11bc20083d114221e2443a8801100e1e1c441880d0f421e1444088170ede079437e87050c52066439c873b198e32c421f8443088a0e5425492e9284d32c624b873f0ba6100423783d10332021c658942725ea17ec2188f331dda1a5c95a4cc7892e1cfc2e981990e7a3ed47818f790b6a4e8a658c199010e0154003801307360f5c03881a51dea07c46e7480787a20f641ef83950736338497a8f9c8343100423783d10332021c02a87050dfa1ce439d81a11eca3ca40f388071ed64e7c31485fb017a37746ec87850f121a644408875102e2004256858f07bd201e064846f0332021c02a87390e7612347ae839b100e50942f885f70d9e1b847b348078ffe20044418875101a1e2421580bd08960ad43c1ce7319ae3cf20d0c40108de0f4424b808700aa07943c1939f092a02f43c287870f12220444188750ede1e844008cb109f6331c0d0880702a605dc03880070066509c75085fb1d21068606381990341331e04381e500aa02f43c5886310861e1c44187a1019206640ca873b0e7a0dc49fa93fb26aa0a8c2818eab043a4e0c7574cb18f1221d4400878711061e843c28881102e1dbc0f280c3080211bc0cc808700aa1cec1ec83df072a001c009844100e206a40d2844502a60d340db84a71ef216c40f885fb042e3bb23c1c1e50192031c237808700aa1cec39e8cb10f0613ec66380bd056e0aec7998f250a0613f41518eaf1e623b26013817f0299331e3c184fb091a0794064840108de066402a87390e761cf43c287870f12220444188750ede205c3d088010336509c2f886cf0db21b8425689dd100e054c0388003194a35642c7931a900f031c0a74783891a0794064840108de021c02a873b0e7a361c05e82b70576331c792839b19ae0a7c1ec8e6d054a201c2258783286d361e02a87870f12220c43a87a11002066c1ec4cb1891a079423784970332021c02a873f0ba632c405e82b70576331c7998f251dda335c2da84651cda112c6c34cb1891a0324063840108de066402a87390e761e1c3c4888310ea1e84400819b07b2509c27d85f10d9e1b840d089dd93ba17dc79985031d5d27767d985031d910e1e06381a182a2079406480870e761cf401380ef01ee0a8c0d481a5069a4f220cdc1e50332021c009839b03520d3466341998342066c0cc80cd01aa035c21c82c524ca3bdc2428cb083333dcc4ee819903421ce41c385ab0b5e066c210937701da503a9bbc73f1f06143c2eb52d98f5e0802951c0f527853dce9238f730d2a06640cd873b1eb24b6490293349ee727740d08739070e16ac2d7819b1ed61cfc39c873b14220b1c210850f0da61b8c2eb49dd8e723dcc39e82c30716066c1c381991ee627747b5847327aa4a8a4eec7390e7a0b449c089dc9ee7066c7b98f6b08e6491c96cd39f254706640d08739070e16bc27d819b010e0154941cf59257a143c75a8f6301ea078c0b19255817a4aa40a04f73870e068465eca11058e502265bc0bd0f0a1e2444088750ede2004038800707b110e639c8438941f0e541cd8ce11f2510e67b085c51de1108e168843883330f440d08739070e16ac2d7819b010e015439e819924b60b0c5078421196e3dac95084230572399c05e942d0cda32f2733c7390e7a076c1c58ef0997b0e6c161806109f6015439f87870f12220c43a880d100210b41ec83e1088a0fec2f88267003a00aca0780ed0bae3dcc2ae83c68847302c39c873d084532de16187390e761cf436986e328423d82507c1990586068439c83870b56496c0cd873d285a066c02a838703421ce42d784fb0b5616c40cc82c3080210e47b5846f010e1cec39e839b07b21ff4400888110ea205c3c484a70896109450780bd033e32aa507cc0b057239bc06f940e887311bc39c873b0da61b5c36c85f1197906661e8838703360684043805514223dac23e8439196e1fbc40088750f1202f40ed819908423bd477882c52809108639c85c524ca3d820ccc19b07a20e1c5088f6b08fa021c21c8cb700aa06843f7880110ea1e2405e8199033e076c3fe88810ef6065439f87390e761cf420f93ed276202340188095084a108450785c503a91fbe23e83d10e7216bc27d85ab00aa1fbc1ca839b19c24bd49e083de99c31cec2214cb785660af49cf8f2f01da32c692a80ca8fdf11f439c85af09f616ac02a83d907c210142fd87ee8873066c1e8838714223dac23e81a10e7216ac2d885af09f6021c02a8401196210e465b85fb1cce3ca415c9265017a076c7764cb780aa0e1c0d087390b5e13ec2d585b103360f445088f6b080232c421c847d0dfa1c14314808707be33843fe819f033a220405e87af196d399e1e8873b0e7a4bd42fd84431e4a00ac9a04ce188fa4b6465ec3df1973470c256443988fa) (ReplayFast.packedGroup 6 0x3b247998f390e8e4ddc6ee83d51ab13b260f2808700aa02f43c488750f8203240cc87390e761cf476485fb199637741a6836d0e8e3d3c96282629d9307940438055017a03240cc873b0e7a3ed47d48f79090250ac755c34d0cd633326e7c0c9018e07940d08199010e0154246848709223e4c7d18f2f1f060e6c15d80bd0f0e1e2444188750f4220041b892c107b60f84760840509f63e841c3888582fe053a1b8c7390e7617c42fb86cf0dc23e9a0d0c1a1110a0dc479481a10332021c02a87391b9e16bc2d58cbd09f616c49cf8f6b25061c1437e87390e760f442008cb10bf618a43fe8ddd1bb2220434c88170959373e0cc8087091e124c2458f591ed63d742fd839b284a4e3c3ff8d89910620321b8c1a106e22216235846f08e611b465e925686e307940d084970332021c02a873f0e721cec44285af0b5613ec65e939f017a1e1c3c4888310ea1e843e5880d10021e5c658837128264e9c0319205257a143c3e693e10bae3b249af4ce58582032a1b8c7390b5e13ec65e808703ca015405e878910ea20046588787110620343e587a10f0a220440b876f0b5616c439d8f2b1f221f3475d85131f0e105c253844506e210fc7bf43718332021c1b8844b277a39e466b8f44996301542008806910b07940d08199010e0154247849309164e7c05e87850f0e1e24440888310ea205c4068801110a3cac7968f3907363cc46724885810e079402a80bd0f0e220c40687cb0f0a22043bd848b091e03240cc873b0e7a221420093751efe32c4217842b0cda001c6e74885810e079402a80bd0f0e220c40687cb0f421e14440876f0dfa124c382848f0c52122c0638199110a3dfc65883710855221604381e500aa02f43c4887510021e1c44187a10f0a22043b781990e7a22141a681a9199603bc009800301ea17ec1ec807128163b2a442c08703ca015405e878910ea20047bc935f0bf64d543b2942504e23c4a0d0c4970332021c02a873b034222147428d891eca3ca47ac81e700c648147ae931b273e3dac05e87850f0e1e24440888310ea1dbc3d0880d0f2e4e3c1ca8013002a3aac20b83eb07da3d8c27d85f10a2e4e5475a806d02814c6e39c873b058e1b4c36b86e127fa17c47b38f3d08320ad49ff4e858e7611c423692ba9b13079444281a10332021c02a87390e7a3a149cf80bd0f16218c421940100c636247998f390e8e334c2cc834d0b6a3c947768ec9858223ea6c4c73b240a021c0f28055017a1e1c441880d03321ce439e8ec9082e4c6c6c4834d19a64f240f2808703321e1c44187a1069a06a40778063198e4f9c7d7817f0a2e05326c4c78b10c6210c3c38883101a07940cc80871b123de298dc063010e079402a80bd0f1221d43e08395002a0fb42f892e98626098a764c78711061e843c288810ede07940cc808700aa4c6c764834d0352000c97453c9a77a4fb2764c73b240a1e1c441880d0332021c39c8f7927923b22a00c7050dfa1ce439d873d1f123e4431487471bba334c6f189190d2e0d346f38f451e430b049fe4e8583321ce439d873d14220b1c36986d700c6481436c86e10be24ff47908e851e6e3c9420c8e909d0b07940cc808700aa0aec05e8787110620349ff84191f3610ac22594011d094ffe13a93fb80aa02f43c288810ede01cc00293949e4307940438055000e004c7908f331e6e106479293fb056e02f29fec73b0e7a4b7414f53fb8332021c02a87850f0e2204441876f102e1e8403884ad256a06940a985b11dda06dc9f4c0e9042d3c8600a81e5010e015415d80bd272a1e1c13c827111063e6c79087a10f964ebc9aa8f52910b06840cc808700aa1cec064846b110a3d947ac81e7240a12447ae939f1ed602f43c287871102220c3bd87cb101a4e3c003801527d24e4c79e53e98e761cf466b829f1ce60a942258096a71f4ef42158f3d0896335c7394eab8e7648147ae8199010e015439f8395000e004c1cc8073034a3d5c13881b71e16014c64584650791221623581a10332021c02a87390e761cf40f28eab273e02f43c3878b1106218c40688431ee648149f4938f1efa22146c4834d277a334c9f6c7471f2d362624b873f0e723b243a38599093210ac6c4930f19ae1192764cf971e9e10ac66b844b1d0122160d0805503323aac235808703ca4e7c05e8f7d1ee61e1c44187a10f16218c421873b240a4fa49c784170f1221d43e080c7072a004c00a81a9069a3b2427d83ef0be22212764c1e508d60324063873b0e7a1f349bb8ec51e9e3eac15185171d920e1a7bec78711061f2c3d081e5010e495c7bc93af1ef94fa639c873b1e663cb49f48f38a71f1cec9028787110620340cc873926363df49c793c98e8e35629c7c1e508d603240cc8087271d3df63c38883101a1e840f2846b0186066404392571ef210ac1a68445088e112c0d38f7d1d0e06dc9d1c04d014d4e3e9fd8f97277a3d3a9bbc7470b394c6e3c288810ede015400392e984ea01ca7b9c1990e721cf47c48f2b1f221d1c669834d1e8a4d54788827115cd3aae0f2846b0192021c39d873d091a12447bf8f2b057602f43c287871102220c3bd87a10f962034658842b000e4ebc6e7cf4519ae0a7c73c82a5012d32c615d80c3010e1114223844b1ede39e466b804d1e8a4e3c054437183ca021c02a8007275e01cc7a2827126aa3c420d0c199010e))) (q (ReplayFast.packedGroup 6 0x5ac03847658122302c0cd93cb0332021c02a80bd0eca1e1c441880d100e3d947b5848b1eba0e6c9c748078122302c0cd93cb010e015405e878910ea20043c388830f421d94161806103321ee41a681a900263c723dccc0b1e9e122c3cfc78910ea200460592f11e8d1d96200819b01220b0c0308199010e015405e87850f12220443a876f10021e7c7b587b90eca17c413382251e1600d413d80728ecb015405e878910ea20043c288810ede10040308765284e09ec1ca8007072e3c2c0388f57044a014c0b5802d01ee3a523dcc58707a21bf439c873b0e0e14bc75a85031b760f7c3508dbe8f3f10040cc873d1d220244161943c8337024460581990e761cf4249848d09220a1c0cd8f591e8a3aac7bf428783ca079c7b2419b89260244605808700aa066c05e87b9010e01540cd80bd0802123424980910586302c03081990e721cec21c87ef100e0adc7ae839b107e1b3c36c86e11ece0a0448c88810ffa1e7c40583d9086213ec28184fd050e3ad47b181a902fe03bc0a6491980aa1dbc40b807700e612b40a9816b006216c474a8e73039a47f241fc39b056e10040cc808700aa17c430494251ece1ff43ff82811102220c3b787a1101a01cc2188003050e06a2403c0911816021c02a819b017a066424984390fde1004246849705861ce439d8f3d25120e6c48c86cf0db21b847a98281107e16c4504876f11021ff44034a0980aa01dc039815302d600c48fe8e93039a39ba41fc08700aa12b440d881d102e21d43f988810ee61ea441f80730b32000c1b781a88873125c39f81ef0b6a174c21c49198802302c02a85f10c1250947a987fd050222043b7807700e605bc0b0817502d600bc01880370fde3ac47a68e931cde3d040e684ed23a9066e200848d092602441618c0b0332021c02a87390e761e143c3819b1102220c2f8876f102e1e8436786d90dc212b448c8f651e9e3ecc1a682810352000c03949198e721cec246819b0be21b3c370878910ea2004200819900aa24645048f5d1ece0e6c1408807900e0f62504c1990e721cf46c3834d0b1e334a48cc7390e7612340cd85f10d9e1b8420081991e7a3d4c6c38281100f163c57347ef9de20adc77747b99eca0adc7a744398e721cec39e8cc91ba63744143836f1e79066e3c4887510021e1c44187a1284a509c0cd8f5c81231ce439e92790121069e95380bc83430ad4931409183321cec0d080911ec203b40d3846b03fa4cd43d793a0834f06840488f6101da066404380550e72069c7b28439090a076c0fe85af273e1ebc27d80bd1eb21e2495e88751d6a1e5c95141a7834202447b080ed1e52066404380550e76079c0d381fd273e3dac05e878711061f2c40687af1eb2018c9028f5d01960b0479e822327251ebe7b58f290e0a1bf439c873b0e7a0f442fd8629122a37646658ddd01961a641608ddb1e7a0b5c1428b6c83fb1ce439d82c72689069e0d080911ec23ca40cc808700aa1c1437e87390e76120424184871eba3d64314939f1ed60e6c2fd80bd1bb237743c4869910ea376c40086e507b6101c7b340918342066439c873b03ca024423581a70b5e16ac65e85b103fa090c90292bd0a1e4f5c9b987af25fa0c6463786a518d51ebe03287391f52504c7d785c50f2a3bec781888125b1090e23587390b5606640ca873f25423e0c93691ab0b8a17040ea8f6f27c63e1c2088a1883fb11ac39c85ab0332065439e83d108fa4a847d48f23235617041608a0926ce32920d3c46b0e76069c92c8fb508fa11e49d69400834f11ac39c873b14220b1c36992050dc63e8c23b8f92812307940d0808700aa02440d38cbd273e02f43c4887510021e5c12187ef274e02440d081a703ca021c02a8199197a4e7c05e878910ea20043cb82430fde1e1444087af0ede1ce42d585b10b5e13ec2c380650f9a4bac2e285c103fa4af47538ec326e608020fecef31f0e05c40fe9389036e06ec7888c8b1cf1090e39c85af09f616ac02a8fa9282617049ee8806834f066438286fd0e721cec39e80c9090a123c249848b1a364fbc7978f930c5217ec6ec8ccb1bba19b41b4869926be3424a0a8dda812307940d08199010e1ce439e82430f7202447998f2f1e721d1c0768cd31232032c1a693648123079404380550342090c3dc939f017a1e2c431884303321ce439d873d1b9e0f449028091034e0d34666937f19a5069e39d920507a2018c0f280871d92069c98782c128453b267d18f4f146303b467241a780c6021c0f287b903321c1437e874726ee166427d85b1034e032c160939c834f065439f80ed01be03a48e28ef703aa06ec518409183ca021c02a80bd0f0e220c40687cb0f4206647d48f7924ae03b41a68223275e10ac0d38289088a02440db82a501563a1a6e7d39f03321c1437e87390e761cf431494011b9e17ec48a8dd9199637741a687470d323d3c7908dda9b9f1e1c44187cb0332021c39d873d1ef20d341118f7719991ee639c873b14220b1c36980630dc64ff47978f4b0576088ca01424383ca06840cc808700aa1ce439d873d0192373c9cf80bd0f0a22043bd876f0f723b247b984831f463cbc7d4874719a60d347a591c526aa0a8c14f80311e2e0074013821d054a09c49c482430126054c181810d036e04c474d4ec983ca021c02a80bd0f16218c42181990e0a1bf439c83d10c52) (q (ReplayFast.packedGroup 6 0x1cec39e8edb0eca3cf2504cca5058e01a439c873b1412284436b86d300c60f442f8860727fa4c3c7a58f251ea6022c23682bb083239ac0cb93fe941332941638069091a124c2488a0915ce1ef40cb82bb06e1329606780d723890dc6045846b058e01a402a80bd0f1221d440081991dc620fc1b8926125823b02573c0690e761cf476f87651e892826034873b0e7a3b543b28f248f7b01a439d873d1dc23d1c3b2d2bf036906660348159084a02420cbc1e903da3b149308ee48123022c20080550e721cec03580bd0be21e1436788810db25042035c05501161ef4a124069a48e01a40cc8091019e035c65e87650e76065c7398f6b24da3d743368ae300d232f47b581990122033c06b87651ce649b47ae866d0e7601ac6a948ed9e523dac38286fd0e7618a47ac85fb1bb1065e39e8199194a01a60cc8091019e035c65e876501aa1ce470a93b10f06065c0308c0b05863bbc7a78a090e8e120c3cf93f311da26ec0348ae691db3d3c39c88ed02fe36fc27e8f4c832f02440678e6d01aa035c9d88cbd1c2a066439c8197122a50040318ec90e8e2b9c04881990e7201ac6ac49158e0a1bf439c83d10bf618a448a8ddd0e8e3b220cbc1990122033c06b8cbd0eca1c1437e87390e76120c3148f730bf637646ee8d510d321d1c2039343032d1d9638286fd0e721cec39e8f611f5247141a688f5199a334c7d1866d0d423e4c665920509161d943144cbda74a024406b80cf03321cf47b091c5194b0d34548809103321cf40358ca496db4dcc9c54a0f8e764aea48cd2ff1e71090e1a68319183107f63a385fb1bb9065e39c873b1bce377c3508dda812302440308c0b0586065c235842103fa4fdc92c82431ed611e4a1a8764848749640cc89191cd6090a0fec42108d60b0c1e8847508f61d9479181fd25411d9639c8fa31f26496c2d5442188d61ce4237847308da3a1492b85ab2702496c7bf419781220b0c0cb876503ca399c9328421050d1d9604882c30e721cf41c58765032e02441618c0b00c2066404380550f3e4fdc9ea80bd0f1221d43cb8cbd16da283c5044cbda86a3d82507c8f5141d2826a1a8f4a8f3f4fbc3cf87b9100e282447a891894133d842418f5891eb1ce439e834d0e8e334a403c79f1f52120c7c847b99e96120c7a2479f890e12447c1476581220b0c39c873d0716065c04882c31816066404380550e721d943dc93cb017a1e1c3c4888310ea20344008cbd100e282447a85ab24b61e7c9e0839b039a4f1a403c08700aa024460582c3032e1d943dc93cb017a01840cc87390e7a201c1a68cd30e8e283e06580ed1f511ee602a87390e761b4c36b81fd0dc24fac2f88f61141e3e9c15b8407259d1d960cb80911816021c02a8765107e4f2c05e87b91ec212147b247b98f0e220c4068197107e02446058199010e1ee447a84850916346c0e68f92907f124c2438fa28ecb065c04882c31816066404380550eca4f2c05e87871106203441f8cbd9e7a3d847b58f23039a3d7241fc08700aa02f43c388830f961e840cc873b0e7a201c1a68ccd035200447bb4807832e02441618c0b03321ce439d8f791e961d1c7918de30cce3d1a3b2c73b0e7a12342438f931ec23aac7a5419781220b0c03081970eca079447d8e668ecb024416187390e7a0e2c0cb8091058601840438055100e4f5405e87850f12220443a88170f2e1d9441f8b6d1eca39ac7ac4b6d8586302c03081990e721cec39e89190b5e16aca09925b16da0d34666866d1cd63dfa5b6c4fb00aa3d1428f850f1d623d3407a81630281246639d873d1f123d3c7da9205069a4e5c7cb483fa70250647c44765810e01540cb80910586201c9ea80bd0f0e220c40687851102205c60581990e76246441f87649233065c04882c300c24e047c685b511f63bca403c1970122302c0cc808700aa1ce4200880712324f2c05e8787110620345048f3d1ed63d940e685ab24b63d72504c78910ea20043c38883101a1e840488c0b0332021c02a873911ea16bc2d584fb24b60f643cf801327c923d60cc80871f6a3d3c47a81cd1f2d246620080911816108c48c8f648847100402a87390b5e16ac27d85b1084524660cc873d1d223d3a403c19701220b0c60580610332021c02a873b100e4f2c05e87871106203441f8f3d1ed607349dd8f5c907f065c04882c300c223ec3c588631086161c0488c0b03321ce439e8cc70e8e334c2cc834d0b6a3bba403c401032e02441618c0b00c2066404380550e721cec36986d9100e20fc47d8ef0907f161c21c91c0900f024416181970e721cec36b85f10da61b64605806111f610040cc808700aa1cf44038e911ddd201e9dc92b4832f024416187390e7a0e2c0cb47739d1a08020e6c39b2779066e39c873d19a633242c78cc0832f065c0cd81e5050e123c7ac419b832e0244605819b2796066404380550e7602f43c38883101a07343b2cf3d1eb23dac9028f5d0cda112421741cd8122302c0cd93cb010e015405e8197092e066439c873b0e7a3df40e68457069a3334669866d0d321a846678ccb0dce183c7c4848b1efd115e7a7848f1e89073660587390e761cf43a38cd31bc60d34333930e832f066c04882c31816066404380550e761cf4200876503ca399c1438f3d1ed6122c7ae839b0cda4e3c666880f032e21d422b8a2d0ee639cc0e68e950066) (ReplayFast.packedGroup 6 0x324063806902b24dd4735848b15ce19b47bf466981ae11ac06480550e761cf40d89261036a009c07780f9054607ec20f9205261e3cac75d8e9701120c640aa92a483f711ac034815900aa19a404480bd0f1221d43cb86a70cda3cb475e81fb1d311a9e02a8ecb1d4207ec79c466988d6032402a80650f7a3c94758808b063202f495493068363035c23580c900d2056402a873b0e7a3b7c774920526463b849aa8cd7053e022c7698e63054a02f401a844b25be025a04cc0910362026406381998e7a361a04cc73d01921cec0da8027054603e4077926100d2056404c848b033207a47658ebd084319b47584199a6fa035c235806902b201540cc826d011202f43c488750f2e246402a85fb1d963a840fdc319260906661e886fd0e0a18a406b846b0192015439c806b1f3a3cb43de8ebd1d32088c04481fa8133498437e83d10e0a18a439e80c90e7606d401382a326fa03e4077802924f606dc20080d7092e11ac034815900aa1c1c0cb84950a5e1104222836f03324fcc04480bd0f0a22043bd88170952129c2d885b503360a1404c84210d2e108e78181c71d0d108639c8ddd0b1e36e21b7c069032e0f4437e87050c524df402a87391f6a3d3c7998ec51d3e02242fd822303f70c640aa86a7190906669be840101ae01a40ac8055033209b404480bd0f0a1e244408875102e2004253878d0b123b2c0fd8f3884db3d542fd8f2483330f4437e87050c524df406b805503fe02240cc41ff8e723d547928eb10e8e0c6464241b180d2056477481b1181619a476b41b180d23ba415f840107a2035c23581590e0a1bf439c86291daa17ec0ff932309163b940d88ce083ff01a402a935519ae3b4c73182710ebd06c60348ee91daa17ec1e886fd0e0a18a415f80d7092e11ac02a8739032e12547728747124a066605e87850f12220443a8817100207fa048c0690e7e1cf416393a51a12024476d8f6124f606d401080f9084201a499e8edb0e7a06d407c8e9502aa072402a846b091a124c2488f5d1eca3d641cd8cc681234e9416380690e7e1cf40488dcf012209b40cc873b0e720b1c369806900c24e04a07921f1dbe03a416f81b083331cec39c82c701221b4c0cc8a1100c6487c5b6426d8e761ce416386d3274a34241e8846f080228442118069032e302c03086d91a120154a07921f01d20b7c0d88ee5276a3b3a048c199274a342403486fd0e721cf4383846b091a124c248819713ba0244771883f1f2649840da808b1d8214bc07785031b7e33041b7826c93bb01a42498197092211ac06393a51a120b1c02a873d15ce3b7c04482b724c206d405e8ebb01de03e43c48e9710ea05543cb813f1b760c64795409180d2124c0cb8491091a11ac0cc93a51a120b1c37e87390e7a1c1c04887bd1dc23e5c04482b724c206d475e852f01de140c6df8cc104db0db497d409193ba302c0348493032e11ac06393a51a120b1c02a873d012249840da802701de03e413685f1284a01ac40182b710c63d3c7588e930f32140c9e2409181162774605840100d2124c0cb846b01864e9468482c700aa1ce439d8ed7056e024403580bd088a111c22585f10f0a3b7473186cf1102013405486e10ede0b74773925f1d1609fc03949dd80d2124c0cb848d08d64e9468482c70e7a277479687bd1dc23e5c15d8089194927760348493032e11ac163873b0e7a333c93081b5004e0a8c4ee82b71ba70aec79249dd8736022c20093a51a120b1c02a87390e7601ac05e85f10f121b3c43a86e1100227741ec4ccf80d2124c0cb846b274a342416387390e763b5415d806b0be217dc36783718dc23b9a0ccd3a51a120b1c034873f0e7a066476d8f6124f606d401080f9084201a499e8edb0e7a06d407c8e9502aa07240ac805508d6123424984911eba3d946678f5883334e9468482c700d21cfc39e83710332373e7718d51a4f606d401080f9084335440654199a74a34241b880690e7e1cf40cc842127023b7c93d81b5281e03e46a844218e764e9468483711422481403181990e720b1c36986e10dae17c421082b7011201a402a94290196065c74280e9017a1e1444088171b9e3cb47cd841927fd373e37086d9274a342434a806902b210948ee84a908323ecc2da8f0083331cec39c82c7274a34241b886d30db21b5c2f88421056e0224034805507a211bc2008a110846065c05e81990f0a1e244408875102e2004a0d84a91f2e111421f4d0980d2035406780d71dee39fc0e38ee286e301a424981970922123423580c708420adc04493a5058e015439e80bd0f1221d43cb83711b763424771883f24c206d476080ef01f2140c9e28e9a9b7701a439e8edf1b0f06d401382089a1301a402a873d03323b847cb9261036a3af407780f90a064f1474c43718842022415b80690926065c2358055017a1e1c4418761092212349d282c71b0e342479783711f25361e044806902b2015439e8edf1e563dfc0da8223085203bc07c801700663a5a684c0690926065c246846b0e7a06647708f971e5a329693081b51d7a03bc504c319275510869d282c700d21cfc39e8ca51412302c7a58ed7084249ec0da80f91a12503c6a8c0df01d20762684c0691dae4984758873d036a03e474981550066056402a848d092612443de8f4f15ce333e2148cc78802140c03883d9197b4a2c3b7476580d2))))) (q (q (q (ReplayFast.packedGroup 6 0x14943ff8181130607e47798ef70736128e25183d88d473d8406c8ef083ff1f2c3d0834d03fe503222bc0691c5e03647254083810601a471d842182fa039402f8080839316c497640839e8e10847aa84791e4a01640348e3b1dae0dc494e8eef0106072405e80d11cde108e02080e500be01f20e4cf5508f23c9402c87390f1221d440081c9257a16bc7a284fb073609b41f041c98f16218c421878711061e847778f5508f201a471d80e51e4a3cf47a787470ae216649a385b5034a245400993de81073bbc7a38f5508f23c9402c83710e0a1bf404180bd01b23d2c3dc8485090609b47a786292735020e7aa84791e4a01640348e3b01ca1e2443a880103923d3c22b8485073609b47a583db07ea0ff47a08f4d008e060404141c98f16218c421878711061e8423c8f3d0e8e15c40e4859c884301a471d80e500be0b1c210817d01963d1c9d28f4b08da3c9402c80691c760dc494e84930922108c05e80d31cde19a6020931288473d1c7a2839b1dae3d3c2b8846d00d238ec94e878711062034215844708963d047378047262510869d28f4b058e01a471d80e500be0dc4777839581b207ec065437186e20adc15a8f2886e3374c79e41fb89224b1c249846b274a4a7405e81fb07260dc41ca932b1db50e562358491258e02f43c388830f961e843c28881102e124c06193a5058e0bac17186d90dc20a941b7834d1ec23bc47b28f591ece0e1e1ff92b486e311ac24892c7017a1e2443a87c101860b1c1c38ed51dbe088c13185f706e20baa1c3c46b09224b1c05e878910ea1f043c388830f961e8424892c70926030c16382eb05c61b84152836f069a3ca47ac8f67044617dc131436f851207fe008822303523cb42b88f3283f71e2c43188430f0e220c3d0846b1e7a3d1c76b8f4b1e9e3bbc2b885b50b2e072627d83868363124c5084069a48e01a20aac46b08ea4e047ac409988423b2a048c5c30a5501a6034815900aa1cec39e809101323b6c99e8f6b036a072401480f91d2a05540d88089057219b47ae920508863d642358481091634247b08f65080207ac74741b181321d941608f3c8133024439f873b013207fc60582c30f1a07ec0d88497087e110ca0f940e83ff0264034873b0e7a07fc1b7920508863b7c01481b486df07fc048939f013201a40ac80550e721cf41b79261036a1e34010802901de03e416083950b5e13ec35184230cda3cb47bf8ebd1d32088c18c81550cd2050a211d2611e8e3ac40f484228d4701547658f551e723e440f4831904461a9c334c79910c61f0c13185f107d90e56160873d036a03e4077926100d2056402a8739032e0e54211930f141e3cb475e8e9904461d1c18c8155184604fc1428799166e218c16b87c3191e1a5c13144238e7a06d407c80ef24c201a40ac8055011611e43368f251d263ac40aa8319027e1e64431878b017a03540678eef038e39ba1cac069032e1cf40da80f901de498402a8f551f6a1a9c04492590f32218c3c5842301790dbe034815900aa1ce476f8ee91daa3b840d88063011611e49aa8cd705824ff47358ed31cc6065c772821f04e2033c3a393950d2e2c0a0ffc091013201a402a87390e7607fc2d784fb06de107c21f8443088a00a41ca839f24923b7477492ef006e0fec23e83e10ffa22043fb83bf00d21a0c0ac436f81321ce40ff85af09f616ac1e88091273e01a40ac86fd0e0e0dbc930878d0a560b042e085610b86342474486690d4610049e0866d1e951a8e39c873d12e2266c1b689808cd33a24930806902b201547658f551e723c0c18c86a286df0f44950806900aa3ba476a8ee1036217ec1cd935507c23b4c402821f04e2211c3e2825c83ff1bf4048870507a218a49cf809900d2015439c873b032e07fc20f844300520e541cf92491dba3ba477292ef07f611f43a383db124a200443a8789017a033c684926d1cc507fe37e80910e0a0f44314939f013201a40ac87390e0e4a841b787bd24c21e3429782c103fe0224403866d25ea3e5c75e87470cd1201e39e81b501de498403481971d964fd479c831925f6108e06a80cf08451ef637e870507a218a403487391dc63ba476a8ee5036203b43a385fb0582248c065436f81220f449508069032e4e7c04c815900aa1cf406b87bd24c206d43c680ef01f20b040ff836f011202f43c4887510021e5c65886a70a064a7a3dec0d707a24a840348ee91daa3b842fd806a8f1b1cfc39e8d50836301a49df4099813206c406480c70122302c0cc81fa8ebf022497d41fb80d205647718ee91e464c8a0d8c06901321d7c0cb80c90122056439d873d273e06c4403878d24c206d401380ef01f20a8c3dc866d03f648147918f8283f707ec68484831efd1e3677184831dbd1d7e064806902b21cec39e84851a36122c7718f93036a19b401382a31e9506c637e80910e0a0f443148099019201a439c870703623c8c7d48ee31e5e3e8c2fd92610e8e3b0429786698a0637220d8c069032e02449cf80c902b21cec39e81b124c206d401380ef01f20a8c0fd80d5019e07fc211866d1dea071c73d41ff8dfa1c141e886291e9e09b40ff41b188d6032403481590e761cf47748ed51dc24c8c045935519ae0a8c7698e63043a033c9c14099818e0244034873d01321d7c0cb866918164df46c381b08cd301a404c875f032e02449cf86688ebf) (ReplayFast.packedGroup 6 0x394047831304d9023e1a687390e761cf44698c19183e109c2b880990cda10a407a8f391f6a4dd411185af09f61f340a387990f2e218c43a87670f9e1e8c00b8289034600bc04782a5036e0294743407b839204e437e80830e0a1cec314807b1eba3ca47ac8f6b1d6a17ec33692f680f71bf409c87050c5207249df80830e7a0d3403d8f2d1d7a3e7497a8319183901ee0e48139277e0d34041813b03f201ec24281fa80f7039402e86fd0e721cf438385ab0b5e14ac2e1856100f6010c02092d507264c5450989f706d6281a0fdc34d03f21cf412181fb1831090e37e87050c52090c136c3151d5d090e39d873d06323aec765809919d907ee06180c70e7e1cec39e8c1f084a305493e846483f301a439d873d1c6e389ca188e5a82770d3437e87070a5e0dbc09d85710cd23ed20e4c139277e020c1b880690e7238ec79e8f471e4a3ac47aa805d01ca0c6423c81c907a207e424785af09f61f3412185c51dde03440fd424380d238ec072805d1e96034c0fdd27d1cdd07e639c8f4f279a1d1c63741c99eaa1c1437e873b1e8a18a41368667190104e609c819b9dc23b5c335815882730b1c04181390336018c2488e6b058e1a9c0e4419b8dfa0dc494e8707036214bc0e4819b1eba3ca47ac8f651d6a140c2b8831718bd066e38386fd036214bc50893a50e7a0d340fc813b27b607ec7968f7f1f2e0c642818c1682771cf45b68c191982066c108898302760c4c75741fb8e0e1bf4297873f0e761cf49ed85711e663e2418c8c1f182e10942808c151f56119402091d883f31c1c37e852f08d64b1c39f85d303364f6c0fc80f51e5a3dfc7cb81ff1411066e39e8c1903363ccc18c8ec483f311ac39e857127b63ccc77e883f01ea0c6406c8c1b017a1e1c3c4888310ea1e843cb81a303e204fa0e4c0690e7a38dc7138e3f2372090a09cc2c700d238ec79e8f471e4a3ac402e80e5063204e40bcc491019504e675886fd0e0e06c47a2852f1e9e140c2b88c5e8107020c0e493bf03f2108404181c9277e04e40bc92bd07a207e407283710e7607ec7ae8ef1279e3dac33692d7084628b40dd8e7283f74af41e893bf253a07ec2519399141d128e1a692bd0e761cf423c866d11ee33342b888f91dfa220c3c380bd01a2108c74041fb869a4af41e880e50e7a3c0c9ec92d70846282c0dd8e8682f307e421086fd0e0a18a40fc80e50e761cf40fd8f5d1e523d647b587af0bf619b40bc41fb8dfa1c14314805f0e7a0d340fd8f2d1efe3e74a0e85fb0efa487c64c836b183907ee1a686fd0e0a18a439f87390e761cf41b785ab0b5e144c2eb81fb094619b466f92f91e5617cc79b44a38dfa1c14314873d1e723e447d78fb9080617dc654436f869a1ce439d873d06de19b4674874725c10dbe37e87050c521cfc7c88fb50ae20dbc0fd85d30eca3ea209cc0c30392020c39f81f902720e54251848f0906145c2e792ec894707e41ca805f0946167c8ed92d524dd04e604181c908d60dc494e878d257a121496381391eba3cb47bf81ff1f3a02f43c488750f82505c98541398dfa0724382929d010607e43c692bd0c5212142c380c306e21cec39e81391e523d647b585fb0cda23b40bcccdf033a4b5c51c413982720d340bc93b725d505e61a686fd0e0a18a4963846b0e761cf40bc866d11f2337c4418787017a036477685fb1de505e623580c300be3ce4781822301b202f43c388830f421f2c14482a524ba068c07780f31d4205e40a5478d89460f44241878d1eba3e5c7ce834d0e8e50ba3c6c73f0ba611ac1b8878d1eca3ccc7da8efd1f46016406c935b11f11e3639d85710f3e1d947788f6b0b6a19b46e847658e7a0d3447a8cc90b6a3c0a251c7050dfa18a424a849703f6128c7ae8f971f3a0d343a3941c8947128c7b28fb5069a19a633692e089471bf438286290ae21e7c1b788ed0cda3daa1b7c73d069a23d46658f390bee3ee20fdc6e50cb907e603487050dfa1cec39e8e371c7e392472d834d0cda33348dc92bd0c5233b472341c980be0b1c0fc80e9019607e402f806903920dbc71541c9892607e4074808300be0dc403486f50e121cf425181c91eca3ccc729834d02fa07ec1c6814b062603bc07b896d0f4e3a7c186810d1711128e02f80691c920dbe0be814b003649ba0fdd2d723d1072624892c708d607e4074808306e24a742b881fb11061e1c3ff8841017a0dbc1ca84fb0392165a1cac17d029f017c0a7436f8ae21244963849308d64e9402f80690e7e1ce439e8e3f1c96391c1a6839b19a60dbc66485970b9e13ec442436f8b1e128a0fdc571092211ac9d2805f101a07ec0be836f1ec23d641cd842b089619a4739436f89261f2c3d085710e761cf41a6836f0d0e33320fdc7cb00d238dc71f8223069a19ac14741f9a74a0b1c02f837100d207e47158ee31d9e03941ca41f9a74a0b1c0418371253a1ce439d81f914221b5c95e85f10c0e07ec7998f971dfa3e8c7d98059044611b413b80d9272907ee95e82c700be01a40fd86a7237107ee9d2873f257a174c163805f00d207ec1a68e3f0d4f039406541fba74a0b1c02f80690e7a33240cd80cb0a2e039472785b31c9507e69d2808306e24a742358493092207ec35181ff03f23bf406c883e83ff3e4c06c8ef483f30d3422b92c70e7e174c37e87390e7a1c1c2b881ff19a633240cd88830b1e)) (q (ReplayFast.packedGroup 6 0x1a471d8f4701061cfc37a870926963c1c185826b00864b540238e931e82119c0de8305089e27b20aac08301d200e4605806100d21cf40ff81551f3639247a38423069a010493780791d7a061c7ca937b0e6a30820aac039010605540fe8423008209aa211c1ff01d20b0c605806126960ac4173826b003a099c9a480ca84d703a495541fd869a07f41a681ff00d2395c074873d281e124c8dc8a9119a209f419b83411c662e9c4c18c8b0242273a0ffc2c30e721cec304936a83fb01a49d28e4b01d21cfc39e8e2108ca112c6598423237105569d280390586020c605806100d21cfc71d8f4b02aa0074021804500824b5402382671d263c1c2328e6f1e82182422581bd1ea617b4511415580d2302c71d84a31e8a03a416180610dfa1c1c93780791d62061c9bc8f4d0a5614041358c670c124b2a04cc2250499020e01c806100d21c1437e82c3010602640aa8e3f03fe05547ae803918163cf404c8f6b0cda01a471f80e51de2018493e81fc83ff39ac0ff86e50c3e099c00e91b082ab05540348e49032e00e20aac03918164a740418099032e0552143c73b0e7a4a8405e805b11ee19b47c8419781ca01840cb41ff81ca0b0c1c982ea82ab079460593cb05860184034873b0e7a396c71d84790cda0d3447b88f911061e1c05e81b108ad026604180390586018403487390e764e9424984a30da61b5c36c86e10be207fc71f8f5d02aa3d843518f591ece039402d839b07fe0f6c3fe8881102e12a4223809883ff00e416187390e76020c24986d70be21b4c37086d909464e94605929d03ca0a1c7a38f9303fe3dfc7cd82b700b611bc1ff80bd0f0a1e244408875102e2004256938507bd0a1e0f2803905861ce439d808309261b5c2f886d30dc2128c9d28c0b253a0a1c07284238926503a0cbc19704110a1e0348e3b08ae392c7238e57056e11b402d839b02770ffc96740838072302c94e806100d21cec14380831c7e3d7479e8ef11eca039423b857108463dac9e5866d122e04ec7ac81cd101a220c3c380bd01a249f473944239eca11dc0348e3f01ca3bc46058061274a128c7b086a31eb210e42da805b073602f43c3878b1106218c40688430856165c223850309fa3d5c75a8f63008e060403c40838072302c39c873d01063bd47cb8f47069a108c7ce874707260e3c64f442380d239240728f971dea018439f86fd0e7a1c1c9d284a30ba63e4ca1785b51992164c66185250a5e060403c804300824b5498a8a0c810700e460580830726199c77e8f4f069a0e3c21146678ae2199c1a688f508460e3c78146678e723d547778747071e34321c3d285051d020e14380390586302c94e873d274a020c07284a30cce19a43b2839305c60bac15286d90dc21d9c1c380d91dde3bf41a6857119a2325419e8a908ecf1cf477b8fa31e9615c41a6838f19290e1e05e878910ea20043c388830f961e843c28881102e1cf41c38efd1e9e3ecc7c4834d275e0ffc1c78c9d07b618ec54643878ae21d9c7778f45070e3d4a3b3c34d269e00440d44765856e1fbc7a78f4b0ae210e2334c2c308d611d49e846678e7e174c39e805b1e8a3e247c18ef3069a16d447944a389224e02041c0691c760d34041407b8e7201ec1b48c528853123c314442780d238ec8dc88f51ca5108e39d873d192a326c2b8866d1f690dbe02c92e88513464460b426d81c64a3a121c78b017907f67b08f5d0e7e1cec739846503aa112c0fdc1bb144902669278f5681071cfc2e980690e7a46e47298e4b1c5e16d4664407b8e761cf460f8c19084a305201cc0690e761cf403d82c1054600740118039239238aa01cc73d00f61cec16082a3004600740348039239238fa01cc08701061cf403d873b05820a8c011829f054a335c9aa81e50132072401c81f981ca068a01cc069007239220e4c0ed0906032a01cc0691cb611e471b80590071026639e807b0e760b04151802326aa335c14f82a50106021c0f2809901ca065a04cd2a1258e01a47248039013206c60768139890a032a04cc6fd0e0a18a403487391c6e396c72391b903fa394a041c73d00f61cec16082a319ae01a439f86fd0e0e4e942328139092612440418ee51dbe3b6c7708e2b1daa3b8c731809908963a8c29783190a063132041c07b02721244249873f19ae4e94232873d0e760b04151828300d21bf438380831c7e3d747b087831eca3d6404c844b0ae23ad429785031b0504e639e873b05820a8c011873927fa1b4a041c08701064e9439d807b05821cf414f82a519ae4d5414192c7258604e450880c30e7a1cec16082a30347008c0cbc01d00f904e603480391c91026601380230dfa1c1c0a58151011f0604292403980d238dc7258e331c420aec01c844b01a64d7404b407b8e0a1bf439d873d00f6020c9df81e503c60a1c7ae8f291e7a3dac75a92bd0cda18a47ac88ed0bf6067c66f4083811e3b6c0f4819701063a8a047c1e503c60a1c75a8083a57a06c203dd29d00d2020c09c93bf039201ec0478e3f1eba3ca47b58eb501ca19b418b8098827701a471f83d100c61cec9e7807d0086010496a9315145902660348e3f00c61cec39e8c1f18d6067450192d500f9023e1b887390e761cf41a6808f1e5a3af47ce8059044603d418c8c23183e1d1c3508f9704c6123c2d787c509f6211c3cd8146811f0dc41e8834d03f2) (q (ReplayFast.packedGroup 6 0x1de43cf84ac939f1b1c3aa499b843608544c1c57d0e852606359867a92eb0b1c37082e692e7017c065496d8afe1d0a492c67d0e1a08ac186824e92470b140d84919826604dc07d9202922f1b5436985e10cf924562db84a691f30e5c1ec48f78d6a032a47ac0f702a10dc602f837091e717c41f648ed87420f2a469c03103760c2a42ec49310b922261ce83ea910b0b4c8f248838bc21892440d27504c121f624783ea909321240d0485d8ea6217243ac6d90cb921ce2bf84f290e3120c25f486f873a143c1f5486b873a0f1a434c02b0791219e20b807690cb47bc12648638a06051a42fc7cd0de1217616986d490b713b41e54853a60201ca428c491236521263e1878b0685211e3a982d30711210e16980ca8f7b1ef43c1484181b6471a41fc1db037200cc185483b81c2117c0544833873a0f2a1d1c16b00dd0e861d183a10e2120c603792710ecd20be39785a10ea9209e3e285b8903b4b241ed41fd803e07f240ac0592729069e02c81a68c03018c300406b88ea01aa3b4c05b0ed120360ee9296901704948df40bd80b202f2404c089269d201e06b930c900311c495a41cd811607323fec47f26ed1fe602d930a8fef11dc96047f58c5648023f9c73d24151fc68c6918880fb018c03e41c980c607223f7c1dd27851fb623794268fd70214a1b47e9882e47ea3efc73d241101ce02a807280df0154037407580aa01d2038c05500e101de02a807684b7016412d4097810a025a145c0890515069604381a48353021c0d443dd80b60f721edc05b07b5024e0428092885b022c21643d980b60f621f0c05b07c10f7e02d83de84bf016412f426380b2098a12ec05904b9098602c8260828f015c0a3414180ae05020a1c0570285051602b8144827f015c09f442b811610aa217c08b085d02560428094851f02241474431811610c20ccc73903311f7643e886e8fb721f4417401790ea005a3ebc8750fb51f4644093a88f9f220440547cd8fea1fa23e5c7f50fad1f1642988508f83214c41d47bd90a620c23ddc853104d1eb642987ac8f7321a442d47b590d220223b1c8890ec51ebe3f988668f4f1fcc42f47a18fe621223cfc7f310391e6642388648f2f211c42e4795908e1f7a3c8c86310851e3643188328f17218c3ee478990c61ed23b0c8830ec11e1e44187f88f0b220c3dd46f190e61bc23c1c8710de11d8e43586f0802f1d8c00b47618ec2005a185c0d500aa0c2a3bec34d03ca0adc1b941a180b206823b3c0f500ae4a4a104c06104111d9639c92428ebb018c8d3430f8e2a0c3a132c06104c919e639d867884d30184134426780c2099a3adc7390eb91d6639c875a8eaf1ce43ab435d8e7a0d723aac7390ea91bd639c875889e71c4c279467d8e7619f21f6c06307d9052e02f814a82a3017c0a8408180ba02020a6c05f029913e638984f889eb1c4c27a44f18e2613c227bc71309ed19ee39d867a8cff1cec33f46778e7619da186c71506190c4638a831086c71cf41b1435f8e7a0d7a1adc73d06b50fbe03183ee87e3018c1f843eb80c60faa03cc41f00f11a8e38a91f28cd30e948f64667808e4762251c061232901a60348e4e893b01a4725445780d2392221cc0691c8d109e0348e42884701a472b43f38082036c947437185a64c7a185d30300dd0a3602f817724ed0a1e2f3802c84d70c4c0aa41ff83ca016418c935083fb00ac12841c7804200a41f641b380c60fca0ccc6b30eb5056642387f082ab0aec02c81e5270e020c9314117862e49ca05ec2bb03ca0d34931837901071f0443a87ec80f3491c01c403d8fe6205201cc03d00c2066401c403d80721cf40da802700f200f203dc02900360f2a03cc73b0e7a4d0201ec73d007200f40da801b004249ec07481c7032a0564034873f00f64cf471f8f5d1e5239cc79e80790cda08147b582c7274a0c5c1758f6108ca1b842258f6704ee29da03dc73d036a006c010927b038a03a40e3819502b2498403e80690e7e38dc7248e271c4638ec03d83190cda08140ab8e5b12ea4e94212846512e501ee5b680690e7e38dc7248e271c760c64212866d00f6396c9d28464807b00e401e8f5d0e761cf404180691c7e06cc02e80e500f2054c0458ef1032a4cf40ee8f2924c205540ac83711e7a19b47b593a51ec21a8c23680bd0f1221d43cb8317022e04fa01ec039007a472c0d9c0430e7e1cf40d9407b80f6309a0cdc0452395055602b80591d5d045e0779248807b06540ac926100d21cec39e8e371c9238bc71382bb03be0c6401e8e5b0cda38ec041c2c126660a8a01ec08b00b201a439d873d058e4e94725845708da02f43c488750f8200f4131821d04460a8c71d403d858e01a439c873b0be21b3c36b86e10922395c2fb8e46807300e4605819b0072020c01e8069030638fa01ec0390106055460593cb03ca00f408b818380c209ac00e8208822f0d3416181e518164a7403080690e72392472d8479084e171447c8e6b1106391c3c387eb07360a1c0348e4b0e761cf472d866d08f203a4161811705c60a9414687d1108e204c216849d1955045e39d873d152a018437a8709071a0dcc18e925106162eaa01ec08301d200e4605806100d21bd4384873d1c764d2c78381fd008249bc03c8eb102a6060c02b80f526f24d441858e930f2a00f4182888117122e543c8819d022d07f601c8c0b1cde) (ReplayFast.packedGroup 6 0x453420d914e9e97104420991689e8f0fec203840522b53d167c0840d1ed93d062028401080e45ea79ec22310293ce615a92e2941b09c45064f378506465a22bd03907ee40ca03cc07908ad3cce81e844f1f953cc6883840122113cbe7978417083245a2797d1650836459a796c3f9205d247631c864512393cae38586ff0a55189e38a91a28c47189c37f86229e5315fc6a84f2583ba4392791c031252939e60f18e789e4300848d181ae9e171cbc7854f1d9e3a3f547dd81bb1fa53c7678e8fc1037a3fca78ec1bf03723efa654c015000a32a2789c401081a3c4c88f4f0180be01747804f178afe2db2789c02500320f2a788c40107fe413264cc39719313c2e031805f099a14aa783c1651fbd3c0677d8f0102d23c0e0ae8fd09e03017c77d805d1dfb3f7c0ab8fd49df705bc0b5816121413bde1319275028d3bd62758742919f1d34413c8271121097e12f921c918b233c4618239047a2312779c2dd049922567798ef511260c7444a4ef5863e0ca44514ef3912e229419a88c88f7b1c9c3de923a8f0b131c91d85b904bf20ac4254245843e1ffc402878524d21e5c122825f06421952778d28f003a0992777c775100610041ec800700e1045e0b081169ddb1da412e4ee9872e0fdc1ec4ee7843e3b9615e825c90a7129c407c85310351fee3fd880e9dc747c41f6421b818605fc10d4ee188b60e7c21d4edf84620992409c42d0d521e644094edd8ae206a276bc1e301ea051a76ac05703d64cfa769c1e901e2055c62f4ecf89a60eb61d68710826303ec00e82f9026105de0bb814c9d970ad41314ec98206146c0a84ec583d2051a109c213096e174a74dc6850d06364a3f3c48d0cde0eb421e46e98aba3a5c748828d1d350d3e2f086eb0dd2327c33c841f050615cc3f3834e919f3b1445b8239119d3b1611f823b11453b0e17a819d244d3b0639e87429d7b1ae475dc72d0ea93ad638d87369d6315f42e94eaf8e321cda755c58d0ae53a9e38792029447288c0394ea384220e4a3b2c72d0ec93a867509073088e41ba750c44b089e4352469c1db11a53a7e867831722393a6e26685a10e5e14a274cc7830f76136a637cc6f0eb13a5e2bc855d1aa120a691184dc8f971f2c4144e95806201ba2ffc5ff0e2132ae23a8caa8f2b1e543bb4e9383360c42748c5a10ba13a3e2c685749d1b00c403893530fd53a2e10283928edb1db426e4e89837a420a742c2c31d093a1e56d8ac9076e2ad2119c233046a1c42742c22504cd3a062e185ac9cff11e41cd85fb07c139ee2fd83de9cf303d471f4e73a1de113c8764e6f857607b49694e6d8b66166a735c49107e1399e16086770539398e37284830981396e16082a9044e0a6a72bc2c507220e0a443c88710ed394e225844720bd325664a83d882c7419c0b190509c9f12443aa4cc181d603748324ca588de100465283de8f9f1f3c84e8479212d280e20083de8fa7105c20690d68f9f11b450147c98f5e1f4a3bdc7a50f0202520cfc2c50705002623c866d0572034c22580950ef61f243e7842d085e002400a8cc1033e0a3a049d3530125392e33686aa9c930b2c0654e478cf24812721c105036938fe02b925481070adc111831904c6020c1bb4e3b818603043a986d29c6f11f42f983da8347032406181a304cd38ce07f81509b9312246e44e2f83ba4abc0a242ed85960e0a172c2ed01820b92516ca2d072538ae2c180a303b1389e7138e2b14da190c6014e2b8c9a18fc5324e27981a29ac3238c009c47124c8dd492786ca249a710c2110af20f3a70ac9230bad379e18a90c69bc7131c29984dc9bbf16ec3e288909bbb208c4464ddb82420c326ecc6470e6d374e094830c9ba315e43a14dcf8af213c209bc0f9035904d609b801b026937261d283ec879f175c2e8892307250f161e2801f079d36fe2c685ba8ddb1bb426d4dbb8e761d0a6dcc2f7061d361e17b830c9b07133427a4d51899a13ca68dc29706c11f9641187e49a1b082c1c94d09909a16e2676c4c9246e20e2674c2d725b9338636080ca99bf04b41874cd78c7e1cda669c71323fd334614b8678999f0bdc1ad435385e60d4a666c2270539332e0968310924316249a688e7906e213449385ba91772484473832b117533262428cc78976032a2bbc4c90aed330e02c8805259a49a4969800d04b9330604584790fa132ce1a68378996310fc221839f23a132ae1cd840719530f6c652ccbd00e504e607581388fef015c28187f723ee051a64fc5e10ced326e2be81d8993300dc1fd83db192b32f40384c818082029a1e6c053049a092c015812d079931be2d38c6b8e5e1d5a62fc315027d314e08282f7035931360728c23808e471a60ec14b02a2144c0c94c1981f207140d64c178496093417c830c982b034c01d8451012d195e20a87350cad216e028885a9817021c02c82bb03ca49aa5d5c4fb0b350a1e2f48286974f2e9c238847b22bd2e9e8b8846f22c1184630886170e212db638a8742960715fc9204ae78b021d0a548c583015128e62d085ce874f0ea41d38710945b073c3a1438781120adc1a68386944b15ec2304a238f6209720ffc31903fe49d412d43c787420f1a509c48307d928463ee88390ae5283e35f8754941b087c9c487b104b5282e24883ec941303b49c64a07891e06ca501c473213127de277874293db1cbc2d086f493bb)))) (q (q (ReplayFast.packedGroup 6 0x99431452dd8e7a468a96cc3b91e194b5e1908b2a96e31a1c5b852d594ca0cac5cc528386664a0a90ed21d1a3d4b3e19e8a6e970738343488b82a5971a4458c52c9835e009c14e52c786422c8a962c6f30dee187a94fc57b253d4b0e28190689de3039477852bd86664af2960c79710094afe2c78748a57b0c8459052bb8666281295ac2f10e521d8a957c32118ad4aae3418b62a553154c5e352938d224a4a953c4b50ba54a8e3438b7aa5430c84597529f896a173a94ec4b50dcd2c5e3418b1696172c1c1938b0aa52f08442e8529386422cc21d6c3ab07592c5e3438b169b23498c6c886910d1e2d626c8cb770d263642944d26317021a4c6cc52638d0a1a0c3438b56a403012c05351eda3da2f7c9318d04a3db48048f652858c5e3ad2941c337154949f69358e0aa4ef1a143418d94a4e703840534a578656295a937c32f15a949b619b8a9c94b70cf452d526b8d1e3662932c7310c3d498e18d8c5ca4c30cbc576525f863631b292eca6d06462e8292dc6831bd949661468526a4af1ce43978710a4ab21e441b91928c73194431c8aeea4a31cc43144cd38afe334a927c19d143949162bf87131d81490e1908337150d48de757858d110d48ae19b8a8492d725ac1968ba2898b16ec2628736a45318fc3208d78a32b0c9c62248cb9196465447e832111ad342641b8d08a4470ccc19b8ab0a43b0cbc5825217803e093a905c027036948260da81d6a4030ccc1908c28a1db0ccc87651fb864230b2689cd13064e31e28fbc4d3005947ce0ca8576977b0c9c5de51ed97660c9c5c85189a3122eea8cbd197177147a61938b94a3cb1cb4314445988b21d0a8edc5490a9a35726afc5490a9a357a8ecc0ff035d475607584c2a393123436951c59d9e110a8e0c365032a0d728dfc7210d3a1d228dccbaf06d62e326b8c6990d4235c26f8c6990d4237c28d3c53d0aa634d28cfc02d05fe1fd626a87108fd31fd43f4519b94c63aae1958b9689b73aac91584da9bc337dc2c68de093e748a439b49d593e6275419589e8909720d44255197867a298a7ffc68319b52e267ff819094ab2eb452a832b17114656199831b11dd46461dc9212a31b1eec43f8eae9adf35bc6bb511d8d064472867c333219d46261938b98a2c3173c2e982110ad131c61908c709c5f015c717515f8a8e1524510511d8d02383a884c5470a9235aa51ec32b12ad28d651a86891479441e1908339066e24ea876c321186143a62a385490a66352286bcbbf173e0c9c6064eff9dfe3ec42da8fa492b325a44ac832712ad433e1908c34a18f386c3448e0a98130b343694b9d8e3e2e8a465c8cb11a20c9c4644a69981229a41958b9c9f57151c2a48bd490a7035c429481388f2204a1c3c1e5070d142638e85088bfb1c842fe4eef81ae3bba790c0c51e41045e13a81169cdf0164737408383d2020a736c4711cd9329606b8ca48fef07ac3fb4cb3856e32ca0ffc2bb03fd01ae06b806a9aeb125c6ba43a380660e8a778c2c31de13cb62038f2c9e973d1c7a54edd83ce3b7273dc47d1cf5398e0768e6298bf0b1447d483f83d2317a0b3c167107d202615b88089003036440041cd88ea07323fec1ed0ff91fe615c87f89f43014c7d54f0b88da3e82420c1871f251fae74b8f0a80fb039403e470b819e1faa062c73b018a00940638443248a00e2301c6030e1501060208840a1470b248cf50a180a60f2284ec2c1053942660bf91fca12f17ec776486f891e21ba841c20b1d6141ee161943a996f32dc000800f192941ce18b8ecaa0df1c3431247b1862e058413a80f1006641bc09f80b7015a09843d8806ea0df00cc13a879b23ea49a43ba8261015e0e8a81ec31711b1400617b835c87bb0e5c1ee4fff829e23d40c94f65891a0b3433986d09ddb32a47764ecb843e09bc12d4e9b89261d4c2d5482984463b2a284c4c70a1214dc4144d979d36365c34586891b21365e74d8e090d1e365a74dc6811d35142629b84c70a113a267b28e8921d13f662bc84f29fa305b47e84fb58c823ed26bac4011ec12a666b78a991ae935be34e86991add18de31b86350c9a2afa31bcac50c6e35ca3facf2f0fe93f561b082a90fe51fa679790450fd241227a0cbcf1a72045450e4f2f9e823cba7e9cfb51ad6193455e4fb58c9e192c57a4fb387760ee455940938062024a7d7d2750289320610f82bb04b5036e06d8c809f570aa47d4c22704993e9e2f2802c9f471c648cd874893a70e743ae497f92fe25ac19089d29f430e64223842a9f3b0d841c54f9b8c0e282a7cbc22d242d3e5615d8313034d024e067809300dd3e4e07180809f2305bc06a806e9f1b00fc20585ed077d3e2624585aa9337179c21b86768d9f03a44cd46cd8d9a0324367470b8dfe1bdc382870b1f0f08c41344f83809a02927bfcfd902c2428a7bec5390a7e15146d7491181ca0202485c911121614f448449118a9214dc4884ee58bf63b92548c0bf00322a440524f798b0607627bbc57f09ed3dce37c86f30a5d3dbe26484da9ed717042d34f678b8e1d0a7b2c1bf037241ea785c05f00c6149c0638f0b0b553d8e0f5850302813d867b0840d0826459a7b0d14b0832453a7aec4131ed93d662c08d509eaf3ffc80183f520013d5603180610e621892796c3ff1e593d4e3b584aa8bfb1a742fe4f4f8e1e1c0c2974f4d8806103c8154f4b9e96) (q (ReplayFast.packedGroup 6 0x168c3ac4b178d222c724e5c20b2679269e26484cb1b4d239e39e8626911b12dc25780ca90f7239c5b892ff11ce269c63c88e7134e382c43d8e0d1b623754446832117fd269e4d386fb24c5269e97f89a6937326e497b8b9893730c8497049a791ce2d044d3868725422c5a4d3c87b11ce2d046ed8b61139626e4196888d134d272e19689ca96c33164634888d18fd2d0e8769188937331a419689b896834a8c473c8c30d064a4c473868305ee4b2a58cc33515d92c563988711137f178c7d348e7937e239c58c88c2937f230c473868317ee376c639832d137d2c2e5f285411799293e1e084f6937b014c1e4895380560932473c8c311ce14f42ab85490d061a445b3895324662d8a377c6ef0ae9239e4de8b6f11861a0c473858d16161a4458a871924662d8c2648a4e962b1a449854b0b8b1a1c643488b670996293e5858dd9149d239e97f88e6961721e443b88371b8247042ba49bd937a1a0c9654a9fa6664d424ded3491186239c6fe888d16dd258e551832714f9258654f832714f1239e43d88e6924329bc1908a8a91cf1a0c5c148c39702230a45ec58d1d1e22f491a487b90f62584473892118e22fd2490d39905ee343c6ed833f1379239e4b0887b12c648840ca8b0b27321524490872f2636161c2a4837d11ce2c52490c37d168231a44908c6096830df458a892106422f9a58acbf127064eb2585c87b1b621a1c5b0496392c221ec4b18b43064e2cba4b1c96110f61a1c689496190f6230e5bd86871c1521ee4b0872f10f6230c4b18b0b24424c6c0ca858727321a445b98b1516d62cb42ee84c90e3e0bc49134b0b90f61a4459688c310f61a441938b4092c7230c43d896327324abc5ee496390f6230c6818de910f6230c17b896318ad230e867887b92c21cbc6fe92ab170215243488e8b1616488498d81950b0e169443d88e725ad21ee2a48b1311862c1c9c0921f0e3e20e458d887b19ad3a2e1be8b0ba57a2c2a473c8e727012ede5db833323d12ede8fd8bb698cb497c5f949858b4a1d524b1c327065a26124b0c9611702258c58cc3210d0631ca4b1cb1912c24aac5c0837d172e3a2c4b14961963237f45c0939912c24e9c341832118c94e9e2a49221032a0df44908b6f8d221a0c5b74961a44206541be896117260cb4745895e92c315241be892112c22e525c0c6910d062e02955d3991631433e3418df69bd30ccc5ee4b199bd21a443418b19219e2e026fec691255537a638a93a68f071cac17887828fb7132c3ed857496e32dc46f44df38e46132c2c991cd0e9937c66f88df31bf94eb6634831f1371498e96e9262a75706540e94ddf9bbe1d329d4c04f01312dde5bb86810d0e1a0c5bc49ad8b1a163c4d653a7a5ba36429d2c54707723dba12bc25722651f6e3ed8506a743122c2d3417980c605e29c5d38b27014e7e1688edea73b1cac283539b8aaa34fa9ccc37d199e4e5c14e82270d454e5e06482cd18dd26166ed8984a72b0cf453b496f865625ba12fc25f0b714e4e3968756a71f134c92b538d85ee376a21fc481087d47ce20f91f2911b163426482f70a92208c41c888d1d1e48f40ca83652001208e41184dd02160c329c5c83910463dba6f9c6971be548861be9220887b122c21e5387876a484a9c1c32106664e0c616496186fa25829c2c72f263525861968e8b12c14e0e1be8e8aa70313242ba4e8f89923a3a9bfd37f21d12e2e2a4854d0aa2264252bcb8b064e295a5c5ca53067a2e2a9bfc54b0a9e35829becc750a8e312a5cec7371d5e2e729bdcc5d063a2b729bcc337064229e29bbc32114fd4dd614691b6a5534dd46814fab9f562f545fc854717bd3eae9bb8fab25514dde5e6854d17b94dd62a98cf2a6e7315c2a68c42a6bf469c995d32b06360c7455751a786660cdc1908a72a1d3270c4cc85471355256699989589b3f367c87491a726bd4d9617f835a9efb367c874934513563df46d34d9f9b3e4dcc9b24d9f9b3e36bc2a08d36a6e714dc2a68d42a6d70fac311536780be01740c753659ac214d46e1535f9b4e14ec69f535d8e321c7c38d8c84a6b714f45e44d09a69a16246844963865a258a9aac71f0e3a2e4a9a8c96917420c945e0534f85ee4d26096830ca4bb49745e053478582037c17352cfa59e2f0a9a2c5570a7a154c4c65343899a495a9a0d3410a8a15646a15341932215044d742ff85fa0bfc016522186ba1c0c9105333a66a4cca99ec37d07254cd61c692f106360cc44be5333a5e230e418f8986a6572a241978c38a4430df4910835f059a1d5a991c5a709261d5a98dc37d0de937be8df8deea62b1624684919292ff0ce44bf52b980ae4ae2986c4990aa616e2941d30d0d0e1a045c25261a5064982989c6250c424c3e24883ea9f47163c29e8fa289b7132426d530d9c361a345c04d77830a0e4a5bfc5050fb71f6c41c464b96fe18fc3258d6696ff38243228d7696ef2dfc346868916ed2dfe704869116fd07160e281aea6170ce44a952ff8e264bfa983c5e50e2149869308d10a60b012406f80a4a607164c2c68dc2a4bf497c68552ff8b023b0297ec33d14bd4be61938b8ca5ef0ce44bb52f586420cdc54052f186660c8419c896ea5df12642dc52ed882a103c201914aa5d71c341ad4e218ac63882974c7310e214b8e1968b8aa383470491e4dbd898e36f292ad2550e6d4b861968964a5bf) (ReplayFast.packedGroup 6 0x28929ffc6b1193d41de18990aa837f06fc0dc9076a1570aec130509788fa425a766c73515a9399624183f09cc3399476681bf1cc139960de81b91cc92bbe577905891071b4c44186d4879f017c1e750a981ce1d74853c01f238d429683390a7037642aa577d0a5037642a240ed05f20b2418423e821f072e0fdc40e463795de18da875c1bf037a43aa57bcaf514da08fc5284239847208ec6014aefa7fe2bdc579863515dd2bde317863f15ed4ffe31d86470c9a380a31bc637158a2bd43208b008c6f18dc6be93fd8c92383a31bc64f0c6d4fe601a8070a7ef0b4c369417382ba05bc0b98feca7eb08cc14d50ada162100485652418af249029f9c23324314fbe0188070a7db040c0a853e780364f9a9f5c2f506a13c0e0b481ef1df63c0a83cc089010e41e29f3c02907914f96015802906020e823b9c1dd0ee604fa9f1c22d059209929f0c0e505860baa9efc0ff02994f7624483a5036509162fb824507b54f6e66183db27b3003c00a8814922b0ff448a53d788fe1aba9eac0f702994f461bd8ce5199d4dce10885a126e617529e7c129062116ee2c485baa79b11b425453cb80a609429e3d3c716b94f26874802d02320c322f1c5e307ce18928c6c4c70a6e463426e53c796ae19145a353c5891610ea9e1c70f0e0614a29e0cb6516ea152c4aa488f8bc218823dcc7b9111d4efe02992a0a2e711dc238847f22e5301e6418d170636301a9dec05527f13e362238f8c853f11d41cd83d8846b0a7c14d82350ced218e0f58862981319cc60453bb8d6619e29dcc7271d314ede2f08cd0a76b0c5c47743538cf20a0c1a953b188fa087c40e534d833a4d329d7c3fb22ad4cbe2a9932f247d4eb69cd88d111de0c7445f53a7822a13829cdd39b11920cac451539b866e4e6619088a49237161c44348e180c6017c3868f2b030a0c3245ac8b511c2246a9c8c4c70edb1db439b48e186562382975ccd1052e4baa485c4fb1216243c299891aa707186c4c84eef88de3bba659c1e51965497e2c3925e82ef03dc0bb46e98af21ba2122c27d04894a9602b92a4924b0aa4492481d8bf620747724c95881a00dc03847ef82b63bbc20091f50fde004c0018c949cf3021c73c537f85b60b54065537d8e2a260a907c051241e04ca9b9c9ed105e0dfc2439434986b30d419e8a84a6d70544670c2fb061903ae075931e8d7f1afc67047ab8e7237420e0c4c9021e13743d581c0a6a34d143ab839326930b1c47d534586fe032a9a0c563252d476e0fa85ba9b57476c69d85531b5536669a08e1b0d1636629a0c6810d0a366a443c8871d5d4cce999833906822972999c95d066e250a91ac58d2469494624a92510b514cae06080c30da54c2e33c90a30c514bf696582e69b7b3d2c8188dbd20914be69108528a5ef0fa435d9264a51b0ccc97c4c3fa51a1dc226fc4c909bd26ee61f89baa43b487468f526f89a60eba54fd117209209c489b495992b22a7a4b7c34112dd49b69378bd8976349b45d852f18d6219e2375c6eb06a14b8e375874c8feb1cc43fa520ba4160a6a970c36906a14b5e3118c690cd14b3e634936aa557032495552cb85820b1c33c52bd85820a6a957c2c505c54aae06182e2a553089c150433586520cd45d04f7f9efe05ac0ab8feca54703fc0a552a1873e00b2949c3371569498e0a0800b0fa149860788140a4bf11dc5d3525d892214ba91dc66d0515489e1d5843aa4471c3c1864c3fa6e6154c61f456f8fc621b42b783508daf0b4c36b5221891e0fb290eccef06ce32428fdc0690c4d47a61918ae495170cf41938a8a9b7b0fe481b4c438292062a4d3c9a71b7a36a261fcc3f188615246254e8b958a2b742a38aec9a27344c74551e1873a43a28e6cfe5272229ca8e0d3452681469e56f832f1a0d465e19b8aa0a2db040c3884f11a2da3c448be5189823a00b2876cb4f0a922d22874c2f905f600b241dc04d107543565aa8b750a8e2d92868c485097d433e7f8850320713f961b5836d1519264616882668aaf26444c585571a6d26462a8854913213e9e8a09149069a43da74fc33325f93a2e64e836d187137f69bf90e9273636ba639d26118e5335e66b9223243937a626585932475375653e858d14fd36c6090831099ef3eac4db8333063626ee9be8c5c936f26dc67f8d050a8e34424dbd2a90a9a152467b49afa6ba1cda4d6c9ad136e164c4d749b5937616244da4cb780b632da192cdb11baa0c8c192894c9bab25f419d8a889b6330e45578329130d368e19f8327067a24ea689c36b06d2308207dc0fb01fa1c42687c2030195335e9678c0e998f2e8c1958a6e99630db474f4c7f820214aa639d19717f131c6111838698b3295c995925c94af469c52b437b86f6032a602c73b130526c61998b0c935326c44d4453998b230142a785391a9131868f08cb1086647aa4d1c54d0ab2268a4d8cc61136214d44ca4c698e621882630c54f0a72351a4d4cda31352150c69d4c599b4e26ac2a18d3e980b266429a89b297ff43547f2840121a12fde18e831f863e25325f8c14b0a552f36317863f180925669788959067e4b8a5c1c0c1071108f611f823d14a12e061ce83ee96e712cc6634b718c8a191c31f8ac2961f0c845874b6f858a0e225b0c3bb16c12dae1be89ec96cf1c8c2c984cb239a1d225b1c0c30b5d2d861dc8d308d830e0436087569683))) (q (ReplayFast.packedGroup 6 0x1c5455a8a9b127e081432648cb860a3eb47cf8f1903363934140816b08322b6c8af893e912b0c6c62543b3979a2ff431a8c00840703840b6894501d21c541018a6d1806232c1d98561030e2f545fc86491f4a3954250827b04ea10046068f1f1e6a3e2c373822527050ece38a8a6d12d20ca45d042038e2a0ecc10188950d121c545338a64912b259c1a08a6a84071b9c38a895905ba092c07488951e3e080c0408e5494cf0d044b246bd8e2a1af453248958e2a256444a89b9243e18bc32386bb14cd232e38a88ca876703a438a83b311973eb47a08e2687671c5462c81870ac205fc38987150722081475583b30656255c5328a590586099432283b9003a00ac1e58f7a87673aac38a8a53172e232c5cc86471f4a3954250827b173e0ecc78f4a1b8666465a4ffce9f176905b60b689458e2a25145f6895f97260cac52f4945928a1c4c4af89fb98ce0c7456f495f86420ccc62a8c2b022a08144ff49458e2a27ec4af89b3066e25124fdca1b0e2a04445f6834114bd255e4ab8f27062e3aca465cb8d022a27ea3bec0e90de61c5437c8391058a232c06583890b4a49743aa416d8e2a31640b684d98dc2198a1d9c2dd0495080e0b5827b060a24e20b6c0e102da00cc1d98f9f04061c5432f86630be20b7490f824b07d23c647c2827b19490ece070816d02d600cc755839101d21bdc37987130df21df466484d902fe081432f86631c4a17c416c82dd0c5214bc96f93e3281e122c00e802b08d602941e58e7119323cec3ce91f526c61dd41d98f811db23db21d9ceef07be0f841d98f70999305ac019839101d21bdc37987130df233240bf82050cbe198c71285f105b20b74314852f25be4f8ca07848b003a00ac23580a5079639c418a8c999d7e3ae475b80d71931332638a8cc9063a0cac4b44cc98e2a24e4883894c92af0c541898eac89b31c544ab893b066e25f20b6c391071a05b442084d90efb1df46648e2580c6197c33183e9243d332637b86f3190b18a432f477d87221bec38993e3058609941ad8027035a082c102856c89b338f437987570df61c541ae8e2909b24f8c9a58e391c620d341828a5489b3396415f86f70de638d418984d90f363b4c71285130a2e394472286290e8e17ec64244d986260564934877d1d9638e472d8e3082db1bcc37c8e4d040610842958529091e487c33140e182da038466484d89d571c4c38a8eab24c34dec5ef4eab8e264de4389871514bb2e441958a5c92bb0cdc75544d9a2be1c4c38a8fab12ba13628afc715040a31627b4d40f0c413d6e07881429d7f1b9475f4cc981c205b41088ad78e2a3162070c16d0a62042c0708192879f0abc12540e182da042c07083ce94371c4c38a8ad71b4e0cdc5ed49d1866e29e21e7c531031a1d0438987151eb60f3c7d584d993760c741908adc81c30384298810b0e82136402081d912ba175c9258f7b0a62042c3a080410cc607644ae86e50bad257638987151f5604548af8a330a9a286a44dc6e50cc505b60b685310e821c4c38a895d135625a444d8115126e25647b489c324c2082c4e885d70ba20e4c1628cc89ed33da42d889c90e260b7434893c0a4c31a244e4495d8e261c54930895d0a9a256a930c7130e2a4ccc2a68337127d3da64e48f5f8d122742075c2d301d53a4610585d0947327b44178a391d220dfc0754d379ef6014c6d04a1b9a6e045450d4f5b8e261c548f64cbd997a01d279dc1e924c13b6606b8c949ce33b6479d8e711ed23d7c7ad81bd0011508608a8a20a83f16945075357946604546d74f418dce4d5c10186f30df2479c06584910a49368638988329a1f1a3c6984c9b9ad627163448d7c821b1c4c38a8bdf1356043451449b5840a064a101c6f30df2017c031852a83174d2437340e181c213644e240e181c2062c1018adf0a9a2ada101c2031b8a19246a442038a9a191c6a2418b8e2626d46d340e18a62271407082030a9a15242a88adb031624fa56dc9c50e2a193235ec62f14cd193652c811513b5062e085818b1575080e0708531138a1c54536811513c204444a6810b158a151c576818b840e062a070c531138a18ac07086330c8e1924321810b0dee1bcc38a890517aa35cc6be8111022a2664510818b0406153c32692650c420fa4a07464d8d7a03aa2a7d3570dce1aec687418b8e820764020819281c314c44e2810b0e821c4c38a80e10a9e15342a3841b1f6a27246018ded1c1e045451b82071936175c02084b5078a3902070cd6b0a62271408587410e261c542a4863b0c9a15440708adb0a3e264c6ad8f41040e0764020818a95b714c43a087130e2a264c6ad8f41040e1742070c62b0a62042c3a086f70de61c4c38a86f90a56149402f89931ab635947a08d690b3e187c10381d90d7a032c07085d6938b1c4c4e28adb1b66194469c4adb8e26191c3248d3e938b1c4c56d8add0c8a2ad24dac7131b42191c56b49ad935a26d44e2541d8cc631a2a0dc5e10cf10a6614b829904992b9e3898ae6a833505431454178a1e19a2a0ac2cf1dbd504e1d58442a8231b0c30f4869803a21a29a4c49326915036249848b193d502e39686c30c413f9e02a805700b63f9aa04c1e303b63f7a3fdc57d035d0efe1cc842d0ff60efaa02ce970af2157402884f0a8070a5c1af835b020a06ba978c5e125e13d963708f64a803160427b4a25896a) (q (ReplayFast.packedGroup 6 0x60483383f71c6b313482f4e2d880a100483390650a2612147b54e29833637f6137905697171ab4736879110c1269636d9065058a0722302c5fb072e11f41f04091812214ba2ffc6050bfd15662ac9031080245522acc3f507f6410a2abcdfd0aae2e2c2ac85531349389e02781328a17145428587108a3b146428e82309c4b38948028161217138960ba8f069a27344c90e4ddd9e2a3c342288e689b43148c388444f9b4242bc22790649b4311442239062901f035c4078bea9553122c230438f871e2aa269bc27d1579332600f83ec9933168c5074c55819e3a3240cc44717d619b440c8d8908592fbe13a807697d7111c9e641ff843e07fa5f4ccf917cf46546b54be38916032a5e6c71505ba31625e1c04d1b412efe1cf83ca97770ae4725488f8d62223a5dcd07b27c64bc25dacbb5222a0a048064bb584f609f480f4bb3820a06b259ec69116792e963478b46974734cc3478d6c973b37747b74b979df63c0c77e4adb88020fd48194ab588164592537c01d00560f2a533c4cd25d12996263853709b92916264810f09b927ee74490a493eb15f48ff461f8e061c3430f49f18c56101c7b049ef8bee40ea4afc1bd20fd2556381906e8bdb415c2f6905e9257404c3369020919b13342ae852a8277016c069813a8efb1cb42f094108d7b00ac014830087e71ce43969306860b0b14065416d852e05ae158810d81be029a078c6a31b0e013c14c408f811e3aaa070c6290cd219da047c16d01c203c4047830502d60c8419b811514f6042c3a0820313ae043453f43cf8d222d120b5c16b1d550e8e3448dca82d7023c08a830501e205b4070810b0e8227ec101816b063a28140868c7482d7080c3a089e115da04360ec810d1dd63c6478a85b51e3601040b5410d8e2a0f3a047c10d0e2a023c5e0871518061a2460682dd162d080e3a085610bad05a658b8c02811f023c086c38d15ad023e078816d01c21c540868169040631641c982c501ca017437986f901960fcc3aa83a30922023a1f9c3930e82174c1f9839301ca01743a085d30e2a49e48cd837b1dfe389c3738f4103020e8a1f9c71506ca18ac1f9919b173a21dc6e086bd246e2e8a35ec32b246a29ba1f9ca6106562e52101c71512bd05a63a0816d021a174c07880e102161c4c0c981890aca1c5428b816906ca080c1f986bd179e191c52c46bd8e2a19143288a6487e71c5496a87410ba61c5435e8b971dfe0fcc5d188870b1a2e5235ec715065629641958715055e198c16e85dd8d2229121f9c6f309b21d52157ce5514ce3e92101c2c50e82174c379871517762ee45d783890c8a1d5477f86890dc22efa0b4c6f30e261c541c986f517762ecc5d78bc307721914757887910421df2086c0f102da0384085810d02d2064c0b5c513031105a638a8169072631620b4c0e500ba161c37b86f30e2a0d9416281691776221406585a5091e2f0c443862b0c8e187c35e41698216039402e85870e8205a40b58203035e01040ec420381ca006c8e3416b858a0d9408587410df61c540e98f9d02d639844f589f113ea1914443416b85564b6a0b4c5a526890436078816d01c2042c38a8bb5072604340c681690311043616283650e2a23345f3871317b6161c070810b0e821bdc71981d313de398406f888512e6043424588870cee2fbc5f48be306fa17742648ba517264d547614169858a0d9438a88cd0b0e1c4c07280cb021a221c5f785a30ac9043638a88cd0c560432078c16d01e205ac0b489111c5904368f3820281e3043438a80f1147a24e2078c10d02da03c419b830502161d0438987152666045449581d907e60f3c71840f1821a0cdc0b6810b0e821c4c38a80f12666092c08a82af03b224aa078c03300ca043419b833306420c140b680e11dd63c6478a816701aa3e4476880f10eea4f7c28987891e3604462da81e1040104360b6810b0e821c54088896913920c1408681d907e62b6c4aa8ab51e292b6e08587410e2a25a408681d913922ad4718495582da044438a8969060a2552376c6ed0bdd25564aa840d1331255638a89690e26042c3a0810d03b2272434889551c560abc1e28f0c956b0abc49bc69112a904460b6815702d605a47528e2d02220c149888eea8223038477c87410e261c545f685130ba615b2086c10d0222045449b49aba6a61c2a4abc6891805251660186891819232e3448dc48efb3dbc5db40f19c6203c4754464d865a265a320c4350ced153e37986f911d10e8e06386f30df2221492e43318ad208442b242038e2a2f9c31f8bea82db03840b6820311961c4c32683a302a60444198856d1a0a04342e1908287471934070816d128a080c46583050e261c541d1854f02fe144c4d5856d12b2045484189368a9f1df44ab934b1d520c5478443a38c9a03840b6820311960c1455a817f030e2b6c477854e81e30e8c07892710285153e3898c4b18fa31743188641022a320c646854f14092b6e7d28f1f1d8e3954078814301ae47d43ba8eef192a34dc7c54ab58e261c544d5856d022a24dc105895894cf10047c5464d81c205b410188cb01d219344b3c18701011936101833706420ce4070816d128a232c389864d1f4a395406b83a30ede1de494c879f1eb63b1c0bf85130a2e15b47d88f8b0b6211c420084ad0d12264a326c203066e0ccc19083390c9a1914540464d8e26) (ReplayFast.packedGroup 6 0x195e01f84a320b60f74836847f1e4e41743a3815920d61e6432b84830912419483186db1775259e836847f007e3c9c82e8747057e41440f4815920d6210483384ff0cae120c83286db1715195e01f80e3281d0f76248826d858e1a9a0c1c04704d900fe82c80e3007e41b4040815920d617d415e818702fa419c82882770e6a0c5c13087c70f4e060c925865720c9060e2fa905f081e19540cd85ec807f038c4b3905902b241ac16380e303060bac3719065007e418424886a68307419c835839120ba0c4c13b8735151105660718ef920c2060c7b0906d20ba313416386e11082417c175906707ee0e347b6905905760c4c21090510a0207a479e879b0f3a05649b1837707ba3ba43a2846b1d713db637086090cb53be60718ef920b2429c75f4ef99df241740718841184602048e3906720be054c0be801f1da241447cd831903d241b453a840920ca3bbc3ae4f61830641b407182d307224d82793c0e3238e007416782671e4e41ac307860920c2060c8364f27808e417c02290571e4e17b413e906107f22af2793c05d01c60b3c0658491090618ac1c886e727c1220644081449df33be479346578db6195a7adc4131e830fb41ce905e9e7b14040b281449e77007c9874f2780ba317a77ccef920b2183c0d14ef98912418c241906500fa31347688ef89def07a402b8319001a4b4c97d93090022098a006c00b001a3bda78dc2b305860b1482c905d04460c6476bc26324ea3b5a783d06d08fa11e483090632836481230cc2c520b90ade06180c1056e184e3538fba856f186c830860920d6033401a840704fe01cc3b780ed20ca0adc237847320c2186c83642b781d241540769065019a030c01a85f10112397c72e8f0720c21004652824509f61dd43c48f1b016e0adc15c905d20da184c30c8f2720a2056c28190690ea6211c2d6838d0b620802793c151020245b278dc055101a1f4482881db1c66414a783c0e920aa03b483280cd018600d402a80890c36183c836906b0572106440687d1048a41440f08f070be208dc3b7877725221e5c11090590c36183c836906b04fe106436d8653111217b2110c221056a09c412e485d81da4194236846f08e211cc831906120d241b41d2851f261d14760728fbb01d241540769065019a030478d905910ba1474133485d819a03947dd80e920aa3c6c82c80c110ba4184793826690bb03a482a80e51f76056c0ee808900aa03b483280cd018610043f7850327f213ec834876f0ef24c043e8879f1d660ae482e906d10ba1d4c36c93d30b593c9e01580c307d9147672f8e5d08da11bc238906320c241a428e93dc9e37077415a81169e13054c0ad814b20a11e1e27d85030f0d3c1e28f90689e071d4c2d74eff80c6123c72480cd01ca3eec9f18efd822e416277dc66505453be6420905f08c6394c8338ef188122aca777c4fb057a3bac95b907320ad3bae3e191f5062e05120a0c013002a050493a825c9da7200c40291f524d20504008825c9bfb039c9598dfc9da301146fe48179036205c95692629d8f4acc8e39057003e3afc13790589d7f183c0d183ec9d7317c42fb86d50dc241aa353c05d0d4d3ade07690649d67022415b92d294630ad4518905a9d5b0e943ae4e9b82fe4da25f5c15302ea4da4833469b9c6a1a6a48ac1dd03b6414482981810a264f7a488d06703024da234dc0d908da313472989110d3607740ed905120a60604833891510364b3414f84fb1c651a6e7569069189a394c82f80e501b207bc1cd805b08da022c75983db0ffe4b346c4881b25a610b42538beb056616c436c869b05d641b474d83929d67125c20f8c4d08c6394c07285f12566471c5599057003a09bc13490589d5b313472980d908da16d4253881b259a0a7c28184fd20a2419c0c089109c6b0fd471a4ea9a0a21e360c090668f0f05448284667910a4b0a0c1c421030641421cac3490715060e1ca847d189a417c42090671dd2200c40291f524d23e4c0a9818320b20af42fd831704c600440a1455ba81e4164714881c872b13ec2ad839520a1156e280884120cd091606b8072807f156c833866720be0e5c0c38e8d08de4c4482b85ed007e091477890588ab7038c02e855b20be0e5c3c6804520ae1e1c83686db04fa3a223c3c5ed20ae417c1cb83d10a623a3423782c7269241a427e83d90ffe1e1c7c69063091a25cc2938d448ab7038c02e80470f1a0e6c8318ea90ab6123475685f720b20b440654ead9d1a017423783df09fa4d248344ea9808e3a34237906d0be63aa41ef850126424142754c6db0be63aa23c6ce8d0f1a41b42f98e370db63aa640287970cae09dc13e8ea5a0b23a7e9a590568f1b038c746846f0ab60f6c1ec85f70a0213f482c905120d20b4424989728ab7156c071805d058e032a2adc8030f1a038c746849320d213f42d987350ab6054c9474e8d88020ff41fa8fbb20ce199c82f4e898be6417c2f683f91c6e4b0432947c9850201d2145c2b905161f243544e7180b21e3c40a803d002a10c2734c0891e79398620090969cb3017407388849c9b393482d8f390f8e1ebc35486650cda394690290629c9b123c02e8e4901c641540ee90510a3e38ca511c001001a288a725c08b08da4fea71ec1ef03ba076c82890531ef24762716ce2d029e052c289801b20ce0ff42029065235a3eea716ce2d1f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c154834906b2415c829821f0ae23b743d187a9002e1e8401a85991f7616d479e4a31857a41b42438a30922b1d5437f867690cf12343b5c66f088516562d9847300aa105c6ae882f153235ec6a984ad0b2a1daa28ec5f5057a09e412e87c70f3e1ebc28e481d8cda416a2f2c5e50be21a54013801d1cbe397410e81511d92419427d83e90a3e1cc407681c920d208cc8f782310c420b1423f905b20ae4164372807d20ba130c7dd81ed0e8e16c4110859b0f421f1a10ec5f1004e007472f8e5d01ae0874828815102963b243988153046647bc118905b20ae416403e8fbb122a088210ec47301ae17942f8869500ae207410e9059045a183c82d906b01120ae436d933f0f321aa43368e4720c5087640e80d7043a008c15e88670112022c82d90630582089c24490570d4e032c7dd80e904e2415412e815b122b4a443b7938890cf0af402b847301ae08749699309062e098a40ec02303d607740f4906920aa41742478c5e8eff0af428185fb1dad1816239847d0efd180e07490548743035c72f8e5d192a417c1d080710802106420b906120d6419c301860f0a160fba168c473057e4b4a0d0c0590446022406b82750626302c0d09053261239bc759906903be07a482a905101fe3a6c5f5886720cd05f682c821f20c23b943e3930924d24d8c302817d20d213f42818ea882fb4164830821f1dca1f0c8fa930908fa0af40a98059007e4154168906501ae20748338181122a4144969831702f92076626881c8c0b11f415e85fb02a6016401f90550c0a0f841ef905f001e011c775906905a2419406b83fd267e24548334eeb807e41540f092d3019a471a73cc2c7263d32e606a817100e11dde3e3929126c61dbc1ed800700e9016e200847d00b60ae4044877703da07ac0f0905d20a2415416288811cf217c465c4e79858a100423e8e79197303a406b8e5f1cba1b3c175817f0db2419c27e85b319720f7a73cc5fb1cb341ec82c47778802035c23e805b057202243e8876f1cf239642fd90591d0a415c01a877700e5396604482b908fa016c06b878f26c61f443b784011cb139e602d80d70f1e4d8c3e8876f080217c472cc7ed108a0f7c003905109f601c40a9814e9bfb035c02d803f189a415482f81e107ea4b42440c38d01ae0e4482a81e1250204422e0c2b924750e3e15d805f20a207a408b42d1890a039c44090670b82130c372848501ce220483385c109861464830803f20aa017483580cb05a241b42f9940f12460b6482c862320ba09dc1c742d180ba121407380cb1102419c2e084c3007e415448a851920c20b4416686bf20b2416c2d682730bee3ce427d85131dd64142440c0e7090a1464830805d256e415c626905f0196503c1cb83f7058e41648368dfd2761146628c8817803e472a28cc48f007e415491083eb09f6143c28f906720a2146482c861b0c1e41b48358f6d102e2204832481788e6205a440c0e7281d205e0ee805701ae16dc36d8415102e12b228cc48f07d6147c828851909f648842f88e5f1cba3964832888101ae3bfc83586070c0241b415e8e791dee414c82e83571c853bfe4408e5920ca123c01f905504e63bfc7b6c2b30d4d3bfe91085f1091e0fac27d851f20a20774777905d01ae39a477f905a91033964832803f20aa123c1f5851f20a2077427d92210be202ec239906d1f3641ac139831711013bbe18c8faf215509ce1398ee89cb300fc82a848f07d6147c82881dd09f648842f8805d01ce3bbc8368e5920ba0c640658145059a1e6c82d8f61a4d220a2777c03f20aa41440ee8eee9d13145c82840d781ae03647444f3d807e4152793c22705520a7277cc2751dd923e61fa88f89dd3066c82b4ecd81aa045a75cc6e309853ade11982a29d13415401f8fba997b05847dd4b8b82ba41524c8c7911005259e0b09050910b11f423f847920c241a4a0b9062908b140c1ef46678ede4a6441f459185520b9a28ec2bd04f211ac247848309121ab4834906520c6106406b8e4b0b2212b215bc5f3080e32f41ef413d845a416c044822520ae414442282cf0a0641a427d821d0be2397415b851d0cce418c09e8eb68ccf030c116822f0bca199c1f98b628ccf19e4a09451da0ae41442819069043a008c00e80cb090a122c8329063027a471c7dd413d8736016c01a942500d61ffc09e8760856f08b482d822520ae008c28e861b056e199c830451d845a416c112905709f600ac011884120c2140c834851d11092116116905b044a415c27d802b00460ae48368797110a41a428190610c36210624881b28f2f0ae483682b70a391dfe83281c920c11dde74286dd84f6415a32bc0e912e5194e2378035083209143bc879f0eee1e5c06b865720da1b6c2f984a90d1e194a32bc46f006a106412287790f3e035c24690630dba1dfa088c0d702de044227fd05f072e3a220fcc1f91321113e137819720b110869f1905a88071a6c83141838f864c248fa92d302fb002c09f4159862a414201fc15920d605f483081831082419c201803f1e4e41742109051062a29d20bec17d0307056483580e304fa4acc82b417d807e056483580e309fe05f40c1905f0586503c42081c90912419c231844f1d9913fe01f80e309fe41a4247940e89ff41441ee89670be200fc793905d20da1d1c0f480e31082419c27f8657108a39b483290a7235d) (ReplayFast.packedGroup 6 0xa7482c80ff20a6005c2418371090a418483690690bf6079c73442ff853a416407f81f30476414c06b90650902418c24290690ae2120c83682ff1136188a17fd05901ae419424190610bf62b8211dc2751c523eea084c46b053a416407f9053002e04240f381db20d24154249848f090a00fc836906120ca3eec2fd8e8d1df1042623580c3039a417414e905900b203fc8298087002e006c72f8e5d04864cfc969878f0f4a1e64966803d021241b411d848909161204830906920ca17ec141839720be0bfc33286a90db2313417588811f750bfe014845908810a0e23580c307b61fb41fe8fbb0f1a4a3a11dc0ff20a6021c00b846b053a416402c82430f4a1e3c01e810920da4b4c96680ef004e418c11d82a306923b74834848f20c217ec1cd8e2d07b508ee831906d08d6021c00b80590f1e00f496992cd267e1e6433281e50ae241a4247848520c241942fd839b0d520f6c24d842c83cb11ac014801b086210bc1cc84450792417a084c46b01de009c2488493091a418483490630ae23b741cd8108839b0a7482c805901fe414c0438101002e03bc013836503ca07340f9823b0f4a0a0c2358491092612343c7906120d2418c01e85711dba0e6c1a6835d08610a0e0e681f301fe414c0f28365053a416404381030202005c0138e5f1cba0a0c2f886110bfe41848358387087a416c17f836f0cca19cc834906308f615c4738443d83ca005c0148223069a39a479c84750f7e418c97284430cca0a3a1c3c2790c250dbe17f86710b321c42141c029039a10f40f980ff20a6021c00b81e5053a416402c8101020600840658283267e4db41b2802706de0bfc82d822310121a1c1c3436f80b2397c72e86650b321c44338836e8b331d3c29085ae887b07340f980ff20a6021c00b81e5053a416402c80290202040c01080cb05061e3c01e823b0f4a0d9407780271cbe3974834843d20c615c476e834d20b60bfc33886650e2210c41cd90610a46210221ed05308860164332867306df31c482d42839cbe3974141906908f611dc83090631082219c6d042839cbe39741b7906108de4194141847520c50a0e14184b9097610f43f386b30e2214842d6436f8a3e210211dc1cd03e603fc82981e5053a416402c80870206040400b80291cbe3974121823b20d20dbc237846d20c2418c28f861127b90dbe01481010206073407f905303ca021c00b829d20b201640f98243004208ec83481b120c90a0e36886d50cde1d3c388423b9cbe397423d90610c22282a0f9c021019a035c065848720c9073607f905303ca0d9414e90590202005c0778021004e41b411d80cd01ae032c8328483090a1204830906920c617ec3a38571050613f483381f310c220449eb81cd06bb199417f905a83e7035c832848520d21204831857101621e943c881a50b3206dc2d881f321324152141ce7f13221ff211dd06d01fe414c0f2829d20b20164043801704760d7499f824325a649a43c892cd050613ec30a90610bf60f8400a836e8c2b13ec07f905303ca00a428f851720d2419c3a38e6d14264192141c0ff20a6021c00b81e5053a416402c835d267e1e64014861520d20a0c2fd83ef20c10a0e3a3801727ae19941414615853a416402c80ff20a6021c00b81e506ba4cfc9348029140e41842fd83131f2a3b2c13a905706c7066c7dd435d820203fc23f847d08f241a48309063240e4f7211dd06d053a416402c80ff005217c411d87310e5a0a0c1ae847308fa41943ae906086bb19942f8906d20a607940438017267e1e64357874720d250342d7428381fe414c1b2829d20b2040400b802705fe416c1898282847717c483680ff20a607941b2829d20b201640818101002e00a400d80271cbe397438885e105fe416c1b18223069a0d74404828f054a19b483185971cd2093482b91eb047641a43ad874719b9165e08080ff005211fc239847d20d2419483092070eb90d76043801725ca4d6423e84791ca2418217fc35d05450a0e0f2836500b2021c141834d10520d8c60f87c326124dc496986a519650ace30a861d0e210a760138264821310c405bc3491df5005e159802704ca005a05ac161106102ce2008e351f75005e05782b301de00a400d8021004e416415e82bb056a41b482e905b1462419400b8c5f01961a9c82a8fbb01660d2417f835920a602d414e8fd519d2415c71d86d30da200d413890690ea216d405b810320a2110c0ad9063271230fc76e40b78be202ec0578e5f1cba1c4430885ff20c241ac2008cab10a6418c22287e6816b416415a905b0576417405983590052008400d82ff002e0af483680271cbe397433880b520d23c0c26a919f0a42042205ad059056a416c15e906d0ce6418c33282bb20ba02cc1ac90530692005c0108c5f20aa28c483280bb016e03bc01485b50ae23b743d4803d0f4210c42cb839b09f64c3c83040b3a0b20acc00b82bb20ba008406582b520b6009c90c82db0705005e82c82bb20ba0acc5f5838b057a41b42469063092241841cd849320d200845189065056a416c15d905d017602d405980ef0052006c1a482ff06b2414c2b88edd0f461ea401e84311e16199482f8fd520ae087c00b8035189a3eea5f5c2bd20da1234831849120c20e6c2499069004228c483282b520b60aec82e80bb016e02d405982b301de009c3a286c7053a)) (q (ReplayFast.packedGroup 6 0x41a401480210112022c45d905b20c6122c22180cb16c619d48f2415982be41640009061016e414402b8017058e0b04836905b0bf602249338828821301fc7dd40ff89261d4c740400f8042033406b80cb090a4192006c027001a416400782cf04c9003e0069059004e417407f800f058604240e3400fa0ba000483080ef016e414407f88630f3a4d8c956800d20b207ac2818057002e009c97d8eb3001e416c1f082c9021317c4133400d8212000483081f320da17ec0ac80b720a207ac281801701de071c00692fa82b3000483080b720a203bc16082c520b6417418c815910c507ce05b905103d6000483085030166414c00b80ef058e07cc12d8e3f25f60a740a9831920aa41741c880e9070606ac10a425b80520224045905b04b6418a14ec2c703e602dc82881eb00024184281801701de0a0e0ae8e3e84b712343398442839b330c9ec83e081670734836815f20b202dc82881e3002e0b1c0f980b30d4e045c7dd40b3839a41b405b905103c6021c000906100ae005c235848d0926121c3c7906320d241949b1839b0a0602cc1ec41cd84b60324000906102be41642fd80b720a20b04162905b20ba088c78d83190efe13ec28081cd20d2419c06b8f6b20c9096e000906102be41642fd80b720a2096c18b81c684b702dc828815f20b20c5c0e641e5a84a418a0e6c00120c211f405b905103c6005c04380570f1e4d8c99f926902be41642fd80ef254a069c1318015043e0f6c82b806d06c5071e0009061016e41440778021019a035c0659065090a120483487f720c5042605b831720a1000600080b720a204240afc0270411050e05b90510042248c076905d281e0c6482c4109862e4162000c001091e41a405b905108d607ac241906501ae03bc00b848920c6022c95281530186006c9478cbc80030424832802907da008400080ed1cf23394783410980520fb42f883eb016e414400b80d7038e41a4287906702be3eec0a18163082e1e6c8fa810924d21dd482c8071000a098a0afc03f0a32057c82a41c781ae00a41f685f107d6135427d80b720a2005c0778e5f1cba07ac23892fb010e00348299059020a0aca084c02700020b0c3028108836701cc002825a828702dc82880ef09f6143c0b18142835309e451181a6800302dc82880ef0052000416182c50582416482e905b07d60fb427d85f11d8a056693a8828800302dc828801701de00a40108e5f1cba032c0e486a7019a03a48328fbb20aa056c0ee813f254a47d404380010eea414c0388105020e1064300906a821341b430d826681ff056405bc0b701fe0b1c83640ff816e0b1416082c320ba416c82c80ff0f7e04242f883131051042607f87bf016e0b0c82c82c520ba0b0482d810920c20c4c3fc4109816e03240e340ff81fe414c05b82c520ba0b0482d834d0586416411180c9002e00a4972828f0cca19b42184103806e3d0205bc109016e195c82a40b7850641b42cb80ff20a6076c08481a920c200a4479829d20b2016407f9053010e005c01081090196033499f87990352418405b9063050641b40f281cd20ba040c08080291cbe3974734905b0886199433a86a90e222694291906b0c1606ca0d4c0b720c60a0c83681e50042042406580cd039a417414e905900b203fc8298087002e03bc01485fb08fa10f482a81db04864cfc1b88cc3102a1e943cc90690886005433283e10d5e164c3a28395035102de141906d03ca008408480cb019a0a7482c805901fe414c043801701de009c23c82ff0e8a0d7483085fb087a41540ed8243267e0dc473487a50f3241a482d8edd016e1aba21ec0cd007e3304217ce8d212e3eea1aec10900520fac17f8745050641b423c80210212032c066829d20b2016407f9053010e040400b84fb240e41a40f3857104861e442ce42ff850641b423c80210212032c06681cd20ba0a7482c805901fe414c0438101002e03bc17f906106ba481c1c590690692079c9438edc86bb0a0c83684790042042406580cd039a417414e905901fe414c00b80ef06ba16bc83442ff850641b414e90590bf610ba141c2ff02120a0c36a81cd20ba008490f83888507397472f80ff0202040c0e6905d087a0a0c83182ff0be218442179060850719bc33982830e2110f617f8109039a417408181010052397c72e86d70be21844830842f0863110c831442f83ca008408480cb019a073482e829d20b203fc829801701de11d41ae906906e2076c82a803f19823a347768fba86e338b49ed435d80b2021c0f382430f4a0e2c1a48edc85ff07940108109019603340e6905d053a416402c80ff20a6021c0818101002e03bc01480271cbe39743a287510ea61c4483481e70ed6418c23b857104861e3c3d28791007a3b742ce834909f60bfc151905b1cd217c4368921f07050bfe33285e1086221041cd906083cb042414e90590d4e0792141c7511f39042614e9059047604220f2c2751f75042614e905905fe042482d846b00b203fc8298087002e0a0c830848f09121244834906320da079c2b8866d0f1e00f40f2428386ba419414e905905fe042482d846b00b203fc8298087002e0a0c8368493091a41a483181e70ae20e6c3c7803d0cd610c2141c22308d603fc829801700363b942fd87c71cd24d8c0f3828320d20e6c1b7c48b20c50d7617f810920b611ac06181cd20ba) (q (ReplayFast.packedGroup 6 0x4e417590650196418c1c680d708de0ffc249839b20d20f6c0f085b510064b343c4881b0402129c0a98e53008e4a3a073c08103f241b205ec08107ba41b2040c0e500ae41ac04085f10be641842fa9059238e068c6644081817a419402b906b01024184925905f07f2492c073805720d64acc82b85ed1a6d02f6040906100ae41ac07286db0336308c82b827d09fd020602b906b0102030c241848920ca418c0cd8c2320be118c72985ed081634a2040c08100ae41ac072940f04e64162040c08120b20394a074081810241a405e905d0e8e00fc82a81e108fe3db402e80e519ca416c79c8e690f861f1c06b87910f5e419435693d70db219b426190630b622eac75640bd858a1a9a040c05720d63db401f9055010202e40ef81db20ba414c4d28e4c81033db402e80e519ca1a9c82d82c520ba0c4c79c87c326e2000407f8105017a02041bc41059e721efc9728223007e41541b4828f0d4a39a40fb851881ff00040aa83730103414c1a481b480fb145c0a64057807e415444d906501ae01f482881dd00ae039407f906d08e6066c8e3808102ba415c00f810520c23afc82c8317057a060c765410587a2065c227817c81ff226c832803f20aa0f7409c840320c101f60838109007e41540008e5f1cba01f40f081df03b641a482e90530a3e1484830869b20c6122c71e843b036a0d5c767407d8212313407280ff027201f483690690a26122c28f90670ab63ba207fc109007e4154831869b20c2145c082906680fb161c626905f007e03fc24b8109027241b40a0851700fa0e9483385d51d7e102455d8ed120b105062388587189a417c07280ff01ae125c08484fb007e41841fa839707b2200c96687911036166c256869d0d3e02046fe81810baa240a09cc48d04d904260008150820f226c8324105a0c6125c62680e520be118c7298ec71de103fe01f9055000216d42db891120d103be140827b20d6415c3048e848177307483440b7806a32e430140b1a0d61b7c2438e5f1cba03b4057c743002f13042bd84c2800b017c06a905500ca035c83280b1015e03340108e79039206c400b906d20c241a440285f324d202b414082b7000a00d412e8ea4815b000427d84fd029a05fc833406781ae419403280210392418420380b1015e41444b380670a0641a40d88061050241642fb83170eee0982033c96720a2035c8328065004207248308407016202b4057806720d206c4242806120b20e1c2fb81411da60f6a033c96720a2035c83280650042072483084070162019c00b884500c217dc82c4067880e200c9b191f50ef23d8c00187c880433eec06a905501ae419405880cd0002032416382c3058241b482c905b0bea09e479c87c726c600848308407002a39ec3bb839b072e13ec0a9906320be053422981630b9a12fa010cfbb0586416413c82c720da17d4160905b1e724a443b787c70f4e1f0c3c582c520ba035482a80d720ca019c059815302fe419c189873508360d1432a807506060904017803720ae093c010905e816700040a54067a0a20b0c82c8279058e41b42fa82c120b63ce4948876f0f8647d4162905d01ae419405681611dde20fc27d800300ea104c4e9905e804317948da4017819a035c8328e7920da07240659061090200541cd9062802b101c71b400f81da39e2006cfbb016202e405d800d058e06c2006c0611df9000672f8e5d004200a400090610166414c0828107001a11ac23e847b08ea11bc836906920c64194221843b0cde1c443a78f89058e2232006c067001a41a407f906d04b6003c00a80b720a2005c077810920aa0774141410981fe41b4006906900424d2207fc00d20d2019c00780150002418405b9051002e03bc00d80210362419407f905503ba1fbc7dd86a701ca122c947906302a6022c71f40ff81fe019c0069069004206c48328015016e41440af9059001e005c00090610bf63bdc82e803f11f60e440748e8d1f76122c95582eb1cf609c483186d9100a415c3cc82a9103a1aa207fc067001a41a401081b120ca0004830815f20b217ec0078015016e414400b81cd03ba415401f842e80cf00540af90590002418405b9051002e03fc033906d0bf63bdc30c40ff819200540af9059001a41a40009061016e414407780ad01ae41940a182c70582051c836905b0f3617ec7b04067802a057c82c80b720a2005c07782d3059a417482d81e906321d7a00ac00d20d2000483080b720a213ec2809067002a035c007906501923daa00ac00120c202dc828850120ce13ec0af9059001a41a400b8021002a07740f4905520ba00fc07f8fbb20da019c09c90651d1a09d484b40678b8603242d34015816e41440af9059062e005482e800120c202dc828850120ce13ec0069069002e03bc0ac906d04b603fc5c592a4802b000483080b720a213ec0af905900ae005c077831902b241b412d92d326b24a94980930902a600541ea83d700ce32040d981f320ad019e0a9815f20b202dc828805701de006c12a876100ce042200ac0b720a2005c07792a502a6015c9699309259a057c82c800120c2069c1318015043e0f6c82b806d03e505660ac815f20b20034834800120c202dc8288057002e03bc01085fb038e4b4c95292cd2612054c1318015043e06c41ed905720ca10040f9d3111f75071e000906102be41642fd8695001a) (ReplayFast.packedGroup 6 0x8400a90590c1e41ea00ac03f1f7609d402b90650042018c00a803f1f76005c82b806b20b63ce43df929125ca1dbc03980cb058e0b14836905d08e60682039c223056a022402b9065004200fc7dd8055019211ac247848909220684834906320da41742e0888126dd01ae02b90650042018c01f8fbb19ca019c7d084890db2417c8318037081a203a00bc05720ca00840318015007e3eec00b876f25220884773905b20da12446724017807e3eec01a80d7000209149c4841702a6058400b906680af001483586e50042120c72e8e5f015d0086002906b1cbe397402b80210dca02ba02dc4530981008602b9061002a0014835803f1f76419406b840108de016c8319425259a206c039905b19ca503c82c802100fa1b6437084a920da394c15e80bd1f4209c482b402180be414401f8fbb284a4d8c3bc840101ae008403582bb20ba0e447808bee804307740f4802080e7016c831906120ca015c039940f20b101ce00a803f1f765094402926904ea3ce202dd06120ca11bc01f8fbb0802035c02b8015281e416402d807500fa01cc82d407d85820baa03ac057281e416483080d7002a00fc7dd80ff20da0b1c065802300ea416c3398c0905460df41c7905c80eb11bc01f8fbb0802035c039c2b51df1019e160859080b7015ca07905920ca4184002906b007e3eec37080ef20d9015e8308015000a41ac064805700ea019c50482eb20da419436c805b00e6416202dc2a508d600fc7dd82bd017a09c482b82a920b6016c111807c80eb0054002803f1f760e34056905901ce4154058906501fe41b424980b320d201d440140ff807e3eec077c2bd04ea02f2058c03f1f76039c82a80d508d603240638055000202c40d88481146241b4834906303c2022c96992cd0f0e39fa073c38d0192031c01f8fbb0722417413a82bb062641dc3e187c726e24d8c059906d017a41940d890690e8e07b41bb40bd807e3eec06b8e60816700fc7dd80b1091a079483240ad80ae01ce9f1934b0561015e002801508d60324835803f1f7625d4173906d0db21b9483280d7080202043b48ca91dca41649a59057006a329402b876f0ef24a2c3cf9425095a418c24590690b6a140c0399054810300fc7dd823b20b24d2c36e407d851641a4336836e80eb1e240884073815a414202bc4010489008602b905c802f01f48284015802a41642f8800520d60084033906d0bf641846e4807320ca1b9473191b50906005c2334073800a41ac010806720da005482c85fb20c217c46e4906308f2022c03182bd007e3eec02a80011cbe397406b80730582339417182eb091e0aa436c906920ae1d0c138803500ea419c040929502a61b3c7849054810307840f5905520a2172410d4075882e16cc4ee824480e7035c002906b0042019c836801520b217ec83085f11b92418c23c808b057a00fc7dd905b044619b4039905f073a46cc1f79221255641a4152867b0b8216549b690671daa3a22039c479081a0e6443a881880cf1b8416382ea8043005482c85f1000a41ac03386d90dc21b9416c82dd20da419415e85fb20c2035c302838d007e3eec02a80211b92123c83190690116220482e874703da090c3c793710f5e0dd43558bbb06921994996905a80cf00142f8865d20d5008603180ca802b17c483d4005800a17c472c80050bea17dc8369061058e05e2002c00500c6018401f8fbb20c2101c82c805f207a4142002c03f1f760a04040906d0c5600fc7dd8073002a416431182bd000a3394065905b00420b140448f3920ba4c24948876f00ce01dc0a980b320a2058c0f48319110a06a2033c03f1f76104c20d905f20ce21bc4428e6f20d10056039808120da00fc7dd8001281e03bc830840701fe41942409063073600549b187792696415c01a80e700ea02f403340ff81ae039c74f40ef88d60b0c00081c9091e12241f283e920ca41a483180ef005e08748f840ef811600fc7dd82c30392419420c86db01ae015472f8e5d048a203c3bc930120be1e7c40084ad095241542d885b3088a0f1483384e30ad60acc0bf905103d64ef416882b920ba416c1c88355070501ce0398e5881cf00fc7dd80351956418c240865320c901ce040906d007e3eec15e800519ca032c82d80211e724a443b7807320c211f40734073807e3eec7ad803f1f76040c0394005857a00fc7dd80c908d6001407390610392123c244906520d2418c36d84191c9614740f381ed0446414c82e905b06b2396c10f905681cf101c7764005807e3eec0008067000a02f60a9814a810300fc7dd800f058e419406580d7083211ac248848d092641848319069284a022c40292cd26c649a43bc80bd01ce32ac01a90571d0a41647378f390102417482d86c71cb60d641aa8fd481cf00fc7dd827904fe41647429056817b003c832803f1f761234831849120c250949b18779259a022c249906908d6106406b82c70d96020482c80bd01de01ca05ec03f1f7600d474f4081807e3eec00082791cde01dc82e8f090712015e1c89054807f0174040906d007e17c407282c701fe1aec065403f81ca02f4830805720d6039c82c85f7010241b401f905500ba041400782c702724194065906308de0ffc249839b20d20f6c8e18800820b02f4830805720d6039c82c85f70db203fe05e9061010241b402b906b007e415402e800f058e)))) (q (q (ReplayFast.packedGroup 6 0x10c63448de4885f176c215c3b91d3110863e5922e83e307c42a581c0880727f43478a0087c330c41efc68f184d0f76375873687b7152491743d9a702212c8ed43d78b1a051a1aec83d0f821f34448835c87430d9c1bb439599761a3c66c438f8d121a2c65a4387a4423caa1bfcc3b06562ac21bcc6c5193d0dde0ce84c906eb4c9c9f54147833a051a1b9d2bb13d10dc60678e9486c717141b1436f899a373a1b1c4cd236e373a1aed2e325c10d661b393ea869b2b3c3448ad2868b2bd468a832f18050bfe5d8833314b50b8e63d8683190d0b4e3e5830685a333e45e783331ad50b3e38186fb0e121c3c75b42c98b4a393a080c10102a10aee26585930a090ade92d8df68567046c093802c836718b40d9429d8e464afa147c3ff15b50a2e3898a6680df03b403742838af602ea13fc46f11f109f6155934684e715fc52742718bc2502a136c22b2795099e06793ee84c71cc42f14261891a3022109c57b04250976397941e84b7021483c4259899a501201cc73b0e721bf438286cd0c4a124490293f7007109561bf9396835306a429c425186422fda122c6450c71090e6a08d590b1e3532120c66913a6119206ec0dd274508ee5db8c648463013c91c422f83ba057410042238af6175a110c04f04a1016e240805a80af015c2ac840507fa0fdc817405780ae08842088409206908868a584172055015e02b914c843f04a400b421d8b1e233a10dc73915cd08560ce8e8e83f34fb447a84f283ef15f470a8d0c83e715ec8ff41ed8afa3a420f4c2071d6106960d28dce83cb15ec76041df8af24d020e6c57b254d015e02b9164838f435c0e38c37066632320e3c31b064234720e2c1c51c2e1a8470d41c58d321a7470941459c32387c34b8e1c80ab021402a80cf1e4501be2438eb88027033c018806f0ede4a64945808500aa07ac23d8f630a064a54009814504b20f820dac6c3193d06ce2ed91bf0f7217f20d8c67d0cee0b3436a41a9835215044d141a9835215142a88d348353262c29b898c834f15fc27841a58b9e4dd42e841a38d7a0e9a0d0c52b01ee2fc20c1c2f3060d05fe3418b5282fb06749f5415582aa1bd20bcc37d02aa4c6a073c2f510d902f607380bc82e700ac989417192961a244a34163898e1c743b6415f88de1fba0acc5db0e4e1bc20aac39326921d5a0a3d23d0287222c3f188370dde0d420a0c06323c104fe817844b2059044675090d2820f041c0888ace827b0e9c1f54139803a009c0994117859e0e0a088ce87020e0ed455e410980a223b2083cfb31d0d041639686f481fb03f48fb4049809249ca081c0f9035d029e02480a681ff1acc63540ef8cfa0ac42468ee081cf09dc5da40d799fe0336625831b17a902f65da827504de404205dc6f30dfa1d0a05cc02b05360a84166899a816f1cb432f40b38e7225b201dc03b01a206ec3bd81a48163009c00d824c815b0a5c1584077825601da04ac6b30ead020635b88f680fb0f0c7bb4077849236e203ac5790bad01ce03990bb02c2401a039c16f02ba3fba035d04720961d1c81440578ab2103481b403f81da473a01ec1731c49005e2af8d50802b1bfc3818297002247cc1b04011852e19f2006c0f90389002e7bf816502ea3f42003c47101a6112c2b881a50f521e9401e87810856001c04a4005a40a118a001c6cd0daa123433e40018002416400a9051000600149a590570f2e1082000c00300020aec15a905d20b6005c00a9051062e000c15a905b000a020401f8fbb001641540ad80cd106200dc01a905f1f42415a005c0e90009000e00180b9002a414400280cd007e3eec07690651dfa002c830847320da186c83d400b802a414401f846f08fa11ec832906d001a41a2001c00b00224164001801520a2001406680c1007e3eec132943b24a6415c13f906b01da03a4307906520aa418409e87ee80070054828803f1f760584005800300020224043905b002f414c1ac81b4802300548288005019a00fc7dd80e920aa077408b4003802a414400280e920aa07740769065019a030c01f8fbb00aa1f4494a876f000600dc03b8e3f20be100427d888920c1002e00a9051000a0334061803f1f76015482e81e901da03a4832905502b6002c82c8319141a004482b400b802a414401f8fbb000a03a482a815b20ba03349a59057006a005c406806f0016199a00bc03f1f764d2c82b8035000a41ec00a905101d241540ad80ed20ca07a4066805504fe08249f1906b045e416c3068eb326020e82008c0170fa24b4c952876f2612000c0088c9500e2098c82f84010be246cc8304017800a03b4832801520a2033401f8fbb0112002c82d813f1f4247d482f877519290056002803f1f7603a482a816f0212005482c907b0e62015a00ac001029600140748109007e005c00a928b000a03a482a80ed20ca042427d80cd007e3eec000840108de39ec14f83df20da418c2f885f720d63d9482d82b5196e078405d4057802a4a2c00280ed20ca042427d80c1007e3eec72f8e5d20f617c476f851b20c2217450140178326145c83040158212397c72e801520b241ec398801720ce1434010c2310411005e002803f1f76005482c876f01da419420b80b71d3d00563b7803f1f7609d400280e920aa03b48328109019a00fc7dd801520ce145c830840102de01da00ac41702e201da002c00520d6) (q (ReplayFast.packedGroup 6 0x152447f461b8af62db2309c32d1149181606288b70d1e2c0c45644c380ba017c0c481ef031e14c4452832111460c3447086750b0e130c997862b0c79130e2c3932f098a1c6438f83dd91e21814472426f8c12017c02e8211031106f626181bd0dca199a0dec61b0c2622d41ee890500c601843278499120e15fc0de82751e2506f630988b507ba241430d864f0932241c2bf890f0a8e160c45087411e42182426182dd1522018402e826f203a3fd47e181bd03763f5c8eb8ffc84df0f7402f805d04de19bc9da8fe08cdf182426182dd0032008c126464f8c12130c16e806100ba0064011864f203609bc126900e8c9f018400c802304f609d412691128987184c45a83dd120a031c05f8061098624a4250864f0cde09d433191328cdf0f7448289290c9e184c45a84a1017e031c261805d0cc6411230dc0c516da0f74468831d11dd184e30d861307ba186c494857b0d16241a30dc3dd0c12186c2bd89070d260b74463461b8c120f7448280c5004a006448f867105ba49045b68743121e0f2c46292d88c27018402e80190046198c05e869f049d0f7633783dd0c2618562b086528c270cac46e86ab07ba1824108832b00ba017c0c4810b0c361c7446c88db0ca24e421eec6ab0cde0f7427d890b0aca1c7445a806100ba0cac9b3810b11b6378c3dd887f0e6e0a0413b901c87bb1ab433786ab116a017c02e832b066e236446488db13761944319889f0d5e23c446f83dd0b0e181430988e48c0b181430a43dd91be1cbc30486750dea4e14186836511aa042c0ce83db103e1eec3f0887f07b91abe45a832b11b219444dd86af0b1a237a357ceaf10ee370438c8609098a249c91e46ab8d5619bc31c86ad8656237231cc55f0c721faa355c6ab0caa19ba355c66f116a14f438e805f00ba4eb41958129031207bc46c8651098a162446f46a9906a4d32353cd87030a4cf2352c12d19be1c3c2794671818a2db4338469f818a2db234dd279072519d6031805f1e9d19ce392836d1bbd19be195866e8ce30064011824e8cdf23bc1a088968cd704cc18746338c12017c02e82050c65199e304806100ba00640118ef3017919562b186538c12017c02e82110321192e17b84ac8c8704b4a0045b3825a16ca31ecf55117118e609493ac8c6704840c44619825a488ca0046098c321822316c913121a24748c6461f904218764588a65115d186e30d854d0a82242230dc9010a6e23fa30cc6190c1223bc19188be8c330c9c19e88a48c2748fc997887903de208430981888c2b238c34188ea8c1b018c030805f00ba183418a83131fc6101c8604613821648ba307c299199d1836030805f062a0c4c864460991ae23f419588a88c0b018c03085e10d864792301c71d0e3e23722dacb790d26364a1d2c2cd1b210a6e1d28dd30e1e04a4188829b0bfa13da14dc3a50252374c38787030e1a1c242da831124621c4c2bf824d003e0a6c6c846018c02180c70286491ae5180e31e86331ad518065628af50c622be214dc2cd08761234064829b0cf10a3e1479045275e459a2fec053182d17360cd8e5703110e960948dd305f616d41888249005a17f41d2870f04e60b742e645fd9ba61c3c09482fb0b6a0c44124802d04e61c3491885fd05ba396c33c8d968bff446413a90248bfb0b6c16a81290622374c38785e505f616d4124802d04e648c42fe884307160b743638d968bfb1c4c2f68e850e060b740aa88830d9a123449245ed8e1a1c0c384870f0c4a4e7c30f45e585ba198a2e7c6630c491716094936702520c446e9870f09ea13cc2bf82fb0b6a17149df85ce8bc7359c3438b50859b19dc33e82cd27e9173e029824d0b9b24946cb42cf85960b3a2e2c0531de5170e3478ca6851f35d414790388b832a3c1958c128b6f1a4459c45b585f2374a2d9c58109f1061e0718187184613e22d7c6bf268a31aa2cec3211891166e5e78321188916663258e0b2452386a2cbc59716e23f4c6b4865115e5165e2cb8d7d27fa2c022cbcfb51fa6190c562447f894e435223cc47308fe11e48b8459587f22ad2255d15b22d20fd48bd42d3a74e0454169408b811612aa043c087257116462459226812f06746f9408ba5ce025a044c089010a022c847455b8ab61644683832b15411646193832315bd156e53d8c67067a30aa2acc2b309e915162a28c7d15020cf461845458a8a2bd42a5c3231a2915161958327154d14e66468d1d06ce33aa299c5330a7227e41958a148a730c8c19e8a048a67275c4f0832713b10446750811120e2114486e4521a4da340228fcd1d191a0c8c580451d865630da28cc0f50ee50de61bc81b081d71bd42e880eb0b9d143e008848d19a114366d28dfb1b9614cc6db4505a19e41320edc50503b6078c85a45059e4a42ca280d4091fe607747ee44ff8bd20a5433c44fd9be237d21abc3571765138e2c685891a9512fe2f385e9056512b61be835a8953457489e866d22a50e1e1c391de894f15342a48b4e83d707840f590bc892f2dec3448b84808b011460b44898eae4d2437a448181da130a23ec4fb2382358429f8998838b29fc544854914f105160e2814488f715ec25a846501be11ba23ad1c1136635242aa8dc288e31c0c386862088df11947c1846088b311646ca869316f51166348868f16b9113ea0685a6888714ec26585890f7910f6390858d0e99) (ReplayFast.packedGroup 6 0x1a3c69142cb85960252210cd390d1e3482055c0df01550efe3488ba486b31a3c23a42e9864e2c8a169c7151b7508fe9498bc683e31a2469e41bd8242074a0dac68905d234ba0cfc1211c55060e24f91548227217c1ac40c7803233a204dc62d0136180c69c409b833e06d41df809b0032031c6cf825d05c216ba063c0190a6212d42bd8a390bae08440d4409b8c5a195404d8183036a0efc31685b70226031c0da83bf0c5a16dc04d8183022618e42cd411382262d545108d6103e226640de86871af106f600c86b31336070c901830d024a04649e4815d044e4eea089c1130e722db40e082f50e3e06f20e1c7030e1a0be404a9219277506f6264817f08aa18ac2bb873682271ce45b684c9088a2d4450e8d5b033a311438f86871ace11543158112830706d41df862d0b6e026c39c84b50af62db40de8d4f1aae2d3450c8bcb047e045417982d303060ec43ea91d10f5a1eec04681c314ca07bc6a085a1039906f639c81b50af62db404d862d0b6e06f4063cd6b16aa2f54063823f084106f639c819f036a0efc2bd8b6d0c5a16dc04d859b037a0c840e0c691164506f639c857b16da166c26484b513d62e3438f81bd042207342c383771d860d942ed876517a106f60de81c10c3a07bc1b285d713da15a204dc1b5077e067c316809b1ad618f63488b5481371ce4313809b0c731a4412ad2c71619026e00c87390b061d0c379921b16a218e43438d670d664eec3aa867704aa122c065920b013516de2db8ca68c73006439c85830e861bcc64c921e8c5b0efc16e819f833e34e431c86038d222d2223fcbcd0c5a1d0a0cfc3bf0c06067c31c863d08fe194c32acd4f0d222d32329c653167a1a440bf89e5169e1acc0ce83d90b0e16243aa872f1695194e67c8b511ab628740ce83d90b0e16246a2872f0eaa1acc3438d668c7b06d431c863c88ff11fc348864fa212356a31ec63d167a1ce4313869113622d5231ec7390c4e0b4231cc3bf036a2fa431c8683027e2f3431686831b7604fa2bbc879104215dc43642a38546501c16587568c732fa431986831af233ec19e8ac08c671ce45b6862d88aa006416f865f1d7a1d949ff92f10916392222ac6b3069e1154373419f877e06d4319819f0c7218b416846398e72186a0bfc69102fd067e25a86b3133620bc373819f0b460fac32f80b70bc24c2a0cfc19f033118ce0da861f077d18b6341813e8c3f1ce45e6919c8c0732bc3018c92837b25444ad892f037a0454210c421030518760ce8a450fca4faa306c47d194d0efe3068597077d184e39c8626877f0efc4e281b5077e184c30ac6890b3a2f4a309c47d0e2a1a246aa8c4903e61c7c2648d5f0e6e21e4410858b81ce15de2f58f6e877f06d46a78ca71ad635a4340859b0992111439c87150c4e07cc6228a1d1ab61c7c0ce854902271db439b811310f2208441b8f6f270215dc2c583be8c1b34f43448d388c130ccc5e346058d1233f2301c327182517165f4868919fa1a246be86890b870cf4561447d8d1232b20ebc0a303ad08d61658739046a11f49f940bf930202fc9dd41b586a206d46928ca11a4234a42e18d2908ea34c4695871b1a52176c2648c3d05ea039c43c85c50b0e284420f865f069d171635987550e5e348c29b92848b8711d42c8c0191d7a1d9435c872d0bc24ffc978940d0a5a392416f930a88eb1a0c69641b586a211d40da45738d0635e223ac68f0d260b745a8444d86562af20dac4750d1e06d21a7c0190d661b9c48a867712461bfc04a41b58b860d4469c8cf9036a1a146b341b59ad613243598591089a359475e93ff0eca06d42c3841f06ca18ac2b9834f13e51136226863b157916466b591090b21113635984c91d6a21e43f18821106e3dbc22685730b0e1d5437f93bb1e6e31122c8c5371ab620bc6a244c386662f120dac77d0a5a06d223ec701244e16444e744758d1e353a1eec73916d90d461748d2f0d1234a2174c68b0d1e35a2143d2cb01be0ba2137cd3f16c235aa0dec95b047e264a0b1c71102bb0064143413f99f629a41998d78818f508469f40c58d864eda05fc5e7278902be23e847480c70f040d34061803204ac8c4405f827e3f1202ec3fb224500967f8816f2179008e0b0815d2011006600c81bd117e184c4494019804600643158061116a00940de88b10a7a1c7439b887910420174085861d0252193a02ec061004a06f402f805d0c0a15940c74061837a00643158023004a09bc08586530a6219544588163115d009630a8639037a22bc0de88ab116a008c00c862b0a9206f4012873710f22084261810b245e22ca012c7190e3e1c6c1ee40198032008e0de88be80331824031805d004a006401193ad0b8a194c45a863d079636f433340238cce01842b088b5037a130c030855f273618cc0de88af114a2274306802324061a8c33a88a70b0e0ddc4594023a7361c540de8609018a031c05f806300ba009400c8023116e093442d864505ba02bc1474061a736182431981bd0c0609bc32a8ea302160d9403086a7114a2274453861d05ea207c3f08351033a22ca301c1bd0c0a1592030c531273618240de805f00ba0d941c89279031248c408585651182180c0de806300c218b431186950e96187c445462d8cce18b438a81bd018a48fc43c8821233a22bc45893871159199e0de88aa8c9f4e64451463d8aa6))) (q (ReplayFast.packedGroup 6 0x170e269869e87770eec624832b158517061bd866e88fb0bdc03b8d1b035618720a1c36d246a16340ce8142837b0efc6b5863d037a0b741df8c4b19fe0c8c56243bf8b860efc195847d001a17044ed8ac706da2aec1eb8ab88b870d4400692790b850efe62281bd077e0d422e1cea30d71166e5918687188d162e2b0929e834b13342bc81a48adf15741b741a59d2e15740d245518992162a111c4b5044511f600683510d72081434d43bf85ba0702022c20502420c4416e804503250d461a8832706562a6a1a8c6c118490c66121858d0b26350a0eac0a30b0607520decc9b037a18542cd41bd863206f41df8350889b1c1c5b643bf853619341ddc68908990d4618c83bf08990c6618c844c83e34f8c96b41bd993606f42cd83190d7e06f4344859a837b326c2cb81bd0b8a003423e860d06a20eec2b781f10aa21a246af899724f23a8a2b7c36d0a6234e46a78a1d0c9e15440a389930b0e08442e185d088fb0eec38f860d05ea0d44757836d10f21f8c9f586050d1234f42b78d5486a300343048d6c83ef1cec30d41bd8b2e326c2e281f7001a0eec195832d157a1824757887906a21f8c2c181bd1946262c994820502424eaa0deceaf10f21f8c38f847d05ea0db499481950ade263c10281bc8adf221c757887910423dbc2f5856e8c131a246bf41f78a6207b42ab8205024236c40cd819283db082c0fb81ec8c0b493c6a743bf864e181212ac5891d8508d62c484cb1d850036367844d0d221ce40068235077e15fc5b68254846b182416e82350d9f35ac00687390d1e2c0c69846c580a60332319c6330fe5113e2278ebc846b003439c86c5046a33e2362c3270d830cf453a463b8c76359211ac68f160633c205fc0950eaa08d405f46bf86422f4a35cc6b9065a0cac49f46b992e20d0453a46b78652312a226c44d18891abe266869e81d703ac3aa461fa79e0c3412482470e1e09cc3014609801a334c1a841578182086206bc16102ae3f6a04dc09b01ad12261c884888aef04440b0805f80be3ccc22384511f910c3e99186f4847f41240b090e2821f4f941e4409ba51a187a00ac0a32411003604d8015021e34fc006823e821f026c00a810f0c120df417082dd05d215dc3ab87590e061bfc245835b0fbe06bc0138e66827304e418746ad8c8e18bc55f413585c204d2319c1af020602c46dc460986fa1d944e582e105ba108443d865f069e16be9d08198884309742d7413585d215dc5a0410f813600540878421026a367a210c09b002a04d40878565013600541be81550e061cb48de87df0c6e452471990e3062a0eee62283198d1231220dac72f02a900361be9001267a00346c341358e5e05e2087c09b002a2dac08783bb0351043e00a809b0776026c00a81b513960c645b58569026a10840878e9d03e5108651089eb067224ba0dac1b50632026c00a8d6b179e0ce44c983bb84224cf218cc71503e6005404d8b6b06fa3a8c2b481a920024a8c210864b078a198c2cb93e322b644dc8a490e307760c6461e44219ad631141968992802b00546798d3f0c12171400a8d3908421a443418b490c6634ea210c421002b005467f861f002a33e42e2868f19e21a0c67d86331679006600c935082f300640bc40eb803203aa2acc0190ab112fe00c84be8537006414d4231803208c2244c01909110ace00c82b283ef00640fb4155803205520c5c01903151aae00c8be281fb006407e46a7803226fa34fc0191629020600c80808b5f00642d7467580324ac2338c019277d003e00c800e860b0064182466f80324d92333c01926fd195600c93448ca700649b9463980324f42301c019279115de00c86be8ae700649a444c380324a821bdc01906f511fe00c90e888eb006467243d98032388219fc01912450ba600c921e827f006440540cb8032032a016c0190059033600c9198802b03342e28739002a35ac16886910d062d5423f813e85a3343c6b540cd85a217145f380150c7a18cc2b940158b8a00545f380cd0d220ba2066c01901990b465f38015077e00642e280cd84ba33a200ac0150b8a026c168833f019a1a44341813f13620d663598cd1052e1bfc4c093a10ea90cfe16885c5067e0d643488683169618cc6a34359867e1ce404d80150c4e0bdc1688d9f06b235845108d570b120f643488683032a2d5468d8d7886b300546cf809b05ee171419f82d10aee213c348868306b211d40fa85bb169a18cc6a94475969e18cc6ae43598e72189c4f28633143d0b4619f801501361ce416886270c050cfe5f3833f0d1e130c698433f97ce00546cf809b067e18e423a82f70d1e34c46938a170aee07d442785bb1a490cfe3478d31067e262200ac5c501361ce400a8cf919fe0d6430d861f975e0c8461240158ca603342e2809b002a194c1ac86910c3e26c2329c0150b8a026c39c8715233a0d661ac83bf0d660a5c66880bf0dfe1d52107c68f131100562e28d6b067e264c16880191ad6026c39c871505ee4674694820f1a8a15dc41c86930d0a2d446b382971a9e02fc00a8a0f19d1083e00c872f04ba16842b086c116e6032c10785d48c734e3404d410f822a043c4ad462d8bce4e3a30ec15d19a1180e6cf8d6b19f235146ad8a1d05a2353c0fa82f70b7615dc42745c38af60d422dbccfd0b8635f20c1cd7d1a6209bc0c18d608aef131c29b882288eb) (q (ReplayFast.packedGroup 6 0x44dc13a826a8e17367c2b2909f2092108c38a82a504921c2c3a183cb078a11741ce84450fd231523b8c78717111c2e6cf909f209220348ad877125e63054385917b088a12f23c3c043068f15940bf86630846202a021c663068e0c443c389190ad206a40a68043101e1f2a3c3c347062204948e588108da7438c89b83170f0d1b2e381847112aa1b2c1f286d290230d1c331920305f2082405e8810868f066c1a387cb029a06a42b48663101f165c11f43478cc60d1c10682111b3e15942cb839100ce333c09b8fa71ffd0d1e0a9819b101e205475182c50ef23c9c64585970cc63a14211838d0e2a0c0c30d8f67078a0b4414786691cd60d1a40ac19b0fd520463418af4901f198c2cb842302a6322c9a587eb1d461de416281011e4e0c2402781191022186c1e2880e90230934173802b0456030c98992cf0e5a4caa407c423071a1c5418182470c363d9c40782d1051e19a430b8347868e1f9a407c13d0d4e1892406cd9f0aca456c84f90491db2099c8bd8f4b100b120c24047eb8aca2e223cad317062104f61d391f10279138e27187e704ee1c422ffc28104ea44b42009132868f0a3c33484e30fd61e541a344e3850209d42ff913b0cda44ba18cc8052035090e18c824309c6358a405c61b1b2d20260068ba2900b40541fa90168f731a043dc4101861a04040c448038f7e1b2c75d848f2831200613a805d80ba1034200911e80bb01748944033a11210348434001806600c400047fd9f8a3f2c1fa8fc68ff3408c825866d207d1f2654c87c88e2324ac80c420181aa0802147c711051d1fde5ff840d0fdf0fec86d47ed80a2014c18847eb86e21fac206841921291fae84d841321251f9e82090250cda413a22bcf4b08ad1f968c291430cda45da3f0c40122fd15568b791630cda44fa24ec49d084e0fd421c407d89da0f0403e45438a86155429d89b28a87270c2a18dc28fa34c64988831082634d2c104920302620c423e5c68313911f266b88d7e8f8f03941888125238d0dde51b8cdb18fa0ddc6eb4485890a12023e1c4991b351f0638a862928324d2c75347bf81920e2a3dec48f0b4d1ee63418af28f5f480c186804f23a51eb66f08e1c8f5347f48ea47978f2e0c423d3cd6f1af51e8e25a8c61253d1dde0068bd68ac71e8c2b18c34896f4a6c05284b70bad1b0619e8a7e8ac70c9c3d185628aa320842a8461f8252187a0c3ce97030d158e1958aaa826f314c09b45418afe087a0d3c55f099a069a29bc32b1539067e103819e89f313e42a6854117b513e65e48537178d13463bb8bdb0a7a2f7217ec12305fa0aca0c3c5790ac613e426881870d8113462b18fd9031e13440a842fd85fa0a4c3d2c10306c101f603e830c8f471a0c2a247a1809e3ea23cec56d17e11e6e92993e3199d1e66665812d0bfa1862300c9790d0e253a03ec70f00f903ae39780ea848b091430042bb8e460aea0afc0d502bd1a9625a91d086ab160435242c98e5e0b22167c355059d079e8f2925081df03bc33c413b88da2062042c0850275001e0f380068ca71584329476d8eda301a253c4a721a90b8e17186890d0231e2253d0ed094e154c5af47538ea605523cbc051123105369ea8ce102991e460968f588f1f056c4d6461d8e5a1ce430e46cb8d9600623c6c715099a3a5c12c811f0d3d1876353861c8f130bdc6c3811f0d5d09ce387827300fb0be4302807d08fd1e1e8a08849226d0e061c080ca8efb0cac3be478198d6169432a477f824616040e9477da4862e7a3bdc77d065a1dea3beca87068225ea3bdc32b12951de61088b888a3b462c28e8aac890b12142438eba8eef152429b8be48ee708440c9476f8d32381a37dcaa5064e29fa2e2c2f70b8a361a2f6c6fb0bd9097612e82e8837f2bbc0df895f21c91cd63a38a708e371c6c39a476d8eda0c845de476d98660ccc5cd46338d460bdc319466b805600a400f824d0cd51dae1ab8137826e0c323b4c0d91ea51d869018311025611fa3afc0c305d10dfe545837e8eb71d6c597868316611d6e343869118f11d3e17b86a3199a0d6a3a6d203061a1d2e0588e268e8f0cac1938a8c82730be409c47358e3a1c7c631472598ee0c845fe46858e4a2d1c3428b528e4b1a1c3498d2c8d5f1c4c357471193e23cb4815840b2069018e2af84cd0afe018c15980168e0b1c146d1832d14e51c1649e832712750ce619c8321065a24e2378c47f0c0a0c3219cca53067224ea377c32114e9084e4f685a104261952328c6e713a6188a2f1caff15d22a544ef814315c505fe2cb817f0bc60b742a245e38de205fe0bf85e302fe1944377417f8c8a05fa37ac2dd07751bc632283bb05ba0d42377caf10d0e2932375cfa9009e361a36fc32d128d1b7606f80a68db703ec09941d98096013c0ec46d1873a4c4a367c9d9151a067455146c18326492c2eb46bf842217461c985d1067e175a356c93f0aee2aca25dc4bb096625ca274c4e90e85193e25c84b10195193606182188c7700ac00f824c848b091435682450c762af20c6c18d0322010c8d840758ac6084403a44f78312308c27b463d8d760ba230ec0cd0e211856978888f05ba428a306c0c30b55182635886e68c0b04bc30243c38afe0f0c27984f107820aca1e1c57f099e033415983c309f1171e2e386e686df09641e4836e81d716840754605823e00b22e2c13f2405) (ReplayFast.packedGroup 6 0x1b401b87e9030a0e745c0930f0ca106163f486690276041c23186e71e76029209dd15b22aa1064818403780d21c543718743006e36f424183f108e206ea036ca9f0c9205fc66d8e0b16f62724142806d204501ae06886a3001203440c281a9035a076c021814d0622246400f929b0f2e01a409c82a1071a1c5417082d907221b843728743026216642df86010276197c0de857b0be200cc220806b0aee09d453b405180a21b6a0fdc0510795077699285e283b7034400480430e2a0e4c90186a306220b8437081310e1e1c24381870d1232007c32f862910060faa068c009262203420ddc66b0eb906b616e8042830b00242b44177841e264a068c0d10012010c16e8391269605342b481a90b3218043a5800a827747f406540d181a20c3438180431b0e0e4c1ab8c8b001205345cb82dd02760ba464c92788277159c7be89fb12661a1c49640d18086002418482dd0e99002618c800900861c5406892030276057e90182f900620494351860303fe09142f683e505d104ee38482dd171215948ce8d9081ab442c87a909511a640ca068c0d100630404108803081a30024021804f01a208440c28d9f05ba035416c80990e9e04ec242824504d606f209dc2e905b21aec31181c90dcd03561c880d19712010c17083930aca034409d80d502be123432a86d682bf010c16e847b0d090356021839305ba159409d830901a239ac38a800901aa013c1478bbf00f211ec1e381518ea21cca09dc7150086159400486e701ab12d47b3843f00f10346021800905ba15949d4804f0e2a034431e80d48223021c92f8ba708da45f206cc669261e185c03c83a681ab188c2e385d3091e093401583ea81a31b8c7b386230cd201e2043c07104ea44cc896913922064324281815e810b0a0413b8ffd202e40548108fc31fc6404c80d839708e617cc15c81dd010901c680f902520123f3c7f88505056a034418b8e2e80bf17d44f740098632002202ec343062e1f4c86f40338066407201bc45d0789002600480430622049490182f90c061c3438186e104120ba464283e50cbd00260048d87061a0bec1618ea3006315943bc400980864d2c16e8119001200dc02e803102f62e2202ec177010d00de01b817b02ee2e2202cc04f10c900de184804305ba1fcc004804f090a0b64666934b19161b9437081530db20e34043819100ba159433485b10d4a01c401b827500be34b45a38ca1142e3494142819d1fed00de0ed8059006e43fc87e910520fe440487d8399019e04ea043c211072206146cf85990b35017602182dd009e121464581910aca1a9402e8953088101c656086871491017602181910aca1b94370807916da16f424a82e880b31c4402f8d2c806f035410087b32602099c0388037210d002602182dd02320b646668151001200c41c88ccf035900c60c8822f0ac9002602186e10dca4d2c16e804f090a0174334807916da322c1e8810b05b233340a986d9071a0c0c0048211072206141748d9f091e197c2f8806b006200ce892840d22610026044846302a606442b285b10b7a002402c80310a021dc402f80331f82402c801847901a63d4a019c7710a0201640448033062e3fa47f58fef08ee1da2019c089010e27f43e7847922e606ec87c403188c609d41a1831702222b5456485091595002623181db001200c43888ffd1f863fd402f81fa8063118c0198031019e08043d987b726021e7c1b8825b065606ec51f8a29144e28bc1da84252241021e02c85010ee203643c38fdf1fe6400c069808681b314047e08fbf1f7a3f2c06c8086868709d442483430f161dd41b8908d081a4242004c0091ffa3f0c7f18ff501a21462004c1db00660024018d0fd081a4402004c0cf006208043d987b7255a1e7c12d8767037642fc86290cb0012430a12dd0ef21e239cc8ee405d80860b74027848502324d2c64586e50dc2054c18180570aca35dc0bd805d045f49ec3fd8b6c80bb01742d88fe707220b7416c8ccd071a096c11785010ffa1dc47ab878708d60ba2117c05d045e0c5c3fb478781a249fa3b8c2b5057a409a117c05d04ea08bc42480cf01aa42022f1c5e3150916662cc8317062643322cccde72235010e021831983361e52012c0230049017602e8318868f082454f404380861dc44d483470cc616643bd89cd12920cac4bc477b829a08fa3bcd36b031d1dc61a380430ee2480c18886a30ef20be4331859903fe1faa3b8c34700861664331806717111c2e4e3868f133d19b64a4857715a117364bc8577189d12164a983ca868f0d1c02190c6858705442e6426ba2b641246de840d1cca45ea0a7c66d230504de824915b1b7a10348bd84851cc9020e824915b1b7a10348bd87a9029e1ef488890e30f1e4602021c043026e1a043bd406ba04640747f6902900d6020a09bc1370f8e066c09bc04302fe04dc351831124060be4331826b03ff054c1088185183205dc6cf90f721c6412488b827b072208248a481ff226d09ae188812524060be40a9817f071a082413580bd0fd60f1408681071d46442c84a903306ae234c87a426ba4061c2430d87ea845f20041a1878b0eea08bc5ff8ed90fdd08be3c587750fae1ecc3ec9299045e1d9c7988ed921cd04de021817f0cc61dc4033c2110aca367c824820d02a60e34645839100ce333c8a49141026e43dc38582e70586))))) (q (q (q (ReplayFast.packedGroup 6 0x18a401988030cd200ec00c85ac83cf29443248b7a82eb1b9c16c81c882cb1d7498786e682c31ac49ff81f125e104f638384cf00a62c0c1e44137a1c2103486c410595020edc53b408387762d543468d7c8013002414d87d10105033611f817502ca3fc2042c22f1382126c4ce408381061cec004829b0e2a021490183110e061c340668dbb248204c427584ef01b2197c14040d98d620382066c009010a020c09b831109da13bc09792030e761c546e880d905310216041873b00121c540668dbb010a13942778d87061a1c0c38682fb05f219c416e82cc810b033400480830e76490414d81050ad6021409e92f1025e0b747d44105819a0024041873b24820a6c2b5813d025e0b7432f8fa925e1033604180090cc604dc0828053053603344de8597016218ec7d481f702ba19f40b080af04ee46ac0f341058012198c09b805301061cec14d8715048e04146e880a50b2e0a1418680af097a09dc0a081e79e5e412209bc66300120a6c0a680830b2e1cec14d87151ba202940578277047e04dc4d68264820b0024276873b05361c541238dd10b2e041405784bd079241241ce8f2f04ed021614d856b0501020e00480850af2020c0f392028107020c1388009010a083c06680530af226f460b84b70f4506b635c8ac50d7206b44cc403d807a24ea107c271010a020c64586a51b21079e3848b6c835b1ae435b413989c6173419583291399021604292030e12002458180831b2100f62bb8a76807700f402e803a8133198c2cb813b209210348bd408780ae0032042c009053615ac05780691606020c4de808504e2002414d856b015e020c09e8281025e3ea431d80870dce0b8435d930f0b8206b2043c75d1b7a18cc0de403b9ff23fb481f8fcd2062411c1078501200a15c407a803a810b002414d856b015e01a458180830c76428432f80830c76002414d82710ad602bc0348b030dca04f4220812f013209347d4822b025e1c5417086e116da139c8f7860b00ae079c2e081bc80bf0a3c042893f157e009409c805e810b0a3c04280251132021a150c2a109c61ab2150cd2d0aee2652138c08316ed02be13880ae819b014c2768c168107002438a808324060b7438480cd1ba20a6690182f9062204bc35186f1014a198414081bd17020f0425e87e8819b002404180cc81b31c3c2788663028217b2066d20305f20c4409786f105ba0b5416d82090cc61b2a041c2dd0012036404187150cba091406640d985ba020c124824700120a6c32e80d9050209145c082990fd20a1425e4299801a02bc36691830f921e9a140c29b048a0a02142c3c10de10a0613b827104d509de00680af048609962d491808107002404182dd0e2a198c2cb80cd88463742041c0830012091c12486f1073e0b741238249019a0a6c132856b09e9099616a8247049219a438a811f061218748e486632696188a117c49909422682082c3c10c09036600480a5853615aa041c249048e002438a82dd05520b5416d85e50b2e108c6e88083014a0c3413287030e1a1b442f640a58e2a27da041c009053615ac2cb842319161c5411784bd04ca053409e80d9007a15dc1c885bf199e0414052808304e347042a140d9897a15ac2cb815f01b21fa209ed22309e903662118715023e0c2406c813d0e5a16a44d687e504ce19b2117c57f08cd083e8188fcd08a2410a0b0c669261e19fa0afc3bb1331029661e8d3319420294658405f80be405c2f99020827300940b78161216e17dc85a40a59a6634942c98d22806f130c33e4031897a01bc4cd4009863200dc01880a5027206a42b480090f2e480c35183110e0606f448c86151b7a007c1f74139814a00c4107803705ba002472d92f1027215a473586e3035904e633c870d0e990296018815f027200dc00482dd24061a8c37092bd0149057e018803700120b74370874b1b0e0c3472d80a58e1a19e2018c03700121cec1c6871502a608bc018812504e2057c90186a305ba2e241c9870f0e061c3417c876b0aca0b841048615059a180c0fb80a5017a09141cf810701a909c601b80310232049400482dd05c202040ff4267a09a09d489c422f801200dc117920306221a8c17d82f9024a096e16e86e1257a0612117c25b066208bc3bc425b820208be16e86e1009e04640ffcfa9030900de331803703fe04e40d485690b2e0d1c35187970ef606f48ad89430772251a0ffc03700120e340a9920306221a8c17c81250cc6165c0ff8209017a1fac0fb8ea3078a0434083876b01a9083e00482f71b0e013c09980f905320d8206cc0d91cd500de01b800901e3361c17b80f10f4908061dd8d310d262d520edc0030cf1019e07492fc806f198c03381a9006e0cc42cb90490ef605c413a934b226d019e01b86630b2e019a0ddc9350d1224c201bc0370376053401e86630352165c824838d0606396c9a586d304ea44da0ddc037171106b63f481bc806f198c2b48565020204640278ea306ca396c00481f70e2a165c1e28037078a1594298873b1ece061434a8e6b051e202492682d0830b057433c40378202013c72d8037013209c434d403786121cec38a941b006e3d9c30880d1851e06f2021c67d086e11fa01bc5e1027e0eac33e400980121f4406886a300860024068813905ba082401b406b820e04ea01bc0d100d6002402182e102720a840d48569037a) (ReplayFast.packedGroup 6 0x1c0c38682fb05f23e1c3ce8125016e02f423f414d8f7e16aa05ec587037a165c33080bd007e053416d81831336059c3c0814515f6178c9ae92151be1060e3a98e22829b19840de828f017205320b3d16f0fc2413a0afd203061a013c099856d0aae1ebc0149169209208fc1e58f4702bd053601b8b76800300040a6816703c241f4875830a826f144c24a80ca80bf0024398812f026e06841869203009e4d2c0c1802704564fc402f41a180121cc4387870d05f61e740d08243041a07ac188842126964c7431441a18bda1c341c986e10f8104de0048731025e04dc0f8830d009e060c11582250b9d060e3988715061203f434f81190ada068203ec7e900fa0a3a09bc1f1240504be78b800a823f4fa434d410d8ada246400f9221266214a205bc22f0a5d02961dd8c9a80db060c0de4059878a0342005c05900da02dc00580a5061a0c4400481d10492043423f400b816e0164036800b009e0294019811903a200241238ee3021b0f8c33340a5a0f60f14052400b8cc2021400540b780da01640048731016e0c44186934b0e1a00cc33186210bda0b1c2488105031e195c0c9410589220b1c0048517031203a406540d79e3a09d40df40b7801201b402c8663001602149a5804f0612098c01980b7037a171410040b78012016425e8715027a02dc6cb4085a40602f417c820880db0164042806d0622361c1868e5b0e1a035c6e4867d1b2d035e036808500b20c3417d8703053604c400484cd0e2a02942748bf080db01640428661053604c425e80090b2e035c38182f705f20c240de8605017a083c1ce806d00e644cc82291570a2e04dc18b810481af0164097810d023e0214330829b026212f400487152406035c6e481d10552091c77183a7073a0f8c1d4872f0a2a148c8dd81b100e60a820e8c16503a1035e02c8085053604c438a89f70149021614d813100b200242f88217061a198c2f6830d1b0e12f42cb81bd0282360c28b810101ae021485891330f62411210bc00900b204bc08f821706121aba10bc00924060be433182170c09004e8999045213643848b3801322f9002e25e8597078a041c005806d22ad090e8eb828d0a5508be0bd8524806715b42ab8032842f0f9c2f6420f823e13345f884ed014907c633185ec83a318ec1f6405980b207420f5c0f3061a1c3c38188e881e70a348eb852680bf1cc4353862880b307ac170800905ba108416c87150536133409882e923fa0e4c93c804505ee361c02793310f12016437f805f07c61bc4081920c80bf02ac02f80f31dea149a079c493020619dc7ea405f809e11ac245848d0a4e03cc7d4865f00bd05063f6814083d70b8438a874303e207ac10b41f185c21c543a1800908420e4c93c8d8703e207ae14d858480ab1f940f5820f00aa42147669074841f0af415a914483e34cc40f884eb0ad907c643890d10a4d07462c28b6c839f0a34670814a830b165c21140698f22155c034417782ee060e2b680728067198c0194177899a190a0bac439093a109c1fc889b0845053e8ba814f228103ce276920e800f3f6c8228fcf1ff63c7482080f3000d01ae083806b01a9059606480c305cd056e3fd85d6829b443c200910c827b1fa4435807380e6015c20d840f082a40ba09dcdbd1e963d3422b4101826e3fc2057c73b0bc202ba05bc73b0e6217842858624806712f41e28032815f1fd42e1802c814b091432f84bd051e0eec0058c4b0076095c6b940998e761784145407380ae01cc2088409208901ce819841722ad01b6036849909422b4a036caeb09362b32019c057006501ae885903302b64362005c3bb158900260048e9300150026005800902424c62022c6a30715002e00580090e2a0114686924713050116052856480170024035800b001201141e28869025a0d5436284f280d701740f680af23f5017609089b480670eec02e400b801600242d98033035247ea005c715001216cc01981a900d2002c3a1405d897a060a02bc13b00ae102c206904880af410c209917a8017002c004857d097a00cc2d981a9013200242be84bd001a090c2d49179077600ee6be8d31093e3582005c00b001200cc01d80090ad215ac03e812d0b02082c0e9871527ce49244c1403b8016002402b803b025a0d5409e84f280770024019803a80af002c00480458b02160c1e2400b808a002c0048033001215a4096844d280100ee0d4803a808b002c00480330c3207b47be803b80d22db2005c009006616042be8567001500ce10281210201002e00582dd007600242c0857d008a3df42c1863b02ca36f400685a91efa09dc12181bd22b2411c3cd810704f244d2005c03b001216042be80451efa160c1c6830300d6361c186934b029a1c0c386800b0cbe06f406c870b0dca015c01986690c0e0b7460b92a9009601743fc406b80760024022857d0b06160439f8715023a04ac0e78a2d05ba0b1417086e10dca18ec7d4824d09ae06148f78441016e01ac30583ee80d716a402b8495048605dc4b98072807700242c0857d008a3df42c1873f0e2a00ec90186a306220b7438787030e1a0be40de8a2d1b7a4864a0a81750dc607440b0806d00d50746122826b04ed00ee00485810afa01147be873f071a1c5418192030d460c440a6870f0e061c3417d82f9037a04ac0e881cb039e28b412d8209059e0b8437086e50cbe)) (q (ReplayFast.packedGroup 6 0x1214038866302ee06b2005c8510fd1001e00187150e1e1c0c38682f705f20c2412680710bfa012c00384630749001e001934b0e1a0bdc18480710bfa001c0b2863b000200246e48663259e06f40bb810500e5001e33180d0800b1e6400040038002002438a86a30622000c12e82e90f7e28b2001c00124060c4408e87610d4636c466580090e061c3c0de85570ada1e74402814107ce196402b40018006000416e8004800300040018709061a002437e873b00f24814003873d037a000c39d92050e12480c186804f090a05d2003c29b26622332001c7150002000c8ce800905ba0b640558007042204c4174859f034a002c259859f039e1c548ce89bd0e9a1c3c38182f7278602449fa85c90a5a12441f48dbb0cbe091409c8107095219b2005c0010012000c16e800705d2167c0d284b30422073c1c88715233a02ac35192030f2e1c3c38180910a5a0fa432f8245037a02140808107007a0c548a34007800e0024000800305ba00841c982d9001615840c981910612013c25d80128017000c16e871500024674003863b001200841c982e108421d3438787030e1a0bdc3df843b0749001e004800307260b8421082d90089000e00480010006002c2cb866326960924123861b0e2a0aa464582d505b6374401483930046361c3b58007037a016409e85170ac2009401b402399164d2c184802280532db438a83910b961724667813d0379008e00083930012008c2b08653032247647ce402380020e4c1e280090b2e198c38a81330f5e00a407c8361000e06f402c8101005e14b4011865507da05c448b80af027100be16487be80170004004800b005e002c18682fb0006322c9a5803106ae0e440a58b97006f05c406b81ba8063002c186870d0e061c3c001800100124d2c1c980e905ce073c1638091283a0742017c5610ee5002e001800100120c24027800b058a0e4417380ed0042004e7d480b100261d32010c55d0af21742009c5610ca6056c7ce400b82ca000c184800100123a8c4f68393051a03a431c86630c761d340de855d0f1a0d8c1b781d100f9001e2608487105e49e2001c0010006186c18886a30e2a0b6c05380070ed60e446e8838d0cc6165c1e28085020e442c06a816f2065001e00092030e060e4c387800906220a3404886a318323a8c001861b05b6029c38a80210e1a198c2cb8085000e1b6c0288107005e425487a90d92066451c8938313019e02d2003c55d0ade0e741b74003a4061c34381870f06221a8c0008009071a1c540b2930500061dac1c8869b0dd2194c41785a104264cc436d80510a5e007c7cd80850b2e01aa001c31124061c54381870f00420594386800100123a8c1c9828d01d202441738141058e15bc36d801f283a0fb2000c0010e120c340048003000e1bf439d870700f2481405b848b05d1001e00080058cc60612001c0010e721cf408f40018006000400582dd000a37240038311061a322c0a0803108c5001e002800305ba002c000812f260a001c0278013006318ec50940139b921214231400780060b7400280011b92002417084210e2a1a8c901870f0e061c34166865f010a178c34381dc800b000c000800907d20ba2001c001025e002c004880500060c446c3830d2696322c386814108c6372433181bd283a01cc082856c8007002c0978001100a00146e480031916013c4198462800719846e480090d46480c042870f0e061c3417c8141021a049430183e30902118c06f827d003219f40014005800204bc00580090e2a1cc41f483e70902001c645804f0612004c12380af11da0012009c309009e322c1f484810e2a02c43a684850d4e1a7c231850b0a3648140338190800f1a8c901814108fe0494331806c8003002c097805f000200241708421000e361c186870f0e060bec3ce82e909621efc1c981eb0cbe062a003c12f0002002c02f82dd00120b842108007009e322c16c864f0cbe18ec7d484850dce0a3c23181bd091a1702003c0090d460c44901870f0e060bec3ce8243016e05341c9400180be198405e800100a6013c1248d87011206f2000c0bd025e017c0098d87061a2ecc6c38597061a0be412680090e1e1c0c17d879d08fe3a143308c8b05aa0b6c1548001007e01bc018867503d61d5400184e301ae28d2001c7b90bc500066c381bd00120c34387870305f61e740a982f90e1a0e341478bbf006e000c24480190b4a3c4400390ad0bfe0002001c7e90a62000c0b38137028a14bc0c4935d135e161c0f78877098a370427e8df11bde37e2009c0bd061204bc02f86610016165c0af810900260f2c09f808301130a3c038c165090101563448af4802718ec004872f0dfe1c0418486610b2e057c0858e85071a322c16a82db0552076c0018013090200fc33a846b01e60ebc08183b11faa06f402a826709c61eb46d589af10f22084270832b18b501560a985e30aaa1f9c202814f02f6015484590f311a6440a009c63b05520b6c16a8c8b0dfe0c240048119177e004c0818fd4802702243978153037a1fa40b3817b23ae144423c811100e2178c00984010aa90466004926f08663c12084c12f017a0c2402f86610b2e057c08c800b00121c540848183027e1c54645816509020a3c231800d238a46ec0ff41838212134c76780b7191600fc23140bd825e017c00580090e2a1a8c18892030e1e) (q (ReplayFast.packedGroup 6 0x13e002804f0ac6184c944404f800a004c30987150b22015c028804e8027021400280a70242158c05a830d0242160c17d8015002502d605a8545019e0cac1ef40afa4ee49f2053c32501131c1419e896e800b0014057825d015e02242b180a70eca0e0c16b88c2814f02242b18005017e035c2a080a701ce033434180f881cf158c57c8a8915ca1ca426480f281af0224022c563008a03e205fc0010146022605780050e5e022416280fe81731ce411982a2815f000401ec03d010b147c01e868901f101b61938a7680430cf419583e0800b0014010806d0eca0b5c000838280db0214002806d01250216002808500db1cb42f086c30cf24f8c070402180020014396802100da4bc405f4021800a00842b19282813f1b7c54040218d861784331809e800b000400280b90e72035c0578563019a1a0c01040af8ac602bc55740d78ac6035c30d89a701ce03ce2b18afd15f22a2454b89e1155e2b942ef82f5033a044a073d27701990216000856281071a3c6284079821a0402002c0b9000a03cc081802100f21a242864079820a020c06b89a7060601e41c68085145e27845198a2b1476281452083290b12176c17a80e70ec63a643ee882d109a207c1de88390a0e16ec2dc84dd0aea03d40f184a50f25021605b80850d1237ea05bc689191902161d180d7086206742c48ec30bd64e2a041c0d7134e36d46d78a2918ba369c05b8da880430214041802102160d94186870302a9041666d868919d5040e0798001007903ce00280b907ba161432f8454800b000407980b9000a01e407c40a7814e3412079c00101e50406579868b159d03ce002803d82021512002c715000a47fc0f980b90d6606f432f83c5007a0d3c2e386e701e604ea080c6890a3903ce16f90a7235102f6386870301120a449dd40b98002040417787150f5603cc06b80b9017a03e40818c6718da320c50284cb269a176c91241038206044408e80d70ab6067426585891d860dd42ed83671a2d040e06b8a89022e2b9207ccaf50a9631f2079c7150f5603cc081810701f20cac08440f98e36041407c8533033a156c29e84cb0b121f6c18a8374820f1cd43a38289020d040e37d832b020504060808001023104761918a148233374c192411795f22b7c4f085db046904468f48d0a8173344405c8aec820303cc0008100821b1a3c1a641018e2a1eac0808103020a04268c781078e36376443c8837020e042419e8c2b269a3042084c7391606100a083c33d1859041638d8a7d14e6275c53d8a8303ea14f42c4862f0989040e3608c2e82030cac193832d061a04a449e40f9864e2a8a079c0010a890016000800481af035c63387271905035e394872b1b8d00866f68dc51bae16240104091868225da002c0bf000a070c172400580020012042c0910109035657a80d18d062bf2021c0b500861512067c68f153902d619e8545064e1a3c53b4005800a02d417240cd8ac632241918d18800b0c3439c8715019a04949018fa9049a08ac002919d27763642002c71503e60012066c7150f561d3205ac0b5017f158c46140bd952e30841918c9c81730c8c63a40b78bb6095205ac65f00bf1acc37392ab01da4abc02f404f8d66013c37f93bb0cee0bb42d740578d66015c058c65f2539015e38a865f00ad02be5728aed15be16245728add13c22a241d08a96814f31741918adc8123207c66d88350121028e2b18324813f1cb49c981170c41025614b87a48127447486340138b060bec009809f241101e634480788107375c6e280830b1237b2048ca371bae37149a68dec80f3385c6e58ceb1b6e383c6468091098e01e2048ca4119d614e4646817d1bc9020e68a8083004101b603682cb011100c6018826e81130e0c04a40859b8a36cc6f18dec8107336c1b38c7c80fb1a3c680407985ea1f340ac4057869e013c02b86ff277501c61e78d1480db4684129875680d719e433d85e7087501a6363867680cf37ac3478d8c80bf169c0cc405d892606c202ccc7b0c6a31da02bc6b30dce4af401591a880a31acc39780be809f1acc05f404b8d121a445994045a4ee49aa021c68f0d222cfa01fc38906b5000e0018496807b39ac73286e6806703241c44029805200cc707403b8182030c36a403780764bb401b915707fa453a01dc4ab0b2a45541ff914c806f10241fb916680671a243478d9a806300c46d983b507723652018c3b707723602017d187007500a634586891b29004e17b847f0172004a012c73b1605008e39786c7130900861bb8db280271c340214009886e19f2003c6970edd0016002868d0d161a245ab40058b6a1a3c3488b5a80071a343488e0e800300040cd8795000300040018d0d248e00049be80038012000400187091bb60c34096856d00d1000e00182dd00060a9400081b7000a4e349a78d870d46198c2ab856d0066165c3cd9049226e028c13a909f01264cc40664005800600040048005040a0a6c090805d031238ac3318517097a0162002c0010e2a468c57380328007000c0038001000a0c340958fa905b2002412e8715145a2db40e58f9c800b001c004800104ba0bdc17487bf0726081400380030c760ba438687030e1e02c400280090296004c97b856d25f21e72009c00700020bdc387871505b21c0c9fa870d0dc2189c33c8d90800f000c00280010012001c6ed830d0256) (ReplayFast.packedGroup 6 0x56e10f8bf902b30c7463a41559632270a0a8c46d088e201a0a7d2331e524e8a064c0c919c5053601f82c5199d052e24386d4828f124c214414189421e1209fcb43068903ae8f780ea822b04546768214827b1a7470641398986119209bc3690b1a08540ce835c826b0bcc391819d09962d9c9a68695107220f43ee87cd0bb20d4a099ca51065e2d12098cb65022a279a096c69114a104ae34789408187030c21a84af08dd049643983c909e9043629a810c823f1a3c5ec41138d222df2088c58f0365043626393b881f319a4120846681e7179c1c3402f805e37ec3e18d7c81d708cc0b540e78d062522004c24700121bc2066c041238e011c23440bb84f60382004c57f00120f0421b82ad08cd028e089824480bb017433b40798002012e02586450c8e1bbc52c404b80960b7403c404b8096033200cc72f00460062025c06d0146012c2c191a50ebe042c09182052466074c71984f6814701b4051820b1a1a07b41b285310096073407c891b0221028e03680a3040a042a051c06d014602ec036887b16ee0e4c085927905c209742b28c23171102ee03680bb0147028c02540bb80da160c43d8b7701760e4c16282e10d3619543278aa9141d034e050823081470b8490d80810c820ba2050c02b242d01b6036864506a2000403686450dea01b4323864501420c8452c40a180da19140e0406d80da02841bf800514ad01b600080a100da028c190811f0a62049407580e702f2034c079810a81cf039c1ec810c81d704ac0bc80eb0e5e1342095cbe10a9a1dda092c06d024a0284669811081e71ba42bf8075042203ca092c11f01460c84050806d024a3eac075c57b0a6203ac27c412582722f8208fc0a3064201b4092811f02f24cf407487030dfe12b43ef8475025a29a4098868101dd0496092812a81f303e4085412b80f2028c19082dd0e3e1a4439b8b1116122c4c2a888788147028c036812b02f24cf407487030dfe12b43ef8475025a0b8c098c2c105ba4b22096c0510c8104ae05086890d22323c16e8b368147028c092c11f19a601b2051c0a3023e1a4403c82dd165a2c7c5938b0713c62cac170811507b6108440f86a91651047e050811081f3084409240f383f20632051c0a100da04440958078814301b4050856301e614cc04480f101460cac19387471fca2a8c367814707ae37cc3448587154a156c2c5851c814702842b180f301e20224299806d01f2047c348861f0145047e042811f0a9204c40e2411f9d5e21e441b811f067a37548e68886823f30b46088215185d03e607980a10ac61cec30d806c81e7295c050c00101421a0c5348321025a0b8a050c06d004a02840798001026903ce0008133014304dc09e80a1000203e42a480f2814304f4757800105ba028443f87c510f220dc4108691023d04f603681f7021601e4108857b0e8a12d416e8223039a15845b1846f086a0ba209cc54d077d04b616e875a809704b40254137800201e207cc0f90642297209ac321023104ce341922b14d104b6190812c82630cf461740a381462c82050c32b0642177204ec297015a028404e80090cde0e0402884350cf5040e14b80ad001202843378033020503fe07f82d7070504be1be9402825b1a243488b1a825704941c88134824b07342d182e8823f278c5968b27165615241ed8e8f037236fa08ec68f000204741938536823b4e5461340cf8772033a08cc68314d102d643493ca8087010c05a406d8086008601080430d1e01b454e4117943627fa089c5e102c104464908337198d01661d9832100b1019e344806681a71cbc069410d97f6154c5eb40bda5ea4b5203cc68901dd010e0008043017a0cdc03c40bd808603bc34492d480870b7402180bd066e0cac5c7868f1731042e8838339068228f2066c6910d1e2c3c06641098e264d0a004c5e7001100562c18014820f0bfc29041058e460872081c0df060903161bd8252803705b400d801f018a1c340d78d1a818b0044287843a817b031405e41018ac24a5a07ec4cd0abe156207cc9d1172103be3be80ee81eb310c01640f392ba4ddc53140ef950e0c8453540e792fe25aa069cb0b0aa64d6a045c0d3011503864d5837081af13543978c7f24ad033e2a68f6e8087000402140cd8d1e1a4459240c58d1e1a4452540bf8c5605842cb40bd949a1a4c56740a3867a291a048c36d033a0dd2042c961067a0cac61440618e76058a02bc38f072900de14a80ee800b001417b80571bb6001401b864b014d00de00282f7010a4cc402b812b006e1cbc39c871501220a4c03080fd074e14bc2d286670122001414b80a2813f157c6c14091800a1bac35140779b5a47642944037800200da02fc5e101c100de02b800505ee480c01b805f0ac60244042405f848e001403b82f70e721c540628d1b08fa183c0d58151005a05741d68010806f027c00282f700ae480c38a863b00be0214096806123c6239c1f983cd0c6e00da02fc87b00be113c32f40378cb600da04fc71513ea015a048c1210649015e00282f7010a1e9402b82a90d4500de00683ef0aca024495b8036812300346cf856504d502166c3800480af00143518d8705ee1e843d240518d921b1c065400580020012022c04501222a02022c32b013d004e033868b1b150016002861300260112027c3231905004e00280a70242013c00980bd0619)))) (q (q (ReplayFast.packedGroup 6 0x1d6402880b280d300140ba8c5901120e4c043809b061e199c01082d50dfe083403b806b0d5601a4059c681039d026e00281b518b102260438077000a31640ba8393041a059417382c718dd021e0028c591d4605d203bc005017a001462c82dd00ee00140b0831d02d102160e88c6c80ef001462c82dd017a04b457a406b837e07b4077406780ce06440c64067825629ea029c3b923d901364e48f5f009a261c4e482dd126d01360269335037901360008324805b16248c984cb0e4e0f5429d8b7e80130024010c0050179002603c80210136191403c802101360dfc00491ed00ce152475788791042033c11d4021801201e404280210a9a0d42010c06d03b236c411b800900f202141bf83510c8a0ee4757887910ae2084376400980f205ac036802d0f32332c30c87ed00120082016c06d03b248cc03c837f02d619940338117009a14f42c78887005a08ec29e8eaf10fe1f142c7930d10ee20ac7d18887057e1c6415d81631bd248541e98812809b01b403c862f0c7e1db404481c6806f00dc0538129009100de00c8e97099a029c2af809f006e064c0238125073a01343068c22809b1494381830d0093041c347813e806f3a5c011803701c6086201bce970046055c32680a70abe195c0c7402d83060692011d2330381006610d8019014e1c4c26687390e5e01240298011005a00dc02680230abe01ac07b8076806f47bc2f4803680ef008c0028301029203cc92b406b8abe013438980490022008c2668124805b013400c87130092004401186c3193e178427f802d014e157c031852d01ad014e00880490e260064011806b0d8613fc029406b8032029c02480110e26008c00c806b0212013439780050e7213342af81a7013e03ac07b830080d717a4029c0fd014d013600c801d026e01240088005003203fc0fc80288033012416d8018804700140f840118092004410d812e8023012401280112466029a008c0110abe029a008c049052e1cbc011940300d6211c03b81b300210126024800502d6014c2b189b9009a034a029c049000a48cc085404984360122026d3850b4a199a024c1fb0abe012402683c3015d01362af84cd003a00ac17e8124809307ec3978739099a1c4c024801d016603aa024c55f0172014c39780050e72133438980db0786013404f85590092068c043404d8abe0f0c06d872f000a1ce438993e5009a037415980f481731cbc26687130171014e2af872f000a1ce438982b1021e027c7948052821f049c39780050e72133438991ef049d034e39780050e7213343898b030172053c158810f0236034a087c7130e5e1ce4002809f00a7014c087414f8abe1ce458182db0dba053c04f41fb8e72029c58182dd1b3107e60368b428293052401640fb80a6049207bc0f7070e03ea0ccc4cb0331077e0ef933b00e906260fd8188839b013c03c876c833314fc12f40db8786036a095c19918cd039e1958175025607344a3858305a6039a095c12b128d07364a6806d128d03be0778aad150e0c9c58041cb865e072a0b1c71d02c503ce2f080f2818715ec06140bd817a295a0dfc1bf181903be00080ef1601028e051859682ef0734000817714b107de6398bf900f22fd2033c07918e5004e033801283eb0db46f941f18d7a18b20f6c31d191907ae0f581ed19a907ae549800103d507b65d48321183507ae64b83231835078e7c581e187f63dea0eec6990341076603c80a6839f2bf40e78a6883a30c745f9410d85e204320b8c17115a9073e18e8c888383029c000817582ea07020e6c3511589072e191801482bf013c56f83d5158904de03180a6802b31f45d0817512fa1a4459a8015026e308417b8d87012a072a09bc00101060d2400283851a2630e400a8a0519221c5430f8c5d026e31d40af919c826f04dc63640158242376c6c382fb002a020a0e2c1211b62081c2be81d9182d05d60a98174808b029c0e28079008905d60e1817483971a0c644417582160cd40858174838b029c05bcc7d0d222cd416e80b68387000405341c1821625a4128897c837f3004025c04b038d06f64ac8969009625920d9d227036506ee03685448373315c56c81bb0372000468141bb863a2f720dccc5706462b620accbf902b22bb2060c0c1058e3da20a8ced9276605420dbd2590ba906ce2968524817b012c05e411382a60382027caf90226013c68b41139c0a06cc16e811283671a2470b41ad973a48d2089c1131c09002e005807283570bdc01f414d85ee05320d2d1b917ad06862c788270539066619b8b9283230c741958bec831b2b7c1908a5e822f045c8d38bec8317092c78f818595ee061411c823d1639061657a823916f5060e0c183331129060e612832119fd05ee0c18c4917a605ec0008cfc830716746be417d814210ea0bdc17b06362f4a0bdc0010b6d05e60bc8bc918820c846a44179956e000467a8323188105de0bb83370ddd05de6258ac5063a2f520baca89063e29b20b8cbd9063a31420b7c36d020905b65578a9706d22c12044c08902d701e42b1408980f21ac49ff808914ae1e64665861909fe4f9c338408980f2295c044861f0f31059e6e0843c827701cc509813a82c714f492a40119a361c340084161966a1a4463e415fa4f631b40ce8eda82bb1a2463e415b99121a0c63e41558afe2bb40ad89c302aa2fe4000833b1a21) (q (ReplayFast.packedGroup 6 0x16c371817f258a06144e990a900a901ee152889b013501c644d807d000e39941228f8b1d06010441d81e11ca9012e44d8715009603b416082e70dc6226c00386f70de64b143108669045a399a021c2a50e2a010c160807101da226c03d82e70dc64b14025c245009501c602182a5000e1c4c04786630cbe01c415280070e821c4c38a8083030a3c6462c80890d7e367a038c5650ad2001c3a086f70de61c4c38a8c5927c6458475182e100e2051c062408f854a010c047809b8e2a012e05e804a811f001c37b86f30c56165c1228609213a3e5c0b9407b85820722023c07d0e821c4c7d28e5507ea3dec1e2807b14de011c09c4043811a01f400387410e26010c1e280f9013602942038c4d011d02963a08007011a1c4c02183c501f2026c03e8c4d011e100405282a71e3e226c78a40a59ea2226c7a4408f9c720a9c7184043811a01f40038741011e010c07c809b07f2023c0468741008611a405282a711363d42052c89b1e3d010e3898031808600c204dcf0f054e3d0a047cf0d054e3cfa010c6f70de6012c5e682eb01920b1416380c10eae0082041c715017901fe6778ceb0d32339a037c3152739001e037804d0e2a02f47558af5000e01f41dc80791caa31347bd407995ae013438a80bd00fe2bd2003c715017a001c37b807880df001c37b8715017a01bc03cc597017e2f34461406f9d5601f40268715017a2bd41dc8ad700f20e4404484fb0e2601bc1e88083011e080c0ac8e8b09c220943da8691083a29442508bcd01dd020e003806f07ce0fa4755807d009a1c5405e8af5077201e41628ad707220194044871301da226c4b981891ef501be03c808915ae001c3a086f70106226c19f9265020201ba041c07d009a1c5405e8af515ae0194157807f8bca04b203ccad7072603a400386f70de601e41f480cb05d2198c060407995ae1bcc0448393009a001c37b87150a9e15cc96286290cc62ee405e80d480bb02f40c28f1480b31d0406640559c62104c786400781061964003404b8e2a062a010c1451f6d001e0418715009a001c02a806a800f1c5400381cd0e49001e04187150096016437b80210106001c96581db00ba09847db84a31e6a17ec6e48f8a80bb008404186f7000e4b2c33284fb0de61be402e81b11f3219dc235814b09223e947b98f8b0a4a0e6c03c87ff1b121124216404b8dee008404180072596076c33284fb0de61be4317804b1f6e052c36a8e23092212347d2846b1ee63e2c2928f99073601e43ff8d89085a112c74182ab013501e67c58fa5053e09fc1578f7b008e060403f404b8106008438a804b00f21a7466b409b8dee01e41434007810600840bf86cd1f6e1c5404d8007039a3802003c021014a001c70140a58e2a073204dc0210e2a026c35086970096384204dc02102d604f470440898e2a05d2041cbcd0e2a092c32f82451e3e00b605e8184801b0084002800d1806003400280cf023d0036010872d014a00b406986b301621cbc39680a501a61bfc359867727ba4eec25180b3134e013c044800d00620f141ea911f242645442fc881f256a020c04d40d38052033e01686f303e502ce397802d0de6371434781f31b0902960168283004202ba04dcc7d021a3712044c00500424982016c0210e5e026c396804f01121c5c01680b3014a0ada059c9a71b4e034c0bc40a58e5a013c01680b3014a056a059c5db0bbe382a052c09b05e21cbc4d3872d009e1e0c3dd800d088636a48c88dd6805b0294397809b0e5a013c0168dfb191a372c7078de505e2176c221817a805b02cc39789a701361cb402780890e2e1bfc35993bb0aca003433b84a3083e4f7406983d5005a44ac8b58c75019e37b2069cc671b8a0bc4217402d87aa00b4916912b1bae31b4067c5f907720bc474c40b381361cb4027872f0372369c62e8da91b660bc42ed844300190296397809b0e5a013c05281b91b4e31746d482f11b66176c2218d3e814b1cbc46586891bda1a246eb86d90e5a013c04485890282029204dc005128a00146018005162e00145ef808918060464396804f000a1bfc60185db0e5e2fb42638ba10e2e1acc6688bad05ea10ac0064051800a014462c4095809a2bd2044c72f1b3d01f6026817680e3178406c405ba5e2091201dc03b0d9a052c243805b06f10136044800101660cac1918d150652013404480710252061c03e93cf0a8200dc042c9bd013d01f600280b306560c8c6888329009a48c46898cff1a3e156c3f8858f266e22443e292ef1a02187c1e74071811202cc19583230e2a01c468a86831a321cec8ce807c80e301c404480b306560c8c68a8cff1a0a0ee40028d1f065201344db8d11012a344c0d68084812b0bdc6c3938d012a1a0c68c407181660cac1918070811302cc04d832b064602245e040b38166026c05cc0bd174102ce05983030382005405c80cf0242376c103857d1c86074a067c001037502e61818015038200049c681ba8167026c00a80b3016f000405e40b3a6be1514004801481370c0c9af8089817a022416e8169017a0c7405b4089817a01ac044831d12ad022605e815c810f08143bf408581120cac0438001010902260438c6d066e00045ca4087810e30b419e81ca810f0cac1918d0a80d30cdc1908a7c80a30df40284045808a039c0264051800a05d462c8077004201ac1c9820d00d2) (ReplayFast.packedGroup 6 0x25403a8063011f048414a84bf0562116c33e4075802215fc041924502ea48cc04a808f00561a4401980b70152035c066810d028601d407c408f80ee00640014083843e0702008c029002203d2013c027035e483203dc307009a0bc403d40218042028a006c04d001a023a02ec0531a11014602680828083010401180f4808f00fc068402380a21cf4023802b0046010402e829706be00240144059812a1a240654023804601040144023832a016416e8041001a037406f80e306d622f46f9802280b30254020811c8047038401180e480ab00a42bd865b0c6e010c02c805501e61b347dc40ad809a034a04ec6910e92033203ec053034101c607680bd0b1202fa029c53b00f9012e2a3807c8093128403e40338066316416e8089007f1a4404a4033837e0096344809480430c6c1b9401f8d22006a005c00b00f9006e0868088801b1a3c04a400980124914006807080230b7401b400d801a0024008802505ba2e0c00f92ff2402006a00fc00d0012004416e8033024a009416b80ad035600fc386817d0cf9002600f800905ba012200fc12505ba007a004c12500421cf4025809500fa00ac092800d05ba043c03c92f1009e18c42ed8053024e027411b85ef10b21eec9d2800909bd027604e8102824f0b748f64009801207da092c2970225003600682d705ba0e22006c73d018e3264920800c82431a0c03c411f8b1a19ca08ec68f0189046618d80b0822701e4087c683012901e60268078801300249ab40078012001a086c00902650256004809480ff002403f410b80123a2a084c00902e101ae004806a802b002400a41018012056207fc00902bd013e004804e81fb00240b640f98012055207bc009026100be004802e8053002401440038012000a07ac00908b103ce004814481df002468940ed80124c0a075c0091b9503a60048cc481cf002464e40e580123602071c00918a103860048d8481bf002468040dd8012363a06dc00913c103660048a4081af00244f340d580122bb2069c009160903460048b64819f00245ba40cd80122e1a065c0091bf503260048e1e818b00246ce40c1801233ba05fc0091b9902f60048dfe8177002464840b780122cea059c00919d502c60048c20815f002465f40ab8012303a054c009166902960048c8c8147002450a409b80122a5a049c0091485023e0048ad4811b00245b4408b80122b7a044c0091639020e0048a5080f70024544407980122bf2039c00915b901c600480ae80db0024461405d80120172034c009012501962bd805480c304ec03e405f8b060152003c095009a001c068405d808202ba003c0071809016e003806080b3001c0f94055800e36ea025c0072345011e00389828087001c8ce4009808602f408e800900da07640cf81c4808702dc2a240318c56028a015c02b00620134034800114c1010600392dc802300441ac4031806208ea01ac00703c900c60158001009a258a015c04d15c90086000801f800a053200ecddb014d003e1dc807c800f001c00e803100fa09142cb8bcd0d6205fc0f34007803a13640038021032e3952003c021000e1bdc379800f00f24c4c40b8e54801f007401080071cd6197c7c58e550082003c023401d8042001c38a802b0cbe091472a8fb701ca471c00e801f04d20fbc79a8f8b0bf602f4027402b8056008400386f30e2a226c3318bcd049600d402f805d0e2a092c0728c4d0082016402540358056198c5e681970e2a092c010805c8057008400386f70de61c5431092c50cd219dc0cb8e550b2e05fc5e6824b030a38c2010c035000e1bdc379804301da226c3ae8e65090600ac01084c10dc6082431040218e26001c03e80350086274c44d808900e215942418e6501da19a437b86f3144a008406082e6804300d40038043113619a4389807d13a602240388565144a165c3a080f904fa1bdc33e848301da020c33380208087001c01a86690e82015402180f880ab016c02a8007006a19a4032803100fa1c4c1e2807b00e6054c2b285b10116165c5e693c681173e647d281511ef5016e02a8007006a19a43898445078a016c5e685971f323e942238f7a80b71c4c22283c50e2a092c02d808d0115015600380350cd21d0438987150cc6197c5e693ff0496015407c83c50097012c045c02d1bb9012e0188b570d062d6201ac03100fa001c38987150096023c7c08f450832105c1e28f8b1f0a111433185650db22f3437085b104963e3c787805b08e600d4045408f809600c403e80070e261c542008405080e0fec7d28f9f1ee2198c2b483c5179a054c222824b00b602ec78a404b91360134032803100fa001c389804b078a11140478f8b055e101422f8fad1d06044c2b4408f8e260f14222803100fa001c20c841b080e3e147c0856908be054c0708e768097019402581e280631c54152824b0061022620d84111ef501ee03e80070e2606a42b480719eea104c7d6404b80963d74722404b87f2101c720404397861182018c0430e26012c03880e5189a010402c80311ce901c615280430096016c38a805d805a38c202dc07d000e1d0438980551cfa10042068e771cea03e41e240558e2a017403e87150802103420b8055005a3c3a02ac0df000e1d043898669178611847ba80a9015615942b4801f10fa07a2025c043054a01f400387151136012c038807b0b2e))) (q (ReplayFast.packedGroup 5 0x242001c00f00160054001802501d5000e013800f001600ac0388015000602f406480bb009201740cc8195033a011404380928007009c0158017002a0044001805900a6004c052804903ba008c03c401380a6050c1b6811f03ea004c08281ef032a01240ea80d88047014c03e93150d2a008a013c00f001600ac00b8015002202cc0f580e901820124029807d262a1a5403f8023883e327a009c00f001600bc0098057004e1a2c06480eb00460292013c00f0016038406280e30047014c0b74017802e49140074017802a00a2001c003002b00fc16e80cd001e0b740008089019e002c0468015248a02dc036805f005604d406b401585ba03d2008c00f0022334c00b401180220154000804f012a003c005804d00d6019c08080d301fe0442008c2dd012a1a44028400f801a003c0198035004600c416e8011005a0254341807918e647b467b805f00420454015400f806a008c01882dd00220d2400280ef005a0254181804d002a01cc06a810b001e009a01ac005015900c601680110046001404a868300f21a4406880cd094e033c007803127fe013c2ed802b0e4213242c68f6f1d324e2c40f834b02cd00c620f84db005500b604a868300ca01e2008c0950d0601e439d8043000a0254348802d01a2033425380b7019e003c008808d098e48442c7881f1b8220ac054806f266d00b6002802305ba002405781eb009602c404a800f018203bc013c1ad0055008e012803d000201aa002c077004a0014035401994aa0464073401780ee001400b868b00d5005e002810880130254090801700124bac35a80c6802f2dbc011940300d100460208011006a03d2008c0110016005c01f80f6802f002c023802b00220c0c00b802d00f5005e00587d50f7648bc026810a8023044c07880328017002c018811280170704008809500161a0c03c873b006d002e000855f002e1334050800b01f6027a005c0170002028400882dd0cc600642af8095056608ac1148227044a009c0cd80610d0601e433c803b0015009e6348039051500460e0801700223a5c2bc821f044208a42b7826d016a07f4919811b04b23ea41d886e90aba08dc04a84cd0d0601e406186790cfa026402d91f90d2a114c0278717036e176c2c385ef10aa0272008c081246601d40018077002e0254013801101f21a4401580630151009e9199245016a027c0138220810305d403ac0170002029c2a08129010900de581803680c702dc066814301ad005e00b81c30a82004200bc0110afe01d404a8175034e005c229806309721a0c03c84bf010219da031c1a70afe005c04a8063011e000a03ac0110afe020c0ba81a7002e) (q (ReplayFast.packedGroup 2 0x222c3f1868f2672041c0ca869103ae006a004c0050026025400080110006002400f4011801e002c00080050026045c66b834901de00ac00880970041004e0078001014e013491880d3013603f4015800f0016022c04b80da80070064000c005001e000c00081750016077a008c4cb015629544ea80b90b26) (ReplayFast.packedGroup 1 0x12000c019800f0002029c091801d04e60032001c00f00120004053812300820014077800b0b020254181800719ae045c0018c73266e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39040 : (runProg 6 (evenMask 217) (s39040,get4 s39040 0) p39040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h88 h91 h94 h100 h109 h114 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s39040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z6786,(R u1 Z4 1)⟩,⟨Z783,(R (R Z4960 u91 91) u114 114),Z783,Z783⟩,⟨Z1825,(R Z5405 u114 114),Z1825,Z1825⟩,⟨Z2642,(R Z5853 u114 114),Z2642,Z2642⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3866,Z6934,(R (R Z192 u84 84) u100 100)⟩,⟨(R u28 Z990 28),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2007 71),(R Z5499 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6092,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4478 u100 100),Z7418,(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),(R (R Z5190 u84 84) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z5606 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z6344,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z581,(R Z4814 u100 100),Z7849,Z581⟩,⟨Z1594,(R Z5308 u124 124),Z1594,Z1594⟩,⟨(R u126 Z2393 126),(R Z5715 u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,Z6634,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,Z6817,(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R (R Z5000 u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,(R (R Z5429 u91 91) u124 124),Z1873,Z1873⟩,⟨Z2661,Z5956,Z2661,Z2661⟩⟩,⟨⟨Z292,(R Z4114 u124 124),Z7038,Z292⟩,⟨(R Z1074 u69 69),(R Z5118 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2047,(R Z5521 u100 100),Z2047,Z2047⟩,⟨Z2836,Z6168,Z2836,Z2836⟩⟩,⟨⟨Z478,(R Z4703 u124 124),Z7606,Z478⟩,⟨(R u28 Z1398 28),(R Z5209 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2234,(R Z5653 u100 100),Z2234,Z2234⟩,⟨(R u57 Z3029 57),Z6396,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z618,Z4856,Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R Z5325 u91 91) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,(R Z5755 u114 114),Z2433,Z2433⟩,⟨Z3443,Z6676,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,Z6872,(R u65 Z62 65)⟩,⟨Z884,(R Z5054 u124 124),Z884,Z884⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z5445 u91 91) u100 100),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2678,Z5998,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z321 71),(R Z4186 u84 84),Z7220,(R u71 Z321 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5134 u84 84) u100 100),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2079 u100 100),(R Z5551 u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2860,Z6216,Z2860,Z2860⟩⟩,⟨⟨Z515,(R Z4757 u84 84),Z7683,Z515⟩,⟨(R u28 Z1414 28),Z5240,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2250,(R (R Z5672 u100 100) u109 109),Z2250,Z2250⟩,⟨(R u126 Z3205 126),Z6464,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4886,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1743,(R Z5350 u124 124),Z1743,Z1743⟩,⟨Z2485,Z5799,Z2485,Z2485⟩,⟨Z3501,Z6716,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3822,Z6894,(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R (R Z5080 u84 84) u109 109),Z942,Z942⟩,⟨(R Z1971 u118 118),(R (R Z5475 u91 91) u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),Z6038,(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4342 u91 91),Z7285,(R u71 Z364 71)⟩,⟨(R u88 Z1228 88),(R (R Z5167 u84 84) u109 109),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5578,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u88 Z2911 88),Z6272,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4791 u109 109),Z7820,(R u28 Z554 28)⟩,⟨(R Z1498 u94 94),(R Z5271 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2275,(R (R Z5691 u100 100) u124 124),Z2275,Z2275⟩,⟨Z3319,Z6584,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4919 u84 84) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,Z5381,Z1791,Z1791⟩,⟨(R u121 Z2544 121),(R (R Z5833 u109 109) u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,Z6750,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,Z6791,(R u1 Z11 1)⟩,⟨Z798,(R Z4967 u100 100),Z798,Z798⟩,⟨Z1829,(R Z5413 u124 124),Z1829,Z1829⟩,⟨Z2646,(R Z5857 u114 114),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,Z6966,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R (R (R Z5100 u84 84) u91 91) u124 124),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R (R Z5504 u91 91) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6104,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z436,Z4554,Z7463,Z436⟩,⟨Z1322,Z5194,Z1322,Z1322⟩,⟨Z2213,(R Z5627 u109 109),Z2213,Z2213⟩,⟨(R u121 Z2960 121),Z6366,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4838 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5313 u91 91),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2402,(R Z5731 u109 109),Z2402,Z2402⟩,⟨Z3385,Z6644,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z6852,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5019 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5433 u91 91),Z1888,Z1888⟩,⟨Z2665,Z5966,Z2665,Z2665⟩⟩,⟨⟨(R Z296 u69 69),(R Z4138 u84 84),Z7069,(R Z296 u69 69)⟩,⟨(R u88 Z1103 88),(R Z5122 u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2053,(R Z5527 u100 100),Z2053,Z2053⟩,⟨Z2848,Z6178,Z2848,Z2848⟩⟩,⟨⟨Z482,(R Z4722 u124 124),Z7613,Z482⟩,⟨(R u28 Z1402 28),(R Z5213 u91 91),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2238,(R (R Z5657 u100 100) u114 114),Z2238,Z2238⟩,⟨(R u57 Z3033 57),Z6416,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,Z4864,Z625,Z625⟩,⟨(R u65 Z1701 65),Z5333,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z5766 u109 109) u124 124),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3449,Z6688,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,Z6879,(R u65 Z66 65)⟩,⟨Z907,(R (R Z5061 u84 84) u100 100),Z907,Z907⟩,⟨(R u54 Z1927 54),(R (R Z5451 u91 91) u100 100),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2682,Z6008,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z332 71),(R Z4254 u91 91),Z7225,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5138 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5559 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2866,Z6228,Z2866,Z2866⟩⟩,⟨⟨Z523,(R Z4764 u84 84),Z7792,Z523⟩,⟨Z1447,(R Z5248 u100 100),Z1447,Z1447⟩,⟨Z2254,(R (R Z5678 u100 100) u124 124),Z2254,Z2254⟩,⟨(R (R Z3232 u61 61) u64 64),Z6474,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4892 u114 114) u124 124),Z683,Z683⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5354 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2493,Z5810,Z2493,Z2493⟩,⟨Z3517,Z6725,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3830,Z6898,Z158⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5084 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1976 u118 118),(R (R (R Z5482 u91 91) u109 109) u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2723 54),Z6046,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4353 u91 91),Z7303,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 Z1232 88),(R Z5174 u84 84),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2173,Z5583,Z2173,Z2173⟩,⟨(R u57 Z2940 57),Z6292,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4797 u124 124),Z7828,(R u28 Z558 28)⟩,⟨Z1557,(R Z5283 u124 124),Z1557,Z1557⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5695 u100 100) u114 114),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3326,Z6598,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R Z4937 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,Z5386,Z1808,Z1808⟩,⟨(R u121 Z2551 121),(R Z5839 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,Z6758,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,Z6804,(R u1 Z15 1)⟩,⟨Z803,Z4976,Z803,Z803⟩,⟨Z1833,(R Z5418 u91 91),Z1833,Z1833⟩,⟨Z2651,(R Z5861 u114 114),Z2651,Z2651⟩⟩,⟨⟨Z267,Z3885,Z6977,Z267⟩,⟨Z1053,(R (R Z5107 u84 84) u109 109),Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R (R Z5508 u91 91) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6120,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z456,Z4594,Z7484,Z456⟩,⟨(R (R Z1340 u92 92) u94 94),Z5198,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2221,(R Z5636 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2964 121),Z6376,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4842 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u88 Z1640 88),(R Z5317 u91 91),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2411,(R Z5739 u114 114),Z2411,Z2411⟩,⟨Z3412,Z6652,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z6859,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5035 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R (R Z5437 u91 91) u114 114),Z1897,Z1897⟩,⟨Z2669,Z5974,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z306 7),(R Z4154 u84 84),Z7165,(R u7 Z306 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5126 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2059,(R Z5531 u100 100),Z2059,Z2059⟩,⟨Z2852,Z6188,Z2852,Z2852⟩⟩,⟨⟨Z487,(R Z4745 u114 114),Z7623,Z487⟩,⟨(R u28 Z1406 28),(R Z5218 u91 91),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2242,(R (R Z5661 u100 100) u124 124),Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z6436,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z4872,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨Z2454,(R Z5775 u114 114),Z2454,Z2454⟩,⟨Z3470,Z6702,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z6884,(R u65 Z70 65)⟩,⟨(R Z915 u114 114),(R (R Z5071 u84 84) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1937,(R (R Z5462 u91 91) u124 124),Z1937,Z1937⟩,⟨Z2686,Z6018,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z336 7),(R Z4306 u124 124),Z7265,(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5144 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R (R Z5564 u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2874,Z6238,Z2874,Z2874⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4772 u100 100),Z7802,(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5252 u100 100) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2258,(R (R Z5682 u100 100) u109 109),Z2258,Z2258⟩,⟨Z3255,Z6486,Z3255,Z3255⟩⟩,⟨⟨Z696,(R Z4901 u124 124),Z696,Z696⟩,⟨Z1765,(R Z5358 u100 100),Z1765,Z1765⟩,⟨(R Z2503 u128 128),(R Z5819 u109 109),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3524,Z6731,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z163,Z3840,Z6911,Z163⟩,⟨Z973,(R (R Z5088 u84 84) u91 91),Z973,Z973⟩,⟨(R u7 Z1986 7),(R (R Z5488 u91 91) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2758,Z6066,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R Z4366 u91 91),Z7327,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5179 u84 84) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,(R Z5587 u100 100),Z2183,Z2183⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6316,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z564,(R (R Z4801 u91 91) u100 100),Z7834,Z564⟩,⟨Z1569,(R Z5292 u114 114),Z1569,Z1569⟩,⟨Z2310,(R Z5699 u100 100),Z2310,Z2310⟩,⟨Z3352,Z6610,Z3352,Z3352⟩⟩,⟨⟨Z771,(R Z4946 u114 114),Z771,Z771⟩,⟨(R Z1816 u100 100),(R (R Z5391 u109 109) u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2613,Z5844,Z2613,Z2613⟩,⟨Z3611,Z6762,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z6812,(R u65 Z19 65)⟩,⟨(R Z808 u79 79),(R (R Z4994 u100 100) u109 109),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1837,(R (R Z5423 u91 91) u109 109),Z1837,Z1837⟩,⟨Z2657,(R Z5868 u124 124),Z2657,Z2657⟩⟩,⟨⟨Z271,(R Z4003 u100 100),Z7026,Z271⟩,⟨Z1067,(R Z5114 u84 84),Z1067,Z1067⟩,⟨Z2041,Z5516,Z2041,Z2041⟩,⟨Z2827,Z6148,Z2827,Z2827⟩⟩,⟨⟨Z469,(R Z4646 u109 109),Z7576,Z469⟩,⟨Z1358,Z5204,Z1358,Z1358⟩,⟨Z2226,(R Z5648 u124 124),Z2226,Z2226⟩,⟨(R u57 Z3019 57),Z6386,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z603,(R (R Z4847 u100 100) u124 124),Z603,Z603⟩,⟨(R u1 Z1666 1),(R (R Z5321 u91 91) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2425,(R Z5748 u124 124),Z2425,Z2425⟩,⟨Z3427,Z6666,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z6867,(R u1 Z41 1)⟩,⟨Z875,Z5047,Z875,Z875⟩,⟨(R Z1918 u109 109),(R (R Z5441 u91 91) u124 124),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2674,Z5982,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z315 7),(R Z4170 u84 84),Z7198,(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5130 u84 84) u100 100) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2072,Z5538,Z2072,Z2072⟩,⟨Z2856,Z6206,Z2856,Z2856⟩⟩,⟨⟨Z493,(R Z4752 u84 84),Z7630,Z493⟩,⟨(R u28 Z1410 28),(R Z5223 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2246,(R (R Z5666 u100 100) u114 114),Z2246,Z2246⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6448,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z653,(R (R Z4877 u109 109) u114 114),Z653,Z653⟩,⟨Z1726,Z5345,Z1726,Z1726⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5791 u109 109),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3488,Z6712,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,Z6888,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R (R Z5076 u84 84) u100 100),Z935,Z935⟩,⟨Z1955,(R (R Z5467 u91 91) u114 114),Z1955,Z1955⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6026,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4322 u91 91) u100 100),Z7270,(R u7 Z343 7)⟩,⟨(R u88 Z1217 88),(R Z5150 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2151,(R Z5574 u114 114),Z2151,Z2151⟩,⟨Z2878,Z6258,Z2878,Z2878⟩⟩,⟨⟨Z550,Z4786,Z7812,Z550⟩,⟨Z1487,Z5264,Z1487,Z1487⟩,⟨Z2262,(R (R Z5686 u100 100) u109 109),Z2262,Z2262⟩,⟨(R Z3260 u128 128),Z6576,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4908 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1787,(R Z5371 u124 124),Z1787,Z1787⟩,⟨Z2507,(R Z5828 u109 109),Z2507,Z2507⟩,⟨Z3581,Z6744,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3859,Z6920,(R Z188 u84 84)⟩,⟨Z980,(R (R Z5092 u84 84) u91 91),Z980,Z980⟩,⟨(R u7 Z1993 7),(R (R Z5495 u91 91) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2767 u118 118),Z6076,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),Z4406,Z7396,(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5185 u84 84) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,(R (R Z5592 u100 100) u114 114),Z2188,Z2188⟩,⟨(R u121 Z2952 121),Z6334,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z574,(R Z4809 u91 91),Z7843,Z574⟩,⟨Z1579,(R Z5300 u114 114),Z1579,Z1579⟩,⟨(R u126 Z2386 126),(R (R Z5703 u100 100) u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩,⟨⟨Z776,(R Z4953 u91 91),Z776,Z776⟩,⟨Z1821,(R Z5401 u124 124),Z1821,Z1821⟩,⟨Z2626,Z5849,Z2626,Z2626⟩,⟨Z3633,Z6775,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z6788,(R u1 Z5 1)⟩,⟨Z795,(R Z4962 u91 91),Z795,Z795⟩,⟨Z1826,(R (R Z5406 u114 114) u124 124),Z1826,Z1826⟩,⟨Z2643,(R Z5854 u114 114),Z2643,Z2643⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3868,Z6942,(R (R Z193 u84 84) u100 100)⟩,⟨Z1023,(R (R Z5097 u84 84) u91 91),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R (R Z5501 u91 91) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6094,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4487 u100 100),Z7421,(R u65 Z428 65)⟩,⟨Z1288,(R Z5191 u84 84),Z1288,Z1288⟩,⟨Z2207,Z5610,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z6348,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z583,(R Z4818 u109 109),Z7851,Z583⟩,⟨(R (R Z1600 u79 79) u91 91),Z5309,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u126 Z2394 126),(R Z5717 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,Z6636,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,Z6825,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z5006 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R Z5430 u91 91),Z1876,Z1876⟩,⟨Z2662,Z5960,Z2662,Z2662⟩⟩,⟨⟨Z293,(R Z4126 u84 84),Z7049,Z293⟩,⟨(R Z1075 u69 69),(R (R Z5119 u84 84) u109 109),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2048,(R Z5522 u100 100),Z2048,Z2048⟩,⟨Z2837,Z6172,Z2837,Z2837⟩⟩,⟨⟨Z479,Z4706,Z7607,Z479⟩,⟨(R u28 Z1399 28),(R (R Z5210 u91 91) u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2235,(R Z5654 u100 100),Z2235,Z2235⟩,⟨(R u57 Z3030 57),Z6400,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,Z4859,Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z5326 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2435,Z5757,Z2435,Z2435⟩,⟨Z3445,Z6680,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z6874,(R u65 Z63 65)⟩,⟨Z885,(R Z5056 u124 124),Z885,Z885⟩,⟨(R (R Z1923 u69 69) u109 109),(R (R Z5447 u91 91) u100 100),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2679,Z6000,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z322 71),Z4190,Z7221,(R u71 Z322 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5135 u84 84) u100 100),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R Z2081 u100 100),Z5552,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2862,Z6220,Z2862,Z2862⟩⟩,⟨⟨Z517,(R Z4758 u84 84),Z7685,Z517⟩,⟨(R u28 Z1415 28),(R Z5241 u114 114),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2251,(R Z5673 u100 100),Z2251,Z2251⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6466,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4887 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,Z5351,Z1756,Z1756⟩,⟨Z2487,(R Z5800 u124 124),Z2487,Z2487⟩,⟨Z3503,Z6718,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,Z6895,(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z5081 u84 84),Z943,Z943⟩,⟨(R Z1973 u118 118),(R Z5476 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),Z6040,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4346 u91 91) u114 114),Z7288,(R u71 Z365 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5168 u84 84) u109 109),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2164,Z5580,Z2164,Z2164⟩,⟨(R u88 Z2914 88),Z6276,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z555,Z4792,Z7821,Z555⟩,⟨Z1499,Z5273,Z1499,Z1499⟩,⟨Z2281,(R Z5692 u100 100),Z2281,Z2281⟩,⟨Z3321,Z6588,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),(R Z4922 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1802,(R Z5382 u109 109),Z1802,Z1802⟩,⟨(R u121 Z2547 121),(R Z5834 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z6751,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z6792,(R u1 Z12 1)⟩,⟨Z800,(R Z4971 u109 109),Z800,Z800⟩,⟨Z1830,Z5414,Z1830,Z1830⟩,⟨Z2647,(R (R Z5858 u114 114) u124 124),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,Z6969,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R (R Z5101 u84 84) u91 91),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5505 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6108,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z440,Z4562,Z7466,Z440⟩,⟨(R (R Z1336 u92 92) u94 94),Z5195,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2217,(R (R Z5630 u109 109) u124 124),Z2217,Z2217⟩,⟨(R u121 Z2961 121),Z6368,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z594,(R Z4839 u100 100),Z594,Z594⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5314 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2403,(R Z5732 u114 114),Z2403,Z2403⟩,⟨Z3386,Z6646,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z6856,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5027 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5434 u91 91),Z1893,Z1893⟩,⟨Z2666,Z5968,Z2666,Z2666⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4142 u84 84) u100 100),Z7078,(R Z297 u69 69)⟩,⟨(R u88 Z1105 88),(R Z5123 u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2054,(R Z5528 u100 100),Z2054,Z2054⟩,⟨Z2849,Z6180,Z2849,Z2849⟩⟩,⟨⟨Z483,(R Z4733 u84 84),Z7614,Z483⟩,⟨(R u28 Z1403 28),(R (R Z5214 u91 91) u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2239,(R Z5658 u100 100),Z2239,Z2239⟩,⟨(R u57 Z3034 57),Z6424,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z631,(R Z4866 u124 124),Z631,Z631⟩,⟨(R u65 Z1703 65),Z5336,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u79 79) u109 109),Z5770,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3454,Z6692,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z6880,(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5062 u84 84),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1928,(R (R (R Z5452 u91 91) u100 100) u124 124),Z1928,Z1928⟩,⟨Z2683,Z6012,Z2683,Z2683⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4262,Z7226,(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1169 71),(R Z5139 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5561 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2868,Z6232,Z2868,Z2868⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4765 u84 84),Z7798,(R (R Z540 u79 79) u91 91)⟩,⟨Z1459,(R Z5249 u100 100),Z1459,Z1459⟩,⟨Z2255,(R Z5679 u100 100),Z2255,Z2255⟩,⟨(R (R Z3233 u61 61) u64 64),Z6476,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z685,(R Z4893 u114 114),Z685,Z685⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5355 u100 100) u109 109),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2495,(R Z5814 u124 124),Z2495,Z2495⟩,⟨Z3519,Z6726,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z160,Z3833,Z6899,Z160⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5085 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1977,(R (R Z5484 u91 91) u109 109),Z1977,Z1977⟩,⟨(R u54 Z2729 54),Z6048,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4354 u91 91),Z7305,(R u71 Z369 71)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5175 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2175,(R Z5584 u124 124),Z2175,Z2175⟩,⟨(R u57 Z2941 57),Z6294,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4798,Z7829,(R u28 Z560 28)⟩,⟨Z1560,(R Z5285 u109 109),Z1560,Z1560⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3328,Z6600,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R Z4940 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u100 100),Z5387,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u54 Z2566 54),(R Z5840 u114 114),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3608,Z6759,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,Z6806,(R u1 Z16 1)⟩,⟨Z804,Z4978,Z804,Z804⟩,⟨Z1834,(R (R Z5419 u91 91) u100 100),Z1834,Z1834⟩,⟨Z2652,(R Z5864 u124 124),Z2652,Z2652⟩⟩,⟨⟨Z268,(R Z3978 u84 84),Z7011,Z268⟩,⟨Z1054,(R Z5108 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R Z5509 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6124,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z458,Z4602,Z7496,Z458⟩,⟨(R u28 Z1346 28),(R Z5200 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2222,(R Z5639 u114 114),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6380,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4843 u100 100) u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5318 u91 91),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2413,(R Z5740 u114 114),Z2413,Z2413⟩,⟨Z3413,Z6656,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z6861,(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5040 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R Z5438 u91 91),Z1898,Z1898⟩,⟨Z2670,Z5976,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4158 u84 84) u109 109),Z7175,(R u7 Z309 7)⟩,⟨Z1129,(R (R Z5127 u84 84) u100 100),Z1129,Z1129⟩,⟨Z2064,(R Z5534 u109 109),Z2064,Z2064⟩,⟨Z2853,Z6198,Z2853,Z2853⟩⟩,⟨⟨Z488,Z4747,Z7625,Z488⟩,⟨(R u28 Z1407 28),(R Z5219 u91 91),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2243,(R Z5662 u100 100),Z2243,Z2243⟩,⟨(R (R Z3069 u91 91) u124 124),Z6440,(R (R Z3069 u91 91) u124 124),(R (R Z3069 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4874 u124 124),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1714,Z5342,Z1714,Z1714⟩,⟨Z2459,(R (R Z5777 u114 114) u124 124),Z2459,Z2459⟩,⟨Z3471,Z6704,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z6885,(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R (R Z5073 u84 84) u91 91),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1951,(R Z5463 u91 91),Z1951,Z1951⟩,⟨Z2689,Z6020,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z338 7),(R Z4313 u91 91),Z7266,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5145 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5565 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2875,Z6240,Z2875,Z2875⟩⟩,⟨⟨Z546,Z4780,Z7806,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5254 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,(R (R Z5683 u100 100) u109 109),Z2259,Z2259⟩,⟨Z3257,Z6488,Z3257,Z3257⟩⟩,⟨⟨(R Z701 u94 94),(R Z4903 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1767,(R Z5360 u100 100),Z1767,Z1767⟩,⟨(R Z2504 u128 128),(R Z5822 u109 109),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3525,Z6732,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,Z3841,Z6912,Z164⟩,⟨Z974,(R (R Z5089 u84 84) u91 91),Z974,Z974⟩,⟨(R u7 Z1987 7),(R Z5490 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2761,Z6068,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),Z4393,Z7330,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5180 u84 84) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,(R Z5588 u100 100),Z2185,Z2185⟩,⟨(R u121 Z2949 121),Z6324,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4802 u91 91),Z7836,(R u28 Z565 28)⟩,⟨Z1574,Z5294,Z1574,Z1574⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5700 u100 100) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,Z6612,Z3353,Z3353⟩⟩,⟨⟨Z773,(R Z4950 u124 124),Z773,Z773⟩,⟨Z1817,(R (R Z5395 u109 109) u124 124),Z1817,Z1817⟩,⟨Z2619,Z5846,Z2619,Z2619⟩,⟨Z3613,Z6764,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z6813,(R u65 Z21 65)⟩,⟨(R Z809 u79 79),(R Z4995 u100 100),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1838,(R Z5424 u91 91),Z1838,Z1838⟩,⟨Z2658,(R Z5869 u124 124),Z2658,Z2658⟩⟩,⟨⟨Z288,(R Z4042 u124 124),Z7029,Z288⟩,⟨(R Z1070 u69 69),(R (R Z5115 u84 84) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2042,Z5517,Z2042,Z2042⟩,⟨Z2829,Z6152,Z2829,Z2829⟩⟩,⟨⟨Z470,(R Z4666 u124 124),Z7601,Z470⟩,⟨(R u28 Z1395 28),Z5205,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2230,Z5649,Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z6390,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z606,(R Z4848 u100 100),Z606,Z606⟩,⟨(R u1 Z1672 1),(R Z5322 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,(R Z5750 u124 124),Z2426,Z2426⟩,⟨Z3428,Z6668,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z6868,(R u1 Z42 1)⟩,⟨Z877,(R Z5049 u124 124),Z877,Z877⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5442 u91 91),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2675,Z5984,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z316 7),(R Z4171 u84 84),Z7199,(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z5131 u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z5539,Z2076,Z2076⟩,⟨Z2857,Z6208,Z2857,Z2857⟩⟩,⟨⟨Z503,(R (R Z4753 u84 84) u91 91),Z7632,Z503⟩,⟨(R u28 Z1411 28),(R Z5233 u124 124),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2247,(R Z5668 u100 100),Z2247,Z2247⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6458,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z654,(R Z4882 u109 109),Z654,Z654⟩,⟨Z1729,(R Z5346 u114 114),Z1729,Z1729⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5792 u109 109),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3489,Z6713,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,Z6889,(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,(R Z5077 u84 84),Z938,Z938⟩,⟨Z1957,(R Z5469 u91 91),Z1957,Z1957⟩,⟨(R (R (R Z2714 u84 84) u114 114) u124 124),Z6028,(R (R (R Z2714 u84 84) u114 114) u124 124),(R (R (R Z2714 u84 84) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4330 u91 91),Z7273,(R u71 Z361 71)⟩,⟨(R u88 Z1222 88),(R (R Z5151 u84 84) u114 114),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5575 u114 114) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2884,Z6260,Z2884,Z2884⟩⟩,⟨⟨Z551,(R Z4787 u100 100),Z7813,Z551⟩,⟨(R Z1495 u94 94),Z5265,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2267,(R (R Z5687 u100 100) u114 114),Z2267,Z2267⟩,⟨(R Z3261 u128 128),Z6578,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4909 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,Z5373,Z1788,Z1788⟩,⟨(R u57 Z2509 57),(R Z5829 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3583,Z6746,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3860,Z6928,(R Z189 u100 100)⟩,⟨(R u28 Z984 28),(R (R Z5093 u84 84) u91 91),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1995 7),(R (R Z5496 u91 91) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2769 u118 118),Z6080,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),Z4418,Z7411,(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5187 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z5594 u100 100),Z2189,Z2189⟩,⟨(R u121 Z2953 121),Z6336,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z576,(R Z4810 u91 91),Z7844,Z576⟩,⟨Z1581,(R (R Z5301 u114 114) u124 124),Z1581,Z1581⟩,⟨(R u126 Z2388 126),(R Z5704 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z6622,Z3372,Z3372⟩⟩,⟨⟨Z779,(R (R Z4954 u91 91) u100 100),Z779,Z779⟩,⟨Z1822,Z5402,Z1822,Z1822⟩,⟨Z2632,(R Z5850 u124 124),Z2632,Z2632⟩,⟨Z3635,Z6777,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z6789,(R u1 Z6 1)⟩,⟨Z796,(R (R Z4964 u91 91) u124 124),Z796,Z796⟩,⟨Z1827,Z5409,Z1827,Z1827⟩,⟨Z2644,(R (R Z5855 u114 114) u124 124),Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,Z6944,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R (R Z5098 u84 84) u91 91),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R Z5502 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6096,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4506 u100 100) u124 124),Z7422,(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),(R (R Z5192 u84 84) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2210,(R Z5615 u124 124),Z2210,Z2210⟩,⟨(R u121 Z2958 121),Z6352,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z585,Z4828,Z7852,Z585⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5310 u124 124),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R Z2396 u109 109),(R Z5723 u124 124),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3382,Z6638,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,Z6827,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z5008,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R (R Z5431 u91 91) u100 100),Z1879,Z1879⟩,⟨Z2663,Z5962,Z2663,Z2663⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4130 u84 84) u91 91),Z7055,(R Z294 u69 69)⟩,⟨Z1076,(R Z5120 u84 84),Z1076,Z1076⟩,⟨Z2050,(R (R Z5524 u100 100) u109 109),Z2050,Z2050⟩,⟨Z2839,Z6174,Z2839,Z2839⟩⟩,⟨⟨Z480,Z4707,Z7608,Z480⟩,⟨(R u28 Z1400 28),(R Z5211 u91 91),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2236,(R (R Z5655 u100 100) u109 109),Z2236,Z2236⟩,⟨(R u57 Z3031 57),Z6404,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z621,Z4861,Z621,Z621⟩,⟨(R u65 Z1698 65),Z5331,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z5758,Z2444,Z2444⟩,⟨Z3446,Z6682,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3755,Z6876,(R u65 Z64 65)⟩,⟨Z888,(R Z5057 u84 84),Z888,Z888⟩,⟨Z1924,(R (R (R Z5448 u91 91) u100 100) u114 114),Z1924,Z1924⟩,⟨Z2680,Z6002,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z328 71),(R Z4230 u114 114),Z7222,(R u71 Z328 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2082 u100 100),(R Z5557 u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2864,Z6224,Z2864,Z2864⟩⟩,⟨⟨Z518,(R Z4759 u84 84),Z7687,Z518⟩,⟨(R u28 Z1418 28),(R Z5245 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2252,(R (R Z5674 u100 100) u114 114),Z2252,Z2252⟩,⟨Z3211,Z6468,Z3211,Z3211⟩⟩,⟨⟨Z679,Z4888,Z679,Z679⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5352 u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2489,(R (R Z5805 u114 114) u124 124),Z2489,Z2489⟩,⟨Z3505,Z6723,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z6896,Z141⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5082 u84 84) u114 114),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1974 u118 118),(R Z5477 u91 91),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2719,Z6042,Z2719,Z2719⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4350 u91 91),Z7294,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R (R Z5170 u84 84) u109 109) u124 124),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2167,Z5581,Z2167,Z2167⟩,⟨(R u88 Z2923 88),Z6284,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4793 u114 114),Z7823,(R u28 Z556 28)⟩,⟨Z1553,(R Z5275 u124 124),Z1553,Z1553⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5693 u100 100) u114 114),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3322,Z6592,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),(R Z4925 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,Z5383,Z1803,Z1803⟩,⟨(R u121 Z2548 121),(R (R Z5835 u109 109) u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z6756,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,Z6793,(R u1 Z13 1)⟩,⟨Z801,Z4972,Z801,Z801⟩,⟨Z1831,(R Z5415 u124 124),Z1831,Z1831⟩,⟨Z2648,(R Z5859 u114 114),Z2648,Z2648⟩⟩,⟨⟨Z247,Z3883,Z6974,Z247⟩,⟨Z1047,(R Z5102 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R (R Z5506 u91 91) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6112,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z452,Z4570,Z7472,Z452⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5196 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2219,(R Z5631 u109 109),Z2219,Z2219⟩,⟨(R u121 Z2962 121),Z6370,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4840 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1606,(R (R Z5315 u91 91) u100 100),Z1606,Z1606⟩,⟨Z2404,Z5735,Z2404,Z2404⟩,⟨Z3388,Z6648,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,Z6857,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),(R Z5032 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R (R Z5435 u91 91) u109 109),Z1894,Z1894⟩,⟨Z2667,Z5970,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z304 7),(R Z4146 u84 84),Z7156,(R u7 Z304 7)⟩,⟨Z1108,(R Z5124 u84 84),Z1108,Z1108⟩,⟨Z2055,(R Z5529 u100 100),Z2055,Z2055⟩,⟨Z2850,Z6182,Z2850,Z2850⟩⟩,⟨⟨Z485,Z4734,Z7616,Z485⟩,⟨(R u28 Z1404 28),(R Z5215 u91 91),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2240,(R Z5659 u100 100),Z2240,Z2240⟩,⟨(R u121 Z3055 121),Z6428,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4868 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),(R Z5338 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u79 79),Z5771,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3456,Z6694,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z6881,(R u65 Z68 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5067 u84 84) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u54 Z1930 54),(R Z5455 u91 91),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2684,Z6014,Z2684,Z2684⟩⟩,⟨⟨Z334,Z4278,Z7261,Z334⟩,⟨(R u71 Z1171 71),(R Z5141 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z5562 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2872,Z6234,Z2872,Z2872⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4766 u84 84) u124 124),Z7799,(R Z541 u79 79)⟩,⟨Z1461,(R (R Z5250 u100 100) u109 109),Z1461,Z1461⟩,⟨Z2256,(R (R Z5680 u100 100) u109 109),Z2256,Z2256⟩,⟨(R (R Z3234 u61 61) u64 64),Z6480,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z689,(R Z4899 u124 124),Z689,Z689⟩,⟨(R Z1763 u114 114),(R Z5356 u100 100),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2498,(R Z5816 u124 124),Z2498,Z2498⟩,⟨Z3521,Z6727,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z161,Z3835,Z6900,Z161⟩,⟨(R Z969 u91 91),(R (R Z5086 u84 84) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1981 7),(R (R (R Z5486 u91 91) u109 109) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z6052,Z2735,Z2735⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4355 u91 91),Z7324,(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5176 u84 84) u124 124),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2177,Z5585,Z2177,Z2177⟩,⟨(R u57 Z2945 57),Z6300,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4799 u91 91),Z7830,(R u28 Z562 28)⟩,⟨Z1566,(R Z5287 u109 109),Z1566,Z1566⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5697 u100 100) u114 114),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3337,Z6602,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),Z4941,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u100 100),(R Z5388 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2576,(R (R Z5841 u114 114) u124 124),Z2576,Z2576⟩,⟨Z3609,Z6760,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,Z6810,(R u1 Z17 1)⟩,⟨(R Z805 u79 79),(R Z4989 u124 124),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1835,(R Z5420 u91 91),Z1835,Z1835⟩,⟨Z2655,Z5865,Z2655,Z2655⟩⟩,⟨⟨Z269,Z3986,Z7014,Z269⟩,⟨Z1056,(R Z5111 u84 84),Z1056,Z1056⟩,⟨Z2024,(R Z5513 u109 109),Z2024,Z2024⟩,⟨Z2825,Z6136,Z2825,Z2825⟩⟩,⟨⟨Z459,(R Z4630 u109 109),Z7499,Z459⟩,⟨(R u28 Z1347 28),Z5201,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2223,(R (R Z5641 u114 114) u124 124),Z2223,Z2223⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6382,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,(R Z4845 u100 100),Z599,Z599⟩,⟨Z1659,(R (R Z5319 u91 91) u109 109),Z1659,Z1659⟩,⟨Z2417,(R (R Z5741 u114 114) u124 124),Z2417,Z2417⟩,⟨Z3422,Z6660,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z6864,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z5043 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,(R Z5439 u91 91),Z1900,Z1900⟩,⟨Z2671,Z5978,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z312 7),(R Z4162 u84 84),Z7189,(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),(R (R Z5128 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,(R Z5536 u114 114),Z2070,Z2070⟩,⟨Z2854,Z6200,Z2854,Z2854⟩⟩,⟨⟨Z489,Z4748,Z7627,Z489⟩,⟨(R u28 Z1408 28),(R (R Z5220 u91 91) u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2244,(R Z5663 u100 100),Z2244,Z2244⟩,⟨(R u28 Z3091 28),Z6442,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z4875,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1723,Z5343,Z1723,Z1723⟩,⟨Z2463,(R Z5781 u124 124),Z2463,Z2463⟩,⟨Z3472,Z6708,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,Z6886,(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,(R Z5074 u84 84),Z921,Z921⟩,⟨Z1952,(R Z5464 u91 91),Z1952,Z1952⟩,⟨Z2690,Z6022,Z2690,Z2690⟩⟩,⟨⟨(R u7 Z339 7),(R Z4314 u91 91),Z7267,(R u7 Z339 7)⟩,⟨(R u88 Z1210 88),(R (R Z5146 u84 84) u124 124),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u121 Z2125 121),(R Z5570 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2876,Z6244,Z2876,Z2876⟩⟩,⟨⟨Z548,(R Z4782 u124 124),Z7808,Z548⟩,⟨Z1484,(R (R Z5256 u100 100) u124 124),Z1484,Z1484⟩,⟨Z2260,(R (R Z5684 u100 100) u109 109),Z2260,Z2260⟩,⟨(R Z3258 u128 128),Z6492,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4905 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1773,(R (R Z5361 u100 100) u124 124),Z1773,Z1773⟩,⟨(R Z2505 u128 128),(R (R Z5824 u109 109) u114 114),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3569,Z6733,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z165,Z3854,Z6915,Z165⟩,⟨(R u28 Z978 28),(R (R (R Z5090 u84 84) u91 91) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1990 7),(R (R Z5492 u91 91) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2764,Z6070,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),Z4402,Z7375,(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,(R Z5589 u100 100),Z2186,Z2186⟩,⟨(R u121 Z2950 121),Z6328,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4805 u91 91) u109 109),Z7838,(R u28 Z566 28)⟩,⟨Z1577,(R Z5296 u124 124),Z1577,Z1577⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5701 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,Z6614,Z3355,Z3355⟩⟩,⟨⟨Z774,Z4951,Z774,Z774⟩,⟨Z1819,(R Z5397 u114 114),Z1819,Z1819⟩,⟨Z2620,Z5847,Z2620,Z2620⟩,⟨Z3620,Z6766,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z6814,(R u65 Z22 65)⟩,⟨Z811,(R (R Z4996 u100 100) u114 114),Z811,Z811⟩,⟨Z1839,(R Z5426 u91 91),Z1839,Z1839⟩,⟨Z2659,(R Z5871 u124 124),Z2659,Z2659⟩⟩,⟨⟨Z289,(R Z4050 u84 84),Z7030,Z289⟩,⟨(R Z1072 u69 69),(R Z5116 u84 84),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2043,(R Z5519 u124 124),Z2043,Z2043⟩,⟨Z2830,Z6154,Z2830,Z2830⟩⟩,⟨⟨Z472,(R Z4674 u114 114),Z7602,Z472⟩,⟨(R u28 Z1396 28),(R Z5206 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2232,(R Z5650 u124 124),Z2232,Z2232⟩,⟨(R u57 Z3021 57),Z6392,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,Z4852,Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5323 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,(R Z5752 u124 124),Z2427,Z2427⟩,⟨Z3430,Z6672,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z6869,(R u1 Z43 1)⟩,⟨Z879,Z5051,Z879,Z879⟩,⟨(R Z1920 u69 69),(R (R Z5443 u91 91) u100 100),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2676,Z5994,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z317 7),(R Z4174 u84 84),Z7200,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u100 100),Z5541,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2858,Z6212,Z2858,Z2858⟩⟩,⟨⟨Z506,(R Z4755 u84 84),Z7665,Z506⟩,⟨(R u28 Z1412 28),(R Z5235 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2248,(R Z5669 u100 100),Z2248,Z2248⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6460,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z657,(R Z4883 u114 114),Z657,Z657⟩,⟨Z1732,Z5347,Z1732,Z1732⟩,⟨Z2481,(R (R Z5794 u109 109) u124 124),Z2481,Z2481⟩,⟨Z3498,Z6714,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3799,Z6892,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z5078 u84 84),Z940,Z940⟩,⟨Z1961,(R (R Z5471 u91 91) u124 124),Z1961,Z1961⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6030,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4334 u91 91),Z7278,(R u71 Z362 71)⟩,⟨(R u88 Z1223 88),(R (R Z5155 u84 84) u124 124),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5576 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u54 Z2890 54),Z6264,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u28 Z552 28),Z4789,Z7817,(R u28 Z552 28)⟩,⟨(R Z1496 u94 94),(R Z5266 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2269,(R Z5689 u100 100),Z2269,Z2269⟩,⟨Z3263,Z6580,Z3263,Z3263⟩⟩,⟨⟨(R u7 Z710 7),(R Z4914 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1789,Z5375,Z1789,Z1789⟩,⟨(R u57 Z2512 57),(R Z5831 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3585,Z6748,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3861,Z6930,(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 Z985 28),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1996 7),(R (R (R Z5497 u91 91) u114 114) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2770 u118 118),Z6082,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4462 u124 124),Z7415,(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z5188 u84 84) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z5595 u100 100),Z2194,Z2194⟩,⟨(R u121 Z2954 121),Z6340,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z577,(R (R Z4811 u91 91) u124 124),Z7846,Z577⟩,⟨Z1583,(R Z5305 u124 124),Z1583,Z1583⟩,⟨(R u126 Z2390 126),(R (R Z5705 u100 100) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z6628,Z3373,Z3373⟩⟩,⟨⟨Z780,(R Z4955 u91 91),Z780,Z780⟩,⟨Z1823,(R Z5403 u114 114),Z1823,Z1823⟩,⟨Z2634,Z5851,Z2634,Z2634⟩,⟨Z3642,Z6780,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z6790,(R u1 Z7 1)⟩,⟨Z797,Z4966,Z797,Z797⟩,⟨Z1828,(R Z5410 u124 124),Z1828,Z1828⟩,⟨Z2645,(R Z5856 u114 114),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,Z6963,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,(R (R Z5099 u84 84) u91 91),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z5503 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6100,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4546 u124 124),Z7461,(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5193 u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2212,(R Z5623 u124 124),Z2212,Z2212⟩,⟨(R u121 Z2959 121),Z6356,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z590,(R Z4836 u124 124),Z590,Z590⟩,⟨(R Z1603 u79 79),(R Z5312 u124 124),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2401,(R Z5725 u109 109),Z2401,Z2401⟩,⟨Z3384,Z6640,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z6828,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z5010 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5432 u91 91),Z1885,Z1885⟩,⟨Z2664,Z5964,Z2664,Z2664⟩⟩,⟨⟨(R Z295 u69 69),(R Z4134 u84 84),Z7064,(R Z295 u69 69)⟩,⟨Z1082,(R (R Z5121 u84 84) u114 114),Z1082,Z1082⟩,⟨Z2052,(R (R Z5526 u100 100) u114 114),Z2052,Z2052⟩,⟨Z2842,Z6176,Z2842,Z2842⟩⟩,⟨⟨Z481,Z4718,Z7610,Z481⟩,⟨(R u28 Z1401 28),(R Z5212 u91 91),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2237,(R Z5656 u100 100),Z2237,Z2237⟩,⟨(R u57 Z3032 57),Z6414,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z623,(R Z4862 u114 114),Z623,Z623⟩,⟨(R u65 Z1700 65),(R Z5332 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5759 u124 124),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3447,Z6684,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z6878,(R u65 Z65 65)⟩,⟨Z895,(R (R Z5058 u84 84) u91 91),Z895,Z895⟩,⟨Z1925,(R (R Z5450 u91 91) u100 100),Z1925,Z1925⟩,⟨Z2681,Z6004,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z329 71),(R Z4246 u124 124),Z7223,(R u71 Z329 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5137 u84 84) u100 100),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u57 Z2086 57),Z5558,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,Z6226,Z2865,Z2865⟩⟩,⟨⟨Z519,(R (R Z4762 u84 84) u114 114),Z7774,Z519⟩,⟨(R u28 Z1420 28),(R Z5247 u100 100),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2253,(R Z5676 u100 100),Z2253,Z2253⟩,⟨Z3231,Z6472,Z3231,Z3231⟩⟩,⟨⟨Z680,(R Z4890 u114 114),Z680,Z680⟩,⟨(R Z1760 u100 100),(R Z5353 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2491,(R Z5809 u124 124),Z2491,Z2491⟩,⟨Z3506,Z6724,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z155,Z3825,Z6897,Z155⟩,⟨(R Z966 u84 84),(R Z5083 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1975 u118 118),(R (R Z5479 u91 91) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2722 54),Z6044,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4351 u91 91),Z7302,(R u71 Z367 71)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5171 u84 84) u109 109),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2169,(R Z5582 u124 124),Z2169,Z2169⟩,⟨(R (R Z2925 u118 118) u128 128),Z6288,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z557,Z4796,Z7825,Z557⟩,⟨Z1554,Z5281,Z1554,Z1554⟩,⟨(R Z2290 u100 100),(R (R Z5694 u100 100) u114 114),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3323,Z6596,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),(R Z4935 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R Z5384 u114 114),Z1805,Z1805⟩,⟨(R u121 Z2550 121),(R Z5836 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3595,Z6757,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,Z6801,(R u1 Z14 1)⟩,⟨Z802,Z4975,Z802,Z802⟩,⟨Z1832,(R Z5417 u124 124),Z1832,Z1832⟩,⟨Z2649,(R (R Z5860 u114 114) u124 124),Z2649,Z2649⟩⟩,⟨⟨Z259,Z3884,Z6976,Z259⟩,⟨Z1049,(R (R Z5103 u84 84) u100 100),Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z5507 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6116,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z453,(R Z4582 u124 124),Z7481,Z453⟩,⟨(R Z1339 u94 94),Z5197,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2220,(R Z5632 u114 114),Z2220,Z2220⟩,⟨(R u121 Z2963 121),Z6374,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4841 u100 100) u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1612 28),(R Z5316 u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2407,(R Z5736 u124 124),Z2407,Z2407⟩,⟨Z3390,Z6650,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z6858,Z35⟩,⟨(R u65 Z851 65),(R (R Z5034 u109 109) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z5436 u91 91),Z1895,Z1895⟩,⟨Z2668,Z5972,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),(R Z4150 u84 84),Z7158,(R u7 Z305 7)⟩,⟨(R u88 Z1114 88),(R (R Z5125 u84 84) u124 124),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2058,(R (R Z5530 u100 100) u124 124),Z2058,Z2058⟩,⟨Z2851,Z6184,Z2851,Z2851⟩⟩,⟨⟨Z486,(R Z4739 u100 100),Z7621,Z486⟩,⟨(R u28 Z1405 28),(R (R Z5216 u91 91) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2241,(R Z5660 u100 100),Z2241,Z2241⟩,⟨(R u121 Z3056 121),Z6432,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z4869,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1706,(R Z5340 u100 100),Z1706,Z1706⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5772 u124 124),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3469,Z6700,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z6883,(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5069 u84 84),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1931,(R Z5460 u91 91),Z1931,Z1931⟩,⟨Z2685,Z6016,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z335 7),(R Z4290 u114 114),Z7262,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5142 u84 84) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z5563 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2873,Z6236,Z2873,Z2873⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4769 u91 91),Z7801,(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5251 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2257,(R (R (R Z5681 u100 100) u109 109) u114 114),Z2257,Z2257⟩,⟨Z3254,Z6484,Z3254,Z3254⟩⟩,⟨⟨Z691,Z4900,Z691,Z691⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5357 u100 100) u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2501 u128 128),(R Z5818 u109 109),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3522,Z6729,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z162,Z3837,Z6909,Z162⟩,⟨(R u28 Z972 28),(R Z5087 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1984 7),(R (R Z5487 u91 91) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2757,Z6056,Z2757,Z2757⟩⟩,⟨⟨Z387,(R (R Z4362 u91 91) u124 124),Z7326,Z387⟩,⟨Z1235,(R (R Z5178 u84 84) u114 114),Z1235,Z1235⟩,⟨Z2180,(R Z5586 u124 124),Z2180,Z2180⟩,⟨(R u57 Z2947 57),Z6304,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4800 u91 91),Z7832,(R u28 Z563 28)⟩,⟨Z1568,(R Z5288 u109 109),Z1568,Z1568⟩,⟨Z2308,(R Z5698 u100 100),Z2308,Z2308⟩,⟨Z3351,Z6604,Z3351,Z3351⟩⟩,⟨⟨Z758,Z4943,Z758,Z758⟩,⟨(R Z1815 u100 100),Z5389,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2584 u58 58),Z5843,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3610,Z6761,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z6811,(R u1 Z18 1)⟩,⟨(R Z806 u79 79),(R Z4991 u100 100),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1836,(R Z5422 u91 91),Z1836,Z1836⟩,⟨Z2656,(R Z5866 u124 124),Z2656,Z2656⟩⟩,⟨⟨Z270,(R Z3990 u91 91),Z7022,Z270⟩,⟨Z1058,(R (R Z5113 u84 84) u124 124),Z1058,Z1058⟩,⟨Z2030,Z5514,Z2030,Z2030⟩,⟨Z2826,Z6144,Z2826,Z2826⟩⟩,⟨⟨Z461,(R Z4633 u109 109),Z7562,Z461⟩,⟨(R u28 Z1349 28),(R Z5202 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2224,(R Z5645 u124 124),Z2224,Z2224⟩,⟨Z3018,Z6384,Z3018,Z3018⟩⟩,⟨⟨Z602,(R Z4846 u100 100),Z602,Z602⟩,⟨(R u1 Z1663 1),(R Z5320 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,Z5747,Z2423,Z2423⟩,⟨Z3425,Z6664,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z6865,(R u1 Z39 1)⟩,⟨Z864,(R (R Z5045 u114 114) u124 124),Z864,Z864⟩,⟨Z1903,(R Z5440 u91 91),Z1903,Z1903⟩,⟨Z2673,Z5980,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4166 u84 84) u114 114),Z7195,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z5129 u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,Z5537,Z2071,Z2071⟩,⟨Z2855,Z6202,Z2855,Z2855⟩⟩,⟨⟨Z492,(R Z4749 u124 124),Z7628,Z492⟩,⟨(R u28 Z1409 28),(R Z5221 u91 91),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2245,(R Z5665 u100 100),Z2245,Z2245⟩,⟨(R (R Z3092 u58 58) u64 64),Z6444,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4876 u109 109),Z652,Z652⟩,⟨Z1724,(R Z5344 u109 109),Z1724,Z1724⟩,⟨Z2472,(R Z5786 u124 124),Z2472,Z2472⟩,⟨Z3475,Z6710,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,Z6887,(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z5075 u84 84),Z926,Z926⟩,⟨Z1954,(R Z5466 u91 91),Z1954,Z1954⟩,⟨Z2691,Z6024,Z2691,Z2691⟩⟩,⟨⟨(R u7 Z341 7),(R Z4318 u91 91),Z7268,(R u7 Z341 7)⟩,⟨(R u88 Z1212 88),(R Z5148 u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2131 u109 109),Z5571,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2877,Z6248,Z2877,Z2877⟩⟩,⟨⟨(R u28 Z549 28),(R Z4784 u91 91),Z7810,(R u28 Z549 28)⟩,⟨Z1485,(R Z5262 u114 114),Z1485,Z1485⟩,⟨Z2261,(R (R (R Z5685 u100 100) u109 109) u124 124),Z2261,Z2261⟩,⟨(R Z3259 u128 128),Z6572,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4906 u84 84) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1779,(R Z5362 u100 100),Z1779,Z1779⟩,⟨(R Z2506 u128 128),(R (R (R Z5826 u109 109) u114 114) u124 124),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3570,Z6735,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z166,Z3858,Z6919,Z166⟩,⟨(R u28 Z979 28),(R (R Z5091 u84 84) u91 91),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1992 7),(R (R Z5494 u91 91) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2766 u118 118),Z6074,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u65 Z415 65),Z4405,Z7393,(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z5184 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,(R Z5591 u100 100),Z2187,Z2187⟩,⟨(R u121 Z2951 121),Z6332,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z573,(R (R Z4807 u91 91) u114 114),Z7840,Z573⟩,⟨Z1578,(R Z5299 u114 114),Z1578,Z1578⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5702 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z6616,Z3357,Z3357⟩⟩,⟨⟨Z775,(R Z4952 u91 91),Z775,Z775⟩,⟨Z1820,Z5399,Z1820,Z1820⟩,⟨Z2623,(R Z5848 u124 124),Z2623,Z2623⟩,⟨Z3632,Z6767,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z6816,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4998 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5427 u91 91),Z1871,Z1871⟩,⟨Z2660,(R Z5872 u124 124),Z2660,Z2660⟩⟩,⟨⟨Z291,(R Z4062 u91 91),Z7032,Z291⟩,⟨(R Z1073 u69 69),(R Z5117 u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2044,Z5520,Z2044,Z2044⟩,⟨Z2834,Z6160,Z2834,Z2834⟩⟩,⟨⟨Z476,(R (R Z4686 u114 114) u124 124),Z7605,Z476⟩,⟨(R u28 Z1397 28),(R Z5208 u91 91),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2233,(R Z5652 u124 124),Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z6394,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,Z4855,Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5324 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z5754,Z2432,Z2432⟩,⟨Z3441,Z6674,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,Z6870,(R u1 Z45 1)⟩,⟨Z882,(R Z5052 u124 124),Z882,Z882⟩,⟨(R (R Z1921 u69 69) u109 109),(R (R Z5444 u91 91) u100 100),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2677,Z5996,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4182 u84 84) u124 124),Z7215,(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2078 u100 100),(R Z5549 u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2859,Z6214,Z2859,Z2859⟩⟩,⟨⟨Z514,(R (R Z4756 u84 84) u100 100),Z7671,Z514⟩,⟨(R u28 Z1413 28),Z5236,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2249,(R (R Z5670 u100 100) u124 124),Z2249,Z2249⟩,⟨(R u126 Z3198 126),Z6462,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z663,Z4885,Z663,Z663⟩,⟨Z1735,Z5349,Z1735,Z1735⟩,⟨Z2484,(R Z5795 u109 109),Z2484,Z2484⟩,⟨Z3500,Z6715,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3800,Z6893,(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,(R Z5079 u84 84),Z941,Z941⟩,⟨Z1963,(R (R Z5473 u91 91) u109 109),Z1963,Z1963⟩,⟨(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),Z6032,(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4338 u91 91) u109 109),Z7283,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 Z1224 88),(R (R Z5163 u84 84) u124 124),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5577,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2910,Z6268,Z2910,Z2910⟩⟩,⟨⟨Z553,Z4790,Z7818,Z553⟩,⟨(R Z1497 u94 94),Z5270,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2272,(R Z5690 u100 100),Z2272,Z2272⟩,⟨Z3318,Z6582,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),(R Z4917 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,(R Z5380 u124 124),Z1790,Z1790⟩,⟨(R u57 Z2518 57),(R Z5832 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3586,Z6749,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3863,Z6933,(R (R Z191 u84 84) u100 100)⟩,⟨Z986,(R (R Z5095 u84 84) u91 91),Z986,Z986⟩,⟨(R u7 Z1997 7),(R (R Z5498 u91 91) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2771,Z6084,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z424 65),(R Z4474 u100 100),Z7417,(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5189 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R (R Z5596 u100 100) u124 124),Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z6342,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z579,(R Z4812 u91 91),Z7848,Z579⟩,⟨Z1588,Z5307,Z1588,Z1588⟩,⟨(R u126 Z2391 126),(R Z5706 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z6632,Z3375,Z3375⟩⟩,⟨⟨Z782,(R Z4957 u91 91),Z782,Z782⟩,⟨Z1824,(R Z5404 u114 114),Z1824,Z1824⟩,⟨Z2640,(R Z5852 u124 124),Z2640,Z2640⟩,⟨Z3644,Z6785,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39040 ok39040)
