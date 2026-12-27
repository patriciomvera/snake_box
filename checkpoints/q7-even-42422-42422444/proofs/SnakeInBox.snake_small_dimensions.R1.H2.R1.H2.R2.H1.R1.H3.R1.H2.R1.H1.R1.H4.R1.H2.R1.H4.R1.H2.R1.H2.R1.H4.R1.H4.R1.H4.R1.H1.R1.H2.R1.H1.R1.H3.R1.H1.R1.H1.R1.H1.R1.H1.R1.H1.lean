import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s13742 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 3557072917) (lf 129207784521898) (lf 1671244)) (node (lf 46732801187861) (lf 5436399685) (lf 3522861) (lf 7674566185375712411656)) (node (lf 85837127663780156267462668) (lf 14698602707) (lf 8412535036313332006936) (lf 85837127663780156267462668)) (node (lf 58827831877675) (lf 1008928926708973726) (lf 100067638165556) (lf 58827831877675))) (node (node (lf 92918464454789) (lf 9076653868811560468630) (lf 16175145137) (lf 1785946)) (node (lf 117110136283269) (lf 129207314768067) (lf 3490133) (lf 972881983183503382)) (node (lf 14966841503) (lf 14497259668) (lf 98966515908636) (lf 14966841503)) (node (lf 26941055131661) (lf 6913040483) (lf 7896125296833490157620) (lf 26941055131661))) (node (node (lf 918828891648401540) (lf 4094124077) (lf 1859763) (lf 116561923440716)) (node (lf 2214797335) (lf 7449862223) (lf 3457387) (lf 127556636950596)) (node (lf 2886000675) (lf 1008925627905638552) (lf 8412670146501176623132) (lf 2886000675)) (node (lf 11745452199) (lf 195719848296484) (lf 123157516910646) (lf 11745452199))) (node (node (lf 11879456905) (lf 15235375299) (lf 761917) (lf 123159932829786)) (node (lf 102815008792731) (lf 132505178595533) (lf 3219847) (lf 102815008792731)) (node (lf 127005338443943) (lf 6510321749) (lf 100067101294636) (lf 127005338443943)) (node (lf 3959873587) (lf 9076870067985174806694) (lf 116560715481146) (lf 3959873587)))) (node (node (node (lf 1335443) (lf 12148162708) (lf 132507192090831) (lf 125358553464916)) (node (lf 99516339626131) (lf 180325276237892) (lf 3391803) (lf 972886380290555912)) (node (lf 86321998758028) (lf 14698569875) (lf 116558433779736) (lf 86321998758028)) (node (lf 129204227498147) (lf 53332689952801) (lf 8264979113515059462196) (lf 129204227498147))) (node (node (lf 1155085) (lf 434217) (lf 1007735) (lf 126459138850916)) (node (lf 7822230220957683957892) (lf 1053962173263995074) (lf 3318163) (lf 127557845565462)) (node (lf 88521357631641) (lf 135804653068487) (lf 102265050841116) (lf 88521357631641)) (node (lf 96768634470540) (lf 15772459235) (lf 8265096207105371308084) (lf 96768634470540))) (node (node (lf 1433745) (lf 4094009373) (lf 974935) (lf 123158993305676)) (node (lf 84122774184073) (lf 16040730831) (lf 3482023) (lf 972891882009526342)) (node (lf 12013887651) (lf 123159866671256) (lf 100066832859176) (lf 12013887651)) (node (lf 16040583343) (lf 1900773) (lf 131953610063926) (lf 16040583343))) (node (node (lf 14027202705) (lf 6778626117) (lf 3293443) (lf 131957099724906)) (node (lf 120409073885339) (lf 1008921229322190992) (lf 3441021) (lf 120409073885339)) (node (lf 1035927981531652258) (lf 6241820701) (lf 117659287601196) (lf 1035927981531652258)) (node (lf 12148170915) (lf 132506789388457) (lf 128655343566906) (lf 12148170915)))) (node (node (node (lf 872488965) (lf 4228309015) (lf 1080995317913600174) (lf 1736788)) (node (lf 99516339658901) (lf 120410416455883) (lf 3490121) (lf 127557845450760)) (node (lf 10805829783) (lf 1531270608053633044) (lf 126454038577176) (lf 10805829783)) (node (lf 129205167022243) (lf 15101321433) (lf 119858847760436) (lf 129205167022243))) (node (node (lf 112710479126669) (lf 94905178124558541550665770) (lf 1007699) (lf 1884262)) (node (lf 118209782161559) (lf 12249052438445024641036) (lf 3424613) (lf 118758664650788)) (node (lf 123705863938193) (lf 9076770979996205891734) (lf 119857237147676) (lf 123705863938193)) (node (lf 11812577420) (lf 15504007363) (lf 116560312827956) (lf 11812577420))) (node (node (lf 1695919) (lf 105015844192430) (lf 16577781943) (lf 8855419056655101018196)) (node (lf 119307280507017) (lf 14966972615) (lf 3252619) (lf 119307280507017)) (node (lf 55528894308389) (lf 122060489244874) (lf 123156577386536) (lf 55528894308389)) (node (lf 132503030849705) (lf 128108608643239) (lf 8043735279319965663286) (lf 132503030849705))) (node (node (lf 12013707411) (lf 1630279) (lf 3244301) (lf 127556637384774)) (node (lf 981871590655615122) (lf 1728595) (lf 3383707) (lf 981871590655615122)) (node (lf 128104447402121) (lf 123710025195735) (lf 126455380754476) (lf 128104447402121)) (node (lf 12282388627) (lf 131957033566376) (lf 126456320278586) (lf 12282388627)))) (node (node (node (lf 10000375941) (lf 1107989974220161190) (lf 16175194345) (lf 1753174)) (node (lf 117110136316053) (lf 129207314784459) (lf 3490125) (lf 118756651597836)) (node (lf 12819095707) (lf 14497259730) (lf 92369446043676) (lf 12819095707)) (node (lf 1053944578930204834) (lf 15101272225) (lf 128654940913716) (lf 1053944578930204834))) (node (node (lf 112711552835717) (lf 104466155454618) (lf 2023651) (lf 8265096220299510841420)) (node (lf 963870386017198226) (lf 114362968260748) (lf 3457383) (lf 127557845696550)) (node (lf 1008894837821472912) (lf 119311441764505) (lf 128653330300956) (lf 1008894837821472912)) (node (lf 11879702699) (lf 1876069) (lf 112162400469046) (lf 11879702699))) (node (node (lf 9731940489) (lf 13624729795) (lf 1007707) (lf 128657088397396)) (node (lf 972865490711134356) (lf 6510223437) (lf 3449251) (lf 972865490711134356)) (node (lf 10846928735012546469922) (lf 6510321755) (lf 1376296) (lf 10846928735012546469922)) (node (lf 132503030800529) (lf 131407143297191) (lf 125356540198966) (lf 132503030800529))) (node (node (lf 14161240211) (lf 117661570228418) (lf 3195173) (lf 7674521149379438624776)) (node (lf 1286173) (lf 14430150867) (lf 98966247473176) (lf 1286173)) (node (lf 1044931881915957384) (lf 123710025162911) (lf 112161729380396) (lf 1044931881915957384)) (node (lf 3557187621) (lf 13355992207350703931434) (lf 119860458373196) (lf 3557187621))))) (node (node (node (node (lf 1204357) (lf 11363464594523139899412) (lf 1957999) (lf 117661971955796)) (node (lf 86321931657363) (lf 4765294601) (lf 3391797) (lf 972865489569316872)) (node (lf 720662262378037388) (lf 14430134467) (lf 100065759117336) (lf 720662262378037388)) (node (lf 96218878664867) (lf 1008928926708908190) (lf 100067638165556) (lf 96218878664867))) (node (node (lf 92919001325701) (lf 450613) (lf 132506789224625) (lf 126458870415456)) (node (lf 6641530511650192507012) (lf 981897982156300482) (lf 3490135) (lf 891795194289618966)) (node (lf 8191210140627843104918) (lf 12618104422856248672326) (lf 100066027552796) (lf 8191210140627843104918)) (node (lf 24741897609229) (lf 7181475939) (lf 8265060178308352278580) (lf 24741897609229))) (node (node (lf 918828892453707908) (lf 4094124061) (lf 1728691) (lf 8265123241897275113548)) (node (lf 1677910025) (lf 14027448523) (lf 3506539) (lf 118761215098948)) (node (lf 11476983971) (lf 1008925627905638552) (lf 8634031075386093895708) (lf 11476983971)) (node (lf 12819226795) (lf 15571132642) (lf 125356540198966) (lf 12819226795))) (node (node (lf 14026940553) (lf 1017928978064261315) (lf 208915397312572) (lf 128657491050586)) (node (lf 120407194837147) (lf 123709085556881) (lf 3375485) (lf 120407194837147)) (node (lf 127005875314855) (lf 6510321741) (lf 102266124582956) (lf 127005875314855)) (node (lf 3691405331) (lf 132506789404901) (lf 117660227125306) (lf 3691405331)))) (node (node (node (lf 1597587) (lf 1482900) (lf 132507192090799) (lf 126458065109076)) (node (lf 117108525670547) (lf 180324605132808) (lf 3547567) (lf 1044943974328483848)) (node (lf 87971467526284) (lf 51132995510293) (lf 117657945423896) (lf 87971467526284)) (node (lf 129205167038635) (lf 1585320401457348688) (lf 112162266251316) (lf 129205167038635))) (node (node (lf 42334217805837) (lf 434201) (lf 974947) (lf 128658162139236)) (node (lf 7822230220957885309060) (lf 1053962173398212802) (lf 3490145) (lf 118757591121946)) (node (lf 123705863954589) (lf 9076798002144061571270) (lf 112160655638556) (lf 123705863954589)) (node (lf 11812577450) (lf 15369789635) (lf 8412670159695316156468) (lf 11812577450))) (node (node (lf 1695889) (lf 1564735) (lf 974903) (lf 126457528238156)) (node (lf 119307280507029) (lf 13893198023) (lf 3359091) (lf 1044949476047454278)) (node (lf 15235113123) (lf 104576584825608357357961290) (lf 112161460944936) (lf 15235113123)) (node (lf 1450033) (lf 13208400242012121219142) (lf 1490998) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 6778691653) (lf 3482023) (lf 720657312494387220)) (node (lf 120409073901723) (lf 1080978823360118928) (lf 3473789) (lf 120409073901723)) (node (lf 1384489) (lf 6241755165) (lf 119858310889516) (lf 1384489)) (node (lf 12148170899) (lf 131957033582820) (lf 131953878499386) (lf 12148170899)))) (node (node (node (lf 4630814725) (lf 3691307031) (lf 1080995317645164718) (lf 125358687682646)) (node (lf 117108525703317) (lf 129206509478091) (lf 3391821) (lf 118756651335692)) (node (lf 12819112095) (lf 12544200348022960848916) (lf 128653061865496) (lf 12819112095)) (node (lf 837765199746654370) (lf 123710025179297) (lf 123157382692916) (lf 837765199746654370))) (node (node (lf 112711552868493) (lf 94905178115550791936065562) (lf 811091) (lf 1917034)) (node (lf 118209782210711) (lf 12249052440094493409292) (lf 3457381) (lf 118759067353124)) (node (lf 123705863905425) (lf 9076798002144061472918) (lf 123155772080156) (lf 123705863905425)) (node (lf 7449485359) (lf 15504007331) (lf 119858847760436) (lf 7449485359))) (node (node (lf 113261375897744) (lf 105015844192414) (lf 16577650871) (lf 119860995244116)) (node (lf 119307280490633) (lf 16040714439) (lf 3375481) (lf 119307280490633)) (node (lf 55528894341157) (lf 122060489244826) (lf 125355600674856) (lf 55528894341157)) (node (lf 97318390276241) (lf 131407277777095) (lf 8412670160794827784246) (lf 97318390276241))) (node (node (lf 14161191059) (lf 6912925767) (lf 3162383) (lf 15571026043)) (node (lf 981886983952629915) (lf 5839167571) (lf 85772107743256) (lf 981886983952629915)) (node (lf 128104984289417) (lf 123710025195727) (lf 128654404042796) (lf 128104984289417)) (node (lf 12550824099) (lf 13355992209000575549514) (lf 128655343566906) (lf 12550824099)))) (node (node (node (lf 81373256810629) (lf 1107989974220161174) (lf 132507192074449) (lf 123159932829786)) (node (lf 99516339626117) (lf 120410416439491) (lf 3391829) (lf 127552744620044)) (node (lf 14966579355) (lf 118761551708308) (lf 94568469331996) (lf 14966579355)) (node (lf 1053944579064422562) (lf 15101206689) (lf 131953475846196) (lf 1053944579064422562))) (node (node (lf 112711552966797) (lf 104466155389082) (lf 2023635) (lf 8412670172889455689804)) (node (lf 963870386419859607) (lf 13758972044) (lf 3359083) (lf 972874287944171562)) (node (lf 1008894837687255184) (lf 123709622509721) (lf 131951865233436) (lf 1008894837687255184)) (node (lf 11879702695) (lf 195719848542276) (lf 116560447045686) (lf 11879702695))) (node (node (lf 11879456909) (lf 14161600707) (lf 1007675) (lf 126458199326806)) (node (lf 972865490711134344) (lf 7583965261) (lf 3473785) (lf 972865490711134344)) (node (lf 100616656707747) (lf 6241869909) (lf 116559507521576) (lf 100616656707747)) (node (lf 1080961229026328720) (lf 9076870068535266394310) (lf 126456051843126) (lf 1080961229026328720))) (node (node (lf 7748434236364146507923) (lf 126457663250626) (lf 3309861) (lf 972859992011096072)) (node (lf 18143888236557) (lf 14698586323) (lf 98966247473176) (lf 18143888236557)) (node (lf 127554691580040) (lf 122610245099727) (lf 116559775957036) (lf 127554691580040)) (node (lf 3557187605) (lf 131407411765419) (lf 123158993305676) (lf 3557187605))))) (node (node (node (node (lf 1335429) (lf 1482930) (lf 62129856929895) (lf 119860995244116)) (node (lf 99516071190675) (lf 5436399625) (lf 3178809) (lf 118756383162376)) (node (lf 87971467575444) (lf 14430134419) (lf 102264782405656) (lf 87971467575444)) (node (lf 102816082665643) (lf 1008928926440472734) (lf 102266661453876) (lf 102816082665643))) (node (node (lf 92919001391241) (lf 450601) (lf 16174948529) (lf 131956428636256)) (node (lf 7822122132367603810436) (lf 1053955576194228418) (lf 3359067) (lf 936831191234412566)) (node (lf 1318945) (lf 135804653084887) (lf 7527091322972686172188) (lf 1318945)) (node (lf 26941055082509) (lf 7181492323) (lf 8486421107193269551156) (lf 26941055082509))) (node (node (lf 1216014783430770704) (lf 4094074925) (lf 135255098540210) (lf 8855419052257054507084)) (node (lf 2214797321) (lf 14027448519) (lf 3539307) (lf 127557308121156)) (node (lf 12013854883) (lf 119311374647448) (lf 94569274638376) (lf 12013854883)) (node (lf 16040452267) (lf 15571132642) (lf 126456051843126) (lf 16040452267))) (node (node (lf 11879587985) (lf 6778560579) (lf 1974497) (lf 126458870415456)) (node (lf 102814874558611) (lf 132505178579089) (lf 3391869) (lf 102814874558611)) (node (lf 127005875298467) (lf 6510321693) (lf 112161729380396) (lf 127005875298467)) (node (lf 12282405043) (lf 128108608659625) (lf 123157785346106) (lf 12282405043)))) (node (node (node (lf 1597603) (lf 1499191) (lf 131407411994831) (lf 128657088397396)) (node (lf 117110136283283) (lf 1663051) (lf 3408201) (lf 972891877848776712)) (node (lf 6375612447) (lf 1531274456545771588) (lf 123155503644696) (lf 6375612447)) (node (lf 102816082649251) (lf 1585320401457348640) (lf 116560312827956) (lf 102816082649251))) (node (node (lf 9887652997286160605188) (lf 335897) (lf 974931) (lf 1867876)) (node (lf 100615582834835) (lf 51132458639373) (lf 3514795) (lf 118757993775136)) (node (lf 88521223381137) (lf 8191327264458147414166) (lf 116558702215196) (lf 88521223381137)) (node (lf 96768634470540) (lf 15369789603) (lf 8486457135990288580660) (lf 96768634470540))) (node (node (lf 1433759) (lf 105015911309487) (lf 7986798679) (lf 128656551526476)) (node (lf 88520954929289) (lf 14966972619) (lf 3391859) (lf 127557845958726)) (node (lf 1017911383730471075) (lf 104576584816600607743361050) (lf 116559507521576) (lf 1017911383730471075)) (node (lf 97318524526761) (lf 13208400242012121219110) (lf 7822338321638029361206) (lf 97318524526761))) (node (node (lf 10134659219) (lf 6778560517) (lf 3514795) (lf 936830094608564244)) (node (lf 120409073868947) (lf 1080987069898670224) (lf 3506557) (lf 120409073868947)) (node (lf 2751782949) (lf 1826911) (lf 123156845821996) (lf 2751782949)) (node (lf 12550856883) (lf 128108541542568) (lf 1523770) (lf 12550856883)))) (node (node (node (lf 9463472261) (lf 135801968320663) (lf 202317723713616) (lf 128657222615126)) (node (lf 99516071190661) (lf 120410282221763) (lf 3440973) (lf 972870987395973132)) (node (lf 14966595743) (lf 1531274456545656852) (lf 131951596797976) (lf 14966595743)) (node (lf 1053937981860438178) (lf 15101321377) (lf 125356405981236) (lf 1053937981860438178))) (node (node (lf 95118293049477) (lf 105015911211163) (lf 811059) (lf 1966192)) (node (lf 819742003801809042) (lf 114912724082829) (lf 3506533) (lf 127556636950564)) (node (lf 1008894837821505688) (lf 9076798001593970114710) (lf 125354795368476) (lf 1008894837821505688)) (node (lf 3154468903) (lf 15772442819) (lf 126455917625396) (lf 3154468903))) (node (node (lf 1140957193) (lf 105015844126878) (lf 3080310) (lf 123159530176596)) (node (lf 119307817394313) (lf 16040845519) (lf 3408249) (lf 119307817394313)) (node (lf 88253503491431971867082756) (lf 122060489179290) (lf 126455112319016) (lf 88253503491431971867082756)) (node (lf 132503030833321) (lf 131407277777063) (lf 116560447045686) (lf 132503030833321))) (node (node (lf 10403111059) (lf 127007486173379) (lf 3522845) (lf 675614715459846152)) (node (lf 981886983818403986) (lf 6107603027) (lf 92369177608216) (lf 981886983818403986)) (node (lf 96768366002312) (lf 123710025195679) (lf 1409068) (lf 96768366002312)) (node (lf 12550824083) (lf 13355992209000575549482) (lf 116561923440716) (lf 12550824083)))) (node (node (node (lf 1122313) (lf 1107986125593821334) (lf 16175194321) (lf 126458467762266)) (node (lf 117108525670533) (lf 129206509461699) (lf 3424597) (lf 972865490508840982)) (node (lf 12819095703) (lf 118761551708308) (lf 7822194192156302082076) (lf 12819095703)) (node (lf 1417261) (lf 1013431976446263456) (lf 1474612) (lf 1417261))) (node (node (lf 774704907479523460) (lf 102816283967642) (lf 2023603) (lf 8634031101774372962380)) (node (lf 963870386419851410) (lf 13960323212) (lf 3391851) (lf 127557845729322)) (node (lf 1335331) (lf 123709622493337) (lf 1277980) (lf 1335331)) (node (lf 12819243183) (lf 195719848542244) (lf 117659958689846) (lf 12819243183))) (node (node (lf 14026940557) (lf 15235342531) (lf 1007709) (lf 128657222615126)) (node (lf 972865490711117960) (lf 62128917192781) (lf 3506553) (lf 972865490711117960)) (node (lf 127004935774371) (lf 6241869901) (lf 98967589650476) (lf 127004935774371)) (node (lf 1466419) (lf 9076870068535266394278) (lf 128655075131446) (lf 1466419))) (node (node (lf 1220629) (lf 126458200121538) (lf 3162407) (lf 720650711733633032)) (node (lf 33537319477261) (lf 14295916739) (lf 100065759117336) (lf 33537319477261)) (node (lf 127555161366664) (lf 122610245099679) (lf 123156845821996) (lf 127555161366664)) (node (lf 4094074917) (lf 130857656139978) (lf 126457528238156) (lf 4094074917))))) (node (node (node (node (lf 1597573) (lf 12148162708) (lf 132507192090855) (lf 123159530176596)) (node (lf 117108257235091) (lf 5436383241) (lf 3359035) (lf 127552476184584)) (node (lf 87971467575436) (lf 14698569923) (lf 112160387203096) (lf 87971467575436)) (node (lf 102815948431523) (lf 1004422578034032798) (lf 7822257255745224917044) (lf 102815948431523))) (node (node (lf 83572548509828) (lf 450585) (lf 1085498367650955440) (lf 1835104)) (node (lf 7822230218758660702340) (lf 1053962173398221003) (lf 3490139) (lf 7674737329858134196246)) (node (lf 10625473221738958618640) (lf 118211661586583) (lf 8412535038512355262492) (lf 10625473221738958618640)) (node (lf 11068316684945203691532) (lf 15504023779) (lf 112162266251316) (lf 11068316684945203691532))) (node (node (lf 1302673) (lf 4094074909) (lf 974951) (lf 119860458373196)) (node (lf 88520954929301) (lf 14966989007) (lf 3457393) (lf 15571025988)) (node (lf 15235080355) (lf 123159866687640) (lf 98967321215016) (lf 15235080355)) (node (lf 16040452263) (lf 1876194) (lf 128655075131446) (lf 16040452263))) (node (node (lf 14027071633) (lf 5704884293) (lf 1966304) (lf 128658296356966)) (node (lf 120407060603027) (lf 1080987069898670284) (lf 3416479) (lf 120407060603027)) (node (lf 1035923583082487970) (lf 6241820749) (lf 116559775957036) (lf 1035923583082487970)) (node (lf 12550840499) (lf 132506789404841) (lf 125356808634426) (lf 12550840499)))) (node (node (node (lf 106663500726404) (lf 4228309031) (lf 131407411994799) (lf 131955623329876)) (node (lf 86321931657349) (lf 113813212455107) (lf 3457353) (lf 1044949471886704648)) (node (lf 10805829787) (lf 1531274456545771540) (lf 125354526933016) (lf 10805829787)) (node (lf 129205167055019) (lf 1585320401323032608) (lf 117659824472116) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 1405152774043533336) (lf 1007715) (lf 128658296356966)) (node (lf 100615985504407) (lf 12249052440094493458500) (lf 3391845) (lf 127557845647392)) (node (lf 123705863938201) (lf 9076798002144061571222) (lf 117658213859356) (lf 123705863938201)) (node (lf 11611226252) (lf 15772475619) (lf 8634031088580233429044) (lf 11611226252))) (node (node (lf 1695903) (lf 105015911309471) (lf 16577781975) (lf 8265123246295321624660)) (node (lf 119307817394327) (lf 16040714443) (lf 3506547) (lf 127557846040656)) (node (lf 55528357437477) (lf 122610245001371) (lf 117659019165736) (lf 55528357437477)) (node (lf 132503030849709) (lf 13208400238163494748198) (lf 8043699250522946633782) (lf 132503030849709))) (node (node (lf 10403094675) (lf 55531042086981) (lf 3227913) (lf 999880489391865876)) (node (lf 837756402579759250) (lf 1080987069898653840) (lf 3539325) (lf 837756402579759250)) (node (lf 128104984289447) (lf 53332690034775) (lf 125355869110316) (lf 128104984289447)) (node (lf 12282388643) (lf 131957033582760) (lf 119859250413626) (lf 12282388643)))) (node (node (node (lf 10000343173) (lf 855784546461073558) (lf 202317723467824) (lf 131955757547606)) (node (lf 117108257235077) (lf 129206375243971) (lf 3457357) (lf 972874285930905612)) (node (lf 10671579287) (lf 119311307530389) (lf 1245208) (lf 10671579287)) (node (lf 1053944579064430763) (lf 15101272273) (lf 126455917625396) (lf 1053944579064430763))) (node (node (lf 112710479093893) (lf 104466155454634) (lf 13651140118577370775602) (lf 8043735291414593568844)) (node (lf 963857191877664914) (lf 13960323274) (lf 3539301) (lf 972881984257245222)) (node (lf 1008894837821505680) (lf 123709622509781) (lf 126454307012636) (lf 1008894837821505680)) (node (lf 7449468967) (lf 15772442787) (lf 102266795671606) (lf 7449468967))) (node (node (lf 3288604689) (lf 105015575691422) (lf 1007723) (lf 126458065109076)) (node (lf 720660063086346376) (lf 1712209) (lf 3424633) (lf 720660063086346376)) (node (lf 1368103) (lf 120410617757850) (lf 128654135607336) (lf 1368103)) (node (lf 132503030833297) (lf 128108608413863) (lf 8486466144289054965814) (lf 132503030833297))) (node (node (lf 12013756563) (lf 127008023044291) (lf 3178785) (lf 7305586267904576503816)) (node (lf 981886983952621714) (lf 6107619411) (lf 94568200896536) (lf 981886983952621714)) (node (lf 127555161366694) (lf 123710025162959) (lf 7822338316140471222316) (lf 127555161366694)) (node (lf 1482805) (lf 13355992209000575352874) (lf 117661435084876) (lf 1482805)))) (node (node (node (lf 9740061028098951421956) (lf 1107989974220062870) (lf 16175145169) (lf 128657491050586)) (node (lf 117110136348821) (lf 129207314800843) (lf 3473749) (lf 972868789043773462)) (node (lf 14966579351) (lf 14295908500) (lf 98966515908636) (lf 14966579351)) (node (lf 26941055131685) (lf 1859683) (lf 7822338320538517733428) (lf 26941055131685))) (node (node (lf 918820095555379332) (lf 4094124085) (lf 1859795) (lf 8855392030659290234956)) (node (lf 1253401) (lf 7449747535) (lf 3441003) (lf 118760543928388)) (node (lf 2617548835) (lf 123159866687700) (lf 7822338307344378200092) (lf 2617548835)) (node (lf 16040468655) (lf 1603336999258325028) (lf 119858981978166) (lf 16040468655))) (node (node (lf 10805715081) (lf 14161633475) (lf 1007677) (lf 131955757547606)) (node (lf 1269787) (lf 123709085573325) (lf 3187075) (lf 1269787)) (node (lf 100617059377319) (lf 6241869853) (lf 98967589650476) (lf 100617059377319)) (node (lf 3959857203) (lf 9076843046387410583718) (lf 112162668904506) (lf 3959857203))) (node (node (lf 46731190542357) (lf 126458200178887) (lf 3211559) (lf 7305631303900850290696)) (node (lf 33537050976269) (lf 14295916691) (lf 7527091320773662916632) (lf 33537050976269)) (node (lf 1400875) (lf 1008928926708973774) (lf 128654404042796) (lf 1400875)) (node (lf 4094074901) (lf 130857656139946) (lf 128656551526476) (lf 4094074901))))))
set_option maxRecDepth 524288 in
private def p13742 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19bc33683890cd51ede0c280eb00a51ed611f82470a510406123808102011ece11185c687ef115c1fb4793821e04da270c33909c1007e16b801e8e9f1e4c3664393837a1d3a08ac11507250d3e08d834e818f044406343d9838e0f621e8c3610e8105161e881448db7070436d47a58f4a1ebc02047b1854e0a94006825f0e3606623d7c005000e1eb60ca805105491eae07483548f5303a43d3c353088608f23d2c0490096065400682a48f470b741c547a182a6069a39ec0e90e791e7e0f682188f3b05441de416d88820f7a0acc443043904fe09f816d02b11e6e2f082430a591e66121852e8d3709bc1df467f80d201941ce401f850a19fa008c69b0d0e004400f403f80b200fa39ec2fb06a51bce08d873c80ab0ecc007402d82861bca00fc055005a007a1a7c2cd069e0e0a360c3b5052e0ff20b3c18b0355051621c843f02de05140dd81668d030d6c17a830c8cff1b0414386ca8cf319f434082810cfd1246140867888db11b422a428989220a223cbc43d06691e56236830c8f270a0c363477f81d21dfa3c8c4d5090e0c523c7c46909a51e3621f84390661124624884dc87df0fc41f7878b874e0f1a3c4c3a107751e1e14c83fc8f0b00ec15e478382a60f023c0c0e902090c8e3988204843f113410f83228eff07b411c40c7818e02da3bec4d5095e0eea3bdc2f908a611123bcc26b0eef0e8c1dd47758162114c3b9c30106a21cdc19a477184d20eea3b7c1130e911db6135872c8ed70a6415d476988a60caa3b3c2bd072e0c623b2c1eb011a08221f9c405074a0fca3b1c03b03591d8603e820a8ebf053c1e0474b85b610521c6c74b071911d6250830c88c70264105410188c611d4080475d87460ef23adc4bb07e91d661d384448eaf11b418747198e32132a397c72f06191d5622a84d5095e124c21783bc8ea705240a584448ea311140a5823c87270e4c1c2474f80ca044c029427f85a609fa194c30306520974222474d86021c6a37dc33705f21bea1dfc3a3077d11be12984da87b30f640b4402d88de00b23a5c4ab09d11d260e180528e8f0ec42288444817b045c03a80bc8e8b0b4413f473785961cda34fc03b02150846108869e8e870e841de474185e60c3a39fc30106a51cf603780ee8e77070c12b473985f60c6239bc25904f51cd625684be8e6700ec0d8473188820f1a397c4a109d11cb624384af077610cc18644a985f60c7a1fbc4e309520fda395c0b10e53114c19a472788a6086a392c49d06191c8e26784bb07f11c8617c831a8e3f0a641a8471d801e0eb41e1471b81d20d4a38cc49d061d1c5e0e182548e2b027418f4713875a0eac00744cd861e01f408582bd024a0b5c1c7446b85f60d421a6c1cf099904c61ad834c825704c409580528467027c10441df89c6077c235823289a3134422a4711813e082a387c3f908aa1c3624d84be8dcb0e8c1fc434d85ea0d3236fc2bd054d13c61d783fc807f005401f44ef86f60c041a844ed822e01d407744eb86020dc41a8407981de03cc03c835089cf0edc36f44e5837a076a12dc25d04b61112270c2f9063113660f28204823f047c05a44c9822a04da260c255086f095c0f6823c8157048421b40a5814a02ac03882048947018401344098812014a21bc1c90dc9087e2518436842f085c21e821e8963005c01343f788ae0fda1fcc45707f10fd622b83f487e7115c1f9423188b608c21a6c459069908ce22d8232895b1364258449389ce1392245c4e709251206245848088eb122c23a44ab895a12aa253c4ad094d128e25684a2894312b42504499895a1262248c4ad092112ee26484c08973132425c44978992125a247c4c9091d12ce26484b288d313c423444a989e212ea23dc4a908f511e6270847888c713bc23144e989da118a272c4e508c5138e2718462899f13ac23144cb89d2118a21bc4cf086d11a62658436800311a400046e380c61b8a374c2590dd11c2e00a8059004d1c2608880c70e0d1b7e1da800e819b04bc233405f819a017c013407b815a01ea263c33b004d06d60da84c689bf06e402944cd83ae014a238c4e7099a10da237c46f08e1135e0de82548913139c24444d188c6135427384e488db11b4250449b89b2135a243c4e7093511f60b1821888ef0b24029446f89a211ba235c4f1090d049e21b84630dbe132a02bc4df08f9011602b8127008a11ac23b470780da02d225ec4e709791c160e18196898f05040ac447380ea03da235c4df08e5094e23584c684a30b5c15b414784a601341284145828a051c222446d88da1372381c0b104391c0622384548907139c24146ff81221bf2191c44d04e60c8a37ec1e5040d1bee04f831a8df30be419c86f781260c6a24ec4d90939129627884a48deb08e411d81f303291bce0e0819485df0a6415b42e785ce012c17746f185e60c32151c25905451bbe16582590555028e03680a28ddb079c10246eb88c612c426c84e88dd30b2c13c46e7859a0aaa372c2d500a50e0621c843f065d04ee02f80d5004d04d609d804702690cce03281da85470b2c151432d866610ec196437f8702013c1bf46e3858a0bb2370c44304091b7e27884e28dbb07140cb46db8286064a36cc4d5095f139c25746d7888610ec0b1821c8dab0b8c15e453b8a76090c2f546d385fa0bfc00746d1828607040b4434b86b211641b782f70695) (ReplayFast.packedGroup 6 0x5fc15a828d059618cc1fb82450aca15bc189851a87ef19b439183f70a6a0e7c1d2840301d21a6c31442cb8a3e1d3416540a7825e029a189c26f0dca03a408484bf06a601f424e82f106251a6e1f0843b06a519ae01f84a7046e05fc146866b0c660204123828d0f8919ae2ae85990b2a092433644a78012002c3d642378f5e1fd43f9800e807f00fc11b87a701d2119425386558d36181a253c36106d2129a11bc237052200fc3ec866b0caa1a6e1b2852c8cab19ac23286548cd700fc1b48361046e0a443ec84a6846f08dc01f863d8aae18ae2fa836b0a59160e31e836b0a85155e1b383690a55152e3fb858c807f00fc30844fb82a206ac0ea8558894f1194299403f88ca129c01f85930202137e1148550894f00fc253810109871f4c2cc44a7807e13ec11b8101094e1f5428f44a7807e13ec15a845702021674040824709d208a411582230942152427a83d1061e153c178872a820307540d540df81be040221bc4490c31109611185ca80e716041128546807f13ec03984250b32137c11b82290aae0fa40be803f0361109603984fb0b3a05fc11b828d02960f8c29b83a50b060fe21f1c2470fd10e26114854a82970e9c1f183c481ff0c24076835280e705fc27d8237051a0e24039817f09f608dc14680ff0296091c29a852b0dca09bc25f84c3095a126434d82b102a200a40d881d50a3103fe0bf828d01fe01cc0bf84fb046e0a34210c62b08ae1c8c274843309420c3c04087e087131f1c33540ff8cda18ca039c28d09f608dc0bf80730b16165428f859904de1b9433684bf0986127424c831501fe0ac21a5c1ed0e8d0b2e2c585950b1e166413786e505e61c9215ac25905960a9211bc0e906a61e9c184825f030e0a94232804b009e003c01a8109020e023c09c41ad835610841e4413181e210da037c4650c220194037823709f6013c15581ad0016001c054825f0dde0a342ce86330262189a11bc10f022608ea098c7d108ae04c406f823b047a047421e833509d2129c0e7c62106961862066c1ed049e08da037c06500de08ec11e81ed04ae073c0d5406f89f6037c03780f1019a1ee43088627051a019400582ab05c2167431987d10263115c0d7802909d20e2425381310a6106b615a8425035913ee03282910f4e03ac1a6c34d03550f0e22b83a307271bac1de42ed85860bb2033c0670fd60f0c0c3803b09f61b4c18f80930ece0e4c1a3466f845614321c9c0670fd60f0c0c3803b0da61d9c1c984668117022c00743938076061c1e186d3030a1bbc3c282c305ca014c0708393020d0fce1f985838e1a1c0227dc6d3063113b627d82270b050f0e003803905560b0c15e4183810e01ea0a5c7cf0b310336087813701e2012c00582aa80df000c00380f1009e0aaa033c2fb052a0a441a980670076039c071871500de003a033c2fb06a6019c17d83530f9a13b414887bb0cde1ef40a1829502fe0a34007814b078e16743ed87b50cda085c3df406f830606c402980690f09019e037831e80cb01943f58067078600ec3f887ff01ee042408380cd100117ae11f85ea9003029c0d880050372066a3ffc0090016066c02882aa8fe3013402787f08bdb046412a43c380ca019c319859d0bda0f0c1f487c1845215622f6c17f051a1f0411f85ec80cf1fac03280670c211ff611585088fef088c2dd40678c6606140bf87f700cd1fee115851680cf0a3403386208b7f088c2df455b8452156a033c06707f20e8c31647f78f0a0b0c3fb406780760a3426184a70262037c3c282c30556002c0038109020e029c03381298252014a3fcc12d014d133626a84dd090e12ac26647c98f6a1f223f3c28d0fcd1fde15587f584c20f1a3f9c14b078d0f0e3f9819b00a20aac13083c28fe7052c1e247f18336003415547eb8fd61fbe3e8859c8fdb0cec19547eb82fe0a343f386328fd31c8c1cf83c68fcf115c249872309aa10ac22a47e5859e10423f1c49d03fe0c3a3f0c66d0a691f1622b84cb0e461274219830e8f2f093c10d46d5860a111226fc1d50fa50e4e1c9818500a61dbc088879704710e4e17282bc83bf107c15e41d7883e0f0a039c7c70f89019614881df0076075c03280e3072601cc2334393807606c436a84de80cb04240838353061206c40dc80650336137c0028129014d075e01d829101d2041c1a9844304720e4c0d8407380760a443f187d900760424083835300e611943f0800503ae023c0cd804d02711f8605381290fc11f8e07187e1869a06c23ecc03b01d2041c1a984430fb21dbc11c470f84e60f2a0efc1df0e1d1f7e13c83e08f871124268470f86a610fc0bf870f0fa20a341e387c28fbb087412b470f86a610fc39f817f051a16641e385950b1e0e8c224870e83bf05fc06f87cd0b3a1ed40ef85ec8fb7088c10b85c68f9b0a443dbc7b700661f323ecc03303ad1f363e682bc83af075c0d8472388ae1c8a3ebc42909251cd639a83bc8fab08a428c47d38452155a3e8c2470a791f3e12385388f9b1edc03481b08f97135422a47c98b0a090c28f47c78b1a091c29647c58b5619b42d747c38c661f06336862c8f7f088c2e14143828607040cd47bd800a000c0cd804d01dd1eee02480470336002407747b980de02a2392c725097d19ae30684570cd61822337c1c30232014a336c4570cd70e8c39141df88b6077a1c4c0810202)) (q (ReplayFast.packedGroup 6 0x77e22383a50f1e1c02015c02b08cd04c611482230a91038611484f4805700ac1e481df083e00dc15b87f502621cc411e402b800603a4070802b07060d3c16382b685230a4415b4385859a0e1227dc36106b2194a1fac44b088e176a098c0f1031a1502015c02b0a8502761d2840507e9022e0f382328007000c27d82f90df20c7c04f84ed02620be418f809d01151516089810489f70c4c1a384fa8627024c189831e8a8307d400784e381ca03fa0fac1f303ea003a192c44b089216f20a5c45908ae187a001c00305f61cf40748357059a07dc1c28319064a052c39880fe829707cc1d684448007189c23384e308ae000c0a58543035a1254274c2450ae9138e331835909c615fc12284e90956132c24d80030a8a19342a0866905ba0d64380838b0cce0dbc22a83a70cba04c4262454588ce150e15b841f079115061a687d288fb114423e408b887e0eb41d5808b063d14fe17883188a67088c2e0452187be0f7428ec2d304f1000e00182cd069e0e0c0fbc04d02421bd2001c1f7000513ee18983188007000c23344e388b2198a092c07d024a0412262c44b0bb912fe00c803c897702d419a44b58456144a001c0030c6512961228570884309142b643bf886a080a154c4510766111212bc2570de9065600c805b0079033621f843b019903fe11e823903860652001c0030b39019e111822b09f9000e07f80670552097c001802b0a7a0c7c0e7c0930ff506b60d685fb06ba186a0d6c35906c617e2033c02b01fe000c29e81ad039e00ec03381ae839f11940e781ad88ca06b217fc6d908a9073e14684570aea189c12284e30456129428b86f9039d0aae29883590a6506b631383590c4104c60f6877a819b05941f0400388ca000c07f83a3048e0a340eb872302fe0efc0eb83c2800703fc00182a7055203e40278051001604c40bf80cd048e1f9a066c35f06d60d942328642800703e4015800308ca075c3f581ad04561efc28780cd05fe021c18f41d786be0d9430d400381f218b40eb87f5057a0aac028804b009e03c401e800302610d361f483c881ff0d3401582fb01fe1cf425a84bb052a0c7c2108465045208ac262836509e612fc28c44c58aa2143425fc3e9012e1c7225dc02b0e7a11941f144b580561cf429e834d0b3a091c0a58457092b132c24d87010c6111d6223864a869b00ac39e853d08ca0d341b2862688431cf423a434d869a10821e1c2b50ae90d361e1829100560bec1a980eb0f6e0d3223ac4650a3e0d942c943c38b3a0f0c01543e387c617ec1b5853287c70d8c1b2852a87870a3439e86010fa214f4316836b0cda05fc1dfc4fb07850986329835d0c8103c6078819483af0b0c155826103ad00ae0158610855f07540d8423b84d61de411bc475096905460a981510a8907ee11b851e824f091c1df40f1875a0f1a015c02b0c6501be03e820280571194015406586b60d9c323402b805608ec032814b0b3a0f8c22b862105ea15d43188245074a111c2748127094207ec1874065847603c401583e30c4e019415784ba80cb019403742af85ea115c1468601097e099c16c87e3092a0aba25fc2670e5d12ee015862081e300ac1f180f10a4216cc17a80650b4e052c2da82670f2a1c02032c065094f00ec0d7449784de1cb2165c163059508ee11d802b07c610862ce85750c5a0ad612282b485630d6c1b383610c8508ee015859d04760ac41f1c35b06c21982158c06f00ca1d8c0ea87c084770a34313862d06c2188430082f504de0c3424f849709760ac4372802902fe06ba078c63300560da42ce8247047603e403780f1051a18b43fa82ab00a2012c02782e106d203e41f1817f0262000c01e82bc81e3115c06f40cd83da08f406680f0847700ac2ce80f9054e0aa4005804f00a204c40bf8369051a0f8c123836902fe19b407c8420826303c4098823a8797088c2b0403189b612e41e5402b8c2200ac24c80310a7912660748353062710fc1e3403188ca00c20e8c1ed007f114410e403180560da42ce8247010218cc313845709d2088c25085cb07a207b430c803106021da422987590e6d00c61a4833f06021dd42298758805718cc232859d03a200ac07f8291007e0a34316831301d21ea41a9817f05e2110c3728239097e070c24e8195000a00c43b78107020a00a403e849908c20c3a24cc6e5098a120433683610f4215b2189c62d06260efe122851a8627146c0a983c3055b0d8429940318062041c3fc810883a3074431941d988a602c419741d18b3a115c12383690c5a037e26584ad0ef1031e0ec81d100a500ae01580c701be1ea431540df8f52155a015c611018e1ea429e8633018e00fc15684570aea18043d3802b01bd0ad60a983c2855b00fc22b855f049213a424c828d0b4e00ac13382b0846f09242ae40c7807e0a340bf84a7046e0ad42d585770626031c1568542818f129c3d787a5005a031a156c4610a3a14fc2a081530dca12fc26284ad09020efc15681a68aef03e41b585830aee167c31d83a30dca054c39a45ab807e0ad43d287af094e00b42ab80c78f6203a43a6810700a2013c14d800f06a6042437a81490876031c3ee42b5807e129c11b82b5062618340bf828d0c1219b41fbc2450acd0c4e01f84a7046e05fc146859f0b5e16ac1d186e5097e12b43b842cb88a21e7a15ac66b007e129c11b87a5005a) (q (ReplayFast.packedGroup 6 0xc43804331813213e418d42d18e260f1a0dec44f02c61c0c1ba80b10aea110c220832f06621094168812104ee014c27181bd004605d2348c00d032606640e286c0882b0b7420a468d85f20bf42c14689815e07b43cb440988161022343c44104111a1613783ba8d070ec413b83da8cf70da403f87188ccf0a141438688818b0314333433986721c8233ac405082919b6179826f06ce0c320c5c18b080119ae369831e88ef110421c8218837f01a40df42eb87f60baa066c1ef019a0aa20dfc1bf08ed19a63a9819a850b19a434282850d8519a614082830d19141e283822b0b15161632f82410b09199e34180c30d39198e1d083ce8cc30f0c393465f848a08fc2b1465d81620cfa32dc01901510fce20383f28a8f151c0a885528cb30a141408686871f0b741c7447b887a11041ed416d887a05b2000c00108f6055228cc44905550d46005830701df0d5c077835085ff147c3ce851885570bfc3bb41d783ae0aaa329c24906ca124a328c3e10dd20ff2327c17101ad192602d810a84431144110464783a606c2321c1dd040919061ab86f306a1060e39687ca81db0bec0f680ed0305016619e8320802b005402c463f85fe1de22a7c337063113c61d7854e8717101c278432b88760caa175c1c503350b0e1b48492818b0304062867a85831d4c0c9411b808e013c17540ef823603ba15dc2c30575028e00b80a2828b05141e342bf85820afc1c542c7874e0b1a31dc70b02e901b603680b88c7316e4111858a87bf0ec413b83de87271d542158429072518de21e82048c570bfc1e043f3875e0f72128c25107e50a261448454831f1b440bb4185831e061400141c18382014a30fc3630f45186e14186c48bf7110421c821c8be7077423445ef8eae11520fdc03b0575049e09381fa8bb707540be420783d6081a2e7c33d063516fe024804b082116d6026804f082116ce1ff86db07c116be01d82ae8b571d3c348421b8bda086a2d3c0ad0439160e22881630a41016602c8040827704ec08545338a66164a2afc34d0abd1606090825489df0d441ab84ef0236014a2bfc45107bd15de08780f68aeb07b42a14261889209822afc55f05bd13d611384f48abf156411682250a2e1bfc2e543898712162a2adc45b08ae17ca2abc45908b617ba2a8c2fd063d153e20383fe834b113c36a41a3811e006a0d0c3670c91067e0cf86bb0d2e068c359419f8342067c0d2869483431a4c0d086b0856b159c1b0856c8273024409c40e781ce0ad20dcc1b9037e0ffa27dc1b9032501d608b8075016913e62218206816f047405b40e181c213e4116854689db0b4413d44e9852a0ada1bec05301c70df4071835289c711441e1844489bf163c114854e893b156c2c644258092011c12a43f98802102c0c943cb83d207ac00743c383de07c400743a986c60b641c7439589be164a0ecc0b103b20cb4181827a870b00ec15c43758162085a1b9c09104150cae22182188613145c115859c825b04bc1ce40b381661ca2094c12d02510bd6089825485bf1f042ce40e18456038215ac30906a50986223865a82630ea41e34073826201ca032c06504c10a961ce82b90dbe0a3c373428d8d4a19d414286a2834f0cc408f832a81170e8c3b840098012069c0458320839f10dc22a408b8012073c045423d8892197a033c06709d9069e045800900060cf43fd408b8116167207fc17f051a0fe2045c08b001300240f381ed01fe069a0fac35b06ce173a07fc23d001207b40f381dd054a167407f81f4854b0f2c2a0835b05ea0ad41d184570b02112c271423d8012079c0f6854a834f1ecc2cc400980121bb4310861106b618cc274857480131bb4074823d02fe00240148633099e16740d3857484af115c32c41f78ca20d7431f41f5800607b422180e90e360d5c1ba8373072a0a940838257000e012402040ff83da110c074835703ea019a053c4050e1d0026004800301fe041c0848005014d037e17182df00a5000e001862d01be07b40f3836c831b10fc17e852081bf037c3134125889e111402ac3b100a9037e319812501be0d641e1414b829e1252092c1250b39037e0a580df031a0be4229838501d218820a5c0df029618820c6c0df024a07dc2a0873d01d206320fbc0df024a052c2a0418d86fa06320a5c2fb03ed049611980df824a052c27d86110dda18cc26780de86db10942ce41258c6618441b080e9047a05fc22b86ed099e132c336849d051a0d5c3d582f106da04922a1c4530e050f2e1e5855c8a8316fc2c844e38f1e115224ac4550db21d7211cc4870471002600484e2884310842c94037806e042a0fac0e9052a12540fa44e9856a1672267c4e90b3912de0a9857489330d642494481848a15ba0d3c153034e12043ae43858ea203fa0fbc0e90e360d5c0fb83848903120425b4495811e00dc084446d899e0e8c3ad438d82a61d0a187c32f06620b441c140038dda000a128c28d04a108e6187807d040d049618781250719063611e873b047100ae1b183610b3d000e015800301d212640c6844306ae1fd4166c2cd054906360c6823c879b112423686f0878b136c25c83cc85630ac41e24003800616720c6c0ff031a03c223ac26708e90f161e2836306b218da1e2c63906ba193a1a7c42d0e5d000e015800305621e2c1a74003800618421a7c4e902961252163c3e50789) (ReplayFast.packedGroup 6 0x87404480b688bf117c29cc2c70da9117e192845509a613542eb827908c2117c1d187110a7209042f082390bc514e62b385690d7e158a11cc2f30be608e2297c573048217a2289c567049214b2185c50f0b850a262ef82430a5501de2f482430a7100a637684d9058e00a418583250c5a18442d9860080531c4426c83250dda0b1c04c8535051200a431f879a80531bb408e802909b21d9405c80768513144c11385c6823b0f9c08e402989b20c9404c845509aa12bc376853b058e14d429782050bfe110421e845509b6094c26a848b08c209a43a582db05120acc201827100520f840b7847a8a5f0b1c29a808b0c0114060b081cd02e9131601986468617082c10281e90616029401c819b8362066c0d7430b894e1ccc0cdc1cd033506a60d5814303510a3e370831880ef13640a3820b040a1c4405084430a0201dc2338767063200cc1cb839907220adc091828f00a605840e681a9840a05d43858027035201243344233839a05da0bcc12b020904760ea81790e1606c2064c7030351026616380990192079422881630432087408e86ed07ce095426b86f281331bb4064846501310826185860c8133026432f855b0a5e131204cc65f0ab6026419c85ad064a13441048233063d08260eb82fb06a2140410445ad8cbe0ce4192855b09a20dcc1f144b18a7a0dac30040c98b5a12c40f2845102c6086410e811d0dda1bf426b80c902e912c62d686ed03ca11440b18219043a047426b84250dfa12c40ba45ad8bb2197c37683250c5a16b419885d30baa18fc2ee45ad8b96174c04c855b0b5a13422ecc46708e618b42e585d38896115426a8633095e1de430844c589a210b422584c50baa08ec2ec45ad89521c440eb452f86e60ab2293c5c7047616ea292c2770e1914060f4808d063d13fe11385128997089c28442c38c060b0c29744ad89261354192845480ff132c256849309aa1154215842d089614042dd86850e3213fc03f85248a03112c21685d30a0219ec29344a5894a165a1fbc3f70b19057600184f8829b05740a645358a6a179a2d2c5eb0b3512ee2da8693097514d612185348a6f16941b385ac88230d6c322418786e2039a0a6c1870299091e2cb82470a6d0b2616484108b93051c09a8122855f00d415740eb81d60d5a0bcc6bb02f116a622385c88b4717141118596805700ac2d483670b451c5630883670c0116e628b82270b760d9c2dc470f8c4e0d8430840e781c60c0407384ba8e1b110c0f581a681370814105809b0795197e2e885ca8baf16dc12085608ba3089c28b44f98cbe13e42ae45cd844e148a2e4c4490896175a288c2270a21063e0ea818f020114562e482270a2916562e8835d0b9910c6218830c8a1f089c287448189021652381c70b02f91bd611185948de705840bb43dd80aa0f72377c01502151bae0e9802502f91b9e36985ce8c8b0d9c32246e58192056236fc7fd0b19173e33185ce870302bc127821685cb0eac1c042e185ca0b8402946d98096013c09b422b8a2208ac2cb46d58ade09042f3469583aa059a13cc279048609242b142f985f20cd2071c30101c5190617d8640819f033c10e408d8142023221fc31907630bf43318320863b0ecc21f83b10639151604985448b4f04bc34a408d811a003a181c1f10b4d0496181812486630cf419846cf8492124a1b7c37106dd045e0978105022e0362366c40d081e014a365c75303311b2604c86fc8d8b07342bbc1d300a504262bb810885af0b5c3c2468d81260c7a2a2c7150cd5128e0bd84a302ed0d5621f868c84b710fc221825a823304642a2426f8dd20f8203cc07906a908de230826f046e16ca0c1c36704de060c11bc42b085a08dc1dd45b3892e1f2a176c3af0b6501a63c281fb0e6601a417641b98372016c0ed46c389ce11122bbc577021511be22a846f0e95029e1d280a68bdf10a421885ee8d7f0bcc0f041038082040a0efc45703bd1a3e1b486f08cfb030433e43c587420f12345c36509a1186e0c983fe803f007c347861b0d9519661fe8401038a0b02315c2690c55007e00f86590d151aee0a181aa8d07011c38342818d8e1b3414086ce863b198c18e45538b8608942a9406b804a04cc03543b78a2a08ac2cd4189876e06241ff43818d060e021b7c301065d01de03b8351079508ce221823285ef0e843b8425b84b60f8210fc2f706de087a03dc1f100f51ace0c483b702991ac613d80b28d4b072412a46a38016001c054468389da1e3232ac5cb044a1562156c65506d20ab20b7c16f028606a2334c43d088619a203bc07701e9198e0438097001d0d4614a83508b0b111c331454f889e1a0a27cc19d0b09028e06480a287bf113c1ef447385f2153a08bc11708e513be18084ee855307bc154415988760562142c28509f21afa0c1c36304de060a19cc09906711a7626584d1095a10ac3b8442f895e0d8c3b8842f09250e3e1b1838e85af072c16b84168d37134422a842f0ef91a5e0b2814c8d2b024c06e469385aa1042333c6e9056d125e1b384968a5309f436644f98cce1b221bec59b04461722040c611010214f214fc4ef053e0df2271c40107fa071420943bf832205320f0c45b03c211c21cec153095e120c1df83bc84f3146c120852884b7096c13c4377820e0064082409d83020272196c4cb085e0eea162c377073a0b14196403184e6)))) (q (q (ReplayFast.packedGroup 6 0x76a00bc135041608143768071088610f40f48043014a005c0458349023e01b4063411f814a005c0dd8207044a13ec278408b8086082c0528017026a022c0368341018f031428b408b8086082c05280170dda08140f48441087a110c038808b008e02d409a811e811704d404580c7023f145c1a480c4818f01d408f873e8117022c05a8349061d022e026804f0326076c1ff817d02ea0f5420940438262081410580710dda07a4046823b01ea0284220843d0886119c32c829d052e0924036837f0b92031c02180490816077c1ff86db02e9010e021855703260d1c0454249840a110c220843d0dda1964151820b00e204d413280470492145a132c0b507060be2124c20503d21104376820b00e2077c17480c3003e02d420c804d0c35022e13c819f0aca022c34e856e84470fac11184a284770a8432042398882084c1e5422786a2003a077c2a101dd084e14b840083cb038c10984ee804f009c00b820a8187030c0f2422582fa0f5c0ba42078692029400384ed04f6089419741a58e12081c05a4125834a04940074225809e1c1a111c07702f9087620382ec81831abc06086a884270a6c0294211818a140a0f2c67903ca03042488676838b07140c9420f89ce0ffa0fbc1f70426083c35041f784221ada0fac27f04c5078e052820a8187030c0f1828c83cb19f414641e3850e0a0c35341df804e028410541b385ce0a120d4c44104c50686229833b01620dba09ec41103ed02f605e85f906be14aa045c08b0a350436296835f0c09040e29e83690c2103260f68351078502160fa8594800300042e5406989aa126c257832c80030004319404585ba10541c7861f082e0afc0d9810d008900a6179823a800300a41b68001010a01a2000c62d00520db4000833901921842044c36901110326225863e817b0dac1ae8530812b134404a85f506c6181a04cc5f50d0217e204ac49303ca0682042c095010901ce2c383610b110006000832300e502261ad853080e70224039408b86be15aa044c00101320b1c225822306fa168c2c78405074a00c2034c687078d000600080bd0112184c2a9860905e601a4314864303bd022611280bd0002022c225809902061f2c22b80c905e60b0c376808882070e8c301860f0a9a01a4305840500610266232809881930e8c22b8102817b000404c83310051000622580010dea18fc2a540018dea088c2c7808b0a3e089404c8029067a115c2258519092a1154136826509aa134c39c83190a820ec405e835f027a078c3678000817b115c1d1853f08d10266045844b013206a4191845509aa12bc0648487055a115c05e84d0835302642318028810b021416840c98c261de430140bd84161bb403e87410f350266111859c811700a41b982230052022c2258073017a1bd4232845509b612e404c40bd8c7e152c02cc09300b1022e2258029011606a422a84d5090e02f411380c8817b112c0d4845509b612e41118029017a0dcc03982c7069a09220d4c02906e614ca064c45708960794105854a817b112c045845509aa12f401480c9047206a405e837302b90326225808b08aa135406480b70c250326014808b053e1184225845509aa121c269822308ae0f4403e81a9043a032214fc3730a9508e6243822780fa0244111858d07a2163a05bc5f7092e180a045c0290126022c10585328117112c045845509aa00a4049845709521c4424c85408117112c22a84db0972088c045855f0e2201cc04cc2c70491022e225845509aa12f42578029012606a41d18711016e026404586388353082c37a4029835213f40d48029045a15220d4c029035107861f783c883770d240d341a9844a13d20a8c1510a8e053c2ae40c98b1e162c336858c80cf0b5c39940298b9613fc014832300cd02762b3860f0c1602742f040298a1e112c22a84d5005212bc3bc40298996019c0648457089600a41138711053e08e4239868b0a1903260348205041607a405081a909461b440b481cd019106a605383ea805300a42e3802909fd029e0ea80a6817b0e8c04c4077837605a2014c32500ee115426a832508ae019c01480bd0b7616f42e282f3074a040e3218470817b144411383a50a12142c17981e10dda141205dc0bb017a01b40238111020501de03b871100cd02de05b8480814f06ac0d886d10c7501de03b85a908aa136c25c84d5053e17440d485610b8a171c2de8457014e194c28a84650b8106a603382050416079c05085c50b8e16f4053851503aa06a214fc5cd09e509262c78597014e166a0aec15d024d09161d382e484870cf42d34241848a0e7211dc361099907961b084d0823b0c0414f40ff88ae11b2053c44d014d02de00484f88133129c07f81fa80ef019c034c06901320b1c1b986ed08c601dc3cd853508c218fc216823a80d3136404c8069048602dc00185d7089602640348243016e000c2978711023a18fc29c411d8ace09042f0406989b20b1c18581e5016e090c37684d90132118408e806909aa1154216844b0a4d01a623084af0eda183404580690be9079638880b78dda026405b84d903c9090e014847309b20b1c185809909b2090c230876d0c21090e26a84550896172a11cc4f3049213da10ec3a30471079611385b70486148a05bc4f304861412044c7990bc500a604c80290dda09e4297845f08a207940b186fd0432) (ReplayFast.packedGroup 6 0x111c0988040800302741898000808311bc20284b50b31000e0d684d0800304c4045800101c21b7c283822b069a0d9c223845509aa121c1338095062a07fc2cc859b080a11ba000c09d0002000c2af846703c20f1c21c83c9026204bc02080ef010602b43278302808304bc05c83c6800704c404e808b00820574001855b00c2009a020c0cd0002027c045826102620194130845509aa12f427c80bd0c020d9c0204065813a022c098800101e2133c03280c6819b157c04e4027804e115201ac035034502e61d683ab019a02e4041800e81e31dfc074824f049a03c426040ef878e07841d68713006a066a05cc03506ee06bc0d8823501710336082810b01ca00d4389409d81160c2404e80cd07c604c404584e104c2039e3f780c681bb15541148596819b022c098809d08e609843f784b1018f134422b8632818b1ce42548663068d030e0ad83be813b04c4045863d0fde184406084750139030604a84d508aa10a41a74095890e0252040c0810b39027622a84d509a202741338256813f027c1e340bd84c2156c26840b9878e0f240a28476816b037432e80d6814f07bc34b40a1824a003c2218277066900b62288705005a06640cb86dd0d96052402880cd04420c9c12d408d81a6023204fc0b10676091204ec49308ae193203cc2990f0e062c27182d5009e01e204dc08b06d902562188492811713640454091800e156411685168117001c32a40898dd20872042c3af0ca101de06f82b880eb17b417a8106800f1364003407181960a12000c131000101b620483fe80c717b42c0835280c3111c318404984a219d2020c09d0c19009e04a84d4804317941b085e0803f1cdc23584ed06521d1200bc31b0e4210ec0c6400b84d61842003c00b08ca0004102801706e6005c00f809b000e07a4010813107d5008601084a301de009a00fc6ed040a005c1b980170136082c00381eb008202e4024800b002e027c00f8275068a128c0b0812b00c5007e024847b02da071c03082c90b7e009c00f4061809211ec0b681c7002e027c0f5804100161034095806080c7030428b406181720d1428b80890189012600b83730136110421e804100920f5c1e986510001012610583e5002e01f404f806100021b04024406180020f5400b83e50082002c206840f0256018415080ba80c3051c0f580b9013e0d140fb807d000e018406180c7042101860a3834503ee021403040418dda0814227800b002e110c0368071002e026c00b800b089e110c036806303d6153c13b813507be071c25d8041000e030c14b839707090106003813504ee110c2278397003e0e4426380c700821a0c19a406d89d60dc404d82590fda039a031c00b002e01c400b809b00da002c1f280170df6082c050806280db0f94221844f0016005c1e9809b00da061c1b887ec80db01b4038c0910676045a036c00703d6110c22786fb034e01c40368391066901b60f5844300ea01b405a8107009a16d401d82c1047101c6221844f01760b3c153840f07220cd403a817900c701f4024c5b900c1002e376800a801b03a418382a106ad002e00b809b002e01c4031800d00160002020c0150275002e1da800b07fa08140c7825908f5003600b807100c601da005c00700160034360808b041e0a840c98049009a0104053407787d20f9c31680010d820ed41fe82a10e220ac4308826b0ec201da038c06300e20286360800080e3005c0388063014209741fe80008177110c0d4407180e20002053c0f7021204e408340718262018c00b80710e220b9c1f5828106e60d22038c3b500e218dc1ed407185ce1c4431b83e106e605c41a4828480c7005c04d801700c60284006825d017600041c5807106e6029a05dc0010262005c1b980bb00c600341ec8007094502ee03183d307d5028612c809a80c7018c0508467083a0ada052c3b50d22084a050c01700c6026c14b8000811b005406a810a81170ed40384089823e0a02031c01700c60814221844104c6026a031c01706e6018c00b809b001a0bac08087110692031c0d94063840a005c04d8007087a022438680bb001a0234167814701160b9c174841b00c616aa046c3fb0331022e14282810e1605cc0b881f7033e1582044c0170e220d0c21e801701361c4412f800b037501fe012813301b5005e191801680ef18441fa879108a9005e00b8463041601f408180618c5a18441358315093e128425984dd08aa10ac1dd404781120432010c17d00ee05ea00cc401038a0ff200bc017004e00840f1828f002e009c01081e30dda005c013870b00c206c405e40178dda005c023808b04160c8c052807d0032023428b80c500fe0e6c15e408d8646029400c807500da14f4316861104d61aac34c80fb0d59022e023820b0646005c052801900fa0e5c15e807f8c5a1c5403f879b046e0a2203fc07f0bde1842036c1110349011e1028443063205a410580a1040a07a400b84650646088c1cc80010a02082c19b806d040a07a404681eb0886051c02380f5072e0e440458123044a09d42bb4169851e02f61058017040a000405083cb066e0c5c13c80c3008e155c05e84ac826b10f42924017802e000208fc063004d03be0248168802f005c0638467014e0f9c2ed40c7804e1c2c03081b08187079c1e586910471022e061851680e30fe41fe4047801603ba021c04d008e)) (q (ReplayFast.packedGroup 6 0x3c37c80b108a6009c375804f00ee0474277877303ca0b3203bc07708aa1354257806705620334249876d03fa16c203ac543015a05ea007c2df0052114c01380e108ce075400785750d12055c0af82e100ea109a007c0270052038423381d50162013c0be81770356008c0ab8143001e01d62018631088e0f14380404f82be08ca007c1890d821984007830504aa160402786b080530b7c040802903aa1ccc03a8027067e039436340678e8617f42d9860a8053020403a826108aa136c12980b70076019c014408180ea02040e7407580ea119c04982af03aa009c06c8176810703340eb849280eb038423381d5004e006c0be817702b61b4c04383188037008c00d402789b2009c16f402f88a200fc10c83e1015e1a92013c02f08ca0ee41f58007004e00bc1848039867606f2017c0a9007200bc013846707ce075403a815702e2131439982ad0c2209ac318870109aa136c24384b9061a0c542c282f100fa09c405a84c90e5501d6013802f08ce0f9c00381d5007215d41ba85430496077439981ab0f9205fc308826b01421234247848909b608c438085f08073009c00384e1061100be0038039014a00e4070802700ea0f9c0ea807708aa135424381b1035600bc041809901c61dd41bd874903820dd2050c0b106ea05640ba81c30e2e00742c080b304e20a2a041c0770b66184203bc447020101d601380b10772038422983eb02c600fc0e88375060617ec0f78075039a05cc01a8581014101d61dc83eb02c6009c058803f03de17ec229830306ea0744212817500460f0c050827701560f8201cc0e1004e1be40544027800e0c2401380390b5e0ee4013803901a204bc34f8083006e01d401d83eb08a2058c02a804d01b61ccc280810904de01da068c5af08cd01d60b98732809b01341c080af00ea085a013c039000e009c22883e702c6034402c81cf09aa12bc243806301ca0f041dd87770866039c0e980c701d9039e0b18451090e12bc00380e702ea009406380e507761ddc21980ed8b320804188860c81cf03941e04063800e01640e784db04a61354243804d070202bc08d821702b204640908063025a033406981750396039c20b82db0131039e11e85a5027a1342072c26b04d217d2068c02707ce119a013c3b907d6119406880e504c2009c05c826901cd0396068800707720fac130845509aa009c05c85b300d21a54072402788c2117401340e581ca1632068c03907720fac15781d50126034406cc15b0cd5034604981750d1a0c840688158818f1b3404240a9800e0c2201cc0070612001c01c80d908a2058c05480e101ae036c05dc0c7008e02ec0768351049a0b2a076c1cd02c61144181817500460154064805108f902ee00380c7008e035c05d80df0521031e0e784d501da1f5c06340ed8eda1f1a06dc085081e103405d40d7839e13540268381015e1f2410b815900c6033402384928177037c02986c5006601aa054c0d902c61144181800700720cfc07080a9039a074c0b980bb0d8a04dc05a865b05760af205dc381015e085c17a80da815300e406c83e701c202a4156816308a20c0c0ba802300aa02ec07683e08177001c20181ab02fe1fbc07f8632815300e406c8007067e058c2288085081e103405481750d8a0e0405780d7042e1a8c05d40a982c611441818007004a008c36680a901ad03b6371866681b30ee41f5846501b1039e22a82ab09aa185424386f10c190366003803904c21154040c4d5090e020206bc0af01b2044c10b403980720f9c2338065867a02540b18451063a01ec02880bb03da01941d884448177095417a80af0175014602881c90fbd02ee0b1803f01b602b601183c280f7058c23e832b03de173a036c2fb06a20aa4331831e80730ee41f5846501c20ee41f581d500da075c05d817102be056c00d803900f603b420f84e9001d01ee0ad817105f60d440b782270cc600cc056807b0f26035a05dc2fb03aa05d439c808781a60c7a036c00704c203841dc83eb03aa01b40b8815f02b6039c01cc01b02ce021a00dc039012e006a043c6d30632021c21c82150176003c331807b01ae1b6408a810f0e3e03ca05dc6c1052e07d2043c6d3017607c40568087043601ea05dc6d3001e1b0c360829704fe02ea036c00704c207540ba80250046039c0b3806d03de1aca036c6d30632034c0688551042e17ec007806d0bda01ea014c6250c1e00a430b40b784c2115426a80b70c2203dc30040a58dbe141c0c180ee805700ac03480f4811f0ebc27884070716023c0c282930251003600680a481ab034c06a869e81cb118408185e0811f00dc04780e501060412084c5b5037e1f941c2408f8d820ffc0c8800e806f023c01b410388b608fc24941018202192a040c6270c2202041e88618820319940c1865681f709ac34040998bea09ac04c40e1800218b404d84d901c103de22485b281c31fbc07040c184d60302070c0e10c0102e62fa80b90bed03d62cf80b90b4103c63e1858e81df19bc2c940e180d20dac29e40cd88b21882036c04d038601b205ec153072501a6134806908aa10a434e40618726054c03040b984d60f32053c27107c101961d98064813b0ecc053409585fa0c62045c459043d01960f9814c8063112401840618afa15e40c1857a8083012c2df825a80031e2c045809d0abe0004283822b076e) (q (ReplayFast.packedGroup 6 0x42338003013e0c22000c003069a000c163800704c218d400082c70c62001431940078262000a002c45509b6094c02440038c5a000c04883090007136416f800f0006138400380090342011c0024009800e000c27082ad001e0012003c0030772001c058833b007201fc0978465058a0fac0ec837900a6057c1ba857509ae05da003c003001e13843878005899e0e4c25b80c10b61000e0018005001210dc37f8007001e115426a85590016115426a84af001e011c00683690a3609ac3af400d801e159c0a5860d0ed60bbc02e84bf0df9002e005814f07261db4289400b8eda159a004c6c9000b001400484df001e1274224845509aa12bc011826b07810026002800904c2115426a84af0c2209ac3c4863080130024002800302c6003c0e784d5090e10dc005858f0b1a1db4179863f04d603ec1b485990622164428f83af00fa04bc006400b801e073c26a8487095e002c00883c0801b1144042800d05321e0428e801903de00ba004c0050012003c130845509aa167425780130eda09ac3c182b48027182c1c6856680130cfc0b5800f08a2058c23383e70d7219cc1f981cf02ba135424981cf09aa12bc19f800f041a0ab4004802d0d7a05040da847f08f2004c21b82b50042005412081810411004e2cc807303021d743bb801302a9005622a84d5095e0aac3c18598802300541dd4005800a119400884df08921154007802b01ba135425780230e85004600284650022098422a84d5001e00740938083000a0074001800f002e0bec0af815b018a13a41a8829501d60b8200bc7390952034c0bd81750846065415e4011800a003c00e812700060f9c00d8027039e020c26a4005800a137c224801d001e0ee41f88011003601ac13980dc8023115426a8483095e049c1ca802307260ef40eb8365086a12a4037851e800b003c00e80030772005c19e843f02b600141f5817702f60044012831b09ca0caa008c17702f6028c01284e5042d001619e843f02b607bc04a845100f60c74013803f00a202bc06f82a902b607bc01f8451000a004402084e5007a05d402f82a4802f00ac130845509aa120c25783b907d605ac007801d024e007c00b8082803f0ef40148743086a01f41018596802f003c00e8127000602fc1068017012e032400f803302a6165c2c9858f0062147a019c51b0ae215a42b6803184e60d9433887c28057003c00e81270006009c0eb802b017a0334078402b8ad215ac22c87c2804f0bec03684a906960aa4331401d8006003c1dc80930aa20074232802709be11240118495098600ac06e83ed04fa09cc35a402b88a2023c044838a804f00742328093017e003c106816b004e098422a84d5095e005c014c743094a188c1c984a906b2187200bc26108aa136c25c80170b2e163c11783a104e600c424283cf036e015c09f401782a615c41d084a9002d009e049855107ce0d542c183b30a89008e1dc8150803b0164233401782a607e42b885690ada022c2b54011813a070c06182548007005c00180110c7a0072008c0030022007600780b900d208dc1fb40118006003c00880e504c2115426a84af090e019c3c483bb0a6e005621980228023000c072801d001e00440e784d509b612bc243848f07821ddc1dd839f0866008c00a8598803b137c1c480f7093900560b1801502f60f9c0b18175025e009c02182cb03a21394025805b0216041c06580e9070e19fa00ac16308a2007400a80250516013436680a6804f058c228812f02f605d402184d7042e010c04281b902160f4c0df80708047054c10083110acd004600880178dfe0382008c00f0022118421083f7030602e2008c00f00561c3c03040038006003c070812f01261bbc12140038d92004400b8261001e038404984550006135425284af0e860bdc0fe858a800712a40668002802f003c07082df01260f9c0b1817b011a005a008c0bf001e009c0708023072a137c2248010804711440b18023005205d2011c093002a008c046810b0dee017c36b402981261a3419084430656033c32484e4804f003c1dc80bf04c20fac070802700220e52013c093004e0234190402782f605f40af81db06661922007c4d90612003c16f401b88a20cf404a831d0a42059421f401188aa137425584db04a613542458389085e0d8c16c83a904d218ac0fe82b301fa01142cd400f801e009c0b1801103aa05da008c00f02c6009c00883df00e90046007845102c60c0c0138467002204bc00d803700aa15fc37481fa8037004400d80230069006e00784670022016422881630606009c02a83dd0afe0b4c03181cf0d8a039c26a401188ce003c0b1845101c200a403280d7018e02ea007c2df001e1194007801101620cec03f8027003604bc16281d906f2013c029401b801e004423980e1001618c4223870109aa12bc0194011801e1194130800f0036004406e8059093a115413584d5095e1e22008c00f003603e405f8027033a05ac02c80770076002c36380d5002101de007801b00b202da00dc261001e009c00d84df08aa1354257848701ba0e8413982ff00d61274135868e80d70cf404a852880370384130801b039e1354257800b00670aac1dd8789073e091c34d804700f218ba014c2e30066074c035401b8036009c007833d012a1b9c0ad817b06321b94190400f85be003c23385af0052) (ReplayFast.packedGroup 0 0x4d84d905be00041a680028003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13742 : (runProg 6 (evenMask 217) (s13742,get4 s13742 0) p13742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h54 h63 h64 h82 h94 h96 h98 h100 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u67 := (R (R (R (R Z4466 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have u69 := (R (R (R (R Z4468 u32 32) u63 63) u96 96) u127 127)
  have u36 := (R (R (R (R (R Z5597 u32 32) u63 63) u96 96) u100 100) u127 127)
  have u60 := (R (R (R (R (R Z5652 u32 32) u63 63) u96 96) u124 124) u127 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s13742 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u28 Z1302 28),(R (R Z2770 u118 118) u125 125),(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z459,(R u36 Z1819 36),Z3534,Z6788⟩,⟨Z677,(R u121 Z2121 121),Z4807,Z677⟩,⟨Z1032,(R Z2450 u127 127),(R (R Z5314 u32 32) u96 96),Z1032⟩⟩,⟨⟨Z179,Z1393,(R u128 Z2922 128),(R (R (R (R Z5631 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z486,Z1914,Z3713,(R Z7261 u44 44)⟩,⟨(R u71 Z751 71),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R Z4951 u63 63) u127 127),(R u71 Z751 71)⟩,⟨Z1079,(R u57 Z2509 57),Z5364,Z1079⟩⟩,⟨⟨(R Z296 u69 69),(R u62 Z1509 62),(R u121 Z2962 121),(R (R Z5716 u63 63) u127 127)⟩,⟨(R u28 Z552 28),(R u7 Z1997 7),Z3806,(R (R Z7801 u52 52) u98 98)⟩,⟨(R u1 Z823 1),(R Z2290 u100 100),Z5015,(R u1 Z823 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5436 u32 32) u96 96),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u65 Z1704 65),(R u62 Z3193 62),(R (R Z5822 u63 63) u127 127)⟩,⟨Z628,Z2059,Z3868,Z628⟩,⟨Z950,(R u62 Z2360 62),(R (R Z5209 u32 32) u96 96),Z950⟩,⟨(R u57 Z1248 57),Z2665,(R (R Z5511 u32 32) u96 96),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1339 u82 82) u94 94) u122 122),Z2854,(R (R Z5611 u32 32) u96 96)⟩,⟨Z472,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3591,(R Z6865 u44 44)⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 Z2128 121),(R (R Z4828 u32 32) u96 96),(R (R Z703 u94 94) u110 110)⟩,⟨Z1056,Z2463,Z5333,Z1056⟩⟩,⟨⟨Z247,(R u60 (R u28 Z1409 28) 60),(R u57 Z2938 57),(R (R Z5638 u32 32) u96 96)⟩,⟨Z491,(R Z1922 u69 69),Z3756,(R (R Z7288 u44 44) u52 52)⟩,⟨Z785,Z2232,(R (R Z4966 u32 32) u96 96),Z785⟩,⟨(R (R Z1123 u82 82) u94 94),(R u121 Z2538 121),Z5375,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u62 Z1520 62),(R u60 (R u57 Z3021 57) 60),(R (R Z5737 u63 63) u127 127)⟩,⟨Z574,(R u71 Z2013 71),Z3830,(R Z7823 u44 44)⟩,⟨(R u65 Z854 65),(R (R Z2294 u100 100) u124 124),(R (R Z5089 u32 32) u96 96),(R u65 Z854 65)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),(R (R Z5440 u32 32) u96 96),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u36 Z1724 36),Z3325,(R (R Z5870 u63 63) u127 127)⟩,⟨Z635,(R Z2078 u100 100),Z3876,Z635⟩,⟨(R Z969 u67 67),(R u62 Z2367 62),(R (R Z5238 u32 32) u96 96),(R Z969 u67 67)⟩,⟨(R u121 Z1270 121),Z2705,(R (R Z5517 u32 32) u96 96),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u28 Z1347 28),(R Z2875 u127 127),(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z478,Z1899,Z3658,(R (R Z6879 u44 44) u52 52)⟩,⟨(R u71 Z736 71),(R (R Z2160 u44 44) u58 58),(R (R Z4833 u32 32) u96 96),(R u71 Z736 71)⟩,⟨Z1067,(R u128 Z2486 128),(R (R Z5344 u32 32) u96 96),Z1067⟩⟩,⟨⟨Z288,Z1469,(R u57 Z2943 57),(R (R (R (R Z5646 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z529,(R Z1949 u54 54),Z3778,(R (R Z7508 u44 44) u82 82)⟩,⟨Z799,Z2239,(R (R Z4983 u32 32) u96 96),Z799⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R u121 Z2547 121),(R (R Z5381 u63 63) u127 127),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1601 u96 96) u127 127),(R u121 Z3059 121),Z5765⟩,⟨Z581,(R u71 Z2021 71),Z3854,Z581⟩,⟨Z879,(R (R Z2342 u110 110) u125 125),(R (R Z5120 u32 32) u96 96),Z879⟩,⟨Z1215,Z2643,Z5465,Z1215⟩⟩,⟨⟨(R u65 Z421 65),Z1765,Z3375,(R Z6647 u52 52)⟩,⟨(R Z647 u69 69),Z2083,Z3881,(R Z647 u69 69)⟩,⟨Z1006,Z2428,(R (R Z5242 u32 32) u96 96),Z1006⟩,⟨(R u121 Z1277 121),(R (R Z2718 u100 100) u124 124),(R (R Z5580 u63 63) u127 127),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1389 u92 92),(R u128 Z2909 128),(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z482,Z1905,Z3677,(R (R Z7012 u44 44) u98 98)⟩,⟨(R u71 Z745 71),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z4908 u32 32) u96 96),(R u71 Z745 71)⟩,⟨(R Z1074 u69 69),(R u128 Z2499 128),(R (R Z5348 u32 32) u96 96),(R Z1074 u69 69)⟩⟩,⟨⟨Z292,(R (R Z1496 u94 94) u125 125),(R u121 Z2955 121),Z5710⟩,⟨(R Z543 u67 67),(R (R Z1974 u110 110) u118 118),Z3789,(R (R Z7628 u44 44) u52 52)⟩,⟨(R Z809 u96 96),Z2272,(R (R Z4987 u32 32) u96 96),(R Z809 u96 96)⟩,⟨(R u71 Z1158 71),Z2560,(R (R Z5432 u32 32) u96 96),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z361 71),(R u65 Z1698 65),(R u62 (R u57 Z3130 57) 62),(R (R Z5785 u63 63) u127 127)⟩,⟨(R Z595 u92 92),(R u36 Z2041 36),Z3861,(R Z595 u92 92)⟩,⟨(R Z938 u3 3),(R u62 Z2351 62),(R (R (R (R Z5126 u32 32) u63 63) u96 96) u127 127),(R Z938 u3 3)⟩,⟨Z1227,Z2658,(R (R Z5498 u63 63) u127 127),Z1227⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z1813 u67 67) u100 100),Z3489,Z6759⟩,⟨Z652,(R u121 Z2112 121),(R (R Z4786 u32 32) u96 96),Z652⟩,⟨(R Z1019 u82 82),Z2434,(R (R Z5267 u63 63) u127 127),(R Z1019 u82 82)⟩,⟨(R u28 Z1290 28),(R Z2744 u54 54),(R (R Z5600 u32 32) u96 96),(R u28 Z1290 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1313 u58 58),Z2825,(R (R Z5608 u32 32) u96 96)⟩,⟨Z467,(R u36 Z1822 36),Z3564,(R Z6789 u44 44)⟩,⟨(R Z699 u94 94),(R u121 Z2123 121),(R (R Z4812 u63 63) u127 127),(R Z699 u94 94)⟩,⟨Z1050,(R Z2451 u127 127),(R (R Z5326 u63 63) u127 127),Z1050⟩⟩,⟨⟨Z181,(R u60 (R u28 Z1398 28) 60),Z2923,(R (R Z5633 u32 32) u96 96)⟩,⟨Z487,(R Z1919 u69 69),Z3722,(R Z7265 u98 98)⟩,⟨Z754,(R Z2210 u44 44),(R (R Z4953 u32 32) u96 96),Z754⟩,⟨Z1082,(R u57 Z2512 57),Z5366,Z1082⟩⟩,⟨⟨(R Z298 u69 69),(R u62 Z1510 62),(R u121 Z2963 121),Z5725⟩,⟨(R u28 Z554 28),(R u71 Z2007 71),Z3808,(R (R Z7808 u44 44) u98 98)⟩,⟨(R u65 Z849 65),(R Z2291 u124 124),Z5017,(R u65 Z849 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z5437 u32 32) u96 96),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1706 u98 98),(R (R u62 (R (R Z3194 u54 54) u58 58) 62) u64 64),(R (R Z5834 u63 63) u127 127)⟩,⟨Z629,Z2071,Z3873,Z629⟩,⟨Z952,(R u62 Z2362 62),(R (R Z5222 u32 32) u96 96),Z952⟩,⟨(R u57 Z1251 57),Z2693,(R (R Z5512 u32 32) u96 96),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z2855,(R (R Z5612 u32 32) u96 96)⟩,⟨Z473,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3620,(R Z6867 u52 52)⟩,⟨(R (R Z704 u94 94) u110 110),Z2154,(R (R Z4829 u32 32) u96 96),(R (R Z704 u94 94) u110 110)⟩,⟨Z1058,(R (R Z2475 u44 44) u64 64),(R (R Z5341 u32 32) u96 96),Z1058⟩⟩,⟨⟨Z267,(R u60 (R u28 Z1410 28) 60),(R u57 Z2939 57),(R (R Z5639 u32 32) u96 96)⟩,⟨Z492,(R Z1923 u69 69),Z3762,(R (R Z7373 u44 44) u98 98)⟩,⟨Z788,Z2236,(R (R Z4980 u32 32) u96 96),Z788⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R u121 Z2541 121),Z5376,(R (R (R Z1124 u82 82) u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z1553,(R u60 (R u57 Z3022 57) 60),(R (R Z5746 u63 63) u127 127)⟩,⟨Z576,(R u71 Z2016 71),Z3833,(R Z7825 u52 52)⟩,⟨(R u65 Z856 65),Z2316,(R (R Z5116 u32 32) u96 96),(R u65 Z856 65)⟩,⟨Z1182,(R Z2634 u52 52),(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127),Z1182⟩⟩,⟨⟨Z386,(R u36 Z1726 36),Z3335,Z6111⟩,⟨Z641,(R Z2079 u100 100),Z3877,Z641⟩,⟨Z970,(R u62 Z2368 62),(R (R Z5239 u32 32) u96 96),Z970⟩,⟨(R u121 Z1271 121),(R (R Z2713 u100 100) u124 124),(R (R Z5518 u32 32) u96 96),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u28 Z1349 28),(R Z2876 u127 127),(R (R Z5619 u32 32) u96 96)⟩,⟨Z479,Z1900,Z3672,(R (R Z6955 u44 44) u82 82)⟩,⟨(R u71 Z739 71),(R Z2161 u58 58),(R (R Z4834 u32 32) u96 96),(R u71 Z739 71)⟩,⟨(R Z1070 u69 69),Z2487,(R (R Z5345 u32 32) u96 96),(R Z1070 u69 69)⟩⟩,⟨⟨Z289,Z1472,(R u57 Z2945 57),(R (R (R (R Z5649 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z538,(R Z1950 u54 54),Z3780,(R (R Z7518 u44 44) u82 82)⟩,⟨Z802,Z2240,(R (R Z4984 u32 32) u96 96),Z802⟩,⟨(R u7 Z1139 7),(R u121 Z2548 121),(R (R Z5396 u63 63) u127 127),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1602 u96 96) u127 127),(R u121 Z3060 121),(R (R Z5767 u63 63) u127 127)⟩,⟨Z587,(R u71 Z2022 71),Z3858,Z587⟩,⟨Z882,(R (R Z2344 u110 110) u125 125),(R (R Z5121 u32 32) u96 96),Z882⟩,⟨Z1220,Z2645,Z5467,Z1220⟩⟩,⟨⟨(R u65 Z422 65),(R u36 Z1773 36),Z3382,(R (R Z6695 u44 44) u52 52)⟩,⟨(R Z649 u69 69),(R u57 Z2086 57),(R (R Z4738 u32 32) u96 96),(R Z649 u69 69)⟩,⟨Z1015,Z2429,(R (R Z5243 u32 32) u96 96),Z1015⟩,⟨(R u121 Z1279 121),(R Z2740 u54 54),(R (R Z5583 u63 63) u127 127),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z1390 u92 92),Z2910,(R (R Z5625 u32 32) u96 96)⟩,⟨Z483,Z1908,Z3708,(R (R Z7014 u52 52) u98 98)⟩,⟨(R u71 Z746 71),(R (R Z2185 u110 110) u122 122),(R (R Z4924 u32 32) u96 96),(R u71 Z746 71)⟩,⟨(R Z1075 u69 69),(R u128 Z2500 128),(R (R Z5349 u32 32) u96 96),(R Z1075 u69 69)⟩⟩,⟨⟨Z293,(R (R Z1497 u94 94) u125 125),(R u121 Z2956 121),Z5711⟩,⟨(R Z544 u67 67),(R (R (R Z1975 u98 98) u110 110) u118 118),Z3801,(R Z7639 u44 44)⟩,⟨(R Z810 u96 96),Z2275,(R (R Z4988 u32 32) u96 96),(R Z810 u96 96)⟩,⟨(R u71 Z1161 71),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5433 u32 32) u96 96),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z363 71),(R u65 Z1700 65),(R u62 (R u57 Z3131 57) 62),(R (R Z5810 u63 63) u127 127)⟩,⟨(R Z597 u92 92),(R u36 Z2042 36),Z3862,(R Z597 u92 92)⟩,⟨Z945,(R u62 Z2354 62),(R (R Z5156 u63 63) u127 127),Z945⟩,⟨(R Z1232 u96 96),Z2660,(R (R Z5502 u63 63) u127 127),(R Z1232 u96 96)⟩⟩,⟨⟨Z436,(R (R Z1814 u67 67) u100 100),Z3495,(R Z6760 u44 44)⟩,⟨Z654,(R u121 Z2115 121),(R (R Z4798 u63 63) u127 127),Z654⟩,⟨(R (R Z1020 u82 82) u92 92),Z2438,(R (R Z5276 u63 63) u127 127),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u28 Z1291 28),Z2761,(R (R Z5601 u32 32) u96 96),(R u28 Z1291 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z2826,(R (R Z5609 u32 32) u96 96)⟩,⟨Z469,(R u36 Z1825 36),Z3581,(R (R Z6859 u44 44) u98 98)⟩,⟨(R (R Z701 u94 94) u110 110),(R u121 Z2125 121),(R (R Z4813 u32 32) u96 96),(R (R Z701 u94 94) u110 110)⟩,⟨Z1051,(R Z2452 u127 127),(R (R Z5327 u32 32) u96 96),Z1051⟩⟩,⟨⟨Z184,(R u60 (R u28 Z1403 28) 60),(R u128 Z2924 128),(R (R Z5635 u32 32) u96 96)⟩,⟨Z488,(R Z1920 u69 69),Z3733,(R Z7267 u98 98)⟩,⟨Z758,Z2221,Z4955,Z758⟩,⟨Z1088,(R u57 Z2518 57),Z5368,Z1088⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u62 Z1518 62),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5729⟩,⟨(R u28 Z563 28),(R u71 Z2010 71),Z3809,(R (R Z7810 u52 52) u98 98)⟩,⟨(R u65 Z851 65),(R (R Z2292 u100 100) u124 124),(R (R Z5060 u32 32) u96 96),(R u65 Z851 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z5438 u32 32) u96 96),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u36 Z1715 36),(R u128 (R u126 Z3304 126) 128),(R (R Z5846 u63 63) u127 127)⟩,⟨Z631,Z2072,Z3874,Z631⟩,⟨Z958,(R u62 Z2364 62),(R (R Z5236 u32 32) u96 96),Z958⟩,⟨(R u121 Z1265 121),Z2696,(R (R Z5514 u32 32) u96 96),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1341,Z2863,(R (R Z5613 u32 32) u96 96)⟩,⟨Z476,Z1871,Z3653,(R Z6874 u44 44)⟩,⟨(R u7 Z714 7),(R (R Z2157 u44 44) u58 58),(R (R Z4831 u32 32) u96 96),(R u7 Z714 7)⟩,⟨Z1060,(R (R Z2477 u44 44) u64 64),(R (R Z5342 u32 32) u96 96),Z1060⟩⟩,⟨⟨(R Z268 u5 5),(R u60 (R u28 Z1414 28) 60),(R u57 Z2940 57),(R (R (R (R Z5642 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z522,Z1942,Z3763,(R (R Z7464 u44 44) u98 98)⟩,⟨Z795,Z2237,(R (R Z4981 u32 32) u96 96),Z795⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z2542 121),Z5377,(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z330 71),Z1590,(R u57 Z3032 57),(R (R Z5749 u63 63) u127 127)⟩,⟨Z577,(R u71 Z2018 71),Z3835,(R (R Z7828 u44 44) u52 52)⟩,⟨(R Z859 u82 82),Z2320,(R (R Z5117 u32 32) u96 96),(R Z859 u82 82)⟩,⟨Z1209,(R Z2635 u52 52),Z5454,Z1209⟩⟩,⟨⟨(R u65 Z415 65),(R u36 Z1728 36),Z3337,Z6151⟩,⟨Z644,(R Z2081 u100 100),Z3878,Z644⟩,⟨(R u28 Z972 28),Z2401,(R (R Z5240 u32 32) u96 96),(R u28 Z972 28)⟩,⟨(R u121 Z1274 121),(R (R Z2716 u100 100) u124 124),(R (R (R (R Z5520 u32 32) u63 63) u96 96) u127 127),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1387,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5621 u32 32) u96 96)⟩,⟨Z480,Z1902,Z3674,(R Z6978 u44 44)⟩,⟨(R u71 Z740 71),(R (R Z2162 u44 44) u58 58),(R (R Z4835 u32 32) u96 96),(R u71 Z740 71)⟩,⟨(R Z1072 u69 69),(R u128 Z2490 128),(R (R Z5346 u32 32) u96 96),(R Z1072 u69 69)⟩⟩,⟨⟨Z290,Z1487,(R u57 Z2946 57),(R (R (R (R Z5651 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z540 u67 67),Z1954,Z3782,(R (R Z7550 u52 52) u82 82)⟩,⟨(R Z807 u96 96),Z2241,(R (R Z4985 u32 32) u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1141 7),(R u121 Z2550 121),(R (R Z5411 u63 63) u127 127),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1603 u96 96) u127 127),(R (R u60 (R (R (R Z3092 u44 44) u52 52) u58 58) 60) u64 64),(R (R Z5773 u63 63) u127 127)⟩,⟨Z590,(R u71 Z2023 71),Z3859,Z590⟩,⟨Z885,(R (R Z2345 u110 110) u125 125),(R (R Z5122 u32 32) u96 96),Z885⟩,⟨Z1221,Z2646,(R (R Z5472 u63 63) u127 127),Z1221⟩⟩,⟨⟨(R u65 Z424 65),Z1803,Z3458,(R Z6756 u98 98)⟩,⟨(R Z650 u69 69),(R u57 Z2089 57),(R (R Z4755 u32 32) u96 96),(R Z650 u69 69)⟩,⟨(R (R Z1017 u82 82) u92 92),Z2431,(R (R (R (R Z5246 u32 32) u63 63) u96 96) u127 127),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u121 Z1280 121),(R Z2741 u54 54),(R (R Z5598 u32 32) u96 96),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨Z141,(R Z1391 u92 92),(R u128 Z2912 128),(R (R Z5627 u32 32) u96 96)⟩,⟨Z484,Z1909,Z3710,(R Z7198 u44 44)⟩,⟨(R u71 Z748 71),(R (R Z2186 u98 98) u122 122),Z4927,(R u71 Z748 71)⟩,⟨Z1076,(R Z2502 u110 110),(R (R (R (R Z5351 u32 32) u63 63) u96 96) u127 127),Z1076⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1498 u94 94) u125 125),(R u121 Z2957 121),Z5713⟩,⟨(R Z545 u67 67),(R (R (R Z1976 u98 98) u110 110) u118 118),Z3803,(R (R Z7683 u44 44) u52 52)⟩,⟨Z811,Z2281,(R (R (R (R Z4990 u32 32) u63 63) u96 96) u127 127),Z811⟩,⟨(R u71 Z1163 71),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5434 u32 32) u96 96),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z364 71),(R u65 Z1701 65),(R u62 Z3182 62),(R (R Z5813 u63 63) u127 127)⟩,⟨(R Z598 u92 92),Z2044,Z3863,(R Z598 u92 92)⟩,⟨Z947,(R u62 Z2356 62),(R (R Z5195 u32 32) u96 96),Z947⟩,⟨Z1235,Z2661,(R (R Z5505 u63 63) u127 127),Z1235⟩⟩,⟨⟨Z440,(R (R Z1815 u67 67) u100 100),Z3498,(R Z6785 u98 98)⟩,⟨Z666,(R u121 Z2117 121),(R (R Z4800 u32 32) u96 96),Z666⟩,⟨(R (R Z1022 u82 82) u92 92),Z2440,(R (R Z5297 u63 63) u127 127),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u28 Z1299 28),(R (R Z2766 u118 118) u125 125),(R (R Z5603 u32 32) u96 96),(R u28 Z1299 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2852,(R (R Z5610 u32 32) u96 96)⟩,⟨Z470,(R u36 Z1831 36),Z3589,(R (R Z6861 u52 52) u98 98)⟩,⟨(R (R Z702 u94 94) u110 110),(R u121 Z2126 121),(R (R Z4827 u32 32) u96 96),(R (R Z702 u94 94) u110 110)⟩,⟨Z1054,(R Z2453 u127 127),Z5330,Z1054⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u60 (R u28 Z1404 28) 60),(R Z2927 u118 118),(R (R (R (R Z5637 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z490,(R Z1921 u69 69),Z3739,Z7273⟩,⟨(R Z779 u32 32),Z2230,Z4960,(R Z779 u32 32)⟩,⟨(R Z1101 u54 54),(R u121 Z2535 121),(R (R Z5372 u63 63) u127 127),(R Z1101 u54 54)⟩⟩,⟨⟨(R u71 Z320 71),(R u62 Z1519 62),(R u60 (R u57 Z3020 57) 60),(R (R Z5731 u63 63) u127 127)⟩,⟨Z573,(R u71 Z2012 71),Z3829,(R (R (R Z7813 u44 44) u52 52) u98 98)⟩,⟨(R u65 Z853 65),(R (R Z2293 u100 100) u124 124),(R (R Z5075 u32 32) u96 96),(R u65 Z853 65)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),(R (R Z5439 u32 32) u96 96),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u36 Z1723 36),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R (R Z5865 u63 63) u127 127)⟩,⟨Z632,(R Z2077 u100 100),Z3875,Z632⟩,⟨(R Z966 u67 67),(R u62 Z2365 62),(R (R Z5237 u32 32) u96 96),(R Z966 u67 67)⟩,⟨(R u121 Z1268 121),Z2699,(R (R Z5515 u32 32) u96 96),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u28 Z1346 28),Z2864,(R (R Z5614 u32 32) u96 96)⟩,⟨Z477,Z1898,Z3656,(R Z6876 u52 52)⟩,⟨(R u71 Z733 71),(R (R Z2159 u44 44) u58 58),(R (R Z4832 u32 32) u96 96),(R u71 Z733 71)⟩,⟨Z1064,(R (R Z2480 u44 44) u64 64),(R (R Z5343 u32 32) u96 96),Z1064⟩⟩,⟨⟨Z287,(R (R u28 Z1415 28) u32 32),(R u57 Z2942 57),(R (R Z5643 u32 32) u96 96)⟩,⟨Z525,(R Z1945 u54 54),Z3776,(R (R Z7484 u44 44) u52 52)⟩,⟨Z797,Z2238,(R (R Z4982 u32 32) u96 96),Z797⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R u121 Z2544 121),Z5378,(R (R (R Z1127 u82 82) u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z331 71),Z1591,(R u121 Z3058 121),Z5761⟩,⟨Z579,(R u71 Z2019 71),Z3840,(R (R Z7844 u44 44) u52 52)⟩,⟨Z877,Z2336,(R (R Z5118 u32 32) u96 96),Z877⟩,⟨Z1212,(R Z2637 u52 52),Z5456,Z1212⟩⟩,⟨⟨(R u65 Z418 65),Z1729,Z3353,Z6159⟩,⟨(R Z646 u69 69),(R Z2082 u100 100),Z3879,(R Z646 u69 69)⟩,⟨Z1003,Z2402,(R (R Z5241 u32 32) u96 96),Z1003⟩,⟨(R u121 Z1276 121),(R (R Z2717 u100 100) u124 124),(R (R Z5565 u63 63) u127 127),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1388 u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5622 u32 32) u96 96)⟩,⟨Z481,Z1903,Z3675,(R Z6988 u44 44)⟩,⟨(R u71 Z742 71),Z2166,(R (R (R (R Z4837 u32 32) u63 63) u96 96) u127 127),(R u71 Z742 71)⟩,⟨(R Z1073 u69 69),(R u128 Z2497 128),(R (R Z5347 u32 32) u96 96),(R Z1073 u69 69)⟩⟩,⟨⟨Z291,(R (R Z1495 u94 94) u125 125),(R (R u57 Z2948 57) u58 58),Z5709⟩,⟨(R Z541 u67 67),(R (R (R Z1971 u98 98) u110 110) u118 118),Z3783,(R Z7601 u44 44)⟩,⟨(R Z808 u96 96),Z2269,(R (R Z4986 u32 32) u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1148 7),(R u121 Z2551 121),(R (R Z5418 u32 32) u96 96),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1604 u96 96) u127 127),(R u62 (R u57 Z3129 57) 62),(R (R Z5782 u63 63) u127 127)⟩,⟨(R Z593 u92 92),Z2030,Z3860,(R Z593 u92 92)⟩,⟨Z917,(R (R Z2346 u110 110) u125 125),(R (R Z5123 u32 32) u96 96),Z917⟩,⟨Z1224,Z2649,Z5476,Z1224⟩⟩,⟨⟨(R u65 Z430 65),Z1805,Z3469,Z6757⟩,⟨(R Z651 u69 69),(R u57 Z2095 57),(R (R Z4771 u32 32) u96 96),(R Z651 u69 69)⟩,⟨(R (R Z1018 u82 82) u92 92),Z2432,Z5258,(R (R Z1018 u82 82) u92 92)⟩,⟨Z1288,(R Z2743 u54 54),(R (R Z5599 u32 32) u96 96),Z1288⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z1392 u92 92),(R u128 Z2921 128),(R (R Z5628 u32 32) u96 96)⟩,⟨Z485,Z1911,Z3712,(R Z7223 u44 44)⟩,⟨(R u71 Z749 71),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z4939 u32 32) u96 96),(R u71 Z749 71)⟩,⟨Z1077,Z2507,Z5363,Z1077⟩⟩,⟨⟨(R Z295 u69 69),(R u62 Z1507 62),(R u121 Z2961 121),Z5714⟩,⟨Z546,(R u7 Z1987 7),Z3805,(R (R Z7799 u44 44) u98 98)⟩,⟨(R u1 Z814 1),(R (R Z2289 u100 100) u124 124),Z5002,(R u1 Z814 1)⟩,⟨(R u71 Z1165 71),(R (R Z2585 u54 54) u58 58),(R (R Z5435 u32 32) u96 96),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u65 Z1703 65),(R u62 Z3183 62),(R (R Z5815 u63 63) u127 127)⟩,⟨Z599,Z2058,Z3866,Z599⟩,⟨Z948,(R u62 Z2358 62),(R (R Z5207 u63 63) u127 127),Z948⟩,⟨(R u57 Z1242 57),Z2663,(R (R Z5510 u32 32) u96 96),(R u57 Z1242 57)⟩⟩,⟨⟨Z453,(R (R Z1816 u67 67) u100 100),Z3500,Z6786⟩,⟨Z669,(R u121 Z2119 121),Z4802,Z669⟩,⟨Z1023,(R Z2448 u127 127),(R (R Z5309 u63 63) u127 127),Z1023⟩,⟨(R u28 Z1300 28),(R (R Z2767 u118 118) u125 125),(R (R Z5604 u32 32) u96 96),(R u28 Z1300 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13742 ok13742)
