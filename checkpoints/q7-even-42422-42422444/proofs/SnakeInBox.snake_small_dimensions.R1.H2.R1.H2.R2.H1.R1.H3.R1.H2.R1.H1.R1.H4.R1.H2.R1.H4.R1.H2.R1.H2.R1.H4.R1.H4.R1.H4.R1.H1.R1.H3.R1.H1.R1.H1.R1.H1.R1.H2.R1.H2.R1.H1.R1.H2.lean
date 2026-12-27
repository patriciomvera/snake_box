import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s25150 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740900531290140) (lf 90117) (lf 90117)) (node (lf 11879686315) (lf 14362083414) (lf 11879686315) (lf 11879686315)) (node (lf 6107586627) (lf 138001460543550) (lf 6107586627) (lf 6107586627)) (node (lf 2089211) (lf 792721502327144480) (lf 2089211) (lf 2089211))) (node (node (lf 918828892453707908) (lf 1026922976333217832) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642742935) (lf 9372062992111659581512) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 7453205256490795139080) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 999900278654812216) (lf 3227943) (lf 3227943))) (node (node (lf 5973155861) (lf 9150422829054728552500) (lf 5973155861) (lf 5973155861)) (node (lf 55531042054213) (lf 1130480481410842632) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 7674521151578461880332) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 1400995) (lf 9150611981338590085174) (lf 1400995) (lf 1400995)) (node (lf 58829979623499) (lf 1130534358420930582) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 8781478922788425629716) (lf 62129856929871) (lf 62129856929871)) (lf 94565113888779))) (node (node (node (lf 106663500726404) (lf 131951865233436) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243495) (lf 868448) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 138004682096710) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140204511707358) (lf 87967910117408) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10403094675) (lf 109957605818408) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 9150666041026793046100) (lf 8120639529) (lf 8120639529)) (node (lf 1558297154224275482) (lf 792708305905909768) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 7674755369545411149892) (lf 3309873) (lf 3309873))) (node (node (lf 14698127515) (lf 9150503893848021368884) (lf 14698127515) (lf 14698127515)) (node (lf 117111747289221) (lf 1130525561388253192) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 6789149493632830849036) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 125356406571170) (lf 9150485882748046737466) (lf 125356406571170) (lf 125356406571170)) (node (lf 1495239061920104516) (lf 1130496975696117792) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584210993) (lf 6789122477532624715798) (lf 7584210993) (lf 7584210993)) (lf 786439))) (node (node (node (lf 1613957) (lf 9371909845535072895004) (lf 1613957) (lf 1613957)) (node (lf 3959857203) (lf 136355548954736) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 7453115184498247565320) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 7969822193439333613606) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626117) (lf 125351037239336) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 119853881753690) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853205) (lf 8191237149027105013768) (lf 14832853205) (lf 14832853205)) (node (lf 3244351) (lf 1071978764487688286) (lf 3244351) (lf 3244351))) (node (node (lf 88521223397525) (lf 1116991671688314932) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166964805) (lf 1130517865075179532) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498665) (lf 5903633724897170210836) (lf 57731273498665) (lf 57731273498665)) (lf 3539307)) (node (node (lf 15436529831) (lf 1144016568390074426) (lf 15436529831) (lf 15436529831)) (node (lf 8117504253868195217548) (lf 1130496976098770982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 7674755344256643710998) (lf 679987) (lf 679987)) (lf 119853881704455))) (node (node (node (lf 352267) (lf 837764092583575592) (lf 352267) (lf 352267)) (node (lf 169328549208084) (lf 9371927884122838220872) (lf 169328549208084) (lf 169328549208084)) (node (lf 53332287348821) (lf 7231799291609604079624) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 7969822198936891752496) (lf 3326223) (lf 3326223))) (node (node (lf 14429905047) (lf 102266124582956) (lf 14429905047) (lf 14429905047)) (node (lf 139650796044470) (lf 1144040757645852768) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612375) (lf 5534689831825006821388) (lf 140202699612375) (lf 140202699612375)) (lf 3490121)) (node (node (lf 1564833) (lf 126456051843126) (lf 1564833) (lf 1564833)) (node (lf 48933703852041) (lf 1130488178931875862) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500509225) (lf 7231844334202947633172) (lf 66527500509225) (lf 66527500509225)) (lf 3416479)) (node (node (lf 58827831894059) (lf 125358016593996) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843418185) (lf 1130517867088445482) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495)) (lf 85768349745180)))) (node (node (node (node (lf 286731) (lf 7527109337371195686940) (lf 286731) (lf 286731)) (node (lf 130303739125901) (lf 131955757547606) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 1130522266477199422) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 828750299346173984) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 13422362664) (lf 3288473613) (lf 3288473613)) (node (lf 855785096552431766) (lf 112157300359244) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441764553) (lf 720650714149552136) (lf 119311441764553) (lf 119311441764553)) (node (lf 3457321) (lf 7969903268128231079992) (lf 3457321) (lf 3457321))) (node (node (lf 5973155849) (lf 117659824472116) (lf 5973155849) (lf 5973155849)) (node (lf 97926681115941660810297348) (lf 1130491476527284232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007363) (lf 7010456379322219577356) (lf 15504007363) (lf 15504007363)) (lf 3490135)) (node (node (lf 12013854883) (lf 109963645616186) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1130500273828397082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 7453367392674450538516) (lf 69826438324303) (lf 69826438324303)) (lf 1026919677798285323))) (node (node (node (lf 1409392645) (lf 9371846795140289593372) (lf 1409392645) (lf 1409392645)) (node (lf 62125695672361) (lf 126459138850916) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 138002266128458) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040505) (lf 972865487422292000) (lf 1040505) (lf 1040505))) (node (node (lf 14161207443) (lf 1117002666804314152) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475188) (lf 9371927891819419615318) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610379350219) (lf 7674674271766769500168) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473717) (lf 936856481612562500) (lf 3473717) (lf 3473717))) (node (node (lf 12550627475) (lf 9150539922645040398388) (lf 12550627475) (lf 12550627475)) (node (lf 7822338331541218279556) (lf 1130485979237498892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 6789194529629104635916) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 125356406571140) (lf 963872581281824826) (lf 125356406571140) (lf 125356406571140)) (node (lf 121510062301387) (lf 1103486373048336416) (lf 121510062301387) (lf 121510062301387)) (node (lf 7583965233) (lf 7969714098252183502870) (lf 7583965233) (lf 7583965233)) (lf 16107044875))) (node (node (node (lf 581639) (lf 1116978477548699676) (lf 581639) (lf 581639)) (node (lf 12148170915) (lf 8043699260418551283784) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 5903624711100845686792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 7674701309857208188966) (lf 3293449) (lf 3293449))) (node (node (lf 810733704834072708) (lf 1035953265466703912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576148527) (lf 9371972930014716657754) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 972852292208869384) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 121506572230797) (lf 837769592691966006) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874311) (lf 1130485979774369812) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 7969669061156398088212) (lf 66527500755017) (lf 66527500755017)) (lf 3359091)) (node (node (lf 31338833174537) (lf 119860189937736) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898083468) (lf 1130507971215212582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 6125039693076896153626) (lf 2007219) (lf 2007219)) (lf 7114326027))) (node (node (node (lf 42333143932933) (lf 94564442800168) (lf 42333143932933) (lf 42333143932933)) (node (lf 1098979476296319124) (lf 8486529204579442917448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348809) (lf 675614717875765256) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375385) (lf 96764003139632) (lf 3375385) (lf 3375385))) (node (node (lf 3825393685) (lf 117659287601196) (lf 3825393685) (lf 3825393685)) (node (lf 5033746499) (lf 1144046255204073568) (lf 5033746499) (lf 5033746499)) (node (lf 139652943790294) (lf 6789068428839538032652) (lf 139652943790294) (lf 139652943790294)) (lf 3440973)) (node (node (lf 1826971) (lf 139650191573046) (lf 1826971) (lf 1826971)) (node (lf 99135754527523827993837576) (lf 1130496975025029142) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1630363545429098538) (lf 720657311219318804) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10469212171)) (node (node (lf 90068884532267569981440010) (lf 136353133035596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553310987325458780586000) (lf 1130534359763107882) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 855768598575562778) (lf 8523800663) (lf 8523800663)) (lf 7379472334386467536924)))) (node (node (node (node (lf 548899) (lf 112160655638556) (lf 548899) (lf 548899)) (node (lf 1062946280693907596) (lf 125358956118106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 1130534361105285182) (lf 14430134419) (lf 14430134419)) (node (lf 137455329968348) (lf 855771897110446112) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 5435957257) (lf 14630469672) (lf 5435957257) (lf 5435957257)) (node (lf 3825655861) (lf 1144026463994724428) (lf 3825655861) (lf 3825655861)) (node (lf 1117012018962530504) (lf 7231871349203642138632) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3375405) (lf 999900279326097464) (lf 3375405) (lf 3375405))) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 1103483072902791176) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 7674539165976971395084) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473755)) (node (node (lf 12148121763) (lf 119859250413626) (lf 12148121763) (lf 12148121763)) (node (lf 14631403723) (lf 137999044624410) (lf 14631403723) (lf 14631403723)) (node (lf 139654084813030) (lf 81370840350740) (lf 139654084813030) (lf 139654084813030)) (lf 12482723851))) (node (node (node (lf 10000343173) (lf 8412670146501176623132) (lf 10000343173) (lf 10000343173)) (node (lf 11216124826914795094032) (lf 139653278580836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834406084) (lf 1130534362313244752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991329) (lf 7010555472807673069606) (lf 991329) (lf 991329))) (node (node (lf 1220629) (lf 1117004865827602472) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1117010363385905238) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 7674701293364533772296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408183) (lf 999913472794427462) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 9371909858729212428340) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167501956) (lf 1130494775330652172) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15973802210) (lf 7969822179145682452492) (lf 15973802210) (lf 15973802210)) (lf 3424615)) (node (node (lf 88859811084653856798556166) (lf 8486484160886587736122) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 1130514567882424352) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990160) (lf 7969741119849947774998) (lf 132507124990160) (lf 132507124990160)) (lf 1080973869248479243))) (node (node (node (lf 79791760605864921497911300) (lf 9371972895929856196636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 954873078608461896) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 666607516339306504) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 91266445000742) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957683957892) (lf 1080990361923141672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1432179320012849198) (lf 1144034160576118874) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690034775) (lf 7674755336560062316552) (lf 53332690034775) (lf 53332690034775)) (lf 3162439)) (node (node (lf 121506572181645) (lf 9371783759039157452854) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 1130494775867523092) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 7010456383720266088468) (lf 62129454227529) (lf 62129454227529)) (lf 3506547)) (node (node (lf 57728186064937) (lf 13422641224) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214727) (lf 1130525563401519142) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795)) (lf 125351439925259))) (node (node (node (lf 81000834017446539126980612) (lf 12080021544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855654) (lf 8855473093253559795784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 7674539163777948139528) (lf 5973401673) (lf 5973401673)) (node (lf 3277083) (lf 7453367412465659838520) (lf 3277083) (lf 3277083))) (node (node (lf 5972959255) (lf 11543593004) (lf 5972959255) (lf 5972959255)) (node (lf 14161633475) (lf 1117018059967381604) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 7453151215494289850380) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 999903581619568790) (lf 9371864823832450269238) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 114912455598217) (lf 1130507970141470742) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177933) (lf 747678908983590932) (lf 16175177933) (lf 16175177933)) (lf 327691)) (node (node (lf 12483657899) (lf 14227865684) (lf 12483657899) (lf 12483657899)) (node (lf 131955422757064) (lf 1130525564072607792) (lf 131955422757064) (lf 131955422757064)) (node (lf 7986667575) (lf 6272640670563140157472) (lf 7986667575) (lf 7986667575)) (lf 6715425576528734748700)))) (node (node (node (node (lf 1597573) (lf 10469769244) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 138002265882694) (lf 1744981) (lf 1744981)) (node (lf 8523604031) (lf 882793494874718240) (lf 8523604031) (lf 8523604031))) (node (node (lf 1543675923) (lf 868392) (lf 1543675923) (lf 1543675923)) (node (lf 8120639543) (lf 963886874932985940) (lf 8120639543) (lf 8120639543)) (node (lf 136354006204616) (lf 7453250292487068925960) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522861) (lf 936853183077679166) (lf 3522861) (lf 3522861))) (node (node (lf 10404369013426366930954) (lf 139650057355316) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 125908377215173) (lf 137997836664840) (lf 125908377215173) (lf 125908377215173)) (node (lf 195720049893444) (lf 7231844329804901122060) (lf 195720049893444) (lf 195720049893444)) (lf 3318163)) (node (node (lf 15369412781) (lf 12483117114) (lf 15369412781) (lf 15369412781)) (node (lf 44535388921925) (lf 137999044902938) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 936830093333495828) (lf 1974385) (lf 1974385)) (lf 13690830859))) (node (node (node (lf 1155205) (lf 9371900838335818137628) (lf 1155205) (lf 1155205)) (node (lf 16107577516) (lf 139653412798566) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834291348) (lf 5460866824533992112136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3252619) (lf 7231952430489609371686) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 1117010363385823272) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 9150621006130030886998) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 882780298453483528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473723) (lf 1071978764487606342) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 1026919677798645812) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848774) (lf 1130511268005314572) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857387704486) (lf 7674755338759085572108) (lf 130857387704486) (lf 130857387704486)) (lf 3391851)) (node (node (lf 127005875298467) (lf 1144016568389992506) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 1103503965234642976) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 828744801788035094) (lf 974947) (lf 974947)) (lf 116555346771979))) (node (node (node (lf 13422895236) (lf 1144000075715657756) (lf 13422895236) (lf 13422895236)) (node (lf 1482805) (lf 9150548940839411433544) (lf 1482805) (lf 1482805)) (node (lf 118761685926038) (lf 5903633718300100444168) (lf 118761685926038) (lf 118761685926038)) (node (lf 3211535) (lf 7453313361573549899818) (lf 3211535) (lf 3211535))) (node (node (lf 5838921751) (lf 139646433312808) (lf 5838921751) (lf 5838921751)) (node (lf 12819325111) (lf 1117018059967332448) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 936823496263729160) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 990878240020267148) (lf 117659958689846) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745221) (lf 1130517865612050452) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139051561) (lf 6125039689778361270292) (lf 57731139051561) (lf 57731139051561)) (lf 3449251)) (node (node (lf 89464347826477860678582280) (lf 116561923440716) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449731143) (lf 1130507971483648042) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 720660609754202138) (lf 2040053) (lf 2040053)) (lf 1117024657037197323))) (node (node (node (lf 94568470126724) (lf 918834384642424872) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015777091751) (lf 1117002666804592712) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 6789122469836043321352) (lf 6510288981) (lf 6510288981)) (node (lf 3490077) (lf 882806689014251576) (lf 3490077) (lf 3490077))) (node (node (lf 2214764553) (lf 1116987273641721900) (lf 2214764553) (lf 2214764553)) (node (lf 42336097181763) (lf 1144040757645885542) (lf 42336097181763) (lf 42336097181763)) (node (lf 12986944728738332016672) (lf 5903633720499123699724) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391829)) (node (node (lf 1319068) (lf 8486484158687564480566) (lf 1319068) (lf 1319068)) (node (lf 118760746287240) (lf 1130517865746268182) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906480301) (lf 7010591491709087449108) (lf 15906480301) (lf 15906480301)) (lf 810742494416699403)) (node (node (lf 26941055131661) (lf 131955623329876) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1130517868027969592) (lf 1728595) (lf 1728595)) (node (lf 13872496543862660726840) (lf 747685506053357600) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 810733701947621404))))) (node (node (node (node (node (lf 155653) (lf 8486322014807327686684) (lf 155653) (lf 155653)) (node (lf 97318390292621) (lf 125358687682646) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 1130514569895690302) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 7231952427191074488352) (lf 2056411) (lf 2056411))) (node (node (lf 9961593105863934033926) (lf 1035930175722176552) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 855785096552530086) (lf 9371909871923351961676) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510288969) (lf 7674566185375712411656) (lf 6510288969) (lf 6510288969)) (node (lf 3260711) (lf 101162049650744) (lf 3260711) (lf 3260711))) (node (node (lf 3825475593) (lf 109963242962996) (lf 3825475593) (lf 3825475593)) (node (lf 55531042086981) (lf 1130484879457419272) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 6125012663782550487052) (lf 15504023779) (lf 15504023779)) (lf 3359063)) (node (node (lf 1466531) (lf 9150620988537844842550) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 1130491477735243802) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929839) (lf 7969849205141493235732) (lf 62129856929839) (lf 62129856929839)) (lf 1080958476085461003))) (node (node (node (lf 1089541) (lf 136349911810076) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 16107044960) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237843) (lf 1130517869235929162) (lf 121510599237843) (lf 121510599237843)) (node (lf 140204511707326) (lf 7674755349754201849888) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12013707411) (lf 1026930672914726952) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 981902372954128470) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 7674638242969750470664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375413) (lf 909834883848290372) (lf 3375413) (lf 3375413))) (node (node (lf 102814874558611) (lf 9371864822732938641460) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311429) (lf 137997836943368) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 765688907164893196) (lf 61029942616135) (lf 61029942616135)) (lf 3375461)) (node (node (lf 125355869618308) (lf 9150503897146556252218) (lf 125355869618308) (lf 125355869618308)) (node (lf 1495239061920104460) (lf 1130500274231050272) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 7231844335302459260950) (lf 62129856716849) (lf 62129856716849)) (lf 786443))) (node (node (node (lf 73735) (lf 9150566931048665137180) (lf 73735) (lf 73735)) (node (lf 3959873587) (lf 139654083887216) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 7674476113383164837896) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 8191183122324250886182) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 7114326056) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998013082) (lf 1117012562409160794) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 882780300735184904) (lf 14832853197) (lf 14832853197)) (lf 3277119)) (node (node (lf 88521223397517) (lf 1144013269855191092) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259987013) (lf 1103503963892465676) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 6493929535256949604372) (lf 66528037642343) (lf 66528037642343)) (lf 3285391)) (node (node (lf 31339370061863) (lf 112163608428616) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707800064226900869260) (lf 1130500274633703462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1666396739890462770) (lf 8191291199919214952470) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 119853881704459))) (node (node (node (lf 614411) (lf 11543085096) (lf 614411) (lf 614411)) (node (lf 12416622771) (lf 1035937872303882312) (lf 12416622771) (lf 12416622771)) (node (lf 48934106603593) (lf 675614715594063880) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 828759095439196208) (lf 3277079) (lf 3277079))) (node (node (lf 117659959222418) (lf 7379535393577343860780) (lf 117659959222418) (lf 117659959222418)) (node (lf 1597507) (lf 136347495776352) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 5682263784414951669772) (lf 14967070935) (lf 14967070935)) (lf 3162443)) (node (node (lf 1826977) (lf 12214681654) (lf 1826977) (lf 1826977)) (node (lf 57729796874249) (lf 1103469879702585366) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 720657308937617428) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3383707)) (node (node (lf 58827831861283) (lf 126457528238156) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388905489) (lf 1130522265135022122) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147479) (lf 7969759136447480545306) (lf 8121147479) (lf 8121147479)) (lf 1026906483658653724)))) (node (node (node (node (lf 548875) (lf 8043618171436002656284) (lf 548875) (lf 548875)) (node (lf 11879686285) (lf 136353804124246) (lf 11879686285) (lf 11879686285)) (node (lf 14295916691) (lf 1103503967247908926) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 7674701306558673305632) (lf 2007277) (lf 2007277))) (node (node (lf 5435957261) (lf 13690830888) (lf 5435957261) (lf 5435957261)) (node (lf 855784546461073558) (lf 1117004865827766348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043093) (lf 6494001586253917896712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195179) (lf 909828286778523704) (lf 3195179) (lf 3195179))) (node (node (lf 10330573028833030750228) (lf 119858847760436) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 117111478853827) (lf 1130494775062216712) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 7231817308207136849932) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 15235080355) (lf 112162668904506) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1130504671874973722) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 7674728321559367811092) (lf 69826438291535) (lf 69826438291535)) (lf 98963160465419))) (node (node (node (lf 4630618117) (lf 918820092333621276) (lf 4630618117) (lf 4630618117)) (node (lf 11215841098488869093392) (lf 15301689444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 1130534361910591562) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040497) (lf 999887085186564128) (lf 1040497) (lf 1040497))) (node (node (lf 12013756563) (lf 1144024264971190312) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 1026938369496318038) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 7969822176946659196936) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506485) (lf 972885278631592004) (lf 3506485) (lf 3506485))) (node (node (lf 14698111123) (lf 8043744285419708792884) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 1130488178260787212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 7231952416195958210572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533)) (node (node (lf 1368103) (lf 9150548933142830039098) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 1130507970812559392) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192107217) (lf 720658410730946582) (lf 132507192107217) (lf 132507192107217)) (lf 16643981323))) (node (node (node (lf 1122313) (lf 1144000075715575836) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 918844281589432392) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 6124985639985762959368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 855775195645329446) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 1080989262411497512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 1035947768177016922) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 999873890375745544) (lf 14832738461) (lf 14832738461)) (lf 3178821)) (node (node (lf 88521223348365) (lf 8486340043499488362550) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453641) (lf 1130488178797658132) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 675621314945531924) (lf 66527500754985) (lf 66527500754985)) (lf 3391859)) (node (node (lf 57728185999399) (lf 13422559304) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465227) (lf 1130511269750145062) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 6493974574551758274586) (lf 2056419) (lf 2056419)) (lf 131948912312331))) (node (node (node (lf 42334217805837) (lf 94565113888808) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 8855464086054305038408) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 5903651732698609958920) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408153) (lf 7231979461982978293816) (lf 3408153) (lf 3408153))) (node (node (lf 5972877333) (lf 119858310889516) (lf 5972877333) (lf 5972877333)) (node (lf 13624713411) (lf 1144050653250650208) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 7010429357724455305228) (lf 6510338137) (lf 6510338137)) (lf 3457357)) (node (node (lf 1564823) (lf 7527172402059630149686) (lf 1564823) (lf 1564823)) (node (lf 99135754527527676485877768) (lf 1130500273559961622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1630363545428901930) (lf 6494001592850987663380) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1080949679992307723)) (node (node (lf 102815948431523) (lf 139651667968076) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901283135817486237712) (lf 1130507971886301232) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 7674728324857902694426) (lf 8523800631) (lf 8523800631)) (lf 7895981168451274506268)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116558702215196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 138001863196740) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 882793492593016864) (lf 2089087) (lf 2089087))) (node (node (lf 3288604689) (lf 786472) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136309) (lf 9150666036628746534988) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311374647496) (lf 747672309632122888) (lf 119311374647496) (lf 119311374647496)) (node (lf 3440941) (lf 1071957873766760504) (lf 3440941) (lf 3440941))) (node (node (lf 50031738724379) (lf 12080463924) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 1130504670667014152) (lf 125908377182403) (lf 125908377182403)) (node (lf 195720049893474) (lf 6125039685380314759180) (lf 195720049893474) (lf 195720049893474)) (lf 3490139)) (node (node (lf 15369347235) (lf 12483035194) (lf 15369347235) (lf 15369347235)) (node (lf 119860459299010) (lf 1130514567479771162) (lf 119860459299010) (lf 119860459299010)) (node (lf 16108085478) (lf 7674755343157132083220) (lf 16108085478) (lf 16108085478)) (lf 102261024309255))) (node (node (node (lf 1122437) (lf 8486457122796149047324) (lf 1122437) (lf 1122437)) (node (lf 1450156) (lf 15435907174) (lf 1450156) (lf 1450156)) (node (lf 9003002018649834406036) (lf 138003608305758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 925793) (lf 792724798580326438) (lf 925793) (lf 925793))) (node (node (lf 3557007381) (lf 1026937269984591912) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371814629418) (lf 1144031961552781398) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 7969849198544423469064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473719) (lf 114356189265990) (lf 3473719) (lf 3473719))) (node (node (lf 18143888236565) (lf 981883681256456244) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 1130496974353940492) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857387704486) (lf 828739304229896204) (lf 130857387704486) (lf 130857387704486)) (lf 3457383)) (node (node (lf 88859811120682653817520134) (lf 981886980462428218) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301381) (lf 1103496268653133856) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507124990128) (lf 747680008495218710) (lf 132507124990128) (lf 132507124990128)) (lf 1026932871938015243))) (node (node (node (lf 1122436) (lf 1035913683316555804) (lf 1122436) (lf 1122436)) (node (lf 12550824099) (lf 9150539933640156676168) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 7674512142180183867400) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 999890383721447462) (lf 3293453) (lf 3293453))) (node (node (lf 954862087519248516) (lf 1117019159478976552) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1432213954964701230) (lf 9372063002007264231514) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 69825498701915) (lf 909801898499457032) (lf 69825498701915) (lf 69825498701915)) (lf 3211591)) (node (node (lf 720662262378037388) (lf 109963377180726) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852101) (lf 1103483073708097556) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227497) (lf 7231817312605183361044) (lf 62129454227497) (lf 62129454227497)) (lf 3539315)) (node (node (lf 57727649128457) (lf 131954818023496) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 137999850209318) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 720660607472500762) (lf 1859763) (lf 1859763)) (lf 1080989262411497483))) (node (node (node (lf 81000834017453136398098442) (lf 1026919677798285352) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 93696104730989123407855638) (lf 9150620998433449492552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 693629116385280008) (lf 8120901719) (lf 8120901719)) (node (lf 3375389) (lf 7674728341350577111096) (lf 3375389) (lf 3375389))) (node (node (lf 3825393673) (lf 136350985551916) (lf 3825393673) (lf 3825393673)) (node (lf 15235375299) (lf 1144039658134257764) (lf 15235375299) (lf 15235375299)) (node (lf 6510338081) (lf 7674512144379207122956) (lf 6510338081) (lf 6510338081)) (lf 3244369)) (node (node (lf 1318945) (lf 963870382258569270) (lf 1318945) (lf 1318945)) (node (lf 119310502109321) (lf 1130511268676403222) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 7453250299084138692628) (lf 16175177901) (lf 16175177901)) (lf 112155286634507)) (node (node (lf 102266125508770) (lf 125358553464916) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027423944) (lf 138000521297968) (lf 14027423944) (lf 14027423944)) (node (lf 2039929) (lf 6494001599448057430048) (lf 2039929) (lf 2039929)) (lf 6862999529118679597084)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 139652607492186) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 138002668585030) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 909815090625691680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 16107044904) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 9150548947436481200212) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 6789194527430081380360) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 936856480001867844) (lf 3178801) (lf 3178801))) (node (node (lf 10404369013426299748362) (lf 900818887963639860) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 117111478853765) (lf 1130514566271811592) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789637) (lf 720652910891106316) (lf 15369789637) (lf 15369789637)) (lf 3375457)) (node (node (lf 15369347205) (lf 136351925076026) (lf 15369347205) (lf 15369347205)) (node (lf 44535388921869) (lf 1130534358689366042) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 1071938082557460500) (lf 62129856913489) (lf 62129856913489)) (lf 14227767307))) (node (node (node (lf 13221601413) (lf 963856088607408156) (lf 13221601413) (lf 13221601413)) (node (lf 1966257) (lf 16107044970) (lf 1966257) (lf 1966257)) (node (lf 1761367) (lf 5682227753418909384712) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 828753595599355942) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 119853881704488) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911276699) (lf 1144031961552863318) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 7453367386077380771848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506491) (lf 936859780147445834) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305635348) (lf 98963160825908) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98531217821735768159698950) (lf 137998105100300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 8191264172823892541452) (lf 62129454243941) (lf 62129454243941)) (lf 3441003)) (node (node (lf 12215181474) (lf 9150611983537613340730) (lf 12215181474) (lf 12215181474)) (node (lf 130306155323533) (lf 1130525562998865952) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 7453367393773962166294) (lf 974899) (lf 974899)) (lf 1080980466318344203))) (node (node (node (lf 1638537) (lf 9372026939125384740892) (lf 1638537) (lf 1638537)) (node (lf 169328549208114) (lf 9371909869724328706120) (lf 169328549208114) (lf 169328549208114)) (node (lf 122060287959190) (lf 6124994647185017716744) (lf 122060287959190) (lf 122060287959190)) (node (lf 3244303) (lf 828755796904312874) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044238822162438) (lf 1117024657037197352) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140200551866551) (lf 1144039658134208608) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 972852293282758664) (lf 69825364451407) (lf 69825364451407)) (lf 3342663)) (node (node (lf 990879889489035404) (lf 119858981978166) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166948361) (lf 1103500665894404116) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 6493974571253223391252) (lf 66528037642313) (lf 66528037642313)) (lf 3473785)) (node (node (lf 10920940896786848227336) (lf 117661435084876) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7449862223) (lf 1130511270018580522) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 6789149501329412243482) (lf 2007269) (lf 2007269)) (lf 1144046255204073483))) (node (node (node (lf 112160656171140) (lf 1116992771199516712) (lf 112160656171140) (lf 112160656171140)) (node (lf 105015777091735) (lf 1144024264971468872) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 7010483398720960593928) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 8781532985775163473976) (lf 3522845) (lf 3522845))) (node (node (lf 3825475605) (lf 100067638165556) (lf 3825475605) (lf 3825475605)) (node (lf 46734412161093) (lf 9150666050922397696102) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 6272568601973985820684) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 1335331) (lf 9150566945342316298294) (lf 1335331) (lf 1335331)) (node (lf 118761216090248) (lf 1130522263792844822) (lf 118761216090248) (lf 118761216090248)) (node (lf 1957999) (lf 7969822183543728963604) (lf 1957999) (lf 1957999)) (lf 11543085067)) (node (node (lf 164929965760554) (lf 136353669906516) (lf 164929965760554) (lf 164929965760554)) (node (lf 5839167571) (lf 1130525564609478712) (lf 5839167571) (lf 5839167571)) (node (lf 16712106200) (lf 7453250305681208459296) (lf 16712106200) (lf 16712106200)) (lf 9150395794262824747036))))) (node (node (node (node (node (lf 286725) (lf 102265050841116) (lf 286725) (lf 286725)) (node (lf 11611234445) (lf 126458199326806) (lf 11611234445) (lf 11611234445)) (node (lf 14430150867) (lf 1103496270666399806) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 828750297064472608) (lf 2056379) (lf 2056379))) (node (node (lf 1140957193) (lf 1116994970222805032) (lf 1140957193) (lf 1140957193)) (node (lf 855785096552530070) (lf 8486484170782192386124) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8120967257) (lf 7969714090555602108424) (lf 8120967257) (lf 8120967257)) (node (lf 3309863) (lf 1071957873766481976) (lf 3309863) (lf 3309863))) (node (node (lf 5972959241) (lf 112162266251316) (lf 5972959241) (lf 5972959241)) (node (lf 97926090784102505085681668) (lf 1130485978969063432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 6272586616372495335436) (lf 15369789635) (lf 15369789635)) (lf 3408215)) (node (node (lf 1859747) (lf 9371981917422762115126) (lf 1859747) (lf 1859747)) (node (lf 58829979607107) (lf 1130494776270176282) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574823) (lf 8191210134026410508308) (lf 69826572574823) (lf 69826572574823)) (lf 12080021515))) (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (node (lf 7449600047) (lf 16643981408) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 1130522267282505802) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204511576254) (lf 909815092638990368) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 14161191059) (lf 1035937872303685672) (lf 14161191059) (lf 14161191059)) (node (lf 12416630964) (lf 981902373625217110) (lf 12416630964) (lf 12416630964)) (node (lf 1558295504352788506) (lf 792708308187611144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 7969930296323065118788) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 8486457135990288580660) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 1130534357481406472) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 7453250294686092181516) (lf 61029942616103) (lf 61029942616103)) (lf 3391845)) (node (node (lf 125356406489220) (lf 9371864826031473524794) (lf 125356406489220) (lf 125356406489220)) (node (lf 1495237412451287052) (lf 1103483074513403936) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584161841) (lf 720658408449245206) (lf 7584161841) (lf 7584161841)) (lf 15435874315))) (node (node (node (lf 188423) (lf 9371927859933582409756) (lf 188423) (lf 188423)) (node (lf 12282405043) (lf 139654620758136) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 5534689829625983565832) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211529) (lf 828753597881057318) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 136347495694376) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126002723126591642) (lf 1144034160576036954) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853149) (lf 909801896486158344) (lf 14832853149) (lf 14832853149)) (lf 3309887)) (node (node (lf 86322065875085) (lf 102266795671606) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 1130525561656688652) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 6789077440436839301140) (lf 62129454243913) (lf 62129454243913)) (lf 3309935)) (node (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 1103483074916057126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 936831192845123606) (lf 2056437) (lf 2056437)) (lf 1080983764853276683))) (node (node (node (lf 1155085) (lf 954857684640038952) (lf 1155085) (lf 1155085)) (node (lf 12148170901) (lf 1117002666804510792) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882133) (lf 7674521149379438624776) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 855780693203468336) (lf 3293463) (lf 3293463))) (node (node (lf 2214780949) (lf 109962706092076) (lf 2214780949) (lf 2214780949)) (node (lf 4765294659) (lf 139646433312864) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 5903624713299868942348) (lf 17114587355) (lf 17114587355)) (lf 3195211)) (node (node (lf 1269911) (lf 131953610063926) (lf 1269911) (lf 1269911)) (node (lf 57730333745161) (lf 1130491477466808342) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 7674566191972782178324) (lf 61030076604459) (lf 61030076604459)) (lf 3506559)) (node (node (lf 90067113590792198824411146) (lf 13691076684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 1130525563669954602) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 792718203792261146) (lf 8121147447) (lf 8121147447)) (lf 1035913683047612444)))) (node (node (node (node (lf 286739) (lf 837755299711893532) (lf 286739) (lf 286739)) (node (lf 15906250925) (lf 139652339056726) (lf 15906250925) (lf 15906250925)) (node (lf 14698602707) (lf 1130525565012131902) (lf 14698602707) (lf 14698602707)) (node (lf 2007261) (lf 7969849211738563002400) (lf 2007261) (lf 2007261))) (node (node (lf 2214731785) (lf 14227767336) (lf 2214731785) (lf 2214731785)) (node (lf 1515577) (lf 1144026463994642508) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 6789149491433807593480) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244331) (lf 936849884542795832) (lf 3244331) (lf 3244331))) (node (node (lf 10330573028833030750216) (lf 12080382004) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 125907571876035) (lf 1130496974085505032) (lf 125907571876035) (lf 125907571876035)) (node (lf 1035953273856082082) (lf 693631313126834188) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835)) (node (node (lf 12013887651) (lf 116560715481146) (lf 12013887651) (lf 12013887651)) (node (lf 119860459299010) (lf 1130507970409906202) (lf 119860459299010) (lf 119860459299010)) (node (lf 110621361578709332299202606) (lf 882786897804951572) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1080962874132037643))) (node (node (node (lf 4630683653) (lf 9150503880653881835548) (lf 4630683653) (lf 4630683653)) (node (lf 91882494582086001678942224) (lf 131956697071716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237781) (lf 1130525566220091472) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040481) (lf 6789167522324991524902) (lf 1040481) (lf 1040481))) (node (node (lf 14161240211) (lf 981896874993221672) (lf 14161240211) (lf 14161240211)) (node (lf 16644513972) (lf 117654858498134) (lf 16644513972) (lf 16644513972)) (node (lf 121510733439179) (lf 828737105206640648) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522869) (lf 999906876395864132) (lf 3522869) (lf 3522869))) (node (node (lf 14698373275) (lf 963869282746941492) (lf 14698373275) (lf 14698373275)) (node (lf 8412670170696942895236) (lf 1103469879031496716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 7453313345080875483148) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539301)) (node (node (lf 56628540153895) (lf 9371909862027747311674) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 1130511269347491872) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107185) (lf 6494001593950499291158) (lf 132507192107185) (lf 132507192107185)) (lf 17046683659))) (node (node (node (lf 40134925950981) (lf 8486529180390187106332) (lf 40134925950981) (lf 40134925950981)) (node (lf 12550856883) (lf 918844282260521032) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 6493920521460625080328) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 882796793409601574) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248530) (lf 1117018059967332392) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823216705583) (lf 9150621008329054142554) (lf 69823216705583) (lf 69823216705583)) (node (lf 995415378645057692) (lf 74773770584072) (lf 995415378645057692) (lf 995415378645057692)) (lf 3195205)) (node (node (lf 121506840682645) (lf 837769593363054646) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745223) (lf 1103469879568367636) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273269289) (lf 6125012668180596998164) (lf 57731273269289) (lf 57731273269289)) (lf 3424627)) (node (node (lf 57727112241161) (lf 125357748158536) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465223) (lf 137999849930790) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 6789122479731647971354) (lf 2056403) (lf 2056403)) (lf 139646433230855))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641295912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638441930775) (lf 9150611991234194735176) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288983) (lf 7231817306008113594376) (lf 6510288983) (lf 6510288983)) (node (lf 3522841) (lf 855785091249979448) (lf 3522841) (lf 3522841))) (node (node (lf 2214780937) (lf 11543511084) (lf 2214780937) (lf 2214780937)) (node (lf 14161584323) (lf 8855473108646722584676) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 7231790286609372577804) (lf 53332690018337) (lf 53332690018337)) (lf 3490125)) (node (node (lf 1826967) (lf 9150485880549023481910) (lf 1826967) (lf 1826967)) (node (lf 99135754527527676485861384) (lf 1103483073842315286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1630361895557480490) (lf 6789149498030877360148) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94560953106439)) (node (node (lf 102266125508770) (lf 117661971955796) (lf 102266125508770) (lf 102266125508770)) (node (lf 101553901350691461298454544) (lf 138000521019440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 882790196339834906) (lf 7986798679) (lf 7986798679)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 14630600794) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1130525565414785092) (lf 14698569875) (lf 14698569875)) (node (lf 8523735135) (lf 7453367399271520305184) (lf 8523735135) (lf 8523735135))) (node (node (lf 5436088337) (lf 15301640232) (lf 5436088337) (lf 5436088337)) (node (lf 3825655849) (lf 9372026965513663807564) (lf 3825655849) (lf 3825655849)) (node (lf 136354006221012) (lf 747672311913824264) (lf 136354006221012) (lf 136354006221012)) (node (lf 3457325) (lf 882809987549134910) (lf 3457325) (lf 3457325))) (node (node (lf 10404224881745549475850) (lf 131953475846196) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 117111747322053) (lf 1130507969201946632) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727339076) (lf 6789122472035066576908) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539291)) (node (node (lf 15369412771) (lf 125356808634426) (lf 15369412771) (lf 15369412771)) (node (lf 14631395522) (lf 1130517866014703642) (lf 14631395522) (lf 14631395522)) (node (lf 17047617775) (lf 7969930269934786052116) (lf 17047617775) (lf 17047617775)) (lf 102261695397895))) (node (node (node (lf 13221568645) (lf 954848890023739420) (lf 13221568645) (lf 13221568645)) (node (lf 16107577516) (lf 131956831289446) (lf 16107577516) (lf 16107577516)) (node (lf 9002984002601856041108) (lf 1130534363252768862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 792724800862027814) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 1117009263874179112) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629402) (lf 8486529212276024311894) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 8191210127429340741640) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522871) (lf 118754235842630) (lf 3522871) (lf 3522871))) (node (node (lf 18143888236557) (lf 8486484157588052852788) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 1130500272888872972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503999142) (lf 7453340366678639755276) (lf 15503999142) (lf 15503999142)) (lf 3342697)) (node (node (lf 88859811120685952419553286) (lf 9371927876426256826426) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 1130517866417356832) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367919390896) (lf 792716004769005590) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 112157300195339))) (node (node (node (lf 13422895236) (lf 9371981903129110954012) (lf 13422895236) (lf 13422895236)) (node (lf 12550824083) (lf 8043744296414825070664) (lf 12550824083) (lf 12550824083)) (node (lf 122060287959250) (lf 7969660047360073564168) (lf 122060287959250) (lf 122060287959250)) (node (lf 3326221) (lf 8781650069469870669862) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 1144040757645852712) (lf 1237015) (lf 1237015)) (node (lf 1432213954964668462) (lf 1035953265466703968) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 69825498701911) (lf 7969930263337716285448) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 990879889489084564) (lf 112162400469046) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729796874309) (lf 1130507970007253012) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 693635711173345300) (lf 66527500738633) (lf 66527500738633)) (lf 3252619)) (node (node (lf 57728185999369) (lf 136352864600136) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449731147) (lf 1130534359494672422) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453205266386399789082) (lf 1728691) (lf 1728691)) (lf 131948912394251))) (node (node (node (lf 112711552835717) (lf 837769590141796392) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 9371981927318366765128) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 6125039683181291503624) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 7969876246530466807864) (lf 3440925) (lf 3440925))) (node (node (lf 5972877321) (lf 139649520484396) (lf 5972877321) (lf 5972877321)) (node (lf 1017928978064244931) (lf 9150666049822886068324) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6510288977) (lf 8191020978444014092300) (lf 6510288977) (lf 6510288977)) (lf 3342673)) (node (node (lf 6509830173) (lf 8486466144289054965814) (lf 6509830173) (lf 6509830173)) (node (lf 119311039013001) (lf 137998776188950) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676941) (lf 7674638249566820237332) (lf 15906676941) (lf 15906676941)) (lf 6442778635)) (node (node (lf 12483649698) (lf 126458065109076) (lf 12483649698) (lf 12483649698)) (node (lf 16107839692) (lf 1130534360165761072) (lf 16107839692) (lf 16107839692)) (node (lf 8121032793) (lf 6789149504627947126816) (lf 8121032793) (lf 8121032793)) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 15301640288) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 138003608223814) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884494345342271550) (lf 936836688792567840) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1812127763) (lf 16643981352) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119913) (lf 9150566961834990714964) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232909840411) (lf 7010555456314998652936) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 972885277557702724) (lf 3211569) (lf 3211569))) (node (node (lf 10537361555) (lf 9150485879449511854132) (lf 10537361555) (lf 10537361555)) (node (lf 125907571875973) (lf 1130517864806744072) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 7453205258689818394636) (lf 15906676933) (lf 15906676933)) (lf 3408225)) (node (node (lf 15369412741) (lf 139650460008506) (lf 15369412741) (lf 15369412741)) (node (lf 42336231399437) (lf 1103473178908606496) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 6272613643467817746454) (lf 62129856913457) (lf 62129856913457)) (lf 14362001419))) (node (node (node (lf 1220741) (lf 8412679153700431380508) (lf 1220741) (lf 1220741)) (node (lf 1466419) (lf 16643981418) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 5903588682303826657288) (lf 48934106587207) (lf 48934106587207)) (node (lf 3350935) (lf 7453313359374526644262) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 1117012562409111592) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911211163) (lf 9372026971011221946454) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 7674728314962298044424) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522875) (lf 972891875701358672) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635340) (lf 1116991671688233012) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1646665) (lf 1130514566540247052) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 909804097522712588) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 15436406946) (lf 1035930175990972474) (lf 15436406946) (lf 15436406946)) (node (lf 121509793800333) (lf 137999447556128) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091)) (lf 117654187327499))) (node (node (node (lf 106507) (lf 9372062967922403770396) (lf 106507) (lf 106507)) (node (lf 1387139475112869908) (lf 981894676372734024) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122060220809366) (lf 6493929528659879837704) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260687) (lf 7231952435987167510576) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 1144050653250650152) (lf 12282159251) (lf 12282159251)) (node (lf 17114325179) (lf 1080990361923141728) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418639) (lf 999873891047030792) (lf 69825364418639) (lf 69825364418639)) (lf 3408201)) (node (node (lf 1319067) (lf 12214599734) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 1103503964429336596) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 6789122476433113088020) (lf 66528037642281) (lf 66528037642281)) (lf 3187075)) (node (node (lf 1400875) (lf 119860458373196) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 138000118366250) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 747682207518474266) (lf 2007253) (lf 2007253)) (lf 774704900767809564))) (node (node (node (lf 112161729912964) (lf 1144014369366392872) (lf 112161729912964) (lf 112161729912964)) (node (lf 101717107859607) (lf 9150666034429723279432) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 7231844327605877866504) (lf 5973385289) (lf 5973385289)) (node (lf 3178785) (lf 936849882932101176) (lf 3178785) (lf 3178785))) (node (node (lf 3825377289) (lf 819754094670823476) (lf 3825377289) (lf 3825377289)) (node (lf 55530505183301) (lf 9372063008604333998182) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 7231799293808627335180) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 2886000675) (lf 1116992771199860790) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130525562327777302) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 8191183112428646236180) (lf 62129856929895) (lf 62129856929895)) (lf 918828887084204043)) (node (node (lf 1351106279510458380) (lf 139652204838996) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107603027) (lf 138001058168888) (lf 6107603027) (lf 6107603027)) (node (lf 16712106168) (lf 8191120068630932701216) (lf 16712106168) (lf 16712106168)) (lf 9371756723147742019612))))) (node (node (node (node (node (lf 548869) (lf 7379535384781250838556) (lf 548869) (lf 548869)) (node (lf 15906218155) (lf 14362165334) (lf 15906218155) (lf 15906218155)) (node (lf 14698586323) (lf 1130517868430622782) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 7969822190140798730272) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 1144016568389681192) (lf 2214731789) (lf 2214731789)) (node (lf 828762948696850582) (lf 9371927886321861476428) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8120901705) (lf 8191075019440519381000) (lf 8120901705) (lf 8120901705)) (node (lf 3408169) (lf 7674755362948341383224) (lf 3408169) (lf 3408169))) (node (node (lf 5973155873) (lf 116560312827956) (lf 5973155873) (lf 5973155873)) (node (lf 97926681079912863791333380) (lf 1130488177992351752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 6789095450437302304780) (lf 15369789603) (lf 15369789603)) (lf 3424599)) (node (node (lf 11476983971) (lf 1116992771199942710) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1130496975293464602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 855765300040679444) (lf 69826438324327) (lf 69826438324327)) (lf 98962489376779))) (node (node (node (lf 4630585349) (lf 9150485866255372320796) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 17046683744) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1130525565817438282) (lf 119311307530389) (lf 119311307530389)) (node (lf 1148555359906676926) (lf 936836690403262496) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10403111059) (lf 1080973869248479272) (lf 10403111059) (lf 10403111059)) (node (lf 136351858475188) (lf 9150566962934502342742) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610379350227) (lf 828737102924939272) (lf 122610379350227) (lf 122610379350227)) (node (lf 3424565) (lf 8191291225207982391364) (lf 3424565) (lf 3424565))) (node (node (lf 120409073885339) (lf 954862084163272756) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670172896167502018) (lf 1130484879725854732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273252903) (lf 8191120057635816423436) (lf 57731273252903) (lf 57731273252903)) (lf 3424613)) (node (node (lf 1026919682631024772) (lf 8043744288718243676218) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 114912724082885) (lf 1130504672277626912) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 7674566193072293806102) (lf 62129454063665) (lf 62129454063665)) (lf 868363))) (node (node (node (lf 319495) (lf 85769021292572) (lf 319495) (lf 319495)) (node (lf 12550840499) (lf 7896125307828606435400) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 5682263782215928414216) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 8781478932684030279718) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 139646433230888) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 9150612001129799385178) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 936823494653034504) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 121506572230805) (lf 8043618185729653817398) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933703852103) (lf 1130534357749841932) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243881) (lf 7674521155976508391444) (lf 62129454243881) (lf 62129454243881)) (lf 3482023)) (node (node (lf 57727649128487) (lf 117661166649416) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 1130504672680280102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 972859989864153110) (lf 2007251) (lf 2007251)) (lf 125351037239307))) (node (node (node (lf 42333143965709) (lf 981879282806915112) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622741) (lf 1144024264971386952) (lf 12416622741) (lf 12416622741)) (node (lf 5973401685) (lf 7969669054559328321544) (lf 5973401685) (lf 5973401685)) (node (lf 3326231) (lf 882802290967740464) (lf 3326231) (lf 3326231))) (node (node (lf 1543675913) (lf 112161729380396) (lf 1543675913) (lf 1543675913)) (node (lf 5033730115) (lf 1117024657037197408) (lf 5033730115) (lf 5033730115)) (node (lf 17114587351) (lf 6124985642184786214924) (lf 17114587351) (lf 17114587351)) (lf 3375437)) (node (node (lf 1564827) (lf 136351656640566) (lf 1564827) (lf 1564827)) (node (lf 99135754527527676485877828) (lf 1130494776001740822) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1630363545429098570) (lf 8191075026037589147668) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539327)) (node (node (lf 90068884532267570048622602) (lf 131955086458956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192777) (lf 138000118644778) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 828747000811290650) (lf 8523800679) (lf 8523800679)) (lf 6715389547731715719196)))) (node (node (node (node (lf 548883) (lf 109961632350236) (lf 548883) (lf 548883)) (node (lf 15906218125) (lf 14630518874) (lf 15906218125) (lf 15906218125)) (node (lf 14430134467) (lf 138001460822078) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 8191210140623480274976) (lf 1941725) (lf 1941725))) (node (node (lf 3288473609) (lf 14362001448) (lf 3288473609) (lf 3288473609)) (node (lf 31339772813353) (lf 1117004865827848268) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762026697) (lf 7010510420318724866056) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309867) (lf 972878681561825336) (lf 3309867) (lf 3309867))) (node (node (lf 10330573028833030733832) (lf 125356405981236) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 117111747289283) (lf 1130500272620437512) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 15235113123) (lf 117660227125306) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 1130511268944838682) (lf 13691871426) (lf 13691871426)) (node (lf 140203907735783) (lf 936830091722801172) (lf 140203907735783) (lf 140203907735783)) (lf 12214255627))) (node (node (node (lf 9463472261) (lf 9371864809538799108124) (lf 9463472261) (lf 9463472261)) (node (lf 11216124826914795126800) (lf 136354743648356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 138002668781648) (lf 119311307415701) (lf 119311307415701)) (node (lf 991345) (lf 6789194543922755797030) (lf 991345) (lf 991345))) (node (node (lf 7748434236364146507923) (lf 112156629106728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 1080981565830070358) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733373595) (lf 7231979435594699227144) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359031) (lf 972891874627551302) (lf 3359031) (lf 3359031))) (node (node (lf 981886983818403986) (lf 9150548929844295155764) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8412670172895966150788) (lf 1130491476795719692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 7674674273965792755724) (lf 131407143526567) (lf 131407143526567)) (lf 3408231)) (node (node (lf 88858040197222780681601030) (lf 981886979791339578) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 137999447277600) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507191877809) (lf 6789149499130388987926) (lf 132507191877809) (lf 132507191877809)) (lf 109958276907019))) (node (node (node (lf 4899282953) (lf 9150611967044938924060) (lf 4899282953) (lf 4899282953)) (node (lf 12282388643) (lf 7896161336625625464904) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 6789068426640514777096) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195149) (lf 999890383050162214) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 126450951569448) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216672815) (lf 9371981937213971415130) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 1071931485487415304) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 121506840682637) (lf 9150422830154240180278) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964745) (lf 1130491477332590612) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642341) (lf 6789095454835348815892) (lf 66528037642341) (lf 66528037642341)) (lf 3473779)) (node (node (lf 31339370061833) (lf 126457259802696) (lf 31339370061833) (lf 31339370061833)) (node (lf 6376005711) (lf 1130514568285077542) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 7010483408616565243930) (lf 2056371) (lf 2056371)) (lf 139646433230859))) (node (node (node (lf 81000833945388945089052676) (lf 1144008871808172072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 1035937872572366920) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 693629114103578632) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 8781505964177399201848) (lf 3195163) (lf 3195163))) (node (node (lf 3825475607) (lf 126455380754476) (lf 3825475607) (lf 3825475607)) (node (lf 15235326147) (lf 9150621013826612281444) (lf 15235326147) (lf 15235326147)) (node (lf 6510338129) (lf 666609715362562060) (lf 6510338129) (lf 6510338129)) (lf 3539277)) (node (node (lf 1827007) (lf 9150503894947532996662) (lf 1827007) (lf 1827007)) (node (lf 119311039013061) (lf 1130504671606538262) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175177957) (lf 7674593213570546450452) (lf 16175177957) (lf 16175177957)) (lf 94560953106443)) (node (node (lf 11544125602) (lf 119860995244116) (lf 11544125602) (lf 11544125602)) (node (lf 132505178579145) (lf 1130514568956166192) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798647) (lf 936833391868379162) (lf 7986798647) (lf 7986798647)) (lf 9371720694350722990108)))) (node (node (node (node (lf 1335429) (lf 119857237147676) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 1130534361507938372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735103) (lf 8191237162221244547104) (lf 8523735103) (lf 8523735103))) (node (node (lf 1204243) (lf 15435874344) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 9372062994310682837068) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006221000) (lf 8781397851398063046664) (lf 136354006221000) (lf 136354006221000)) (node (lf 3506477) (lf 104460584534078) (lf 3506477) (lf 3506477))) (node (node (lf 10404368996933625331722) (lf 136351522422836) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 125907840344261) (lf 1130511267736879112) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848542276) (lf 7010483400919983849484) (lf 195719848542276) (lf 195719848542276)) (lf 3277151)) (node (node (lf 12148121733) (lf 126456320278586) (lf 12148121733) (lf 12148121733)) (node (lf 1679437) (lf 1130525562596212762) (lf 1679437) (lf 1679437)) (node (lf 17047609574) (lf 8191291198819703324692) (lf 17047609574) (lf 17047609574)) (lf 1080966172666970123))) (node (node (node (lf 10000375941) (lf 9150539909450900865052) (lf 10000375941) (lf 10000375941)) (node (lf 16107577516) (lf 136354877866086) (lf 16107577516) (lf 16107577516)) (node (lf 9003002017000365523092) (lf 138004682096744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7010591501604692099110) (lf 3195139) (lf 3195139))) (node (node (lf 5704687637) (lf 1035945568885194792) (lf 5704687637) (lf 5704687637)) (node (lf 1414162721943142426) (lf 9150611998930776129622) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675210) (lf 855758702970912776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359035) (lf 122052770775110) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 9371927873127721943092) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 1130507969470382092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973802150) (lf 909804095509413900) (lf 15973802150) (lf 15973802150)) (lf 3359083)) (node (node (lf 88859811120685952352403462) (lf 1116994970223116346) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1130522264463933472) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506990543024) (lf 7969822184643240591382) (lf 132506990543024) (lf 132506990543024)) (lf 1080976068271767563))) (node (node (node (lf 13422895236) (lf 1116978477548781596) (lf 13422895236) (lf 13422895236)) (node (lf 6863008549520194945170) (lf 963880277863219272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917878962176150) (lf 666607518621007880) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162383) (lf 6789194546121779052586) (lf 3162383) (lf 3162383))) (node (node (lf 5838659603) (lf 136347495776296) (lf 5838659603) (lf 5838659603)) (node (lf 11732696719070832541742) (lf 125351439925344) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 52232909938767) (lf 8191291192222633558024) (lf 52232909938767) (lf 52232909938767)) (lf 3260743)) (node (node (lf 990879889489084556) (lf 116560447045686) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120437257) (lf 1103496267847827476) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738601) (lf 7674539170375017906196) (lf 66527500738601) (lf 66527500738601)) (lf 3408249)) (node (node (lf 10920940896786378440712) (lf 139651399532616) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6375989319) (lf 1130500274902138922) (lf 6375989319) (lf 6375989319)) (node (lf 1126034062429536434) (lf 7674566195271317061658) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 136347495776267))) (node (node (node (lf 112711552966797) (lf 12214255656) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 1080973869248757832) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 6493974564656153624584) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473693) (lf 8191237175415384080440) (lf 3473693) (lf 3473693))) (node (node (lf 5973155863) (lf 8855355984270085161004) (lf 5973155863) (lf 5973155863)) (node (lf 1613893) (lf 1080990361923174502) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 666609717644263436) (lf 53332287299617) (lf 53332287299617)) (lf 3375445)) (node (node (lf 1297089471455658000) (lf 9150548930943806783542) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 114362699776136) (lf 1130514567211335702) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906676909) (lf 792714905257377812) (lf 15906676909) (lf 15906676909)) (lf 126450682626059)) (node (node (lf 1417261) (lf 14227947604) (lf 1417261) (lf 1417261)) (node (lf 16107839688) (lf 1130507972423172152) (lf 16107839688) (lf 16107839688)) (node (lf 8120901689) (lf 8191102054232423186464) (lf 8120901689) (lf 8120901689)) (lf 8486313007608072929308)))) (node (node (node (node (lf 1597603) (lf 10469851164) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 15435874400) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 16845176902) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203773386943) (lf 999887084515278880) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659219) (lf 17046683688) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 1117009263874277460) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224275530) (lf 7231916385199915925512) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 107759119417412) (lf 3244337) (lf 3244337))) (node (node (lf 12550643867) (lf 8043699249423435006004) (lf 12550643867) (lf 12550643867)) (node (lf 125908377247941) (lf 1130522262853320712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 7674566187574735667212) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440993)) (node (node (lf 98967590551684) (lf 7896107285733515526202) (lf 98967590551684) (lf 98967590551684)) (node (lf 44535388872717) (lf 1130494776672829472) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211025) (lf 6493974572352735019030) (lf 7584211025) (lf 7584211025)) (lf 14630469643))) (node (node (node (lf 13221666949) (lf 9150548916650155622428) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 17046683754) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 7231754255613330292744) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 7674674288259443916838) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283283) (lf 1144034160575987752) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078634) (lf 9372062999808240975958) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956382669815962) (lf 7969876220142187741192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211583) (lf 999913473465630800) (lf 3211583) (lf 3211583))) (node (node (lf 1279038238836817932) (lf 1144013269855109172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453701) (lf 1103496267310956556) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 5682272796012252938260) (lf 57731273498697) (lf 57731273498697)) (lf 3506539)) (node (node (lf 126456052375714) (lf 9371981919621785370682) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898132676) (lf 1130534359092019232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 999881586957139990) (lf 811059) (lf 811059)) (lf 117654858416139))) (node (node (node (lf 221195) (lf 810742494416699432) (lf 221195) (lf 221195)) (node (lf 169328347856916) (lf 9150566955237920948296) (lf 169328347856916) (lf 169328347856916)) (node (lf 1777753) (lf 6789077433839769534472) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 7453313364872084783152) (lf 3293455) (lf 3293455))) (node (node (lf 118209782145171) (lf 9150395803058917769260) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 1117019159478976608) (lf 17114325175) (lf 17114325175)) (node (lf 12913288357932669026382) (lf 1071931485487693832) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3424585)) (node (node (lf 1319063) (lf 125356540198966) (lf 1319063) (lf 1319063)) (node (lf 57730333810761) (lf 1130534358286712852) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129453998121) (lf 7010483405318030360596) (lf 62129453998121) (lf 62129453998121)) (lf 3219847)) (node (node (lf 58827831877675) (lf 13690994764) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 1130514568553513002) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007221) (lf 6494019610548032061466) (lf 2007221) (lf 2007221)) (lf 10469310492))) (node (node (node (lf 112161730035853) (lf 12482723880) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015642841239) (lf 9372026963314640552008) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 720650711867850760) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 972878680487936056) (lf 3162407) (lf 3162407))) (node (node (lf 5972860937) (lf 837768493180338228) (lf 5972860937) (lf 5972860937)) (node (lf 42336097181701) (lf 1144050653250650218) (lf 42336097181701) (lf 42336097181701)) (node (lf 7181475939) (lf 7453160222693544607756) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 1368227) (lf 1144014369366736950) (lf 1368227) (lf 1368227)) (node (lf 58829040083011) (lf 137998776467478) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826572574827) (lf 828743702276407316) (lf 69826572574827) (lf 69826572574827)) (lf 94564442800139)) (node (node (lf 164929764409356) (lf 119861129461846) (lf 164929764409356) (lf 164929764409356)) (node (lf 6107619411) (lf 1130511271360757822) (lf 6107619411) (lf 6107619411)) (node (lf 136905573990584) (lf 765699904562872352) (lf 136905573990584) (lf 136905573990584)) (lf 100066027552796))))))
set_option maxRecDepth 524288 in
private def p25150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181479c81af1efe2e1a3b2c60112c60b2c51f470b8482096a35bc6030c0a02840a2812e8c3b0edc03e45bb970e15945c945b99da62c1a10cc2190b9a05ac0b7845d0c06180447a886311d623a426c8bfb03a230ca26dc0ed1619086610c84db02ce16e479782791ebe2c2c0e98bd28b733cec0b086090c0618042e681550b7209e40dd816f002e117403c88830fde1fb43f387eb01b213645be45b996ce2e7c0728b5089b7136c0b3860310ce181443081610c1205543ee811311063e342dc44db8c06219c302886102c218240b384db006200dc2dc815702261f7226dc60310ce181443082191f4e059c02985b902261f7430084db0b2916e60b08b07170603b40b58b6089b708647d3816100a63e7c058876d0ede21ac30188670c0a2184300886f0af60a34163859909b6217c062886507fa1adc20e86ff0dee1c843b187651e7a18742dd85b88d6f117c23f8f0510d916e635b870b0566127c10983831e69136e120825d0d5a1a8c36487630e821d9c35b82b304263cd426d83830c3a16e42b348d582fe233a441c88311aa2c9c0998b2a91ab04e409a8b4a91072d3c5c18137165d08667a682188eef16dc2ca421982d63d2410c81611f3e220c3bb88d491072c344418ba091ab085402386010b2e165429085991dc63df2467c267033d1dde0e28fae8433089c10c458b808e197434180830b1606da10ccf4d04322d7c7d38f3b119e1ddc1ec8b188eef2d7c7d38f3b0432233c04988d5161a01843bb8faf838e2c8a46ac60503e208147ad48cf812618140e288cf03ea007c0b388d51f5e017c0768b6091ab180c1ea83db072a05bc61348cf91aa233c1ec8f6181da2dd246ac0611105233e0e280930eee220e0768b688eef05f47b042199f4e011c5af82191ee218042e58f4d02c23e7c58481c50a722ebc1ec85290eee233c46a8faf0afe2e844418f349f5f18140fa817b1ec13eb630183911f420e5c012806e9f573d045974fa98eaa191a7d3cf3b1ee22d9c7d38161173d3e9e07680e516163d7c5a84fa584b617fc15a4fa38ec61ada7d0c60307222cec1d68c1a95ef148c57b4f9f8126023c5844f9d947a18a451f4f738c0228cc7b98585147d045e09881169f372f3c2948c188c9f1d7c3274f359e6a08b27cccb850a522e427a5c5130b863d2c3914f978c2a2b427cac03900f13e4e09a8f91810601bc7c7c6570eba19327c6c02f00f13e2e3048f89805e00c40ac463d87aa0f6460c463b8db6020c31e86608c6b19fc34286350c76190c36c80069f0f196c04146398106195c32d86350c72190c36a8007800e01427c2c083066e196c7c1c7550da93e0634287190db13dfe0bd81f49efb05f40d84f458c063d127bdc2e9088e0cea7bcc529066d3dde1ec8bec8d431a840414f75887613a27b9c601148628ec2c38a349ee305fc7b54f6d9eda2c4c0e88b229edf172c2984f6d839e074c5fe46a18cbe08bc31d86a0800f001c19b4f6b8b9614c40de4f6980be01845c3488784f206ea338c7430ce1220e302860103be221c2c388829ecf18147b2c18703e93d8e302860104f20b827b0c215008e181430080830cb618e4170868104d606ba0d4cf371e6206a25afc161177e05ac5c080ed01ca2d7c5928f5f807a014a7aec75f0cdd3d6e303860504223d660c081f49eaf1d743684f55879a012404186570cb618d431c86f10daa0fa426883349ea719bc7a8c75f0cb13d3e3a186829e9b00cc0294f4b8ec61d227a4c60503e13d1e04a8c309e8b0eb41c84f438c761a127a0c02f00a51ce63b087389e7f1a14041863b0cbd3cf626988688353058c61a41a18342005c0d44f3b8c0a180413d82e09e7305f40d74f3784563cd6041869b0eba195a799c131026604d45af8b47006e01e2798c3d718413cbe302860105c13cb60bf81ba9e5705fc0de4f298032007c0cf4f27806a0dc278cc6010b2d188e2c786228d6b177418a84c70861190632086b48bff3c6435b418b8bba122c2ff41898312062c2eb4f258bb2123c2fd4f23822604ea352c7610d493c7e2ef8f1e9e4317b419984489e3f09141344f1d9dba008278dc5d9080a122c06284328d5f1d8c3574f198ec61a8a78bc3fd08393c56261861084e70364139474d8e9a170a789c6750df71d6437d46738e161d8c3394f118c02188a787c5d90bf93c3625082b51e171c4c39086ba9e131bdc783c7630e153c162ec85fa8c7f1c1c24f863f0e1d3c0e2508f018b861c3c3ac874c8e071d8c3814eff8c0a0b04161825303dd1a9e3ac86a69dfb0ffc2504efb803600742864ef9831e07ba77bc5f108da3bd606c844a9de70fec20d4ef1802a00741944eef830606041624eed858a3bae0c081ee9dd3099405180c89dcf3b9c66a834919913b9e1af8cd9069a331a772c0c900360692771c22d1dc319fc3ae869a858b1814162435f86be0d1c6664edf8dae1d0c3314edd830606142eb4edb84ce032202ac37500a90dce1b980549db3058c7694ed7813e032a76ac5d90bfd3b4e58d849d16413b461758ed086e30dc402a4ed1874e0e32767c19d032a0082766c5790b9a171c765c4cb0c211c963b087249d930e042524ec78ba23b160dd85348b07102420580208b0316042c1808289031344234c3ff093d0d9e23483df06cd11ae240846b08de272a240c9c709022802761c3e107ce2a2a1b3c33306cd) (q (ReplayFast.packedGroup 6 0x7d40f88f9502f607dc5a281af010a00940368b550d093f7e0e68c328d0709bc1108163013a010c301860109d210ec06d86630e861a0c7ea8fdb839a2ef27ebcb9702c62e0a4a4c6010c0a254426989489f7f03b45cf816317a203540b08bc90b9e0a2c0d58b850c0618147df8bc103ea007c1ca8bcf093a3f1e30186010c0a256c50d82cb13213efe0768b9f02c62f4406a8161179206ac5c286030c0218142e682b1133a264426c845d131d3e7e24e8a1a9db700f476d4b4f85620b42472cfa90d3d1db6302817b02fa1db2461c3b707e5219e012886690d714842cb4867826a01b21bfc59717e906ae0ae81ab06fe3f5c1bf815d02d2059430186010c0e3d9c7e387bd10ce0f4c1ed83cf07ae3cc45ee8595183e306c60c85af07223e847a283a704222fb41f78c1303f20d7447247bd8b9a018402e806317422ccc5ef8bdd1e8a111c22e8be109e21ef2433cf6706fe0574461837f02ba059c0b280430c0618147cf80f310ce03b45d38bab1fb62d3c10e80250142020c097865702621d74326806d03ee21aa7cfc15d009602347cf80851f7e2e8a7eec21d04262faa7edcb2f0d6e2d3a7dfc1110fd60574300808d01222ed45978f451f7e2ec2435c17f10d6233a7ecc21d18013f1e1bf815d02d23f1a7ebc0ed173d3f061128be89f7f15944308bbe918703b45d0437f918609ac1bf48e9868a0cda461c16502d22df47de816716e206ac5b38f6716d208740ae8b65011a010c03080830cba1d0c361865b0eaa1b5432b875d0c86230c0038b810c360b52003c0430c02165c2908b7516fe0d4400348c382ca230c0b2816916fa3ef40b38b7103562d9c7b38b69043a05745b2808d00860184041865f0e321d1432b875d0de218040bf81bd0a4223a45c0859516fe16642d78b7516f20d447ddc4f107d923a630d858d10fb166411d437f82ca06ac7968b66835704443f5815d02d2059c0b280430c06173c300860503560a2c7dd887d16ca2dc45be808d04423ef44748fbf1f82020c59486570cb2196c012875d0ebe1d5432686370d022edc5b4817d06fe06dc09785210262165c0368b8103be186c4a84f7f8c0a3ce40d78f7f16d123a60b2816710fa2dc4110815d16ca02347dd85cf03560a2c08887eb00862dac0e2878f11d13f563028f39035e3dfc5d0487d82ba05a443e8fc781da2eea7dcc3db1e6121f67e38fb91f7605940b385cf03560a2c30080ed10fa06ac0ae85cb0c02186c5df8fd38a6a165a7dcc16702ba3ee27e3c1cd1f8d3f4604182d51f9f19743a186c29f9b2edc5d04fcb811a2ef27e3c15d01da2ef27ddcfbb1f8d3f260e68c0e9f8f04443f5815d02ce059402186010c0a2d945b8808d04423f1c7da81c511d21e4416587ac91d305940b38b7102d22df47de86010c0a020c79b865703ee1d747a4869b16d208c40ef859911d226727e3c16502d22df47de816716e208840ae8b65011a04443f580430c0618043028fbf0106195c3ae864d1f822ca4012886716920284097813100de01b41cb81f707223d245bb8b69073615947e2cb7910c22e027e1c1f704650dfe0b2815d16ca180c00e809701420e540098b4916ee0dfc09c806e9f8305940ae8b650d6e03e45a44fbf80c201745b48f9516513ef61eb8b749f7705740b3826f1f7303b45d54fb7888e30027dacbeb04de2daa7a8c01301063d4431b468f8e321a3a7d9c6051eb22f5a7d8cfb117352ede0c08bb69f630ac45f44faf872a2fba7d3c18104213e9633083390db71b1c36d4f958c0a080c0f84f8f9f1e020a7a9c181033d3cf632c80829e770ac40418f5302293b8e5eb82b117d53b4e1868ece976f181410081f290cf039c433488782fe221a5bdc08d010a2e8c4758b2e96973ea43284b07856207924a1c63114cd249e1ff84d1094121ae30486030c0a005401e8039025e1fb60ae815a8fd71fac0ae87ec90cb21944a1486781f22d923f6c7eb02ca1fbc2e787ed02ce0a123f6c7eb0fde012c0b285c50b9e172c303886b10ce2c1c07c80ed16921fb44934b0782ca012c43588670b8a173c2e5860716ca039c5a78167124f0284145817f04ce00f40d280cf085e147a41acbbd01da2dfa3f5c83516963d7c58387eb176e249c3f787eb04fa2dea5dbcb6101da2edc5c14bf78dea1b1c32a4bb796c217340b18b97172211742238a0696f72e2c0ea8b9896ab1c643294b27841608ca475c20b1f2920d605885c50b9e20d4593826911d52c9e5938b519e9a2c1a41ac7eb04b20a6c5c582ad164e20d45834b278fde1fac0738b6104fa249e5c281cd173120d605886090b8a17344938835086610dc2478b1f806a0162493cf8b00a51fe641a8927016a1fe241ac0b3016e20d2475cb8b0fd6171415085fd12811fbe3b287ee91d3059430081690b2a2df430d8b8091b31aa4344c7470d11230e5b581d316fd21be0ad812e90d721ac5b28105160921ae07a80f11611219e5bd8bb701da2c7a430c5af0b291fbe302899912c61804302824305c2219c14687ef1f4a244a3f7c8670fde099c4308b5490cf1fac14a8bf690cb18b449d470d8ec21c32430c86101ce00cc58a486181ce014c58a47eb8c021fac46c485f8cbe020a3f7cb8d02ca2dc23f6c16716c11be63b086f88fd718b446147e78482097215ac24105691f761ca8c028edb07d45ec47658c0a1d944cc4767808e) (ReplayFast.packedGroup 6 0x30345cb82d517ca0ac427983d9183913ce16a8be502fa06ac5cb805f0086180c04186590cb61d7c3aa868b0daa07a42b28c27072a307417182eb0a52137e4748c1485ab18147ac404d845600040b580430c0618041ed84df009a13cc02f80830cb61d5436a82d50cbe2f245e7867f8c363e7a32fc67f0cbe07147d9467f82d6180c300860502f61db40fa861b1f3e2f7a32fc3db0086017c0b581af0a52300430d805f07b6180c3008a1b1e9e194e24e8bee89e700040b583db035618043028b85171a2e245c3861b038a07d43d6817b1e9d013626f83db035601840268b85171205f40e28f4e89bf0f6c11581ab0086180c26f87eb176e3da42dd8083072a196c7cc8b9105c60bac3aa8b8f0daa23a226fc00102be01347e683db0456010c02f80830cb61d5436a804d05aa19743a187170cae1d74326800102d6181427986530c36137c24e8bdf03e23e540fb88671679194e02f860517b207c47ca81f710ce2cda26fc00102be137c5ee81ab0c12180c3008f9502ae05d442244f387b608ac021805f0106196c3aa86d5009a0b5432e87430e2e00040b585cb0a72194c5e48bcf0c36127427984de8ca714a45db83e98c0618045ec8bdf0c36127456742d58086180c3028395003e0b8c17581f517b62f043298bdc809b0f6c115804300be020c32e87430d86196c3aa86810daa195c3ae864d0002057c0b5860305aa0e441ca839705c60fa417583dd1e8a197c33f804d167604d47d6467f80be2f2c5988027026a01ba026c05f008614a47be8337009a0d147c98b388cbf010c5cf8baf175a194e29488e887d3180c000816b02be0f6c021805f010619743a186c305aa0e54171865b0eaa1b541f48b9f176a2ebc1a58f7887d30004301816b07b6010c02f80830cba1d0c36182d507220e5c32b875d0de2194c6038c0109e20d2c1f442d58c06180432982d51805194e30d82b105a5026e301860501362eaa2c5c565136508ae000815f02d606a40d586030c0a0234047808501222e0c5d58bbb177e2e8c5978bb51f2a3d145d0809b97620ac42b2849d13650006000860501363d645b441af9e7e06c204dc00103522df47de8b67035e06ac5b0805f0086180410d809b1702165c2ca8521045606c434287190cbe020c2c0c08f01222dac2d78b78813700045b3821b03522df47de81ab16c2180c300809b16ee0b5624e85651f2d026e0d781ab16c2017c021860307220e545ba8397003a006417182eb0a522dcc0138345066e1b4436986d50eba1d7c3aa86cb0c6e196c18280130106106404d808d010a2d245b28b290296032a0d4c00102da2d9c0d4822b839a2dfa0d4c00102da2d9c0d7816f16e208840218601035206c42908597170214a45ba41af8c0a05ec0be81f516d106a6021800102da05bc5b881ab16c22d9c0b18b65011a06a402f82210b9e0a2c30086850cfe1c643ae865f0d3606bc7da82310eca16642c08595170106be0b6800102c62d9404681ab16c2017c5b3816f16e2088402186850e32197c04186810eaa1b0434686530b9618040d78b6902fa0ac416981e90b123f4c5c041af835605b45b0805f02c62d94046860503e23e540fb8867165106a602f82210c0618043028f7f0d0a19fc34087190eba1d5432f869b0d82020c16882b116d207d40f8801f03ee0e541158b7716d60f541e58fc48003173c06a80ed1f7e06bc163828b035209bc2c580010d0622b43028bf11f8e2d544a241a981da3efc0d7826f01aa173c163828b0b1600041108043011e0b540d486830e9630d2341c26f0b161a0c000474b80be0884302874b17ca0ac443a474b8c0618140fa81f1003e07dc1ca8f3707aa309a0d4c043044209bc2c5808f05aa000402f81ab1faa1d2c0d4861b07b63f423b3cfcf010506a630281a91f6219260fb81f085ab18042cb85950a42166477081b4800308840d586011fae1d9c342867f0d021c643ae87550cbe192434d86c105aa186c5cd85950b3200045c4808f0461000630085950356010c2d78b95173202441e7836301060004028458b835607345cc81cd038a09bc11080430c02181402f894717463f2c7e6817d0562254416886c10d861d543a186810b1606dc4358bbe928f09bc0b18fdf115b18047e3896909a625723a5c6030c0a25244a341af9f7e22b47e481ab115a2e340768fbf01aa173c14588791fc206bc3a58c111ee718042cb87618b9614d23a5c1ab171a017c3b680d50086180c11183db1e9e3ed43a581b10d0a1c6432f86d901061d840428c03166e12747ca8a150aca2f627a7c2230086023c04186570cb61d743aa869b0d0208c40d885990afa14847b94ee19dc208c2456c0ed10f23f847df81ab02c22e0c7ed88ac90f3058c0b78baa8ec3180c1ca8c0105c6111c1eb833a8e97149460746658ec21d2c2e141af8eda02740218879035e1a1438c86651f6e036a43cc6090c0618043038605042a086c1118beb17b230440fa8f950b2a007c59b85af072a301c1e28c03073621e2456c09d1f7e03b402186090c061804303860502c20b841358f4f176212747ea82150436088c5d18ba1177e3e542ca8b2f0b5e2ed41e2839b11593f56021809d1faa1a1438c866501b6111c5d74f4f8c0618141ca8baf003e111c0fa80db1742198c10d8f4f1e713f86606816117752d5602f822100861814158811317ca))) (q (ReplayFast.packedGroup 6 0x133c22e86030c0218144da89ad093a111c5bb422f80023d9c0d587eb0b762e6a111c5650711079630186010c3612744224171843a3f0208bc0070c0216542d7811707ae0f34616816302da2ed40768b78822f001c30085950b5e16642cb8521000206ac7b38f690086180c08b817117ce30bc10e834b0106088c32d83eb0eaa0e5c36a8391066e0ba46144171822e001c30085950b5e16642cb8521035600047b38f690086180c1a8822302e207941178339066e111c17182e9072a2ddc0af8bb0845f3da430186010c0a1b5436b87550e86196c3318083043a2e845c38be102be0fac5b48397013a111c1c880db17be0b3c164849d1369079602180011ece06ac7b486010b2e148408b8351045e058c0f28be4845f05c402180011ece06ac7b486010b2e148408b83511742079610e80830cc21b6c1174171808600047b381ab1ed218042cb8521022e0d440b8822f0daa1d5432d8083043a0792117c0430c06180419c833708760ba4274822e82e305cc02180011ece06ac7b486010b2e148408b835104460b1c00385950b5e166426781711f762f8410e84df03aa08c45fc42238c061bcc37a87550d8e1b54330833701060b8c174821d072a2f7a08bc0070c0216542d785970a4200040d58f671ed218142e681170fd62e345c38b99172a3d8c0b0816b02de0d445c58b8308ba2d845cb81d509e2111c26f81e11351045e08b8c0f02c205ac41a4117800e18042ca85af0b32165c29081ab00023d9c7b480430c060d44111837f0cbe2eac603815f16e2027422383390da21b4c3ae875f0de219bc1f583970722300c24e811702f1197e0008f6302c218f60b58ba701e62d921bfc8791fc1088e1bf84cf02de088a1bfc00106fe30347b1810317f50dfe1a880070c0216542d785990b2e1484021863d02d603b41bf463d8c06301c27883ed0de61d5436a833705c60ba43ee437f82e600040d581711ec6040c5b74007800e0dfc5f5816102d62e8c0768b6a86ff00047b3800717ae06ac5c486090c061804303860505620dfc7bb8bf50b2a16dc5f98bed06a20f5c1e88bf117de058c1c88f4517460fbc0ab8b35026a201a1bfc00706fe2fb21c2c5650c2e27020f4c21d0562003c008811b070a07a21bfc1ab00023d9c7b4800717ae087402180830cb61d5436a860317e60d441bf833705c60ba47d7437f8c021484291837e8c73007c0dd4213888e186c4d64007835600047b38f690086180c3008607000e136c2cb85950a4216642db83dd0426085c31e815f02c618e4041865b0eaa1b5432f868318662dfc7bd844718520cec17183948d07074c1a884de8cbf06ac0008f671ed2085c02180830cb21d7c3378b91183a2f745ba8c1f056202740e9811b1e6a12740fc8fa1183118e630385b707ba00047b381ab0c06181431c8b91183a2f7460f83d3056230641c88fa11e8a3b441f781f90422304c1ae88e28c73181c2db80011ece06ac301860507ae0f447eb8be51866309c158835107223d141f78b45042218e231ec213042e180426d85950c0e00042db85970a42001c0d58f671ed2180c3028b8317422ef45d782b103a60d4426f83d117620e447a283ef04222cbc31cc1f911c5137e02186388427136c00086010b2e148400381ab1ece3da4021887909be2e845d58bbd175e2eec109816b06a20f5c5b28083088e3e9226fc00710f2136c00086010b2e14840d58f671ed2010c0af816116e208ac6078c01181a0d4422383d70c760ce226dcf71000108be0218603184e0e5460e82e305d6137a003c0010c02001c2ca8f70835318f461083d11855001e00381a903ee08bc0fc84da8c8f195c04144db8002040c26d816d04622fea279cf451805136e07680f902062ca45a48b6f00722352117c001000e3d9c0f2c04b17ca05b426d8b688353181c00085b7000e16640d58f671ed2010c27982111e8a06a45f28be717ba2f7c0b781d307a208ac79a41a98c0e00042db8f6709e608447a280070b3205cc0d58f690086084c0d4816f03ca2e445c983d10d4106a600081ab1ece3da402181a9183a309c1e88f3483cb084c30380010b6e3d9c27982111e8a001c2cc81ab1ed2010c301860504460ac4350822f1322266434f869d07061d543af8c291832191c34581d306a20794002805089e700040038f670356181410c822310c6074c5cc804d17cd088e606816d01da2dc2026c2b111c1001e0b980011ece06ac30486030c0e001c1e783d307ae01345ee85b71832307c1c88f451da23e841f781570422304c09a81f906ba1fa2003c5990c0e16cc2678173035600047b38f69008606a4003822b044508c613e8f2c84573f7410b8bd88447020c32b875d0d3608c2003c5cd0002133c0b5845d02e606a47b3800704262da45ee8447111d001e0d580011ece3da402180830cae196c3ae87550c861b540768006835300040d5804b1eda3cb413e827902e10456278836307d901361eb8b908007023c0488ba30b5e2ed2000cf73000205ac001804d044608945e4404d97aa08846084003845600040af816b035218140268bd5177e304461a80031eb22fa2001c1ab1736017c0218f31010619643af868b0cde180c158817d03ca07dc79981150232003c001849d18560e441ca8c21072e0bac7c98c17168e0d147a28f5518610136115800102d606a40d5804d17a2) (q (ReplayFast.packedGroup 6 0x181c1088001161a013458741ab97be2fbc3038605035501360008605009a2c0231ec65d010514e611785391e82182430386050422055c31e82b10d0a1a3424e804d16891a36301860513211a16301860517462cd45f88135093a202a31ec60316662e845f28135093a205a29cc0010c06181458685b909e70ac44c8422f845e137e0008b5083cb00043048b250b722c845848685161a3e540ab81e51601136e00086030c0a16e45908b1d161213c44d7422f9ee608bc601838909b615945db8bd889b72f247b98389180214a40008b150b9614e430486050d3a26f424e8113181a214c0b18f5f02a908be7b985cb0a72173c26d8bcf18563e6c3468f7318563e6c2e585390c12180c300815f02da309c30d822f159e0ac40898bdf10aa3e540ab44db9ee6173c26f828b07d2058c4018bb70b9614e4302863d09b62f345e08bd30562159427948038b9614e430486030c0a2f545c08c2104de30dc293894b12f23ec40898f9502ae200a1f4cf730c0a0fa2346c28b16ee09bc4b044db84de136c1588b688c7b181431e858b8562162a26fcf730c0a05b41f4c68d09be201c1f48be4900f1fac0fa468d8b9614e400086030c022c2c5928b190b721a3459047eb802e014a34fcf8f00e1136e302826f16ea2e0436b84da8c7b2fa42e5860117ba14e434f86171309137e15886010c0a18f42b289c10c36137a31ec5cb0a72308461a849d0c06181415886850c7a26c23f4cc23012a2ec23eecc07012a2eaa3bbc0011612025458e43e997d2172c5ee85390d3e0fa23b6cf4116651d2e1a48fba8e5f0f4460046d78dae2e0238bcbef17ae15945fa422b9fba08ac5eb46d78aca2da234fcbe90a522f02321cf570c851a765e483890c06172c29c8c010a522b2a34dc6650e5d1a3630d8529159d1a1630186010c0a0ac430d89b484470ba411142cf8c06180430282cf13691a0e2e6845d0c062e845b484f1088e2a8a166c4f1059919865d5821d17410b3630186010c0a26bc5628ac103c20b345ec465f8c0221820f2c13503c9194e369875f0dc918f65ea8527186d16ee30086070eed162e2b2894c800f162c0038bdc8b170f440038bde8b03085c1108bc289e7148c4de44df97a230d42e58605183a14e426dc52913790e265af8c1085930094038422f9856172c30086050a723e6c4df40038006020a109c6f107d506ae59e8211009b07e402641179f1e01b208ac60503ea007c04dc6030729001e2e586011ece3f4a001c65b1f520142000c6010356001c0478085012200045c48b2b172a3d14430822e8003001c0488085011e180c302800302c2058c04d8fa1022a045c0008213181a309c61a82b10b15084e0008115000e0214048809b1f42000c0b086030c02181410989b3136a0b2430d84da859f269c26a89ae8593001c04780910136045c61042138006058404d865f0003000404d8388822f18042ca8bed0b5e306a08ac09b000e02140488fa11832026c0018163093a307204dc00302c605840af8007012202140008f670c06180430285cd08ba026c08a8117059e0ac44d989a7136a137c2b2861b0592084c5be44df986a111c5c042cf8b9a11743018c0d16e230446038b37088e3d1426d8aa4822f173422e86030c022f645b48be517d2111c30d8aa8822b026c2e6800302c6057c22e8161000e0244042808f00023d9c08a8117059e0ac410982c9093a137c5f8421389e6084c5a28f451859084e3008605042513ce5a38f4518610b266158c270c360b2226fc007010a000c0b1849d164e2d12167cc0d180e2cdc24e84f2822f19845948f4516f104565f28b3317c212747a28bde81371734001816302be11740b080070122023c0008f670c06180430285950b02026c08a82cf0b5e3b8c08b8bf0859f180c3028c07185a0ac408bc447134d04560008f67000e023c04886010b2a026c001816302c2021408b8c070562045208bc5af166a2fc47a28652822b000c0af80070c0216542c085cd02c6117404880850096180c3028c2d168230bc24e844706a2308c4cf839107620dda04dcbd70b5e2f82001c007011a00040018f630c79000e003808d010a2cbc0488bb51e8a00047b38ba100062efc0478ba3035618242e7809b177605b45bd815502fe082c01c8f2d119e0a12001c007011a18040018594800f06ac08b8b91022e001c0d580011ece3da402182cf022a057c0b081630b76137c04186590ebe19bc331cb7517ba300404e82b10235197e1588c00859f045c00381ab00023d9c7b48043022a05840b18c010b76137c041865d0e861b0c167865e870b0ac43008605070919865be849d16ed197e7b38bdd0562180c6108c1d093a186c60c82d7072a09ac31c42cf835600047b38f69022e04540b085bb0086001c0b184df0106195c3ae86f10c0618042ca85990b5e307c60e8c1b06c612741f582cf183116ee7ec83899ece2f7208ac11502da197a0b8c1710711045608b81150b75197e08b85bb9ec22eba08ac007022e045426fc2d31f723072169c6010b2a16bc60e83cf183504560008f67022e2f740b58c01043a06ac7b480430106195c32e875d0e861bc43618115183a300410e82b11842186c1694115822e001c30085950b3216bc60e8baf183e045460d44db8aca300a1c4cbd9043e30421bfc42f09310b3e1cb8390822f045c26d42c98b9a) (ReplayFast.packedGroup 6 0x1c64362408384420ac479c82d70d021d54360404d800e059c00386010c0a0b847a6804c80ab0fbc1df404d84d60134003816f0002180c2dc8a14809b2edc00381611e9a00045858b0d043615940268b24800f001c0ae800700aa021c04185cf02ca0a140008b15161e2c14589826d023621dc7b381c31615021e003815d000e00040438055012a3d9c0038083023705940008b051612046c0728b02823700045868b0f0c02181c35b8b01042207e40b488f50c322c8204ac00702ca173c145808302ca00045828b0901ca2c0c13382a480ab001c0ae80070002021c003808300aa3d9c00380010c022c6c5868095164a15940b48b210c3628fa04ac0631ece180432f886b03cd0156003815d000e0154000808781062c5202ac00702ca173c145805501071824301860500a63d0400a803110dd015608887ef02ca00045858b1b160a0884137804d164a15945db8b0c809b018c02380010c0a197c58e87770796020c32d87550d0201340db817b02fa07d4586404d80022c8c2938b18800f137c1f48007009a014c7c58178809b013415880070c0618144c880011db1013602a8f6700022c3401980011ece014c586400780aa3d9c7b48087000e300c5ec804d071215941c48beb0b96181c2d98c0f0a6230042ce8af6809b2fac5d5809300022c547b3822b0c021cbc600804905d2020c32d87550daa16ec2cb8521181e0cdc1a18f2717fd001e04380551ece00040038b1b1e8206aa003c055010e0134003811b012a05c20bbc17f034505c67b3822b17d23d9c33f8be50c0618042e68bdd02e200bc0d4417187aa3da45eb8ba101260124041865b0eaa1b54174867f17ca1824301860102ae2ccc09a881f104a13a42c3843b0675046e02a8087009a3d9c00380950c0e16d43008bd717d22f842d186171485001e02a8087009a3d9c1158f690c02165c2908007012b0ac402986090c06181c3028031005e3e2c01a8883078e202c40683811011001e5eb8ba1000e2f74049804905d2020c32d87550daa0cdc19e822e809b3d9c00086030c021814586804d05621a144cc89910b76165458c838113162c8c1f783b713120d0c58b408787d205dc0f4811b00aa180c2e586010b9a088c0b88087012a14c40de801703530b5402b4095870a3d1c5df40879ece17142e586070b9a2fa45d08095010e2f84599802f17ba0dc402b816d06ea2da45f385310a3e17ec5f184590a4610fc45b8ab50aae2ae20b8c0551ece3da40f4822302e20b3415881a90cb21d7c3458f6b02f63f0c58342cd9ece05c47b38be717d20f542e58bdd0a6201241748523037a020c00b869c835318140d4808300921e542b28c2084473d9c34241e98002180432f85950b2e166429081e9162a300c5d5872f180e1f746008c0f00920ba41a483370da21d7437883ed07d613dc1cc8c09059e2ffa0f4c0550c02046c2cb85210cbe3d9c7b4860303d22f7c61187e9183230a410e8049079a0d24041865b0eaa1b547ba833883d30154300811b0b2e14842ca85990cbe3d9c7b481e7046607a4166822305a62ed40458b27165d0b4e32f8095010e082c5a042cd808a01240b68b7484470b3411141e9859a3d9c5d081e917c10b3e01a8372859b0f441e58c1a84470874041865d0e861b0c5a7826b0fd606ea0f4cbe717ba02541a4804905d20cdc368875d0de20fac1cd876c83cf00045868777163a2c64591821d0796012417483491f09046e02a8f671ed20004301811b162a300c5ec8bab181a0f4c24e81e7071205c42b287c11802088c372875f0cb2020c0438f41166d079e60683d300022c545d58f670cbe301c3ee8c01059a012417480830cb21d7c372838707322ffc0f2c03500a5046e0bb8055023607942e585310fd606f208dc0551ece3da430186050cbe136c27682d30b0208cc11d81f70b32079c167811b012a2e840f48bba859f180c3028c2d17c207a624e84f28237020c32d87550daa19643af868b0cde195c3ae86f10b8a17f4302811b17ca30cc60e82b103d20d244cd83370a9621fa08dc49d02362e845ee874b17cd079e11d8599046607dc7b3858109da14e404186570cb21d743af86f10cde1a2c0f38c2d17c2127408dc2b1160e003408d41e79ece0b3c5f28c33183a0ac4583834903ce00341f5838102350b3e7b385cd093a3f1c13e845d0cc60b3c15886828b0308743308be517c2127416642d387a20b4a29cc539176a021c7a08b408a7302540458faa89db18140248bdd183a306c5d782b109e21e4a26dc001161a0ac426d405589be01541f4c0011e9a2c5216ac37509d205b422c422f8066015a02ac05502c60fa40bbc0011e9a2c6a02acf73045e160402f85cf0c0218140bb8bcf17de30ac5d8804701260154613816d05162ddc3b2826f128a25a415885890afe2f7c32486a082ef08bc7b9817702da0b542e7828b0b0218142768539173e2e845df8b6504de162a29ccfc700be1804049876507061b5c02280830cba1d0c36185390aca200c5e0453997aa2fa41378b4e89db181438b8ee3133105de16a853880ab000458d8bb11856017c30186010c0a3ee430d80831436267432b81130eba209433e8f8b02ee13c42768c2300aa3092401c26f0c2e25a234ec65b0eaa1b5402b833d066d19fe30186010cfd1a3631688248d0b00043028b25161a15941588998809b)))) (q (q (ReplayFast.packedGroup 6 0x19125a8c5770c21239605b84208d331a6412d422d91ca08b25a7c5950a6d2d2e62c80f718f12d260778c44968f039462f4b45968a040c07680f91a892d165a28d5d01e635025a2c0e701fa36825a0cc6501ca314a59dcb3b1ca6393c2918e5496772cec75b85251d712cee29385291d812ce607680f91a8d2cde63a81c718ed2cd60e681d31be52cc66fb8c87039a38aa597c20104652cae2628610965302dc3f386ab0c4221e2593cd77189a07346b54b2590ce1f9a31ac5030a6906c631a81b0964700bc02b4b219c0207146fc461f8c3e165a58ec2eb07192c6e0c481ba96330bcc2eb4b178bae2c56179838e962717143884b0f8b161a8a586c6310c5e288a585c24302263c0a09ec4a10ce604f2584c58f09712c1e20285d6960b00c402c4b0386022c0627f851095ef103422e4acf85fa15542884ac18c1e055c0aa803700f92ad628184308e971a9c32e874b04b92a962be85010acd2a8e2bc807704212706186831d004126fe64689bd9c720d1471d49b5852e06b472249b389fe144c3a7872c9363396c69981f91cc526be05a8878935b0b1c78849a7816210724cfc48d1da926164c28d01073233f24c2c39b073a36f24bcc4f312a3188420d494d8c4213ca4a5c56f0c21252626583c4928f35746a7813519d125162da86a891d308fc059825c8b1b08fc12e45398b1a14e442f48e389fe144a470c5530a25235627f81df0ad1233e1c0849e916f11e478b48ad89163c12441cd3f19c204d46a042738be209ca43cc3fb08ce107243acd59189207346b4486f87fa11e405b841d10d70974433c6570e0121862da8510906b077c6f1480d906a20346af81371a2d20d641a8dce90a704e40998d10906b354409c8d08901b04cc09a8cea8c7718ec19a480b830e06f20c7c18d031e175a404c5d7031e0b12403c1d303863912401c037040601f23f7c201039306040f641c3838632940e48e34839f34cc0148d7e838707440e181cf19291fae2aa854f14e11fa62a185490a7a29aa3e0c7c10fbb29143158a408f8318bc3148a428f7b1034398479589fe145a363c0410d8d1e4e1cd839919d91dde37d873a8edb00941cd806e8ecf12741c3409d807a033a04cc099013a338a3b2c04100411d8e28485d687b30f6429183368ebf132c03b815a8ebb13f4289475987f6118420e40d389fa3d2a066c0d3002a03323aac31507d91d4e20386b4866315bc2db4327864e00641984751847e1d3e32b825a8e9b130420384328e9716fc28847498df21c9428885bd08351d1e20383888e8b0c7c1c4474386321cf620283e88e6f1744218804105da0ca239ac58b0d211cce2628731824e10fa397c0c307111ca6283850500411c9e20384348e4302e409f47198c9207fa38bc5bb0e211c4e12082b687cb018c02e83e48e13018c03086d887cb0f941d146d989fe15b2023c3fd0949002602386d91f063d0c7c3800903611c1e00a819e8d371a6c29542d785620b5a321c267007a0692168c3370c86014206dc045088e19ec76f80da810f085c42f808705a11bfe68e839f1c291bd6017807a8de315e41e346ed8342068c124826880e3022c015839f00e11bae1ba805a8dcb16bc1fb450d8a1a175a371c4c90c211b860a581788dbf018410e8f3a8daf0bbc19446c58cda1c3c24f41b38d8a06ca36acb4b00dd1b4636482388d9f122420286b48d9b0b9419a46c98ae21842363c2ef06591b167c083388d87090415946c182a20ee403d46bd803e0caa35bcedd03451ab62ec86108d43111c06d42138c8e084a34fceef033d1a7626386108d33137c3514695879a386a345c3ef0b6d190632084f6829f053c30842ef85de0bb42eb4685841e1842341c6af0d4506d60da8f81066d1a0602e869e835f011c0d74635809218d2041c047010519fe0308b068cfb133c3de467b87a63dea33cc03d1dc90b2602e82c88b7300042dc466f807a233a1afc36106bd0146021805080e30174038433780920cda036c05d00d90cd602483348673012419c411980be04620d9c047036506c602381b0836b011c0da40db808a036a1c3c063070d01be02e806e80e70174039411b8bb2046a336c7590e99198e3ac87308cc31d64383465f8eb21b7a32ec7590e4d191e3ae86468cb71d7437146598d921af232bc6c90d59192636486988c6f1b2433d46278d9219b2312c7210e25188e39087088c431c8437f46178e421bb22fec7210dc117ee39086788b8b1d1c39e45c38e8e1cca2ddc7470dd516d63a3872889bf1d8c26f458b8ec61cda2c4c6c70e69160636386f48acb1b1c36745398e321d12009c75f0025147e3af86cc89ef1d4c2e144f38ea2170a276c74f0b85137e3a485c2802718dc00944db89923c6a25fc6010c4512f601e8ee88977180431342c18c0a0b0225cc6010c4112de300862488671774219443f8c0612e221cc603097510de30184bc886b180c25b44318bb6147a1f6c5dd08710fa62ee8434877f177421843898bba10da134c5df04d10b0e30282c2857f181415f43858c0612fa026c37d00990dce0008b1c86e3000458d433b80022c6216ac001162d0b4e0008b12859b0004587426d80022c32115c0011611088e0008b0483d3000458141e780022c020dbc001162906ae0008b2283531aa40bdc7470d2905c62ba8610823712342fd409589b2135c3b382d6810f) (q (ReplayFast.packedGroup 6 0x28fa3d9c2930b191ec61f7831706ed1ebe6bc8d810c3635f225ac66d0e75115e22b84c30c0604b43c1816706fa12d43d381dd022205947b287af14421ec456d862915b11ec627f856d0e82196438989b90c5226da3d3c167096d12d630184b50f4d1ebe47f8939127613fc2b687410cb20adc11e8243051623f23c5cb810841115e0b384570f151e5e31889fa8f1712dc3c0c62d13f91dfe31489fa88af04b43c5877f09861e5c22b476f8c5a246222bc78b0f02059c0b284b50c061e9c3b784570c06184457b8491016e2d6a22bc45f08ae11da3b7c7a7096e1dba3d3c5d90f4b063c0fa479787de1e5a3ccc6310fb91e5e0b384b70c6618b4521478d8c6624523c5c01703e91e0e2ed86108f030284068447788ea11dc2308a588eff0814261812d0c060e5c0b3816503ee18442ec84b70f161e340fa801b030e03440ae877f0f0200a43c18139107218a441b478d83ea006c068815d016e1e023c5c1670c2212dc0fb85c902ce05940fa801b030e0344145815d0f021dfc014878302721ff43f987f1059630142788c0a8f072ecc5dc8ba916c62e7404583cf008a0884340478196ba2d5c2788b4c8eff2cfc5a184f116591df620e828d0b8209723b7c9170c5224623b5c04b100d1cd659a8b208e33152c4da42d7843a0b5a360c5d305811ae61ee8a748d2f0d445b7436596fe0d92345c5dd160d19fe29e87ea8cfb15c4345467b843a19fa06ac0d50cf91866024867a87cb13041f2459f89962d7a1d1c4c50f790b2604282c8857b017c0318b9300c204545c342078c061814097801d072a059c00341fd806e1b02017c1fd0e32017c031805d00c2167c01783a31a7634946878697040e1e0c3b786b90d261e5c15e8d350c3212dc3ed420780ba018403182071a491a5e2b9877e87471c640fe859f0e6a0e5c30783a30d2e1e0c3b786770d721a4c3cb877d0ed607cc31283908efb017c02e813f017202c43dd873187220e3c203870985d60e220f9c391071e007c178873103e51a5e0fe83a30efd00be34b87090e6a0e5c03e8037005e01fc02f806300c21df46f08c991ae6050c07c8dfa8e13183c30586070d091a5e0fe8735072e0e8c348c07d00320e3a312c60f0b53049c2d0c43f0baa0b121d1c5a10e6a15cc3e5806300ba15cc2bb87d30e121cfc30b83a309de18922d0c7350c1e018c02e80610faa16a42b787d103fe1a4434b8f070c2e0e9417b830305fa1ee43d787c90f020efc20284070b411e0624786310fad1a4e02f80610e25167e0fe87190e6a183c02f806300ba018426787810faa16a42b787d103fe1a4c34886970d4e3c1c30b84a3074a1f0c17b830305fa1ee43d78407077e0e2424780b10b3e1f5a3c0c73503fa133c31287a90eff15bc0d0477d872e1dd603e8773802e07ba3b7c05d00c219260bd81fe8c4b183c02f806300ba15dc2b987d30e121cfc30b8625074a128c17b830305fa1f143dd87b1080e0efc24787cb0c621f622d4c7d50ae61e022d0c0630f7e12043e141fd83fa18cc3e4459f853e09821f2c127174107f6031806103fa15ac552856d0af61e9427d853083fb1cd439f861707ca07f42cf873f0c2e0f9439d865d0f8e13fc47087748b3f15dc3bf41fd80c60174030859f0ad61d0439f86490c2e16a40fe459f80ba01842cf85a103f9167e031805d0d2e185c2cf83a28e6b1cd42ba87988e6b1cd43d985710fa618cc3e3473580ba01843b787730efa15c43ea87350f051df63b9805d00c21df43da873583fe1cd438447738ae615e43db476f8f161dbc2bc87b50e1213fc39d865d11c21dca3c5c06100ba07fc348858b0e121e9a3b7c7810e1213fc39d865d11c21dba3c4c24d05051e1e05b88788e331c643c345a98b520e8a38cc7190c661e323bcc489077d1c663c5856f0f121c2402e85730ef2018438c8740978715043ae4bc1803600540d24bbf8ba614d20d8c2470581001600281b0977b10342708454977700f40684bb786061e52080c10118892eae2a88baa8ab715442a2855b15dd29d61a5817c8afb29bc53a857d14f529be2c2857f14dd2ed6281853096e32dc47734bb1858a0804776435f96e233641af8cda975f322463480e518ad2eb65d58a6d0aba228a5d5c55f0ab623325d3c53b0aa2153c53947e994da1fa45344ba3809e23725d0c407087d2e7e2eb82ef1737142c0104b99830e07ba5cbc17f037d2e5662a80f31a912e46233846d08e62a7a5c7c3cd073e00ac3404b8d898e0e225c5c3fd0835004e0098f3c96ef0d14754417d96ee0d5c1ae8eb2802701840be8012971310c42e88388970b131c202838896df0d245b74b7796ee3a6a5c1c56f15692e06380865704c12dee2ea845c96e32dec5b84359869a0d6465c4b7382c2001a1b2cb731d3a0d9474f4b7386b62dca5bfc34506a20d3c7554b7d84c2251428c4b7b869e0d441a58ebc96eb33341a08cc286e32dd4664404d809a0dc25bcccd1073a310a5bbc3631d3d2dd665f834319b52dce1ae8eb496e32dc41b083631d692dc675783651d652dbe1a18cbc96d7177c7654b6796ce374c09b8d1a96cf04e40998d0c96cb36940738d6296c30ef43084745898e1d125afc57900ee0f221c3c2e9070d2d565aa8c49187204d46234b5596aa30f409b8c6a96ab04e40998c3a85a315c41c7400580220014168451f8ade10c2183c3070a3e) (ReplayFast.packedGroup 6 0x2e7a5fcc70f0cc23bda5f0c6610e1d04ee0ba813a8e1315cc5ab42f192720e3a15cc2b917c20e442ee8571098e23c41ca801f003a0064178870897eb036467c46838d06287a5f9c50115dd2fc6561862d15a52fbe00e801901912fb628585d697d713642698ab0821f013c0874be997320afa5f3c1ef05892f8e126896897c30ae42608407025a10fa5efcaeb0d062b7a5edc4c1080e2f66020803d07112f5e2b785b08d3308fc34c4b0192a22c02581c301160625464a8872a973b0fec5534b158eea096a22bc63114390ae615c84570ae20e42526c3030602293256bc0b7083923c63028eca8f6f0104196445788ae0ae4305cf290729170600f8019034d115e15c845707210ae615c860b0c1e15c43db85c10fa1189630781f30c49219631888ec8b83170415c860f0c1615c43dbc605096e0e3c58a82f1087e0aec2eb463783ba1b622e0c2b90ae215cc1be8bd70b822e742b8860f10ca23c456b86370f6d2b5e2b78af30c5a2b5a478c57311e117063df8bd917b60c0c5db872b0e5a188432b80b70b8121ae435842097b70ae42b787d697b30ae45ed8bd897bb0fec26f4bdb8c5a15c44ef4bd98ae227aa30bc6170e552f5e30784af0c490ae63e982b897a714045e94bd5847e2f4e2f784de85730ae43e84bd1847e096a3c1c4c3024e10fc2ea8eec8b43174c77642b98c0a0ae426187830b412f362498f048b430ae42618bcd0b421a363468818979b2f343da48e191c2097a5e6c2b90f7e2f343eb4bcf8c5a25725e6c0b906fa18545e784ff0d5217142b3857b0b6a1e541808bcd0c5a2f2c4e54bcf8eea09825e6ca270d521aac2da86210f2a1d6418087c50236275a3c3c86b0f0d189e06c87010c4e042a5e5c3ef0b612c6612d828f111918de181806b0c6d1dd61468f0e8ee700e404045a9898a16a2377c2f116310ae615c87728c6f02e41d286e90dde1bec31b841f0e420fe4088843e8ee73ca41c746838a02161c2b344af895e1dcc3ba86829793171c3084b9d90b218b44234a8987ba16da3dbca890c5a2a42341c127019e0562257c01b03dd0ae6302845705721a0c35684af058a174c129838f00320bac21881a48d072ba45d987b706fa185425b8b63058e29dc3418b8790461ece31888188d072c2405c87b312ce28dc11f85ef113a06b414782710d061632587c94504bd1ece05c863112ba287c3d985010d52171442ec5670fd715ec25c477d8fd621722e0c5c104bd1d2e108873f807201ea2e0c5c1083d185e31084208573115c30b8ae905721f4230bc4570f6e1d2c15c8b870f6a07741be87bf0fae1b6439d873f0df6185c587881906fa07743eb86d90e761bec35380b91e0a3c3c22f877c96e30a3c4494807849a201a587c62d104a27ac05c830317391d2e5d9874b08ae2dc43db837d03ba185453b8b63161e208c05c8a3712ce14042b6873b0d4e16345dcc28f11392c3e3188a1f1032257428080b90f662c3c2b6474b83ba115c3db837d0c2a2c245b1874b176728f45d4c63114411d2e53b874b13d22ea405c88229753289451786d906061cec39f86fb0c2e2e762108b9389ea0e823a5c63114ee287440c895d143e277c36c830301720a4c29e874b0e75217642e862d10912e1e5b88b7f840212b25b8c50308622c5e175838e895b165c2d942b98c0a176425b86ad057212b458b4b6385b612da596c3031de51ede26285a1824e1eda22bc4570b422cb416e8b630bb62d5c1d483af156a2dbe2cb85b096c7115c2d08b63165b0afc2e485d316ae0ebc2188b2c8b43115c261812d0b412d8e0b383951dde29c2596c2bf04a62cb40d24b5f943612045064b5d849a0b6415f4b5b8c5a1eb2339c673008d2d5e3028610969b18042eb4b438ac215244644b3f89b2127a384c02101921c2259ac17510352cb600c83948e5f131c190872e8fb31cec32e8b008ad70284064445788ae15ac47f87d30996181430885d90c290ade78582b68ad723fc2b587d90fa11dfe3bf89fc8fb31f64574c79713e11e663cc862b0c522b9a3ccc79915d218bc5754aa5961a29043198a248ad7077455287d30f6a15ac30ac615160f18c43148a268c2b29143168a248ad718141be86ad075218543e283fb160e289c40c8a0f0ad602e420e8b2188be3c12583c62d104a286c05c88388c2b033430a845f02f22c1c5138a0f016e0ff42b5841c8c2b2c8422d456b8dfa1bdc2e28f070ad6185424f4b219daa03841524b078c5a209405b81751ace13bc6b24aa58f7e1f6453bc91714eb18c44864a7180320692537c5d10a6129661798394936b1884395493b872a24e617982eb086123fe0fa801f072923f618b8ab491c3170420e483989023c243ac47778eee1072403c5d90c0a175a2bfc57f0b0e29c23ecc5d9072a0bc417987d88ffb008412a87f38822175a1afcb7106bd1fc61fe80471e12106a3f5c62910491f7620880df08b91f6e02983768fb318142eb82b9096d1f4e16e84b68e3713e4783871a8ce719cc390445788ae048426187d28faf28c43168a1c8fab267431689928bff1c4c2ff870a8fa73b3421f47d18f0227c23e5c66d0e7615b23e3c7c70f9318b43158a228f8f290c3198a268f8b28343e1c62d14011efe3b7890c8f731e34486445788ae1ee23deca6f14ed1ed63da8a208f7728843198a3a8f73130c3dbc43f0b8e180c30847b58c5a))) (q (q (ReplayFast.packedGroup 6 0x27844ed84ff0a26249c783872288f73d341bb446f803e105c0c744399e0e162c3a7429386062c020a3c6050d5e3014257814708de0a4c7ce824708723bb408881230f32182c341877f107218a4545847b14c920e6546847b14cd1a0e562862917e1168617b851e88df051c2578c050d5e18143da87c70fa2303c2628a0f07fa277c1c0846f0b42044476487110b8a1a0c59087f08d071f1c17b8c4717061a0a2d0cc35028e1f1c2b785a088df051c3e3846f0c16346a237c1470f8e2b8c42e414788de0a4c1238605154a252c776814718321896155826888df12bc6848b9308de18942578c050d5e306c12387bb141e277c4e582fb07023c14776845f02221fc2237cc191e1e0a943578625023611bc123811f17cd11be00f846e8c4b301430285db098a18442728624895f1abc64c87d113ce301464c84af10720a4a69ac0b70f1520e631687bf0f6a286c4f583811a02275c08d87c5016e20e268dc2a51e1d31964aa823f10dd21ae4ad890b18ca08fc05b886a9a2310c4020819e9a1b240c68089049933279c1498b939e1e306415249e78d5e279c3e889e71a1a18b460287b50f8e286c4f58d010c16275a4f3c633180a1abc4f38c1b13f1279e4f38d0d0c6230145d98aa5143227a4680860b13a9279e3578c05048e343477681110c66306460d8a3b13ce285c4b28d0119320ff44e9870f023619845c98a089a1b301421c4a4f890611b45274cfd80fa058c0ab4c0788fa119c52b4439848e07ce09382c5180e13140f98438895f049c3578c07095d189626281270c4a10e2529c48314a5306e1238eed024618143058c1a99db15ec26784b8988b103c5a6460b833a3114305851f02463b4a5efc40f0bad11ee1c082fb19321fc4388847b08c617145ef85030bb6175c2078ece986f3c1c2504c35848e30ce08f8eec9837176c2b787370bae14147674c098e1e1bec5c54987824e13144c34bd387fe2e4e2688ef68e9f0e0476484a30b7a1d3a573c9c108612b8e281824d1e1e14d45cc8a7984f20afa42ec59710b91e1e05b8786930f175420a8be7002e30d234fc127180e1cca2d0c69f0b4125b61148892916f05fc29a485d8ade08cc2d9429385262a94262860512950a4e1498a768e9f133c42e4293852617de50c85bb8c62283a149cc05052617dc30a8c190b7628922f5c0b7116d16ee3578797154a27a45d9896707fa182c1c0823f02223b2438885bb0bd60bdc5c987f08bd715bc5c185eb0bde28da305c56f1dda16841298255138117de3a785f70bea18c430a8bb3183230144ef860b07020a9c745474f8c2a2ecc60c8c0512da0ff43188aa512ba30244ef856f047e17942f582f70e9d25b63188d088bd71684218811109f63c04764429394ee31d46028d0d052618c450c86310bd625b461d83fd0c62261c1c08ced13a9261e11f8a7905f6106c38086570522096a4b6c3fd130e25b461b8cfc8bd718c44f442939a1a301463a86af052625f45458a6518662b0c571823f05f617ac5738c3b17152b9e54583810dfa1bdc2dd8f070742127c76184cf15ce2c245e98ade8bd72a2c1c08aeb0bd618ac573856f18362e0c0208737182a067a60dcadf18362f7a34fc0410d3d0a4e50789df12ba08fc149847f0e9e0bec4e5474f97161d3c3804d0d8d5e1e5c684c6af13e134061fe838108ea33b617d83df19d933f617d83df070233b620d83a10b761bf2671c797153d32661fe8ec898eb308c30a4c6593920bec4ee4c558bb6140c2eb4c47951a0bec5334c458a0e14146124c4389c20e8a47dc29911f530ee23c847d14c930de4be847512d930d60678c2a98672b0c1fe8a9e98631c6450f447798122892237c01b082e3052232cc13057d118e2318477090a2e4454d446388de1194231446f95322a7c2378a5088cb119423d8a5698430a7c5dc446394ca118c55846af9842132461884c90c0a252c35787b8986303141c48c2f881224de2058ece926330bc49b84d1126130be26a84d3125530b62428473125930ae1608c2982c20552357c6af18430c941898c21181a30546124c2798260b02612cc130042048c5f34c23823e2ffa609c25304aa0082357cc130d5e13941f246af96e2304c60c86af0c0a13244a58c25077e0e2405e8c051842122c79280e318452ee65dc8966984b304c60c86af0c0a13244a5840b080a30140718c211e4a308e1f88633142e25944e98a0913ce036426883df1b85308630284c912962a9260fc395078d306660c8b628d5f1abc60bc3e5024e301a357c6af16e305a460346af8c0a1324609894b0bb630841df8389182e02c405e8c0512ba2dc43dd8aa512ba12dc2458f25047e0b1c07183f104ba1a8c3578c230722307a611c273155d308630284c91826252c204840b080a2d8c3dd8aa5180a3c941c980e307e225745118c1f941e277c4e58a0107020f8406c8dc0983b0a9476a4c1b8a0212d24b9c5e30bca25ca60cc16917fd305e302824d05b60afc77c85d69297176c4a54c158bb6181412985070bad304e26485db0c0a18442b787c6982313544ff4c0f8ade1ab2606c4251e09302e0888ec88b4316842184c0985262572603c16f1dfd23f62ba88fc980b176c2ba88f098073b740cf4b3f87fe2cfa600c11f05812ffe12682db05811e0e12682db057d16a67c68376895f13142d48783095d2fee302802104a6) (ReplayFast.packedGroup 6 0x2a943cb86310e2e28645058a3d13d22e4431b47178ae223c221cc5f108711b76433841e895f30dc351443981b210e223ec3fb09fe25e2237c381095d0e8e11f82910f0d0aee4da8bb683e70aec0f98147143907ce0a382bb0c0a18cc5168da503e60e8c456846e83e7051c15d87d71832257c0f9890f047e18143198a2d1b4a27845158a0308fa28441c084af09f6140451486af8b1e14c223ec2bb028e18cc516847d0c0a36942648127080e0f9421b838f003233f223ec147057607cc48787d71832257c4f9847d10de284223ec147057607cc39987d683e7181415d81470c6628b46d281f30746136c237c11b14221e2c4f941f38576051c3eb8c1912be280c23685f101b207cc20c8dc30dba044449341f3828e0aec2ec87d71832257c50180d90be211b412386050c6628b46d289f307f607cc508846f09a2044421c42bb8576051c0d04475928a1e5221ccbe109410aee1238439057628844ef84750746136c50789f1164218da23ac2bb0872277c5108247140211d46e18c050222049c4ae8a0f0be203641ff8ec91bc61c3c513866109b22c842254475857610e4510824703e637da21cc6050996353c15d87c7183210e43dd8a2308ea310c45689f1141e0ff423e44758c0a132c6a784390f720aec3e38c1912ba1eec50086af13e211d460e8df288fb1e6423e89ca8d5f08fc27f83fb0be213dc32b8b14887318142658d4f0f8e306415d88ed087227c426d875517ce08d46a04439857618142658d4f06da283c51187bb07fa11f44e5811f14990db612381271dd90aee0a3862d05760db421c81f30342286c26d8b5e8d071c5c1d044af8be20ffc6de44399832346c15d86050bb2051c1b68f25048e261c22f843913ca22644e883df05fa2b8a21cc36d0576051c7928dc3024e1a0c08884db083212bc21c87f0895f20e42574683942a13fc3a7436d8576132431986051a9e1f1c3dd8c1909fe25941b688ad0f72282411f85f108ea285c26883ff09e6188c77b44758992049c2038c35086e1cbc6a4436d9b86136c08881271412182c50b42bb86da1fac35787770c5a0aec50d89191af221bc5f142bb86da1fac3578c190576258c489886f14290aee60c836d0fd61abc3bb82bb0f3211e43418d0d08ea340443789528d07256c485829110d50aee35787770fd60db460c868316e23c3c14687491ae60aec5c9474998ca2412341c9dd12b627fc485830308c21d221b6c7eb0d5e1ddc3168147048e35e460c86830efe046c1b6477f89fe046c23c874f07fa18dc3bf8839911615644e1474f97e22772341c5d908de044434189e5140e2854230874e8d072c8441c83fd0c6e1a0a41cc9dd13fe0c0c1fd8951176d1fae3bb81f28eff20e414989c28d5f1ddc3e889f713b230644ab86af120e08fc3bf89ef16320e0435486a30b6a3c1c3ca848105fa27b408d89c48eff1abc39987d08d5f17643e88c190eee27644fb8147048e1abc4f7839107021dfc08d89c5064e267c17e8ea28eff1dfc088846e8d5f1abc3e847778c6618142658d4f13f21ddc3dd814708f21fac08d8d088fd718cc30284cb1a9e27e43e38777023e2e4a3bbc6330c0a132c6a785d90f8e30644b287bb09fe049c1d18a091aa211842f883fb016221e437b870309be3bdc11e84cf0fd61dda602c2a31af92dc65b884b697d30e046024b01849a2fa43c4447d8aa20c0423e8b00967f0e0459f4df793e228042338dce9be713fc4ae8a0f1402288c48689cb07fe17c411f855109be1c8c4714c1d891e30726f1c419141e277c3f88f25087135064ae8a01144634fc4b68d409b9f283c31b89de9b87132412380c518552e4e2ec846f048e2e4a1d1c4e30745097605b825c8cdb08fc2f8866c95c715640278ae30a3117f62fe872a97cf0594071801b04aa2f9a6decf01090136962658d4e9b030a8c7874d7d818a09a25afc24713d6283451f8d7907020ffc26880c516be09a438782a30cc23bdc4b44bf197e227226bcc9eb143628fc4fe8d7388f218da3bbcd51058a202405881dd07f21ddc34f4c1189a630426a8c15502c23bfa6a7c5710d591a7e27f856883e71a7c2ea81f2901318144048be69a930e2c6094d4181b236d269fc5510aa62222684ca2d13a6285c44d830107fa15645804c998ad213fc2808a288eff1dfc4f74c478d4a19aa3aac4cb091e03143aa452b835a14aa61ac2dd0581306e00b801b019d249e1ff84d1124e2f865f0844a98131bbc1ca4c05808e2c4e589856697f3007c20b4a4d8832091c2ec811b08dd21be11f829110dd279e29f875c93b70e041d0478b93c227346808a2a88eb270c4aa847506021d2605b82910f151b7612389f313ce28421b6ca4d08f227444f2889913b60f7c02787490dba0db25f8c3df05fa22442418b038a2e013c2ac8ae38e5617f41b649e7898203140938c2a93b727442ac8898887313fc1238c19133e13240628c2b022210e479687230a2e0bdc17e8389111217442a08535139d267e4e2855911191fc627f82470992031461581110a2610e4391463787020c0c5c587f10dfa04442e286370589261e26480c507da217602082ef065520e623a8b028e67261c27287328f330a944cf477f92ae27b4305c3ff0c151d3e5158a0706063024493446f8c0a2f9c162801b08dd1abe09382dd03611a0e4aa89db0c1713445fc8926895f)) (q (ReplayFast.packedGroup 6 0x35522aecd4d026a35622a7cd150266341a2a1c54315f6233446d853b11a5150e2ae854f1196150c464454f8a7a153c468455d8a96155c2ae8aec987700cc6014afb95f62bd42a38aee95f715042a98afa986f156457a4c35986a30dc07880ef195530de61a8c5f020e319a61ac105020603b46db4189831206f2619c02500d9309676e8642984303b46a54be3831e07b2002c1cd0a4e00125a4c015184103ee07d8b4895872f8c5618c4c969305cc5a28b491529069e02080210626069a611c06100be3412610c01d065515962b28654983b15dc2184187830e06ea0d7c15f02a9002e01880ce8013002419b800b002206ba40ac1751029305e51381751049302e04f80e2845b023c1168050834f01040d34c058372067a600c5090a692fc630184c50d5918f61228c0489bb137431e4beb882211625f4c0411201183629485251d05000e0218002822b04545f488ff17d6171c306843e97d716b447f81f5003e3c541c74be983620ae25f3c189037d0ba61e882e906692f8e07c80ed1a852e862608ba097c31f9c433875897bb049c2ea82c097731c240a34bb78632147a5cec0e701ca32225cdc5d3050d2e5612084de972715bc5c7c31915691bc603b86f08cb7131432d4055898e01525afc60112950ace26282b2878701145c743c18786183c1e04b4780663c7228cc7250a31193632684be96330ff405a841d1e263c8a58ac0fd1af632ac0738db686e30d941b84b0f81be1162580c0df050d2b8e4b987f2959f14141898430958b03740574ac381f2039462e4aab82d210da553c03f019d24165f5890515852a7e0b081528fd7048c057429f853e1faa4dac19d13692a760b081b083f7077c0fd4a95968a31e45a38c4e84330e0474541e7859a08640f34a5382d2054a527c31308120e22526ce6b1cee186c73d477f82de0b02159c1250efd09b60ef82b284333d2410c81f904d9060e2e981831a2128a6123826881fb2e5407e80e918cd1c1e00d8706942b010421849f782ae056c4f680a102ce00fc003890185d6008246fc90111bd27b600f816710e3026c00342a1850e05ac141429f853e0a84438436d86da2e7454e4121824210fa4f2c62d114126d67678987136927764b985d6936b02ec13449418442084a493c92710ed240648081df1281269e1a48363194d267e05d8020930f0924125802092e7093c4b9461d807618724b9c251004125961f985b692a3399465b81c51c95252663484471999249e165887e923711fc2428a50921f266c1658966920b135455348fb9876294c54f48a7951a0e04562429d853a243243cc36f1e0921be6568e63038a3912435c4c90b06008405e8432907301dc4a447f188f2293a3f5c9170536227214ac967052a22720eac98d0596255a0e8c0e108b9072e53f83df1529070e0e181d503a2072c64547d9814602942eb47778eee38bc0e68c9a8f33058c0aa46f189961bc23cbcda50d5a13141c6429d944a0a74449478b918a06b456f477f882a10fa3bbc1c703a6323238bc16f05851a6614f88fa8c7f11fc23989ec87570eac308444b8be20ffc1c084d90c7e112a22ac45902da115232dc127086d13ae27f8566894314fc57d44778aaa155c2a788a688971364225447585b612fa225c3ff1de910e61fd85f101b210e422581110e0a055437c89a688df0b74600436d87fa0ffc54d41f388e62aaa0a3c36d028e11bc0f9845715b111be31884a106db07cc5d98c33047a17541b684c908ee117c21983bf01620bdc3bb836d18661754264847708be10cc06183bf09d611bc1238253184a121c185891a84b711d412d447789d6196c3bf836d09fe11bc619824d048e172411e81f308ee2a94507871713be096c34c83810d520e442da82a9159e3a2424489ca89d711bc275477f982e0db2237c46f03e62eca3bbcb0f0f2911be318836d08de30cc12685c9047a17540f9865b1842132412d86a90b6a1e5417b83bf09122a944ea871705fa27a2237c36d09fe30cc12685c9047a07cc5528a0b12ce1c5c4f48c1708de286232dcc33048e196a34cca0f18ea28041ff86988eab175c3a7c509173501562b8831500a91cce18783888e5f007c0d1465b83e629da2fac2db160113d65ee872286db07cc30a836d028e115c1b684a1828e07cc517436d894217d432d84f506da310c0f98bb314ee13fc50783fd18461a664ae84770bca1a622fac65b09ea0db462184a1048e177c0f98bb3154a13fc38b8a0f13be373c1fe83030bea14443918f0718163bb232dc4a113e113d625084eb83e62892250c63109d60db4397865b07fa07cc6218147147a2a943198f11096e12fc2bd84cf1dfe044425084f50e2217242e282bf03ba326232dc1f318862862275c1f306da1cbc275863305b6245c51e8967148208fc32d88e30e661cb232dc64d146e150444e464d82de2c22275c63109d518de32d864c89eb13fc50c8a410e2e3c444f4857b17d113ae12385df188607cc5d98aa514321c5c1fe89e90c6e0e0418184eb09ea1a0c24f47498fb21a7a27bc571078d0db60f9836d09ee2ecc4f88a7709fe306423b8a2512e628044ae83fb0d3113de1b681f30e5e2ecc3188a7709fe282c1fd8c1912ce08fc2f884f70e67195c5dc825a8e5f07cc3cb436d83e6177c123836d0e5e2a9438b89f1144228045c88dce8e5f0db412385df03e6) (ReplayFast.packedGroup 6 0x30405d874e85ff1fdc05a80b312490be61e484c3072a0f0210fc21d044237c206bc2cb13ad01961e98766802713042638b070ab6004c03280d707022b4c2458aa881af131c583801300ca130406b8abf15d6122454083df07220fcc1178ba319a1035e009848b1419019654b848b1505004e5838551085a131c260860f08be10ec2748013150e2a5c54683ff09a205d403289710c16036477b81110226042c33089a512461c7c12384f917622a243e34065951a05d406b8923016605e46b34013802618542478dce8027156c21d85510982108c263845f067a019424b80131435042e05982910216311c2c640d785463c7a009c38107fe0e8426884d715c2140419985ed0026129408881131372035c4bf80d9089a1c1431187390ada0774162823d09e5035e4038c1702f22e9c70d40138bda0ccc28087cf0f9a1c3c388865f0cc2198c2e2844d0ace15b406b821f118e013c2a6836906d614b417c82ff07c6004a1d0c3ff119e1c3c38686610e3a3c8457083df02ea13e2032c55b0aa210ac26384c10c1e117c55a8683114e2b6c17e865d07420e9403281790722305c37f465d89fe1ba432e8c650ab2231a341c3df02ea1a0c56484ff05fa2c0c45f46838702134438d84808ab72c1c2a8842b098e1304307845f15ca2a445688aff091e122c53d84e915760f7c0ba84d107fe13e438f86611e422be455a8af302f20bf470b455190b21df4263882f098221141c0884b0856117c247848b105221041ef83ff09a2120434186330e1e0bf442d866110a22e0c79088548367177c0d98f0e8a932414575453b8a9214ec2a288a28a9322942a888c8894314fc2a688ca84df09bc2ad84a10aaa152457644a18ab62bd4287855b0941145628a8260923715cc48d4c3589d205bc25f4ba785e60e4a5c8c4c71a9d2d46181825a8a230c0c2884b1586422e3228ac9450a292a6e5c88a9b08fe121454c4a9b97222ac45c88479153503fe2698aae81fb2c5407e8b511a8a03fc62f4b5181ea03ac6274b4b8bb62d4254fc33f06ae3322341c3810d06233a41ccc3516951fa659284208d43180c26186918bbe184233fc31518cd0fa618c83e90ba2147a333c0210b060c3c67e452f8c0a1b8a080c579107103f607e80f7021204021d6c167153d08e62d7823886730eb4348426f8fd219fc5d38a7c8463111c6cb41b582fe1d920d9c2630bad040e1ca838f098610fa04cc2c103e9004629785d6801308c467b809919ce0ce4004808d19ca057c670816319ea05846758cef04de07342938351088e06d400881b280130ce404c8ce7039a33bc293835100120884675816102d6040a19cc33919ea0f5c677433982da058c081cce101da339204cc231020633840bf81bb04d633bc7a68c3901da33940ae8163013233d435086670db605fc0de852119de33dc1eb8351067108c67a68c388207057c6728103046233a2642c169096d0ce622383388c8f085c3234ac180c208747c3476585de1d92028c09100a10e9e1d38b16923715c4560433f867e32fc1a58ea4867f0cfc1a28cd491f723ec243891a932b115c51749478a9e251a4afc95f059626525a5cb4b190a381c0798da896972d2c07a81091b41243e4878a44974b25741658992824313140904b6d87fe2c4a3c9c7931b152c465888d93073a33ca588c39f073233c204ec09d1e9a2c421ecc2e507b12d4e020832e813b2e946d685d90bba177c156829f013a2d4c073815f16d9034601b80d09b6b00fc0684ba5974a36b42ee85df01f202745a94ba58bb2177c156829f174936b62ef85db17812d4e2ec85df055a0a7c5a94d6b82ce02ba5fbcbf707d52c462ec85df055a0a7c588486f825a06c2419c2c502ce0afa3fbc833016e1fda0e1c1c30eee21ba625c267166f2c9c39a8b37175e35ac0e28c4a966f2cdc0e681d301ca36b259bcac3038e039462d47358e6a2cdc6444d71912605d43ef4b45912618b444f4b27964e2d1462b81c51ae135ae0728db2989703946da4b459ad6071c6254a95837a0a2a224c3ff0891278e4f1806b103903ee0898f0c81d32d1454a80fb189203a462c4dcf93ae18b44e54dc386960cfc6614c6381ca318a6dec3190ef1164e2c984b896270e04589849e979715c45e54d6b839a074c6b54d138af23b2a2c4c5d30a61158e012856318ea1624325417d86a205f20d4c70b035207ea667c527199d2d9e09b8d1295f72d9c57d4db78a063b126bec5031af33cb429a4d73885e0cb26accf25065d35562ba84309aa315cc356466d87fe0e04336873b0acd35363188a00906f18c44ae47fb906e02dc3fd452b8bde14aa371c5dd0dc5352e147823f136535260b48434935b15ec4d64d4383d60b1235ec0170d79350601b80809a3314dc13c8b1a95c72b8c0104d1189ce12da3bfc1690efd34364778a3303be265a024c043008a01246314d0b8c1e055a321c17f0c8534262ee860309821842683c4b902de3c423d8cf4d0f61340e01c807c9a0321c41758006994f00fc1df48cf87fe233a2a7cca70a9e04dc6e64cfd89920e223bcc4050ef1329e09c854e993304e40998d02836b149c11081b4991728e44cb82cb12c10c1e01382e7073a0c1c63ac08500a1319e26383ec98cb0bf42884c4d989a04dc0998d18989b342c09c8dd095f72bec677455d8aba339a621cd53026a358257dcd63026a))))) (q (q (q (ReplayFast.packedGroup 6 0x1340f34a738bba160c4ee4a6d96121852530c0c714c1155e2ab821094d7329c2194a6988e612145594a63890a11cc55744af895e1f9a530c0bf0041295e0dc85348eab103c3aa46dd87fa1b743f349d186c2134c26c8a56928718a42108942931301dc265815692a715c45b540d792a6035c4c4486790ce0e3a15bc24303be0ada2abc039034910862ab8c19084127360b2828a8d3705940d8442193ae1084456855714a2108430089cd14ba1a6a4e6c8a50aad1a6e4a98a61101d155e52889d70aae360434d89cc92072d2446c469b8d36262448189cf111227441208541053626ca34dc58f097e3c3c13c85368aaf275c68d842114c610844e68a51131229a43268557101e272434d895294d3275c45684208aaf1324062855702d21e62531c4e5096e059c5d0469b939e1a6c4444a61938e240c08589ca8d371a6c1ff89c6914713441ff8b0a8f97077c3e544a5914629a215bc38107fe044c15b84a494bb1c340a3446d986a2c22085c17508da042a257c113095d162e391858b0d3d271620287548db3077c36c4925815e2c5401047ed96921d923d3c1690f4d0ba624e82e887331fb4492839b073234aa492ce71073e34b2470cedd03490e961d28b7907320e7c62047ed9a5e3a1c1ce8e728dfb1fb40ac43ed87120fb420284968b7f031451445578aae12da1d6c3ad096d06be0b281ae8aa303142a8455782ce30a22a8c5d50c4910864e28a510aa227344e589d70bb211e452e89030842270c382864d101e273c05c88890a821d74395872d0c42195c47044218606155c40784210dfa16d428b85bf1249155e2ec87050e1e155c4e14a5d8aa2229612388a185ba1dfc25b485b8af21a422a8c55109c22f344eb42938a820a4a2a8c9c50aa226244e489cb10b6203a34dc4fd048617bc0d68541161633b434d4551914a29442b8860116d626244e689c912061934120855108f2097a2a8ca63114213f405b855084bf0ff405b825f15ad2536280894c94b7180452ac09d1a2529464e98633139522964e189c513ae27342abc9c9093e274229ec5570a7a2292451c54b1145275e4ea86311395127e1c0830307fa3c1422f8b8b0dfa1bdc2e28f0709d633b424f49b988ba124a4d2c01b17f1267e7568ea3093a37b232dcbdd0cb50306060899e874b0e9461f49858ae21a723a3c4c10e8d25fe2bb86e292e3031467e85d504d1257e2b9869081f70ffc07d48cd8c52004a454c8a9119a2bbc2ac8a72919b15342a08a6c915322a4466853f11a51ae635c8cd916ee3aca39cc5d30b9e175458d85348d731ae439c8ccc8f13202c3c4494982da05ac25b493f8aea0c7c2638b8892670c5c6aa43ed89920fb2498c5db0c0a30543fe492d8bba1f64214835a92530b7c68848db91b604dc09a8d6491b700240998d1e919738646f681331b19229e49888a71265158669981391c1111de46d8477175a29ac2b088ca91b724a453e8c3711b524a65d58bad0aa622a2492c4210172097a491c05d00c6343a478c06100ba018c69248d98b060e2235fcbdf15c50b5e16b82b10d7e3d7408c48cf8c06175c209c4150826008214bc7df0ffe0a5c41147cd8ba21f321d0c985074233fc1cf8dc0919305fc13481a4918f10bc066459d8b3a32942d18cd88b3b166c2ce8ca2917f252466e48a7927e1364496484589a6134452d469d8bba1a72329c163096d0e1e030805d1a450ba61c3865305d1076e46c81da8c2f15dc42281931381144618186170a21219e5f7873090c314fc27e8c648aa315042a8410f82ea0a6c087485b82ea11e458c4859921a05d43fa44838fce1aac2fd81751e45043e05987e7188e120c08748558c9a2a92428c6311325212e0b481d0908b20bc218484181be02ba417c19b0e5120a60c98ae68ff7201441282cb0ffd1fde5928f168fe31fec05a80b312511f36057874e8f2f35a462481d31ab51df66b48b9d1b551de612089b28ed7174c1288ae684ef09dc22c407580ea032210ec221043a38b22fec5fd1441097e433825e8ecf257c51843d387a610da055c0ab025d1d0e4828ad28943151425040138992004a39cc3491b8515560e28554870f0f441c346a18af21a82399c4c70e65079e7ad81e68e4f009463a471f89121d0a38ec4c10e4d197e02e8c228873119c21c461b85a21e5a043c093010d1556113876a8a7313943e944d5849e2fb21ecc55516850d8652a8a6109aa29721adc03d1e390d4e0fc8c32869f12cc1ca434786860f621a0c61b0a710cfe1a9833f069e0d1c1a08cbc86a7197c1b0835b06a6331a1b0ce9b06c232e232fc65f1d391c6e06180bd0e9d17f60ba881e8b430fe42e885a108350d9e2fe83668e1f13145dc470d8ae61b8a382c705028d138627084b702d62bda382c57911e109ce16382728dff13243bc41d98a9606b40ec46e9848609ca341c57916ad198618186611659198e18f8b828cc3218437e465f953e3aba32ec603080e2f6c35b4421817210822a8c513128a1542311c4e3024116b618b851e88e31fc46038a5108e22a622b2c03f1ae5042e06c810a8ab700fc2178ef1019d1546120825e850f062414343059bea36bc0768c8c805700ac182856500dd13e62308b2c89e716b430844d78ba60944127844d9382147a1f1c0b3016e204a1e9cd49025d0e9665e839b19750e864c28dba86d7005c00d80ca86d3) (q (ReplayFast.packedGroup 6 0x3bc07b81071b55261e63c89871c050bd62ea82f493c7278c50649e58032007c467839093c72564165898e83ab07544fe49d182060e124d3c175144903be6e380ef1d1d261e1a28e04920b05940b582c089d713ac5f985668e870c0c5504549920a15243a184d1157d03be0778e2892e3134454144559e1e11521e4c6090c06181c0038d010791121e2438e92929b3b3c567860f149d250e16a834303551a2634488d691df1274669477d9c4e0d2c710475b8efa03e4610437182d635aa1b2c5df169a31144f2435986e20d941ac875a8fe72bec5aa8345189a002447781351aa51d563f9875500411e4e58887931b1123be6b083451ac50cb600e832c91d307d410848d9930a0caa367c6cf10f522de45b8c8c8afb010419544878afa121a134c98704d1042626383c681e703cc72080f51b5d03ce08480f31b61148e29185250a4e3a12291ce3b0a46391a3dec7bd1926148c64b48b79c760d2c71f486387e205f234dc16b0d3521167148cdb01da371a41bc03f06591ef62928cce8f6702140468d148e5f0ea41c746b98e5e0cb21e4c3c9072115fe00e801901950d864e88361108a299a2bec57d0afd05f60be86b88eb70d945ba47598ba222da2cec59d19bd1c6618f83f08ddb269c6568e8d06963a0a17ac5d305e909a653082688d9f036445c469982da12da344c8b1070222f22bfc57f14fd17963ac83fb0be2090c4a6457584d200f476b45519d0a391c2938e92890f1ef453d447f8e5225cc345441f863e131c2ba8a4f183e00e446c819300f10aa63b1874f13b90a662de841e84a7180c59542198a06233a0f5c31f0e8d020612981eb106501d604084851442020403a848512b901d603a86ed010101d610c8081090a121c23980750a9623b44e58a010d121b3c26484c113be2064507806b07022c345db807f14b234f210cc081090e250c23984850532177403a845f0be618545008601080a1b3c4ef8bbd141e0e441c0897511da264c5f181df0556396203ac08108fe17cc5748081090a121c239829900ea177c22f85f31402272c20286cf13be18545528601177a19345078a1f07220e04155889317ce2b4a03ac08108fe17cc5748081090a121c23985f305521a642a8845f0a9617cc50089cb00ea277c30a8bbd141e0e4410c45518be6020422f85e50aa21bb623f848513e1154626480c50aa210ca2f2c08108fe12144f88081090a121c23984c90d12020424285e511251a265008dbd139517962a5890d1a962872040c081175116a60ec86ec8a57132c5644081810220da22ac49908a907664b883131369020658680811566152c14c85e50bf209742b7875b0b861a242f986311396013c30a864d143e140429581d90af6089c2d9425d8c62224a040cab30be60aac12e886303320a642a581791c1235c404087b3053217cc15581791c1235c40ba89f1016a35fc30a836b0c9a06fc6184081972616a40ce8b9701021c6469989e311dd21fe189898690c709742a585f3053229dc2f285f90eae1a9447487b284bb0a642f982ab156609740cc8147039206542a58e5b1b6e2e5c7228d0d035a218c43f4aff818602f4394425d84ba051c2a585e50d3217e43ab86a50be618c453b89d98e16264a12ec5f315662bfc2a5869905562b2426284cb04ba1264747425d8a96179434c85f90eae1a9455985f30556185c00e83931d1609744ec4aff89922b22569c1ad1c791bb6062897100821bb2559c4570bca152c14c85f90eae1c9447149d993b20e044f7425d84ba29da4a9c60112a529f6300895e93ef1254747425d847e0972491c6010e1922a659a8a1c87b30f644544353810a0d4a214c429156523a614888e88ffb18244fb47538a0a2b4a399c05f1245102620487328cbb18143fe43c381160f0a002c3510009191e2ee865c8127024c323461b8136186a35ac38f14f90cbe177803f065d079e300874f03cd19fe0b084b683e712140f9440b818a30bc67e4315841601f203ac315098e15e435a867f0ea610242058075183d2be6244873c95ef091c5734a5d8c0a297257acc130efd2bce08f81b0882704b42094aef825a10da573c20110652b9600e80150252309a39cc5c90e712b8e57d85270abb157464c8b671b910be62b783ef062e16b433e88eb0a0a0be24bac2dd1a2117862f089748493174c124824b089916a62b883ef098e0c542d483c895c303144b8826906360c2c4c340c18182261c1344adb855628a21a0c3db0681218e0ef8862935311cc4d448b7916e3b1a56bc30313d51f2e12187ca92eb178c2f2897495932d7c30a4937899203145278937086527162bc869c8d2f17744e2417d82fa1a5c65c8355198d269e4d38ca906a239f24f2c4111d9d22ae4f288aa82b72b2403e815a953f176c28d8a9e95a70c446aa4ad18fb2032a564c039007a056a2a5c54b16191f7e3ef887f022622422a5cb070c9a18c4449854b143d2aee2088b0e94e70c4c5394ab5863e3552559c0a5154d20a62bb882894e7140c1928a72955327043948430953f10942eb4a9987e62dba54bc3250e512a462ed87290eca147a546c4d115c12a262808b12950f3bec3ec4a8189ca12da209c4130709188e00f8019034514f6202845c881b103431144a588660dbc1c443d987b214f41ec84a494fb101c26083d3014210da0f3c5830bad00ee01d815a809b) (ReplayFast.packedGroup 6 0x8e6119833083b33c14155406b85560704782826710fe08bc3b9894904c606640ca819d0926076449f8747129a160c03c80af1a0e044411c8179166e35c453d806b10ee2244305888e80d701ac3f0489d90ee0364447487f892621fc54f4773913a05f424981d904ce06644a4893f0e8e0e440ce819504c625343b98583015e04441d0896b149629243058a46913b0aac4a485df0926303443f8325085e175c39487a7015d21a66b28c8301ce369a407c80f02ea272a035c86900d622ba43dcb550f960d2c57d43d79c760f5c72148539b020202312c3190c4a10c23e5c8db1bae236c4298d568d7f25cc01086bf040e1f2a436c19303360082143c973050e0082430c19b0b051e262ec878882af055c2cf47cb84a21f2a42acb830c6a0104602484f952e1892159c4cf0566229a191c43100821afa188c1bd134a0622063c311064625ca05fc0bf018d1dd63ba829510811a2646e854115f911d623a868890831dd414f429b91220a6c485483591260a6c48642b582260ad23e6c251160110265f784088ddf1bbc1c9436785fa0d9c43047cb882221023c4c6011a251e0e5e08bba8e130274384415780ee132c3af815701422a9a3b5c01f14e11d0e0ba88128e63306458346cf810229da364c28f17a10a2e128828a8d6b10244924341844a0d02242c24f0ed511ce24284728d33180c20389dc850f037c14346978c62277a344c2db0f121e0a323c3fb172918962e88aff19f9188e2f28746851305b414445e597de1ad2286c9e301ae0ccc645447f84f6001a23ec80b14f10a5e192831308fd0a5630a808181020a5414b808088f305f41bb842080fb1bf401c807c81df03bc44e425d84ba22721b5c3f302f90cbe32681bc856f177c35b4297848a3cac09c428b85be03741454295954a0b7c25f413985be1a641454081827225d409c86970101079e30086c882e3130c0b840ef856e2902040c0810272091c23740818a1a04e40408aa50c022614123883303ce099c1008075113a091c4198187092a2a6c14a8e611c82071c07741e782722a940408601130a091c1b5850c810304e423e84790a1a02040f38297099a29f214bc139048e143423c826708fa01d404081e70bbe18040cc832f18160a5414b8495153628bc3678e750aa61d0a0f3c2470bbe065c05f81e68b17162c471450d95b604e227ac247106513864f48a3d0702286223ec139048e2e5c4198479040201d409c82ab1452302c7af81c30d9d11e609c83d3848e0e9209cc3d30272254c55244619dba143220fc243060611f21e9c13907a6107c2628978889b0644010441f87a604e4206841f089a125454d82ab00ea0a546718a2f13d20c0c73a862316a5113632383d2883f01d409c82ab0b520f4c2628b5f081a107a18ac039062907660ec89370816098c54f43d3954a193409c8075154a254c1e982ab08c211e21e9c13905562a94230895300ea19344da8b97003e007400c844d11f612641178199052a0aac6558e4107a607347474461924616a214bca9b052d107e24a8a9b113a0a5452082ab046a23cc1148e60827304e427087a7055601d414a899b104605e44d38dcd022628621e9c8d310f6221446b88b5117a1a2443685ef0a020ff43e542b7845223ca149c4851351092e2e987cc8273215409c824980ea259a09cc139049621bc03a82930d42289415b884f0492266a15bc19902710a4e03a8199145e27ec4f48a25146e282c51e83fb08c20a4a125c139154a29f426080750332092a14bc2ab13ed092650c882303d60922125c84f1336259c41181eb144a2864124ca37141613f445141eb83d625dc2f6898283d717bc2f88ab88273180409c81eb154a261441a41eb8272179403a82b709ea01d412585d509820f4c4c0873082731794125813904c609940f58aa516be130c097829683d707ac20f41398c02177c2f285d517ce1dcc03a8aa50c4a0994131824908c6124414a81388c4b15bc1258d0907223b3c43f82f48bcb26ec31280b100ea28944b38a371416266c4fd85e5147928b60ca844c937718943008aa500ea26144c046cf852a05e46b886cf1b4126066058d4114fd0de67af8378909f260456389bb0226213a41ac07509e90a5e17c8463092207245cb886f145a0a5c03a8a1911e6266c51e8113106928b603a8e4112ce06b451b44f595d226544378967146e282c4cd82430bde13f427a8bc2889b1ca4226486f80ea227209cc1791a6239046bd8e071ae204e43ff81ad103911ce2398aac856f01d415b469785ba21ba063c0c70d2d25e653e8aa488fb17c423e47438e862a4a3c9ca1d0c6628b21b5c36b0f2511e65178967146e27a44fd899b1432289418184fd0bde090c1fe847912f12ace6268c4300112a864f4830315d12a0e59c8b4094ff05e4479882312ce27a450589a700d62fd253dc009187a039c67c42b791e6208c4b389e91416266c50c82b7147919fe0b1867e93032b645638ab70c162602090c4e50241299e5618d5b18ee039c6cf40ef9d1e15d40bc80ee94c32e9451349a7934e208a3c9c1ef10650e96775883287431e4c1d280e70741296621788368eb71d6c5d74955996e384407c8d86909b0d844aa483d907a0ccc42648378afe20da4c5c12b087d25566c28e0f01f232d243fc32510fd041e3b3830103a903de4aa82cb131501f603e86fc81df))) (q (ReplayFast.packedGroup 6 0x323407980e71ada10bc01f81611c6e0144022808b00ba2f145e38e45010e02540a684f304750256065857f014a040a049c02703ca38e2046c39b05d1021e72385230b360d02038c00302be37d2028c0031bea00ac03881311a42009c71c81e5191a0094717808b01ce35b401f8e4503860d8c02886450c9e1db41a9806d1c7a38b40fb82eb030203047a94071800605e46fa404b81162fdc0374027804e0cf41ab805b1919009e690804b000637d4013839f011608cc0fb80710caa160443e83ea80973d346468e2f1a42169c1cf8651059207dc0fc8eeb1c5900ae0af8dae804f0f3c007c1631c8500367af8d6c8007000c7a68c8c8007003c0258173020a39042958e4301f235b4182809f011a38ec1eb80951bb6003404c8419085e2e8471c89bf004e0b9400180c917de00dc690813500ca00ac71e83970719000e013816b1c6e376c02f809f011a010c0d8800311d608cc3f78d2103ee087409a811680070b94013805f011a010c0258e2f042e024c7c380030d963e0c3bb8309066a0cdc21d8441088a038c069826b055e021a04cc575019900360b5809f011a2f145e38131013211441ad800c81330a0c071400d809626fc71c8e371bb60f5c71d8043178a2f1c21d8451022a3484006818f01310256025817302ca0c12007c04b02e60414720852b01f235b4182809f001e348408c826b04fe0934127824502a238ec1eb809502ca376a04ac08d026a044471b8e430086033c0fa8e2d043a02520a8c09f0efa26f208cc00f1a42012c0b981051c8214ac72180f91ada0c1404f808d02d605946058ddb087638ec1eb8135097a1034067804f116e26fc7688e3d093a2242067c1151c7200fc2178265019d04566ed8e37004a0174721804300ca1b3471e86d31f06193c5608f8700da38b410b822503ee38bc7238115046d003e0258173020a390429580f91ada0c1404f808d008605ac0b28ddb0232302c25e83d71c7610ec02f8e37006e2f145e3813102a200340c6802105c6003c19a8f831f0e085c717880304061b42007c33d116e230c4df400d9c76017c716821d0dbe2b0442f800f001a3e0c347867b066a07dc45b861d137d04660b28ddb00be05ac71b80371c86027c135824d049e09144b980c9019e0b8c098842f03da38b410e80951c760f5c4df863a812b0ac402f80950562017c08c82d70ce213720f6c20503d9169e7d485558aaa1c9a295c16d06090c5e2ec870485cf13944c542cd8b9604042bb875308620c5c17388eb076e2c8c19882cd06e606ac2d389d306920cea173cb1f0c060e54026c007009a221c3ba82d2820315dc2ed80770202344c2e587fd0861040617381010bb6344c3a9809a85cf132c2bb852b1aa22fc40b08753072a001a080c1010de20c5c1fb42998c420a62032c2e7073a019431b806e8fc317442e980ae8efb10bc55346398c721df41a8834919051df670e836318fd1d6624d84e88c7b125c5db849480af12ac27440198032181430080570c7a023c00c801d003e24044a1833a8c7b006402b86010c0a3cbc06b81b68b7f1ce43aa44db89b618f403585be8e9b0a8c035472f9e1e0202241c0b3090506a611481a88daf176c3028a73049a1b5a31cc77d191118ae2b782f08b4b16943158ccd038e324a315c1d3038a39422d2ce6919420734719458392a2160c0e981cd1c61160e64e81c7191d14362b78b6e8a13062400882750e710d6e177835a893f07047254471903a05d450f440b904205d451143d38b4a226a1d5c71b19f903d6566897b035a22f2078c0f101ea322203ec07d06860d7463f42b7943e18b451c42158302051c0f641b3880a0c4c1928930811f0b840034005811e08540024185934a3b720bbc3a9075501e62ef82ef16a501ae03580790c0a18042e582e1000e14d431c809a80f30aac03580790a0606ca03cc26705560adc035807907a6010439781a302ee061429a43d399fa17440d9420d841a08d21b5c30119850ade155806b03661744281850900f20dac020832b138a0ada1d2c4210c9a218a1b5c267055601ac0d985d10a0601e45c68747045e0dac796817904c608bc238869b074a102c57b8b3683671d640d94359924e227a19fc62b182d061e0c3883283b3223444a888b1132127c448407d9c260d4463e406b80d608bc302860105c206dc286833a80d70aac0ec826700d6369403c870d099201f2035c26305560764035807917220fcc19f895f07a50cfe30785b7165e20ca035c26704c6076403582ab0bbe0cfc1ac822f09262e443a3836b08e10cfe13182ab03b201ac2ef833f06b31b1c5c8885c867f099c11782ab03b201ac1ac8b910e9a11c41f9833e88e3108406b82e10b050d66133822f00d611c41ac81790842035c1708e0d196603e46c147738b5e341a35cc53f0fc9160e0bc84e91099102e21088aa83b301ac155840b03b2010439786b9034606142c18f048e5f098c2ef81911a261fb2305ccd901ce37122c1c4250365102e035858303b22c7c305840a865b0054196440b88161f1c0bc89490eb5182e1558a591e09160e03584a18842373a205c40b0abe12842ac8aec8a770c04465440b894214ec46841d980d61f1c21083f700b605f2035c06b10fe0762035c06b081601e624981d880d7066403582ab03b206743e3856f0d5a147c282823900f21cbc249810907e5) (q (ReplayFast.packedGroup 6 0x2042ef860105de080c782836f013e066411c40258e5e098c04082a30bbe180403e82ef00820094035808d0053146c1b240258c020204397807d032a177c0f384c3075e0ecc2b881790d3a3d341cb81e30082098c17782f704ce0a8c2cc833d023619f43d88bcb129206140dd8b2f0b1e01240d188f108c207dc1fc87a7005205bc045821d010a009403987cb15f615741f5821b0de637fc6fd8dfd1b3a3e0c571861880e70cf42cc808514f601cc32a858107d621a2045cf0508be22a42fe84ff0a2e1cac310841b0e8627c2014c8f1009205e410b8029033a1d6a014c8f1043a0214012821f1abe345c7058029009502160428091011630f2042cc83010a347a012c2130432320c0128d1e843b08741e58694843b38741e88e228433084c3408d1e842f1f2c57d8b550aba20341e680911281065602085df04c60bbc1018f051e4a027c0ca851b181e233c2664203808204dc19441e380fa177c39f83bd03cd01f62ef817900fa078c39f83b903cd078e0bc807d1e8223ac23d80d382fa0cc4210407d8f4e2294040807d1e0a034c375847a833b35c445485411039034e397807d1292099c1bb819d010201f439789491e4a0cf413385990be61d6c3b981e31152299c53d80d3106222cc0e98b5481a7206c05a80d316a9078e040872f04ce01f41518f0512920fbc3ad877308be046c53381e30406085c4c988011076211c20f882a842f204418182171ae220540e987ff01b2318210bcda318fa039c6b0420381021cbc15180b516aa220c0e9889c83c70204792881316aa074c446407d845e080c39782671292078c0ce875b0ab222a403e419d8ade067421887e10e51080e397826304ce1804210856f032a06744a484310fc22a420ffc0410d6d07ee3a9876a83f302e4130851505321aaa0f7c63313e107b6319889a83d704743f041e382f235c407dc07d01f50286050838e83c314fc1b341df8d2e27a20edc50b14ad06c62f081ea831f176c10c418d8bba1a620c0c27508f905ee0ce8a2c827702cc09d41518c0a140c2ed8577032628543aa824d0b7d04de15188ad00d503ce170859701e502263c5897c80d30a2c30b40678702044c3f386a90d461aac2e28f071f4617ec76484a30e2604fc2de8401080607840f1806900ce159c1ed8f50805b13fc12081df0e1617fc12d86a90d4600b40bd85c51f4607fc0fd85690ada1b0c0448137073a08941ea8f90829723544d6826c828b08a444f41358eb609ec4aa402b805605e2098c75310d904860ed870a823302dc28841179b1e08c46a340fb9c4238641a28c8880ab123c02a8a19091e185407d848f01020ab424789a702f21dd45ed808114ee130420388230166357417380c881f7101c0904055891e2a9407d8117091e1854247864d146e180402a837d093612242ee8bb30a02282c1ff84d10bda1b1411e8c0881f7123c07d8bb2822f123c51240fb8912123c22f811715162ac41c083ff026204644be8295127a185407d857b0b1e2db42b38adf099e17142f68b6309da09044db40fb9e2212e416382db099e26dc234824101f61c544248659124609b447c411988962bac0408119127904c624784fb09fe2edc56c4119847e0a442f883ff070219b436286650af6133c35882730975045e244848f141618b42478117122e020452241178c5a045c24d848f09c2291441184811246045452e871111e628bc4cd85c50db1045e26883ff0c5a123c059810b0eea29144b384af1832266a08ac56f0c49044624782ab15c10286050839482070b6403a40f395ce16ca075cc6318fd034e3cb8562819f215c42183811059032e302869080a30a9c02840a5979a0ab2050c4c30ae2028405286030d220ae41c5834f0c22172416240c1855a0a0a050c4c30ae202940508603096618442ef82b88143028405284c30ae20e2c06081ef031a1dfa060c60317922742052c5710986180c30884c30b8e2bba050c0a10ae2130c30186110b921dfa028c0510005028605084c30c0615c45e4843481431a8415c4037806e02840a280c8813f0104195848f16a5026641f8333104d025659784f4812735443e3408d91b21eda043cf051252124a038c64d0fa101be32681c080a3014451b406d81020a92028c60d0aa1011655584e880870ecc1f9402789363b42007ca050a82280a006c91b0d59000e0068c8d001e000c6fa815f01e5003e0018df502f2009c71f805107ee00346468e45001e0d4471d400f80a204c40368e471c8a16640228d21001a3234042804300ba000c6fa852302c238dc1a0800e80db0114690800d191a009404280271c7e1b9471783f30aaa0e5c36a4051808a34840068c8d004a009c71f80031bea0cf41b780510b3201b42d781611c5e070c71b8217045a07dc0fc82151c5901b671c8e3b1c8a0cf409880451a4200346468025010a391c1a386d30db6193c325806d0aaa07dc1198e2e80a30cf409880451a42003464680510aaa08ec7174051808a34840068c8d004a02140138e3f0c8a193c037839707e900360138e3f0dd60032015c49909920fb2006c00d1c82000c6fa80eb005501167a08c8d000637d40af8daf01ce1b846b64027800637d40bc8027000637d40a58d6d008a3234073802a808b3d04013cd21000637d40ae8ddb02c6390c71d809307ba22dc0388daf088e023471e80271c72) (ReplayFast.packedGroup 6 0x940ec4011820a00443bd805f00ba018409f86490ced00460238769005e1e7c0ec87ab00c6004402f805d0f461e7426883ff02ea04f2031c1d9004a1e1401781050f361e7c02f806300ba19ca017c07703c600bc0128784805f017c02e8259020a00bc0c3879b0e4202e433a86a70b1a0a3c3b8402f80ee078c06a879104b200bc3d585d916ae1e3c5ff84ab16c50416023876881ab01dc023805f0f461da43d680250f0a1a4c35d85fb027501de30981d8808f1eac023814703b21e9c03b804703e2197c19c802501aa08cc2db856f0b820b4206ac05f00c208d46ef877b0f5208a43b84077804a18042ec807701aa011c02f806300c207c46f040d58292035203bc733190a059c3994047820a011c03b873302ca079c031805d1a76041c22d848d02ba0fcc68e8d3909e21e8a083c04700ba018c03b873302ca33fc0f38d3b0f3a111c69b4105808e018c02e8077167a1764689407783ce01dc023810500ba0184599818b020e2a8a0c5c06100ba197c0b28cfb1a4e2ccc0c58387088e1e72083cda504750416082807711fd035e08380d683cf041403b804700be017403081690e6623fc6824105862e01dc1c88047023e1cca06ac02f0c2101de2ec8077004a041203bc603098a024a023c5d903b2009408281e703b2009406a82bd00ee017c0318061008e1b8c10483911bc1011e3cd879f00be018c02387850e2a1964349879083cf076406a807700be018c0308539072208146f041e396b61f3a0eccb5b0f45062e0b285d916f61bba06ac1490bb21a1415e89ed0c0a05740fa82bd02ca01845b480d502d22f920c3c02f1a110416017825281c3091c0c340df8a4e39fa014c0291219023e302808e819f251c0678827105a21241ef8e86817f18b460b4065950621a2008c48b1daa009400882a480670a7c1538a37073222c4490811112dd008e0108c131a8500460088489080a0382008c5dd080a037c0828011115a008c23082950ed5008e1ec8013845e06aa008c105115a037c20285dd03161a2c00880130046065c020803d17b600cc01c873d162a33f43778775055a05e45cd845302ca251c536847700ca39e2009c8ad052a10142ee818b020a2382008c40501be17740c58763020a02fc263857d080a04140c580df0bba1d8c05f84c7099213040ec83930c1e00447a688ad03c6008c0cb8039074a13240bc88ad055a1cf47a680df0eea004c0f3853d050205943d78a4d0a9e01942a5818880cb32b46998e911d16379c3d9806483cf114c0b7828483c73d34464827d02f20fcc2d884770eb507662ee8edd007a30941348678817f037c0c585dd080a3b740828bd9034a076405f838883b3062c2ee84051dba04145ec81a501be1d8c42d832a83171dd42028609020a08bc16987610c8609e46808388820b066408280df03161a2c283840518aa14142ee819b050d06260c489d4831718246de819b115a01643ba82d303320ab206fc0df0406174c60e40df84060944122818b01be122457c86ff03ce032206fc1eb01be173c02d81e3048a0ab206fc24f048a10140d281e717b2037c49488cc81bf0914126822f0406188c0ec877501bd07ae10181d904a2091420281ed170a0324425898883c71c343ba83f10dda10843ba81eb03c5080e12885cf052e093c12281f3808206920f6c405007a2c520f5c5950b11079e2028a6b0992010425e873c83c709bc2c8848683b307642b988ad154907662e786e302f103860708458831710142458277031506264d3898681bf037c4d380fa81bf297c48e89a114ca120c413401d8fe2357200ac0df003a005400d85db0a361afa06fc0df03122faa0d1c33f081506260c48489091a0a540664189803a06242b28aba820b22b415640f1908a03c40824189802a016420882510eea176c0d187cd05a631540c441a381be068c4638bea8347037c5f582a306fd06762048394832b140c357417b863a0c344b985db0a06076c3aa410598d204146d5415b8c662b52088c1ad051e000a069c62d1219024631689f0811b02dc5c04081803221c2039c0730c7e117c23581f3063218bc531837907d101ce23980750a9618a45348025185a1dd460c8779052500a63f38992804b023401480250dd60b3c01987da804b1cbc33f8267129201cc012823b14cd01ce33f80d3004a07b4113872f01222524625402980e608bc014802507ee11e2039c72f04c6214c035894906ca1744039402990a61cbc0358081011a02142ef860104c600a4363407d82f201f2069c0811b02034c046845f004a02042ef86011446287444985530e5e02144f88a2109fe098c47187230e5618840888a01091a1084363822f009e0daa088c0251446224c2a9895d010217c41fd8661135e137c4ef881904860c5c4c940d390a63cb431a885301a600940e08a231126257450f8547035a066471a896d11d9034e01281990469024604082a31e59023678280808117054c0b483ac810b0a8c792848b00d501f64448d710c7101ce273845c804b00944a9807d07e60094397807d045e01cc133895301a605f418a84210ade0bc44a483a1138501f6039847b004a254c39782670cfe01f4307857302b501f6040872f004a1dcc151806f17e219fc782837500fa252408889531896076203ec72f129201cc13380250ade10c40f5817a80e700944a9872f04c6)))) (q (q (ReplayFast.packedGroup 6 0x1dfc01e401d807a1dfc01e818309d2064c2bb85d3049a095460e807502de0a945f4886d0cb62b3c787801c807b00f40c1805102a215dc5bf803d0336064c2bb85db1066011c12a81fb0c2e2592028c2011066175422e816b02ca0b0a023c8330ba6197201ec051008e00f431a8051008e00f42bb818300e601d404380a9159e346c06fc29f054e12442318a370006037c74740a98aee28545bf8464810f01cc023857700a228540c18597010e304c079408783f60fcc5eb407380a230740c1807305da201c30a4073849a15dc50a86050bb621b403982c5015a2772039c57716fd00f60c981bd032606ec2bb8a15183a18140c985db0eea09340398c5514e61b5c3b280ad02020b04443803c808f15dc0288a15183a18140c9830d008e021c61384650c2e304c0568c551015021e0de8f2d110e02a2023c0510a6a014460e830d0aee28540c180470c2e304c0918b7f0589011e0288bb70b5a15dc50a82b90306064c0c58413010e011a0c5cc1d061a15dc50a86050bb6309c30b8c13015a175a028c1830aee174c281805116fe0afa0c4cf250f621332081c88906c2203c59840478b2e0b6408181bf008d014628181830b2e3cac16c81031082346c02841838306174c450418385ba12dc2bb8a15183a05a461382c303f60c341008964822b28dc14f8b97054e0452087c9d91219042e3a581f5002e01ec7d3402b940a265c50f810f03062584316810b14722074491802a821f28144cb8183021e1a94385410f943e265c3ab802d146e3c943168897139e28e408780cf01aa20720c1cb2900e1060617f80cd10e905fe375873481ab248c06a8bcc8293080410a40878c0a13346a8407180e207bc4fc40718fa201c409e8ae880e305244f987d100e2033c06a808715d105263ba807113ea05242a0888c829305244ab807113ea13f43e88513004a1cb43a8890682932ba43ba89f100e227d46c0888d120e2f0c39686570e1626343c0824d00e211d416d8bff03022732025c0cf00ea00941528f0f0096193451b8841022b000c43781ad12cd03be25b865314a5038e4f8890d132602dc3f440cf8ade009402581830271030e43288f2809705fc197401d853e0ab400e403d9e1e0072015c0c3009624a403a8405004a18042ed8edd0e0e00f461d81a70e7a33f4245802b0eea0aac0c440c3809610142ed803d0e3d012e2b7804b176e174c2e88b8f0292009430085db022a05e43838f2b007a30ec15682a101c603a2025c04b0ade03bc4b2407f80ea00ca025c04b06321dcc23d404b80fe012c07783f30292275c24b8b0506bd01fe2b78acf0c0201fc06180bd0e5224b4218407f8cfe03bc18a808a809715bc68481490cfe062c3ba859901de15bc567838f07e601fc02587a7019d012e2a5822f0eea1bb47418e8d1afe34cc0e78e8b079a15841cd804a831700940a482ac830f01943ad863906c60d246318c50829315bc79280ef04662592077c601130900f601e80e7804a180460140738e6201cc3ba802d0eae1a94385885080e704fc53a402d8c5218c451389290c62152c3ba8a010bc601cc2fc4011802200b2033c01100cd02a631a8503015210c40738187004a30740a481c91e1e147c2a588fd067a143c3ba81b91e9a3ca4077820d033e397472b8c9b0072237c694818b071e397a0c5c39d060e239c5478a930352268a0c3c0a90a06147c0bdc5951769052628180a90a3e30742fa8f0f0f8102a6787830d063a25cc2ed850303b61dd47a682d302f6315428e8aa901520c6424a40e78eea05240c3831d061a140c7a68cad03b62ff42ed89c101ce27720c3c5030eea307428f82371e1e03bc73140a981521f6407e4149976a140c47e877503b614d40a48c1d0a3e39e411b8d03173216544d88d33004a3ca41c78e8b0c5e0e7447b41498eea3d34656851d090a1dd45fe85030bb631544e080e78eea2ff405487d91b72039c6bf41459486051447a413f9b020a52084c4ef13b504165188ad713f90346012809505c102ce50d862d141d010e012890b1e1e0a343098105027e14fc084804301a21cb432b870b1322051c13080b3102d04fe50981099e1e022430085d9097e163c5378d1881a3238c5658bc31175010e09f8789102e04fc02180890ae618042ec8b61011204fc0688601172103460218089027e1e2432680250c02143c2ec8109150e0342084c61301121e9c33f864d020a27bc0a486130a760412021c613011204fc3c487a70cfe15cc08280250a1e010c0848817030e2acc18089ee830f00942b987890f0604260ce81088087184c044813f0f121e9c33f8105067a0094300850f1aa22614021832d1b6a2c7c43d8816829314fc509413f827e184c0448105004a11b4787829b054a061c60c81490e5a195c3858990830f24ac486893503c2247a09fc613125204fa0b3c7a5134a07d20a4c9e702920bf454241498f2a279c565413f943604f60128d1a827733345828d908113022450b4107857613e2082ca1b0b7603d64e48a19004a242c79289ef1e1e0a3408d89ff07462ca44ad8c19132103560c981bd00d102263198a0e802715c40098b6a80ef28dc07a808909a225dc49781111171018e74885271d010186012884080bf0094152401d819a05e44d3801c80bb179406640478a922cec51b402f89520ae2008c7a30c62041400880b30f0a) (q (ReplayFast.packedGroup 6 0x6fe16f8a8083732f640d241b58e8e010a0d9c3ab017106a621a8042834f2e8402140f781ee27aa0cfc34306a232440e38c9e833b029454f419b9bba37940e28c72832b2b540038adc83030bec03a400b8302002a0c9c3ff1dfa17b4780418f816a26bc2338626831b15c4060418b8036240a0c4c4bf096e3c4451b84cf0af62a22097c573025d04460ae8a9c81cf31b424e8cba801f1dd40c4818d1406223c07389591b022424088800f0f86283450387791832263a088c18b141219343e240e781ce223c0c58a090f8a0964135864d00de28141528110831b06240038a09031718cc50041899a9a282a073c909004a1f1204ec09d01cd059e04e8166830b02740ff4181813a2a1a0bbc09d0a1105c604e817682d702740c24151813a1b1a0a7c09d062104c604e89e4825f0274129412b813a2b4208ac09d0551040e04e870e8203027434140fd813a06d207ac09d13b903ce04e814e81df02745a340ed813a2022074c09d17f5039604e84d481bf02745cf40d5813a2c6a067c09d0d09031e04e8edc8183027430840b9813a175a059c275177d02be0af8152815b130c021402d805a2c1a055c09d17b21ada054ca5d07e10296189832512e5028e2a2807481370274382406b827e01aa044c3e100e9021e1808074808702242fb80071422010c059407b93e202dc4864019811e006404d407593ae12840038a5080e701c45d980731e1e3c140bc85fd004a1fe43dd845f051a1764489850f0c020984355876b17821884326841d11323cac1fc8541168e0602039c0251226207c05c85fd019a05e46b4402d8be62ecc0398075005a1d5c392854b11c501ce22b85f3154a01d4034c02500a30144067406789fa1404578405d808e012a026c60b1b3100560c38888800f00540038232807b099c7874033999636fc0768e1e805728fc4b182cb1331005600a802b000e21542b78007009612b2015cd1b002b001c025856f0b6636046be8596800f00540038503009a066478782a5006620bc3ee80d50b2d00560038503009a06640198f0f054a01a441787dd007a035400a828d032606f4033805d167600ac488405d85663044038899d16522832026c03d000e3c1478785d1009a1ec40cc803309260744152404d800e172c01e8015099a15dc356403d807a3c9402e83f2807b001c0cd851b0fb6001c01e819917ae140c2cb80070b9625fc0198f050ba212dc0b589b8807b001c28d85cb0bb6174c00a8c090662082c1e0894b033200cc0c98503037a019c2f984cd031222b402d817902fa22244e38103101e03d42688b30802b001c2bb85d1033200cc01e812b105d001e2bb8a150326176c04380070c0605c400a8f0500e6124c2ed84d7119d00560cc8d1a800f066468d8087000e15dc50a8c1d1e9a00545e687b103121ab458e807b009900560038087183a00540988072810f001c2bb8199183a2b3c55a8c0d1a12021c3568f051e1e173c1038393085e0a94436847f015d021e60e842b1e09001e034857717e204040cc8a15183a064c7a68087159e3c94435897f0992156c0f481af0726088c00380e502c208aa043c57703322fc468d810100e630747a681991082019c2ed8bcd1e0a0c3430b84d706de117c1988393041601342eb87d9015a054c33f87d5010e16843e840878e02195c385876e80e715dc0cc811b0e6e3c3c152803303a1019e03389f100d2264c0398c1d03320bdc48688410e161aac782862108be2392039c1991e1e019c0348d1b00662434146850309f6264c4f8882f0fba00ac38586a3140217b4323406983320072033c199003a15dc56781990bb6346c7878f0500ce140c5c186350cc628540c6842504ea09e41c980070bad019e4568a0103321dd44c9890d010e172c4bf803300ba01a403980b11442283c4ef88190f42019a039c577033200cc02e80690b9625fc2e985d11e4a1dd448688ad159e064c03984b70f4e05ac057886c810f22b40cc890d0eea00ac7928193037a08bc7828c1d0856354400081ab1e321ef2039c073045e140c0de802b0e7e05e4081833315f61a32039c207015604bc0568c55153101a6315871c80bb0b345c8405180660b7c25b40478c2a00cc5848046807b274449c8384806700740c985770bb600f4019816d02de0144271893b000e017414f806900ea243c15381bb000639b40398503142a1d52039c597146e149473740698bb60c8c0608503037901767828f0f089e0a9462a8a9480a300740c9816d02d200cc01e85770bb613a43018051181e2fc40b884a70336063c54c861700ba02ba028c6150067139c0ca801d032615dc0de8f5916be00f4272816302da05bc09c893b00ea01a410880510a36341c2d783c1027a00ca028c193037a18042ed8c1d0eca175c3ec886101de133417c805080d32d7c2bb820b0b6e07f409e82a71e9a03a2028c13d01bd011e03a8114807b00f4273803d0c9a15dc683861f0326174c0de801d142a05b47a6804700a225cc1448acf014901462e982a504ae04f4051863d01f9011e0c9864d037a01a409e861700da028c0b180e8807b15dc2e98a15183a00f40b181e502da011c15282ad09ae25cc5678bcc808f174c787863d107100f630a85770ba6285460e811b1e1e0a944b980c704ea30041f9850c803b007401e85d50ba6093412a8c1d054a185c0d98454807b) (ReplayFast.packedGroup 6 0x21e401040979e0a0022010c02107ed00ce4548d3f081500860048f05181a10ac1d3802101de05a40c14021801200d47828f27074e22b40bc842f181a000c0c385210eb20374103816507e60454187826b01ca008404b87d7025e35c40198193190231fc06d8c58832704d45b24033806604d4643411580123c3c7828085054903760048035115a000c3ac8f051e4e0e9c7878085085e30340c385b907e60a9405980e5022a037435a418786360c841f9418380e606a20adc06b0b5100d601a81fd02b6060c00181e303f604c418c8994830700d40bf854282b700d40fe862d02b60c644ca854103c9056e316803503fa04c40f240358306056c3168035143d056e0c1815b000628e42a0889e8307056c003816b80061f5a0adc15b02fe21e40b5889b025e2bb20bfc3190e31056e2cc8879014634fc1f8831f02b505f60e78073086505ae0518131113501d61a4807482cf0d1403a414f869601d20a5c35700e904f61b18074826b0d4403a4133869a01d2027c04f00e904c62a68074825f156403a412d86aa01d2093c34300e904861ae807482270f9c03a410b866601d2084c55f00e9040e24d841681f7126c1c84043887e010a077c4370085030e0968042813312c4021408f89ca010a046c4a70085020e093804280ff10540214077898a010a039c4c1008501be301804280db1dd44d940698eea048200bc007002d019e0ca81fc80c3000c2c940518eea075a025c601011d00b61798130803b140c0e440098c2a000c55240058dd63c12001c64d00061dd40168007000a00944898a2b113228cc4cc8bc3128a1c2a002c003005a3c140038009003a010c3ba864d004a00147ac81a11e5615cc02585b702f222a40bf805080bb03ec03a40518fc621cc4608483110100160168007004a0684001805d003a180400289231252059c0254005800601740168f0f1e0a00242b985b70cfe1bac2d9857b000e0074021864d004a184c3d3876b17823cac76d839500a235c403087df1baa372c6358dc9070600146e9406184d6162c6ec8df9010604d2028c7750e6a2c9c23888590a821de40cd81331009012e001805d005a00242b98007003a00943008923125205ac2ab402d80061dd45d98051132a00b436781e7025e030a016c02514ee00242b980030096042c001802d0097000c02e804b058e12dc2678bb30c9a07f400e804314b624a40f38501048201840898b8680c3064c007404b80a2265432681fd00120074021800300ba012c25b892902d2018452d867d00ea14fc74b8de90666026408981e880c300242b985b30af6000c5d98051003a010c326806103d61d0432c810880c300740f84051800601a402e4009800601740128051001208ca023c00b132627c4120825e801701c404685ea8013000c02e87750c9a0094494804700060174782867f03ee0094030801d0eea1934300814f0ee60b7c4a487a7027208f4033800b1e820b3c0a9806d15f62acc3e5855d101a088403880b500120f0c441406d804a003c03887870fe9019e001805d003a0184300864d029e04e412787731e0a124c01281a500820dda031c17d00e9018600187730cfe1dd432680251292011c7828f2500ea016c0be842f030d011e0fe89951766011c0f3877914ed012e00182df00b900d62a08892803b000c0df805c80070b74540804b003a00940c18709000601bc01a842b08f100d600e804b0ae616c44ba8c1905ba15ec01281830c9a00d2001c04b003a15cc2d8897518320b742bd802503061934001803591421f4c02f823d02d23c3c1618bb303ba019a001c01d0c9a25d460c81c100c200943008a5d1a3626140fe806d07221bd4001807f00ee00d458f830b15ea018a025c0250096068200bc01f002e356435e406f86f600be1af8074803b3064037864d004a25d416e81d9003a00bc237810314ba047c11e824d05863c440ee857b027a2ecc033c1fd132a019c0d881ed096a1a7a017c1d90ae61804017869d07e61dcc38484c1008618042b9869d05ba009400e89750b6612dc2bd864d099e3c940fe8bb300ce077c5b6800e805f009416e81d90e1200bc572801d12ea19343008f11096e15ec2d7816302d213943bf82c3099a17540ee867d07720ecc03a82f501de2eec3f9819f029601ca0ecc2dd16e1052e0a5858a805f00bc1d4839080bb009468d805c8373031c0dc419f8fc620f42d2414b8d72067c2d2412f8e161aa435185c51f4609040a5405d804a01744ca864d03fa04bc35485b5008e1d72097c02514ee07643ba86c9025d07660ec80610e1504be38581e0821318540128a7703ce090430082b504da2e1c0618a550059011e2a0825c805b077c30a8025154a248c0978ae900860ff45d98109005a07bc4ca82df008d07be30a8025053a2ba453b81e704822d440ef41098c2a2a944918ae9025e010c1fe802514ee079c12081df176607c432681fd0a0207fc0238249132a2f542f781ef0dce042436241ff976604bc02183fd05be00b2092c125008506261f28042805b00b40c44067805a019a03bc02d00ed01560168054813300b404c41fd805a28da0fdc02d0d1107c601684e083df00b455041ed805a0db20f5c02d09d507a601689aa83cf00b44cd41e5805a23120f1c02d11b90786016894e83b300b444241d18a7e01d20e7c40700850726302824d0171))) (q (q (ReplayFast.packedGroup 6 0xb62e7802d009500260bc8161001200f62cf8d0114a900260b08179008215cc00480f30b9e00b45b94009808e05e40b0804100120f2408b807701f605740b18f4d08f600f2004c00903e5010602081c880af015c03ac08f00ea04f4628408f98ae053c6c8408b80ea04d466b402d805a21c203fc7750fae277c18180e280231dd431687bf0fae1ed43ea801111e9011e0238025000e05ea023c1c9000e010615280050f8d002e3ba8d34800b025c49480050c0204fc00584250856006e0ce81b88017011c00280410c0204fc249836f011e1744176800b126615e45e081a50206076c05680cf0035002e3ba80050926023c0238c1905ee04fc176809f00fe0514005808a811f0104300813f018e069428d830d01e9022e09f8132808f0014300813f01aa1c1c2ea8425085203f409f8005059e000c11a812d164e011c03d40058132001423d404780e202dc3c64005813201540018601027e0014066804714aa0fd2023c1c9027e306c337400583921dd4049809900aa117c001813f000a09e425b8c19011e011c3dc40058cfe001402a812d027e1cd4593813901160f8c42c408b8cfe022c001803907ea296c04e41398baa04e204cc00307ee016c031406180aa27c200dc01b00c1023605b8b7c803f017c3e3401b803e006c081808d01320f120a2c07b1326243436e89f0821f20d4087406b80d6289a09bc4d109b2289a099c0030f1904b60018127913618cc449411b80e2021c0c089e0802f18b44494009802e0022002c0050011001e0038008810b0214004409f813e002208bcd510011044e30d800881c312340044093800608ea048cd1b0011017e02f81c880af02446cc80570126000c44f812d046635d2049c0911b3208d404940919b3202440708093812635d2070c0910475024e09683d281230024001805716b2024c6a88a55012201dc07d816502da364c6ab849d1b2d024e0bc8c171ac9024600485730b62015c001889f01c236645ac8d51012235bc0e68126812310ec5ac81c9022e05dc3ac808c80af0024070843b0226072414686130126024412c83fb0f92001c1528f0508be107438086570c5a00a40d0824d0e12046c160805702ca045a08dc0090226024c12c80e103923c1422f809107f61074316828d0e02195c01482d90549038600480e10236003a096c1d3024f3d34629412582360022089c0091e4a038207fc0ff157903866cc8d8f031604cc0938d95059e362a049c62d121a024c44940d1827e0382049c13f1e5a024c09f86131e9a0344170812481a3024c09f811301a204967248cb1039a3a62089c0930392160c131890504ce05840324093812607241318267022618144828f4d00ca05e404d813700f301e41bb41138c2604fc53040c596420022049c13f0c260054011805b14c232c4027889280d7044c0e5405980b2037403981cf012601ac1df40938012123c0bc8c17023a0174004848f00d7047460b8179113e03ac010804f191101a603581c880b30024049806902fa123c0ad81a1001205f424781cf02b606d4039806f113e001c3a28a4f064a051411a8059054a029405c8195024a213a02cc77500b1024e004807300de024a034c069039e01bc03980c5169606e2034c0c5028e0374004889f009e24644ce81a1000e0514521810900d104ae04181890e2e058c0b44121809e32da08ecb1f160a06d2088c7b900061efa073c187001d03767928008808701dc02140bb823a037403a80ba81bb332c662849d18dd00360048d0b077600341f840d580820272065c59d01f20372054c1c114de035204ac127067501f604d80a8806b00d40d5403d807a00fc03e8095024202ee0bf8c70812b3a8424e8dea80fb04f409680e6807f00fc09e812d198100fe66b81211d4d00f608e899f0296064a011c02505c2005600480150e9a28a45828111007e008c01e8d70807f01f402e80bb01d5005603e8023007a091c482822f02f235c402e80bb002a00fc04a40bb876a0ecc0654095920a075c302812b037d01f61f98023007a08bc03e4023848e241404a8023081e06fa011c095048e24140a381970046113420887ea8047065c05d811f004504de0cc8146812b00241178247120a136c3a68111092620e201ec09509ea052401e4095845e04fc07081c304ce091c4828111166d00f6004813f01c2091c302803d145208bc09b81790346001c0a880950e6a01c4454812f010e399c66181c51c9906fe3bf845c834705e409f802501c208ec0d181be83af1dfc22d403d807a00220e4cf0f001104ae2e88427025506fe7a6873483631d9c2a0835883530024792800707e1016602c804f1935056e0c3815a833f042c2244183839e060a0c6c4cb031901fe2bb85d100fe20a439b419b940a13645464195871e03ba021c0830085064e6f78ebf093a3aea0c5cc531b3204d46c74187915a00220bfccd1093a335a0b5c16b0f2505a61048d0a823b33744778c7281d703ac70e8e27026a320a075c0eb029e01d464440eb98fe04f471040e580ca1d6c09e807501d503766cc8d770b46366a01ac33b00ea0dca010c0090042001c0bf4021801200d40c3802101b603747878f251e0a10bc0ed80b307e6199c08e8ac481bb00840c380db099200d406e874f0e3612940c583b7015f1d3c08e80af049503766bc803481b7303400440218012) (ReplayFast.packedGroup 6 0xbc01a80eb0042006c0784027830e00b4001875901ba00a4017803501d6009c0108e2b1c4a12746ec4035830e00b40018759001a297400380dd001e11c445481370216074475b402f801a2974001800701ba00b4014818700a2017423881d1115100b606e8187005a060c0068069005e0ae41fb402f805a069c0148093005e10bc030402d801a030c039800d005a008c077877f02de091c43381011dfd00b6006852f0256051a014c023001a00ac0bc84c9012e015403e8063085e00a402180830f3100a60028179001a025c02a807d005600240c38163003e1324031842f035e026c52e8041026e066c07f808901460132011c00d0baa025c2138423004605e408f8c2a8047025c2138055039e036c0c38005005600b401a80290046014201ac02b01b6024a016c02b030e073c0028759012e108c213805501b6003404d8a5d00fa06bc032806b005a134c020813701122aba015c09700aa016a00dc42f00be00aa006c00501ba0454006803f003600f43518a27027e24344c98035030e28041ff85e9172a13ec0258ab5035100f609f810e805324fc0d4401b830e00d408a813f007e016c00d8029007a011c263893f004606ac02880db037101463ac800f026e3adc756816719b9011e1f9803e8047016c010805d004622a201ec75f07e500a601f805b0079006e0068115132604fc4868241144e025c01a803f00b602c42178427085a00a43518703003600f60bc8161008e0fca00dc05b00ba00f404b845f030e006c52a80588037003c00d81370bd2067c2384035839e01bc08a805b001a061c02881a702ca003c4498035009e22fa01ac893025e00d450e807b18a9014601f81cf00e601bc0c3804502e20fca01fc03f023a014404b8063085e015c0b6802a80af025c08e8063085e01840d34051807e058c028403f830e016c01f813701cd00fe3ac801f803e022c758813d199500d609781310212019a00fcebf19ba053c75b401b9ae201ec62a88a90bfa04bc036400d8036003400f801b007e00340c38b1f006a008405f8759191238ac269804f113d00d658f801b001a02fc075401f80b602fc02e400d822a00d4006813f07ee001c3b58112801b00d408a809700b6006c006816500ae007c02fc0210eb5007e67e85cd003d015e264842f00ad003601a805b0992061c01f8759003616e400680c080af04fc01b83f709ee0fca01ac05f022a025c02d803f0036061c04980eb006a10bc2128079014a0c9405c80570e5201d4053802a80f3025c08a805b0126109401a84c9027e06e203ac75901f202ea02fc09700b6006c049842f00be01860b2802a80bf0bac217815307620e3a02cc11707e1006e04b811500b205e4264805b027e024c01a84250035016608a816100b605e409f83f707e6001c02381a080a305e426481a70282050c37e403f8c5a0162016c03f0eb500ae072807500c9005e00b802b0c5a287a015c57b1ede01e2011c12f1ae1005e00b805f00e200ac09880230b0a14840168915016e013c09d852900b6325462b8c1b037900b6015804f026200b402f800700e200ac30985290fae013c09880870a321a1c028405f8056061c007810b0262013c016c05b199900ae01185850af600ac3168a22805703745e5809708be001c038862d143a24344ef84fd0a820462011c023027e2f3a011c5870a42184c135805f005a00540118017035a04c4015849e805b161c2c28a3b00be161c0038125001e28ac44c80d909fa06b42a0802d048e03444828db2805b09ac30989990056090c016405f80be034a016c26b0bce00b435886b30cca170c2968125001e18b422183ff07f610f403080711b8e302c0be405f84b209ac0484005800a017a040c775011901fe3ba818e80f702cc0e440298eea00a203bc77503f1014e3ba86e880931dd408640398eea0982016c77504e1004609f8022801300e404b800902f20044375816100aa00b4023ca551a0200f60d5809505a900e60088097001205e40af816300720fbc249802d1d9a1172016c053005900e633f87c680230724016813f012e00240b0815d02be19fc375804708be0fcc02a8125016601241608039002201fc03040118eea1efc00887d10faa2f8400740398392025c004867f07ea0584016815d01660b040ed81f5027e011c1f9805502f2117c2b985570b5e3dbc08b807700721dd402a813f08be0184486899300f61fda01cc7bf0fa2002c3168104805b0724004816102f20a94579803901020fbc01e802d011e15cc03c85af032223a2040c67f169e06ec2ca850b0a6100f60e48009012e05e40b08039054a2bcc33f86eb008e0fbc01e4079815214da01ec1c904660494152808502c23cb403c8a61007901e6316889f0b0607544f187670056041c07b40398102007e1fb818d07e5002600482330072183c2db8079003d024e1bb8062807300e403cc00900a7011c025c13f034100e6796815d007100f62c18b448073025c01e815f02f20024119804700723e24029403983920a9401280390b2a16dc303867d010a1ce403c40398a660da43f0874f0072056201ec1c9012e0a940128161010a011c02d8081018214dc2ca8571064e018a004c179001204fc0b0803d005a012c047c20f01e5012e00480250f8e00240bc813f02c200f4016819712be053479680af0a6901064ef84d312e1)) (q (ReplayFast.packedGroup 5 0x5cc60b800d09a210e4265802f0015003600d800300de06344f58107147d00260108003000a04fc4b480d9003601fc02488250cd619a437c8703165a2f4c01189ea800f0074019801100b6006c004800d036e001c009818d005200c4657804f112a225c0e88e948027006c0048039001b001c019801500b6009409f8c8b06b206c4006804f198600a400987fb0056007a009c013006500260038033002a016c012813f001200641ac8767001a2984097804f1912330c0ba8035005100660198025027e00640038027007600c42b88b6b006d00ee0138033004a04fc00c80070022016c01c818d0052013c6574039804e00de00380330022016c027803702f204bc4548c7a806f00cc008805b024100d600987fa80670084002400d801a035a018c00d023500be00681048057003441b4029801a0c9a002c00d022201c40b58027003a025c001845f000a00a4043812f00ee1a32014c00d00e2049400783e307f610740148700800b00340158005003a0024017867d07de055c119402f801a05ac088802700e2021c0978080805700ac0178a3500060ada017c5990039002e0068125001e01c404b845f1de61bdc783800b13be289c59f8a20801718b424089eb070228fa002c00d02d60014038800b0606041431689de8017025c22f800d00e2002c088402b805600b6010816a8057006c08880b7004e2f0c088872d0053195c01c4027824e000c5a2402380de0632010c0070039007e05a8c56803b00143e3401b80e2003600d823b003600ac04b80dd0046061c001800d07e6024c2158b17001e01140c18137003d003600684c7020208ca00dc0270042006c0c380dd00d2008c0068605003a102458a8b8d01d2304c09480b906e21b0200ec01d00520374003802b0046003430283f3030a024a014c0dd001a18144e2857312c9007601580270042025c06e8029001a18141fb809301d60bdc215840b003a2d2c45480330bfa00b40ee87490af6032a016c01b001a20cc5ae8738803b00ac06e83f7012e024c21580230036003430280ab003a35f2013c021030e03740348097004e15ac018842f012600dc5f7842d001a0fcc1fb857101420f1a013c00d0c0a008c013825501da271406e8097085a1c241f8842f160a024a013c097085a061c06e8069004210bc064803101260fdc00686050182006c01187090b5616240764021805213240108155017a009a010c187001a037403481230041009e0c380dd00d20034010c021049a0242010c01b012e00342648029004618140d9842f0076037a00dc0dd00b603740168187003600143ac801f026e003a00dc0dd07ee0374013802902ca) (ReplayFast.packedGroup 3 0x1e9a00840028007003a000c0928009000204fc005801b12d2003c51f8a27001a27ac2b88b6b182e01fc412400d820e00b2005c007003a003409f802d0006025c22f81250012000400d800f0bd20fec316895d144213fc00584f503ba1a7c39d86fb165a26bc4ef818d1031003609f8016801303140108007012e038400e8003004e002400d8005001e04fc2f483fb0c5a28744ae80d9144213fc00580d10d3631a462d81c709ea2cbc62e400b94c2264c121864100a50026010816b0042001c04b801d0006038400d8005001e289c09f89690012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25150 : (runProg 6 (evenMask 217) (s25150,get4 s25150 0) p25150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h79 h82 h84 h87 h94 h96 h99 h112 h116 h117 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u18 := (R u82 Z864 82)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25150 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4959 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1103 82),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u57 Z2100 57),(R Z6576 u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7442 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),(R Z5109 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1384,Z5707,Z1384,Z1384⟩,⟨Z2259,Z6787,Z2259,Z2259⟩,⟨Z3501,(R Z7751 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z562 12),Z5338,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1726,Z5956,Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z6912,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5497,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1879,Z6232,Z1879,Z1879⟩,⟨Z2828,Z7136,Z2828,Z2828⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4988 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6652 u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7472 u99 99) u116 116),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5131 u84 84) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u12 Z1414 12),Z5786,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6832 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,Z7803,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z629 79),Z5371,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨Z2613,Z6961,Z2613,Z2613⟩,Z3763⟩,⟨⟨(R (R u82 Z912 82) u84 84),Z5530,(R (R u82 Z912 82) u84 84),(R (R u82 Z912 82) u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6304,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),Z7192,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5028,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u57 Z1242 57),(R (R Z5650 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z6725,Z2200,Z2200⟩,⟨Z3339,Z7593,Z3339,Z3339⟩⟩,⟨⟨Z483,(R (R Z5172 u84 84) u112 112),Z483,Z483⟩,⟨(R Z1496 u94 94),(R (R Z5819 u112 112) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2380 126),Z6860,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3609,(R Z7852 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z679,(R Z5413 u117 117),Z679,Z679⟩,⟨Z1820,Z6084,Z1820,Z1820⟩,⟨Z2670,Z7038,Z2670,Z2670⟩,Z3809⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5583 u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1972,Z6404,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7278,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5059 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),Z5686,(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨Z2243,Z6756,Z2243,Z2243⟩,⟨Z3390,Z7693,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z5222 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5846 u112 112),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2439,Z6884,Z2439,Z2439⟩,Z3658⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5438 u32 32) u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1836,Z6172,Z1836,Z1836⟩,⟨Z2686,Z7074,Z2686,Z2686⟩,Z3875⟩,⟨⟨Z1038,(R (R Z5602 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2042,Z6476,Z2042,Z2042⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4914 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4968,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1112,(R (R Z5622 u32 32) u96 96),Z1112,Z1112⟩,⟨(R u121 Z2117 121),Z6588,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R Z7451 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5115 u32 32) u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u123 123),(R (R Z5734 u112 112) u117 117),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2270,(R Z6791 u116 116),Z2270,Z2270⟩,⟨Z3512,Z7755,Z3512,Z3512⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z5343 u32 32) u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1736,Z5972,Z1736,Z1736⟩,⟨(R u121 Z2547 121),Z6923,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3722⟩,⟨⟨(R u65 Z851 65),(R (R Z5509 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6252,Z1897,Z1897⟩,⟨Z2839,Z7146,Z2839,Z2839⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5001,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,(R (R Z5638 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2171,(R Z6668 u116 116),Z2171,Z2171⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7484 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5136 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5795,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2323,Z6843,Z2323,Z2323⟩,⟨Z3568,(R Z7810 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u79 Z637 79),Z5380,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1760,Z6036,Z1760,Z1760⟩,⟨Z2632,Z6982,Z2632,Z2632⟩,Z3780⟩,⟨⟨(R (R u82 Z916 82) u84 84),(R Z5552 u112 112),(R (R u82 Z916 82) u84 84),(R (R u82 Z916 82) u84 84)⟩,⟨Z1952,Z6314,Z1952,Z1952⟩,⟨(R u64 Z2898 64),Z7198,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5040 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1270 121),Z5655,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6733,Z2210,Z2210⟩,⟨Z3357,Z7600,Z3357,Z3357⟩⟩,⟨⟨(R Z487 u76 76),(R Z5178 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1564,Z5827,Z1564,Z1564⟩,⟨(R u126 Z2393 126),(R Z6865 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨Z687,(R Z5424 u112 112),Z687,Z687⟩,⟨Z1824,Z6104,Z1824,Z1824⟩,⟨Z2674,Z7049,Z2674,Z2674⟩,Z3833⟩,⟨⟨Z978,(R (R Z5590 u32 32) u96 96),Z978,Z978⟩,⟨Z1976,Z6416,Z1976,Z1976⟩,⟨(R u121 Z2953 121),Z7294,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨Z265,(R (R Z5066 u84 84) u112 112),Z265,Z265⟩,⟨(R Z1337 u94 94),Z5693,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2247,(R Z6762 u116 116),Z2247,Z2247⟩,⟨Z3432,(R (R Z7716 u99 99) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5238 u32 32) u96 96),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u1 Z1672 1),(R Z5851 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6891,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3674⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5442 u32 32) u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1842,Z6188,Z1842,Z1842⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7080 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z1049,(R (R Z5606 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2052,Z6492,Z2052,Z2052⟩,⟨(R u57 Z3030 57),(R Z7368 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4980 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1126 u94 94),(R (R Z5626 u32 32) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),Z6600,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7459 u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u12 Z1397 12),(R Z5749 u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2289 u112 112),Z6810,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3527,(R Z7766 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z599,(R (R Z5347 u32 32) u96 96),Z599,Z599⟩,⟨Z1744,Z5990,Z1744,Z1744⟩,⟨(R (R Z2581 u54 54) u58 58),Z6927,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3738⟩,⟨⟨(R u82 Z895 82),(R (R Z5513 u32 32) u96 96),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6268 u99 99),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R Z2873 u87 87) u117 117),(R (R Z7156 u99 99) u116 116),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5015,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1207 u32 32),(R (R Z5642 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2183,Z6688,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7579,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z440,(R Z5146 u84 84),Z440,Z440⟩,⟨Z1461,(R Z5800 u112 112),Z1461,Z1461⟩,⟨Z2332,Z6851,Z2332,Z2332⟩,⟨Z3574,(R Z7824 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z652,Z5389,Z652,Z652⟩,⟨Z1764,Z6052,Z1764,Z1764⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6997,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,Z3787⟩,⟨⟨Z940,Z5561,Z940,Z940⟩,⟨Z1957,Z6328,Z1957,Z1957⟩,⟨(R (R Z2925 u116 116) u128 128),Z7223,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4503⟩⟩,⟨⟨⟨Z164,Z5046,Z164,Z164⟩,⟨(R u121 Z1277 121),(R Z5665 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,(R Z6741 u99 99),Z2219,Z2219⟩,⟨Z3375,(R (R Z7616 u99 99) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z491,(R Z5184 u84 84),Z491,Z491⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5834 u117 117),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2402,Z6869,Z2402,Z2402⟩,Z3642⟩,⟨⟨Z696,Z5430,Z696,Z696⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨Z2678,Z7059,Z2678,Z2678⟩,Z3840⟩,⟨⟨Z988,(R (R (R Z5594 u32 32) u96 96) u117 117),Z988,Z988⟩,⟨(R u7 Z1990 7),Z6440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7299,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5075 u32 32) u84 84) u96 96),Z270,Z270⟩,⟨Z1363,Z5699,Z1363,Z1363⟩,⟨(R u12 Z2251 12),Z6774,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3446,Z7742,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1703 65),(R Z5858 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6895,Z2463,Z2463⟩,Z3689⟩,⟨⟨(R u79 Z754 79),Z5463,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1857,Z6200,Z1857,Z1857⟩,⟨(R u126 Z2812 126),(R Z7105 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z5610 u32 32) u96 96) u112 112),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6524,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3034 57),Z7411,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),(R (R Z5630 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z6632 u99 99),Z2136,Z2136⟩,⟨(R u64 Z3221 64),(R Z7466 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u12 Z1404 12),(R Z5754 u112 112),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6823,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3534,(R Z7789 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5351 u32 32) u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1752,(R Z6004 u99 99),Z1752,Z1752⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z6938,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u82 Z908 82),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1925,(R Z6288 u116 116),Z1925,Z1925⟩,⟨Z2878,(R Z7165 u116 116),Z2878,Z2878⟩,(R (R Z4427 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5020,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5646 u32 32) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2188,Z6713,Z2188,Z2188⟩,⟨Z3322,Z7589,Z3322,Z3322⟩⟩,⟨⟨Z459,(R Z5163 u84 84),Z459,Z459⟩,⟨Z1484,Z5809,Z1484,Z1484⟩,⟨Z2344,(R Z6856 u99 99),Z2344,Z2344⟩,⟨Z3594,(R Z7831 u99 99),Z3594,Z3594⟩⟩,⟨⟨Z663,(R Z5397 u112 112),Z663,Z663⟩,⟨Z1790,Z6072,Z1790,Z1790⟩,⟨(R (R Z2665 u99 99) u123 123),Z7022,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3803⟩,⟨⟨Z958,(R Z5571 u112 112),Z958,Z958⟩,⟨Z1965,Z6338,Z1965,Z1965⟩,⟨(R u57 Z2939 57),(R Z7255 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5053 u117 117),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1288,Z5678,Z1288,Z1288⟩,⟨(R (R Z2239 u99 99) u123 123),Z6749,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3384,Z7646,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5189 u84 84) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u79 Z1591 79),(R Z5841 u112 112),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2413,(R Z6876 u116 116),Z2413,Z2413⟩,Z3649⟩,⟨⟨(R Z703 u94 94),(R (R Z5434 u32 32) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1832,Z6152,Z1832,Z1832⟩,⟨Z2682,Z7069,Z2682,Z2682⟩,Z3861⟩,⟨⟨Z995,(R (R Z5598 u32 32) u96 96),Z995,Z995⟩,⟨(R u7 Z1996 7),Z6460,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7305 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4723⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5091 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1372,(R Z5703 u117 117),Z1372,Z1372⟩,⟨(R u12 Z2255 12),Z6783,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3456,(R Z7746 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z557 12),(R Z5296 u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1713,(R Z5865 u117 117),Z1713,Z1713⟩,⟨(R Z2476 u46 46),Z6902,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3708⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),Z5483,(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6216,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u126 Z2818 126),Z7128,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4191⟩,⟨⟨Z1079,(R (R Z5614 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2083,Z6552,Z2083,Z2083⟩,⟨(R Z3095 u58 58),(R Z7421 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R Z4948 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4961,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1105,(R (R Z5619 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u57 Z2102 57),Z6580,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7445,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5110 u84 84),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1389 u123 123),Z5724,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u12 Z2260 12),Z6788,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3503,(R (R Z7752 u99 99) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5340 u32 32) u96 96),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1729,Z5960,Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6919,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5501,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1885,Z6236,Z1885,Z1885⟩,⟨Z2829,Z7141,Z2829,Z2829⟩,Z4243⟩⟩,⟨⟨⟨Z35,(R (R Z4989 u32 32) u96 96),Z35,Z35⟩,⟨(R u7 Z1148 7),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2163,Z6656,Z2163,Z2163⟩,⟨(R (R Z3259 u123 123) u128 128),Z7474,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5132 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1424,(R Z5789 u112 112),Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),Z6834,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3563,(R Z7806 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z631,Z5372,Z631,Z631⟩,⟨Z1757,(R Z6024 u116 116),Z1757,Z1757⟩,⟨Z2619,(R Z6975 u99 99),Z2619,Z2619⟩,Z3775⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5540,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6308,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,Z7194,Z2888,Z2888⟩,(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5034,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5651 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,Z6726,Z2204,Z2204⟩,⟨Z3351,Z7594,Z3351,Z3351⟩⟩,⟨⟨Z484,(R (R (R Z5174 u84 84) u112 112) u117 117),Z484,Z484⟩,⟨(R Z1497 u94 94),(R Z5821 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2382 126),(R Z6861 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3610⟩,⟨⟨Z680,(R Z5414 u117 117),Z680,Z680⟩,⟨Z1821,Z6090,Z1821,Z1821⟩,⟨Z2671,Z7042,Z2671,Z2671⟩,Z3823⟩,⟨⟨Z975,(R (R Z5587 u32 32) u96 96),Z975,Z975⟩,⟨Z1973,Z6408,Z1973,Z1973⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7284,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1316 82),(R Z5688 u112 112),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2244,(R Z6757 u99 99),Z2244,Z2244⟩,⟨Z3427,(R Z7695 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5223,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1659,(R (R Z5848 u112 112) u117 117),Z1659,Z1659⟩,⟨(R u79 Z2440 79),Z6885,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3661⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1837,Z6174,Z1837,Z1837⟩,⟨Z2692,(R Z7075 u99 99),Z2692,Z2692⟩,Z3881⟩,⟨⟨Z1041,(R (R Z5603 u32 32) u96 96),Z1041,Z1041⟩,⟨Z2043,Z6480,Z2043,Z2043⟩,⟨(R u57 Z3021 57),Z7339,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4971,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1114 82),(R (R Z5623 u32 32) u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2119 121),Z6590,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),Z7456,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1393 u123 123),(R Z5736 u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2271,Z6807,Z2271,Z2271⟩,⟨Z3519,(R Z7757 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5344 u32 32) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1740,Z5980,Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z6924,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨(R u65 Z853 65),(R (R Z5510 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6256,Z1902,Z1902⟩,⟨Z2842,Z7147,Z2842,Z2842⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5005 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z5639 u32 32) u96 96) u117 117),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2173,Z6672,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7486 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5137 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5796 u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2325,Z6844,Z2325,Z2325⟩,⟨Z3569,(R Z7813 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z638 79),Z5382,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1761,Z6040,Z1761,Z1761⟩,⟨Z2635,Z6993,Z2635,Z2635⟩,Z3782⟩,⟨⟨Z917,Z5557,Z917,Z917⟩,⟨Z1953,Z6316,Z1953,Z1953⟩,⟨Z2907,(R Z7200 u116 116),Z2907,Z2907⟩,(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5041 u112 112),Z141,Z141⟩,⟨(R u121 Z1271 121),(R Z5656 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6735,Z2212,Z2212⟩,⟨Z3359,(R Z7603 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z488 u76 76),(R Z5180 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1566,(R Z5828 u117 117),Z1566,Z1566⟩,⟨(R u126 Z2394 126),(R Z6866 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3632⟩,⟨⟨Z689,Z5426,Z689,Z689⟩,⟨Z1825,Z6108,Z1825,Z1825⟩,⟨Z2675,(R Z7051 u116 116),Z2675,Z2675⟩,Z3835⟩,⟨⟨Z979,(R (R (R Z5591 u32 32) u96 96) u112 112),Z979,Z979⟩,⟨(R u7 Z1981 7),Z6420,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z7296,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4663 u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z5069 u84 84) u117 117),Z267,Z267⟩,⟨Z1341,Z5695,Z1341,Z1341⟩,⟨Z2248,Z6764,Z2248,Z2248⟩,⟨Z3433,Z7733,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5239 u32 32) u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1692 65),(R Z5852 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2460 64),Z6892,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3675⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5443,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1843,Z6192,Z1843,Z1843⟩,⟨(R (R Z2743 u54 54) u61 61),Z7096,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4111⟩,⟨⟨Z1054,(R (R Z5607 u32 32) u96 96),Z1054,Z1054⟩,⟨Z2053,Z6500,Z2053,Z2053⟩,⟨(R u57 Z3031 57),Z7372,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4981 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R (R Z5627 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z6604 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,(R Z7461 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1398,Z5750,Z1398,Z1398⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6811 u99 99),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3530,(R Z7768 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z609,(R (R (R Z5348 u32 32) u96 96) u117 117),Z609,Z609⟩,⟨Z1746,Z5992,Z1746,Z1746⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z6933,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,Z3739⟩,⟨⟨(R u82 Z897 82),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6272,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z7158,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5016,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2185,(R Z6704 u116 116),Z2185,Z2185⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7581 u99 99),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5151 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5801 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z6852,Z2336,Z2336⟩,⟨Z3577,(R (R Z7825 u99 99) u116 116),Z3577,Z3577⟩⟩,⟨⟨Z653,(R Z5390 u112 112),Z653,Z653⟩,⟨Z1773,Z6056,Z1773,Z1773⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6999 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3789⟩,⟨⟨Z941,(R Z5562 u117 117),Z941,Z941⟩,⟨Z1961,Z6330,Z1961,Z1961⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7225 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4531⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5047 u117 117),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1279 121),Z5670,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6743,Z2222,Z2222⟩,⟨Z3378,(R Z7630 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z492 u76 76),(R Z5185 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5837,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2404,(R Z6872 u116 116),Z2404,Z2404⟩,Z3644⟩,⟨⟨(R Z699 u94 94),(R (R Z5431 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1829,Z6130,Z1829,Z1829⟩,⟨Z2679,Z7060,Z2679,Z2679⟩,Z3841⟩,⟨⟨Z989,(R (R Z5595 u32 32) u96 96),Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z6444 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7300 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4683⟩⟩,⟨⟨⟨Z271,(R Z5082 u84 84),Z271,Z271⟩,⟨Z1364,Z5700,Z1364,Z1364⟩,⟨(R u12 Z2252 12),(R Z6777 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3451,Z7743,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5245 u32 32) u96 96),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1704 65),(R Z5859 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2464 64),Z6896,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3691⟩,⟨⟨Z758,(R Z5474 u112 112),Z758,Z758⟩,⟨Z1859,Z6204,Z1859,Z1859⟩,⟨(R u126 Z2813 126),Z7112,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5611 u32 32) u96 96),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6528 u116 116),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3071,Z7412,Z3071,Z3071⟩,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4985 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R (R Z5631 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6636 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,(R Z7468 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u12 Z1408 12),Z5759,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2295,Z6829,Z2295,Z2295⟩,⟨Z3545,(R Z7798 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R Z625 u15 15),(R Z5356 u112 112),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1753,Z6008,Z1753,Z1753⟩,⟨(R u82 Z2596 82),(R Z6939 u99 99),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3758⟩,⟨⟨(R u82 Z909 82),(R (R Z5519 u32 32) u96 96),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1928,Z6292,Z1928,Z1928⟩,⟨Z2884,(R Z7172 u116 116),Z2884,Z2884⟩,(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5022 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R Z5647 u32 32) u96 96) u117 117),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2189,Z6715,Z2189,Z2189⟩,⟨Z3326,(R Z7590 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z472,(R (R Z5168 u84 84) u117 117),Z472,Z472⟩,⟨Z1485,(R Z5813 u117 117),Z1485,Z1485⟩,⟨Z2345,Z6857,Z2345,Z2345⟩,⟨Z3595,(R Z7835 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5399 u112 112) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1791,(R Z6076 u99 99),Z1791,Z1791⟩,⟨Z2667,Z7024,Z2667,Z2667⟩,Z3805⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5575,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1966,Z6340,Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z7266,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4579⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z5055,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),Z5679,(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨(R (R Z2240 u99 99) u123 123),Z6751,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3385,(R Z7650 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z519 u15 15),(R Z5190 u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1592,(R Z5842 u112 112),Z1592,Z1592⟩,⟨Z2415,(R Z6879 u116 116),Z2415,Z2415⟩,Z3651⟩,⟨⟨(R Z704 u94 94),(R (R Z5435 u32 32) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1833,Z6154,Z1833,Z1833⟩,⟨Z2683,Z7071,Z2683,Z2683⟩,Z3862⟩,⟨⟨(R Z996 u18 18),(R (R Z5599 u32 32) u96 96),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u7 Z1997 7),Z6464,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7322,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4727⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5100 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1373,(R Z5704 u117 117),Z1373,Z1373⟩,⟨Z2256,Z6784,Z2256,Z2256⟩,⟨Z3458,Z7747,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5314 u32 32) u96 96),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1723,Z5866,Z1723,Z1723⟩,⟨Z2507,Z6905,Z2507,Z2507⟩,Z3710⟩,⟨⟨Z811,Z5486,Z811,Z811⟩,⟨(R (R Z1869 u99 99) u116 116),Z6220,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2825,Z7133,Z2825,Z2825⟩,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z5615 u32 32) u96 96),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6560,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z7428,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩,Z4950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4966 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1108 82),(R (R Z5620 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2112 121),Z6582,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7446 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5113 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u123 123),Z5727,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u12 Z2261 12),Z6789,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3505,(R Z7753 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5341 u32 32) u96 96),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1734,Z5964,Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6920,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3718⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5502,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1888,Z6244,Z1888,Z1888⟩,⟨Z2830,Z7142,Z2830,Z2830⟩,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4990 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z6660,Z2164,Z2164⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7477 u116 116),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5133 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5792 u117 117),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6837 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,Z7808,Z3564,Z3564⟩⟩,⟨⟨Z632,Z5377,Z632,Z632⟩,⟨Z1758,Z6028,Z1758,Z1758⟩,⟨Z2620,Z6976,Z2620,Z2620⟩,Z3776⟩,⟨⟨(R (R u82 Z914 82) u84 84),Z5541,(R (R u82 Z914 82) u84 84),(R (R u82 Z914 82) u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6310,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2896 64),(R Z7195 u99 99),(R u64 Z2896 64),(R u64 Z2896 64)⟩,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5035,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1265 121),(R (R Z5652 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,Z6731,Z2206,Z2206⟩,⟨Z3352,(R Z7595 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z485,(R (R Z5176 u84 84) u112 112),Z485,Z485⟩,⟨(R Z1498 u94 94),(R Z5822 u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2384 126),(R Z6863 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3611⟩,⟨⟨Z683,(R (R Z5418 u32 32) u96 96),Z683,Z683⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,⟨Z2672,Z7043,Z2672,Z2672⟩,Z3824⟩,⟨⟨Z976,(R (R Z5588 u32 32) u96 96),Z976,Z976⟩,⟨Z1974,Z6410,Z1974,Z1974⟩,⟨(R u121 Z2950 121),(R Z7285 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4639⟩⟩,⟨⟨⟨Z247,(R Z5063 u84 84),Z247,Z247⟩,⟨(R u82 Z1322 82),(R Z5691 u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2245,Z6759,Z2245,Z2245⟩,⟨Z3428,(R Z7703 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5235 u32 32) u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1663 1),(R (R Z5849 u112 112) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2443 79),Z6886,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5440 u32 32) u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1838,Z6176,Z1838,Z1838⟩,⟨Z2735,Z7077,Z2735,Z2735⟩,Z3885⟩,⟨⟨Z1044,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1044,Z1044⟩,⟨Z2044,Z6484,Z2044,Z2044⟩,⟨(R u57 Z3022 57),(R Z7351 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4975 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1115 82),(R (R Z5624 u32 32) u96 96),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2121 121),Z6592,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3205 126),Z7457,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1394,(R Z5737 u112 112),Z1394,Z1394⟩,⟨Z2276,Z6808,Z2276,Z2276⟩,⟨Z3521,(R Z7761 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z571 12),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1741,Z5984,Z1741,Z1741⟩,⟨(R Z2556 u117 117),(R Z6925 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩,⟨⟨(R u65 Z854 65),(R (R Z5511 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6260,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2850,(R Z7150 u116 116),Z2850,Z2850⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,(R (R Z5640 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2175,Z6680,Z2175,Z2175⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7568,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5140 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5798 u112 112) u117 117),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2326,(R Z6846 u116 116),Z2326,Z2326⟩,⟨Z3570,(R Z7815 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u79 Z641 79),(R Z5383 u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1762,Z6042,Z1762,Z1762⟩,⟨Z2637,Z6995,Z2637,Z2637⟩,Z3783⟩,⟨⟨Z926,Z5558,Z926,Z926⟩,⟨Z1954,Z6320,Z1954,Z1954⟩,⟨Z2908,Z7216,Z2908,Z2908⟩,(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨Z157,Z5042,Z157,Z157⟩,⟨(R u121 Z1274 121),(R Z5659 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,Z6737,Z2213,Z2213⟩,⟨Z3372,(R Z7610 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z489 u76 76),(R Z5181 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1568,Z5830,Z1568,Z1568⟩,⟨(R Z2396 u112 112),(R (R Z6867 u99 99) u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3633⟩,⟨⟨Z691,(R Z5427 u117 117),Z691,Z691⟩,⟨Z1826,Z6110,Z1826,Z1826⟩,⟨Z2676,Z7055,Z2676,Z2676⟩,Z3837⟩,⟨⟨Z980,(R (R Z5592 u32 32) u96 96),Z980,Z980⟩,⟨(R u7 Z1984 7),(R Z6424 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z7297,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4669 u112 112)⟩⟩,⟨⟨⟨Z268,(R Z5071 u84 84),Z268,Z268⟩,⟨Z1347,Z5696,Z1347,Z1347⟩,⟨(R u12 Z2249 12),Z6771,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3439,(R Z7739 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1694 65),Z5854,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6893,Z2461,Z2461⟩,Z3677⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5452,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1844,Z6194,Z1844,Z1844⟩,⟨(R (R Z2744 u54 54) u61 61),Z7097,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4121 u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5608 u32 32) u96 96),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2055,(R Z6508 u99 99),Z2055,Z2055⟩,⟨(R u57 Z3032 57),(R Z7375 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4982 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6620,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3219 64),Z7462,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u12 Z1402 12),Z5751,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6816 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3531,(R Z7774 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5349 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1749,Z5996,Z1749,Z1749⟩,⟨(R (R Z2584 u18 18) u58 58),Z6936,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,Z3741⟩,⟨⟨(R u82 Z899 82),(R (R Z5515 u32 32) u96 96),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6276,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z7163,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5017 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5644 u32 32) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2186,Z6708,Z2186,Z2186⟩,⟨Z3318,(R Z7586 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z453 12),(R Z5155 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5802,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,Z6853,Z2339,Z2339⟩,⟨Z3579,(R (R Z7828 u99 99) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z654,Z5392,Z654,Z654⟩,⟨Z1787,Z6060,Z1787,Z1787⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z7003,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,Z3800⟩,⟨⟨Z942,Z5565,Z942,Z942⟩,⟨Z1962,Z6332,Z1962,Z1962⟩,⟨(R Z2928 u128 128),(R Z7246 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5050,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1280 121),Z5672,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6744,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3380,Z7631,Z3380,Z3380⟩⟩,⟨⟨Z493,(R Z5186 u84 84),Z493,Z493⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5838 u112 112),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2407,Z6874,Z2407,Z2407⟩,Z3645⟩,⟨⟨(R Z701 u94 94),(R (R Z5432 u32 32) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1830,Z6136,Z1830,Z1830⟩,⟨Z2680,(R Z7061 u99 99),Z2680,Z2680⟩,Z3854⟩,⟨⟨Z990,(R (R Z5596 u32 32) u96 96),Z990,Z990⟩,⟨(R u7 Z1993 7),Z6448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7301,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5088 u84 84),Z292,Z292⟩,⟨Z1369,Z5701,Z1369,Z1369⟩,⟨Z2253,Z6780,Z2253,Z2253⟩,⟨Z3454,Z7744,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5246 u32 32) u96 96),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1706 u99 99),Z5860,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u64 Z2471 64),Z6898,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3696⟩,⟨⟨(R u12 Z771 12),Z5476,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1862,(R Z6208 u99 99),Z1862,Z1862⟩,⟨(R u126 Z2815 126),Z7123,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4163 u84 84) u112 112)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5612 u32 32) u96 96),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6532,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u64 Z3088 64),Z7413,(R u64 Z3088 64),(R u64 Z3088 64)⟩,(R (R Z4939 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4986 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6644 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3237 u61 61),(R Z7469 u99 99),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1409,Z5766,Z1409,Z1409⟩,⟨Z2310,Z6830,Z2310,Z2310⟩,⟨Z3546,(R Z7799 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z626 79),Z5361,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1754,Z6012,Z1754,Z1754⟩,⟨(R u82 Z2605 82),Z6940,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3759⟩,⟨⟨(R u82 Z910 82),(R (R Z5520 u32 32) u96 96),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1931,Z6298,Z1931,Z1931⟩,⟨Z2885,Z7190,Z2885,Z2885⟩,(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5023,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1235,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1235,Z1235⟩,⟨Z2191,Z6716,Z2191,Z2191⟩,⟨Z3328,Z7591,Z3328,Z3328⟩⟩,⟨⟨Z473,(R Z5170 u84 84),Z473,Z473⟩,⟨Z1487,Z5815,Z1487,Z1487⟩,⟨Z2346,Z6858,Z2346,Z2346⟩,⟨Z3596,(R Z7844 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5401 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨Z2668,(R Z7025 u116 116),Z2668,Z2668⟩,Z3806⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5577 u117 117),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1968,(R Z6344 u116 116),Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z7267,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4595 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5056,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5680 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6753,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3386,Z7689,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z531 79),(R Z5192 u84 84),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u79 Z1595 79),(R Z5844 u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2418,(R Z6881 u116 116),Z2418,Z2418⟩,Z3653⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1834,Z6158,Z1834,Z1834⟩,⟨Z2684,Z7072,Z2684,Z2684⟩,Z3866⟩,⟨⟨Z1023,(R (R Z5600 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2030,(R Z6468 u99 99),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7330 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5101 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1375,Z5705,Z1375,Z1375⟩,⟨(R u12 Z2257 12),Z6785,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3469,(R Z7749 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z560 12),(R Z5320 u112 112),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1724,Z5868,Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6909,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R u1 Z823 1),(R Z5492 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6224,Z1871,Z1871⟩,⟨Z2826,Z7134,Z2826,Z2826⟩,Z4211⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5616 u32 32) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z6564 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z7431,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,Z4951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4967,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1109 82),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2115 121),Z6584,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),Z7449,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5114 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1391 u123 123),Z5731,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u12 Z2262 12),Z6790,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3509,Z7754,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5342 u32 32) u96 96),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1735,Z5968,Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6922,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3719⟩,⟨⟨(R u65 Z849 65),(R Z5504 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z6248,Z1893,Z1893⟩,⟨Z2836,(R Z7143 u116 116),Z2836,Z2836⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5000,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1182,Z1182⟩,⟨Z2166,Z6664,Z2166,Z2166⟩,⟨(R Z3261 u128 128),(R Z7481 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5135 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5794,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2322,(R Z6841 u99 99),Z2322,Z2322⟩,⟨Z3566,Z7809,Z3566,Z3566⟩⟩,⟨⟨Z635,(R Z5378 u117 117),Z635,Z635⟩,⟨Z1759,Z6032,Z1759,Z1759⟩,⟨Z2623,Z6979,Z2623,Z2623⟩,Z3778⟩,⟨⟨(R u82 Z915 82),Z5551,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1951,Z6312,Z1951,Z1951⟩,⟨Z2897,Z7197,Z2897,Z2897⟩,(R (R (R Z4455 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5038 u112 112) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1268 121),Z5654,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6732,Z2207,Z2207⟩,⟨Z3353,Z7596,Z3353,Z3353⟩⟩,⟨⟨Z486,(R (R Z5177 u84 84) u112 112),Z486,Z486⟩,⟨Z1553,Z5826,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z6864 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨Z685,Z5423,Z685,Z685⟩,⟨Z1823,Z6100,Z1823,Z1823⟩,⟨Z2673,Z7048,Z2673,Z2673⟩,Z3830⟩,⟨⟨Z977,(R (R Z5589 u32 32) u96 96),Z977,Z977⟩,⟨Z1975,Z6412,Z1975,Z1975⟩,⟨(R u121 Z2952 121),(R Z7288 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4651 u112 112)⟩⟩,⟨⟨⟨Z262,(R Z5065 u84 84),Z262,Z262⟩,⟨(R u82 Z1328 82),(R Z5692 u112 112),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u12 Z2246 12),Z6760,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3430,(R Z7710 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5236 u32 32) u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1666 1),(R Z5850 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u79 Z2446 79),Z6888,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3671⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5441 u32 32) u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1839,Z6184,Z1839,Z1839⟩,⟨(R (R Z2740 u54 54) u61 61),Z7079,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3886⟩,⟨⟨Z1047,(R (R Z5605 u32 32) u96 96),Z1047,Z1047⟩,⟨Z2047,(R Z6488 u116 116),Z2047,Z2047⟩,⟨(R u57 Z3029 57),(R Z7360 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4979 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1121 82),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2123 121),(R Z6596 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),Z7458,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1396,(R Z5748 u117 117),Z1396,Z1396⟩,⟨Z2282,Z6809,Z2282,Z2282⟩,⟨Z3524,(R Z7764 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z572 12),(R (R Z5346 u32 32) u96 96),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1743,Z5988,Z1743,Z1743⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,Z3737⟩,⟨⟨(R u65 Z856 65),(R (R Z5512 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6264,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2856,(R Z7153 u99 99),Z2856,Z2856⟩,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5011,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1206 u32 32),(R (R Z5641 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2177,(R Z6684 u116 116),Z2177,Z2177⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7578,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z436,(R (R Z5141 u84 84) u112 112),Z436,Z436⟩,⟨Z1459,(R Z5799 u112 112),Z1459,Z1459⟩,⟨Z2330,Z6848,Z2330,Z2330⟩,⟨Z3572,(R Z7823 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R Z650 u69 69),Z5388,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1763,Z6044,Z1763,Z1763⟩,⟨Z2652,Z6996,Z2652,Z2652⟩,Z3786⟩,⟨⟨Z938,(R Z5559 u112 112),Z938,Z938⟩,⟨Z1955,(R Z6324 u99 99),Z1955,Z1955⟩,⟨Z2914,Z7217,Z2914,Z2914⟩,(R Z4499 u117 117)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5045,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u121 Z1276 121),Z5663,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z6738,Z2216,Z2216⟩,⟨Z3373,(R Z7615 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5183 u84 84) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1571,Z5831,Z1571,Z1571⟩,⟨Z2401,(R Z6868 u99 99),Z2401,Z2401⟩,Z3641⟩,⟨⟨Z693,Z5429,Z693,Z693⟩,⟨Z1827,Z6112,Z1827,Z1827⟩,⟨Z2677,Z7058,Z2677,Z2677⟩,Z3839⟩,⟨⟨Z987,(R (R Z5593 u32 32) u96 96),Z987,Z987⟩,⟨(R u7 Z1986 7),Z6428,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z7298,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4671 u112 112)⟩⟩,⟨⟨⟨Z269,(R Z5072 u84 84),Z269,Z269⟩,⟨Z1358,(R Z5698 u117 117),Z1358,Z1358⟩,⟨Z2250,(R Z6772 u99 99),Z2250,Z2250⟩,⟨Z3443,Z7740,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z5242 u32 32) u96 96),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u65 Z1695 65),Z5855,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2462 64),(R Z6894 u99 99),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3679⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5462,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1855,Z6196,Z1855,Z1855⟩,⟨(R u126 Z2809 126),Z7102,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5609 u32 32) u96 96),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2068,Z6512,Z2068,Z2068⟩,⟨(R u57 Z3033 57),(R Z7390 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4983 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),(R (R Z5629 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z6628,Z2131,Z2131⟩,⟨(R u64 Z3220 64),Z7465,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z387,(R (R (R Z5122 u32 32) u84 84) u96 96),Z387,Z387⟩,⟨Z1403,Z5752,Z1403,Z1403⟩,⟨(R (R Z2293 u76 76) u112 112),Z6817,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3533,(R (R Z7780 u99 99) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5350 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1750,Z6000,Z1750,Z1750⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z6937,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R u82 Z907 82),(R (R Z5516 u32 32) u96 96),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z7164,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z4411⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5019,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5645 u32 32) u96 96),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2187,(R Z6712 u116 116),Z2187,Z2187⟩,⟨Z3319,Z7588,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z456 12),(R Z5160 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5805,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2342,(R Z6854 u116 116),Z2342,Z2342⟩,⟨Z3589,(R (R Z7830 u99 99) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z657,Z5396,Z657,Z657⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z7016 u99 99),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,Z3801⟩,⟨⟨Z943,(R Z5570 u112 112),Z943,Z943⟩,⟨Z1963,Z6336,Z1963,Z1963⟩,⟨(R (R Z2930 u116 116) u128 128),Z7253,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4543⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5052 u117 117),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1282,(R Z5673 u112 112),Z1282,Z1282⟩,⟨(R Z2238 u123 123),(R Z6746 u116 116),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3382,Z7633,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5188 u84 84) u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1579 u15 15),(R (R Z5839 u112 112) u117 117),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2412,Z6875,Z2412,Z2412⟩,Z3647⟩,⟨⟨(R Z702 u94 94),(R (R Z5433 u32 32) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1831,Z6150,Z1831,Z1831⟩,⟨Z2681,Z7063,Z2681,Z2681⟩,Z3859⟩,⟨⟨(R Z994 u18 18),(R (R Z5597 u32 32) u96 96),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R u7 Z1995 7),Z6452,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u123 123),Z7302,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5089 u32 32) u84 84) u96 96),Z293,Z293⟩,⟨Z1370,(R Z5702 u117 117),Z1370,Z1370⟩,⟨Z2254,Z6782,Z2254,Z2254⟩,⟨Z3455,Z7745,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z556 12),Z5265,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1712,(R Z5863 u117 117),Z1712,Z1712⟩,⟨Z2472,(R Z6899 u116 116),Z2472,Z2472⟩,Z3707⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5479,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R Z1867 u99 99) u116 116),Z6212,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u126 Z2816 126),(R Z7126 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4171 u84 84)⟩,⟨⟨Z1076,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1076,Z1076⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6536,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R u64 Z3090 64),Z7420,(R u64 Z3090 64),(R u64 Z3090 64)⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6648 u99 99) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3257,(R Z7471 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u12 Z1410 12),(R Z5772 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6831,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,(R (R Z7801 u99 99) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z628 79),Z5365,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1755,Z6016,Z1755,Z1755⟩,⟨(R Z2607 u116 116),Z6941,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3760⟩,⟨⟨(R (R u82 Z911 82) u84 84),Z5523,(R (R u82 Z911 82) u84 84),(R (R u82 Z911 82) u84 84)⟩,⟨Z1937,Z6300,Z1937,Z1937⟩,⟨(R u64 Z2886 64),Z7191,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5027,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5649 u32 32) u96 96) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6723,Z2198,Z2198⟩,⟨Z3333,Z7592,Z3333,Z3333⟩⟩,⟨⟨Z476,(R Z5171 u84 84),Z476,Z476⟩,⟨(R Z1495 u94 94),Z5816,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2347,Z6859,Z2347,Z2347⟩,⟨Z3608,(R Z7846 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5402 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨Z2669,Z7037,Z2669,Z2669⟩,Z3808⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5580,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1971,Z6348,Z1971,Z1971⟩,⟨(R u57 Z2946 57),(R Z7275 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5057 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5685,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2242,Z6754,Z2242,Z2242⟩,⟨Z3388,Z7691,Z3388,Z3388⟩⟩,⟨⟨Z535,Z5206,Z535,Z535⟩,⟨(R u79 Z1598 79),(R Z5845 u112 112),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2425 u15 15),(R Z6883 u116 116),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3654⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5437 u32 32) u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1835,Z6168,Z1835,Z1835⟩,⟨Z2685,Z7073,Z2685,Z2685⟩,Z3868⟩,⟨⟨Z1032,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1032,Z1032⟩,⟨Z2041,Z6472,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7332,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R (R Z4908 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z5102 u32 32) u84 84) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1379,Z5706,Z1379,Z1379⟩,⟨(R u12 Z2258 12),(R Z6786 u99 99),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3498,(R Z7750 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z561 12),(R Z5333 u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1725,(R Z5871 u117 117),Z1725,Z1725⟩,⟨(R u57 Z2512 57),Z6911,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5493 u112 112),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1877,(R Z6228 u116 116),Z1877,Z1877⟩,⟨Z2827,(R Z7135 u116 116),Z2827,Z2827⟩,(R Z4227 u112 112)⟩,⟨⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z5617 u32 32) u96 96),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z6572,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z7432 u116 116),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩,(R (R Z4953 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25150 ok25150)
