import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32274 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 94569074278532) (lf 136349911810076) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 828750301761896460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757367775272) (lf 8560262136579375169606) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7527046280383705464964) (lf 918820090991050763) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 8265060173910305767468) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 8560289130689348747284) (lf 123709085556937) (lf 123709085556937)) (lf 1728691)) (node (node (lf 10256777027746147745798) (lf 1026940568519524363) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287171734) (lf 136352327729216) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122060489179290) (lf 101165807730720) (lf 122060489179290) (lf 122060489179290)) (lf 17249018049)) (node (node (lf 6375858207) (lf 1117018059967332376) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 126458467762266) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 8560289140584953397286) (lf 15504007363) (lf 15504007363)) (lf 3309867))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 1026926274868150312) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710733) (lf 8781397853597086302220) (lf 59928551710733) (lf 59928551710733)) (lf 16040878251)) (node (node (lf 1433739) (lf 1138728) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8560289131788860375062) (lf 14698569875) (lf 14698569875)) (lf 1693419988264484952)) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (node (lf 846779546229620890) (lf 9150611991234194735176) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364418639) (lf 8191264183819008819232) (lf 69825364418639) (lf 69825364418639)) (lf 3244301)) (node (node (lf 53328528777241) (lf 6862963500321660567580) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 139654620758136) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 891809487940780080) (lf 128108474425509) (lf 128108474425509)) (lf 3506485))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1008926169741606952) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 7305766414088694906892) (lf 5436465227) (lf 5436465227)) (lf 15906676909)) (node (node (lf 14026940557) (lf 1116994971498381370) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 112162668904506) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 7010528444612839030810) (lf 1777753) (lf 1777753)) (lf 1007707)) (node (node (lf 18143888236557) (lf 918828887084204056) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070832476190) (lf 123158993305676) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621381278) (lf 8191147092427720228900) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3277079)) (node (node (lf 864779649745649808) (lf 105563585773596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113812943986883) (lf 5903624713299868942348) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777123) (lf 999907981276201030) (lf 131407277777123) (lf 131407277777123)) (lf 3522881))) (node (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8043618180232095678508) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 693635711039127572) (lf 16040714443) (lf 16040714443)) (lf 1144045712428351662)) (node (node (lf 10403111059) (lf 981896878281670732) (lf 10403111059) (lf 10403111059)) (node (lf 12819308723) (lf 7527172407557188288576) (lf 12819308723) (lf 12819308723)) (node (lf 136354476007624) (lf 6493992592248802672672) (lf 136354476007624) (lf 136354476007624)) (lf 141304358953199)) (node (node (lf 103914654638221) (lf 13690830872) (lf 103914654638221) (lf 103914654638221)) (node (lf 17114325151) (lf 15033172054) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490593) (lf 8191327236412815376420) (lf 141302345490593) (lf 141302345490593)) (lf 3522845)) (node (node (lf 12013854883) (lf 1026906483659030556) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 6493929530858903093260) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076843046387410583718) (lf 1071984267011932264) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 94563771711528) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893214411) (lf 8560009903114404757516) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 8191327257303536304202) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385041) (lf 1026906483658555399) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 981879282807259180) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 792716002353086486) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8121147495)) (node (node (lf 18143619768341) (lf 1117012563684425818) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 8265060189303468556360) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 972878685319921696) (lf 6241869853) (lf 6241869853)) (lf 3187075)) (node (node (lf 14966595743) (lf 17046683672) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 125359358771296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 999900283755282474) (lf 1876069) (lf 1876069)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1117002666804314152) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 7453250294686092181516) (lf 59928820162573) (lf 59928820162573)) (lf 130857723248810)) (node (node (lf 1695919) (lf 94563771711499) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 1720468) (lf 720660607338283034) (lf 1720468) (lf 1720468)) (lf 141303956299961)) (node (node (lf 120407060603027) (lf 1144050654123114616) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 139651399532616) (lf 12685107357) (lf 12685107357)) (node (lf 105785658228184424395685918) (lf 8191327234213792120864) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162383)) (node (node (lf 53328528744465) (lf 8264916049926136627228) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926681079912863791333380) (lf 909804098797781004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127558718603428) (lf 972881985465417790) (lf 127558718603428) (lf 127558718603428)) (lf 3440955))) (node (node (node (lf 13422952580) (lf 3473785) (lf 13422952580) (lf 13422952580)) (node (lf 26941055082509) (lf 15033172008) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 7453376395475658784780) (lf 5302214727) (lf 5302214727)) (lf 69826438291503)) (node (node (lf 11879587985) (lf 981890277923356683) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1144016568389910586) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 8781415875692177211418) (lf 66526426882121) (lf 66526426882121)) (lf 893021)) (node (node (lf 10478164982626875818004) (lf 12482723864) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140200686117051) (lf 125358016593996) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690018337) (lf 972878685588357156) (lf 53332690018337) (lf 53332690018337)) (lf 3424537)) (node (node (lf 1008911880453062800) (lf 8043681221830785957916) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177416278210) (lf 6493920523659648335884) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407277777063) (lf 972888582535184458) (lf 131407277777063) (lf 131407277777063)) (lf 3227973))) (node (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 9371783753541599313964) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 720657308803399700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974899)) (node (node (lf 14161240211) (lf 13690830855) (lf 14161240211) (lf 14161240211)) (node (lf 16577454265) (lf 109964048269376) (lf 16577454265) (lf 16577454265)) (node (lf 52232909840411) (lf 8191093047033168429088) (lf 52232909840411) (lf 52232909840411)) (lf 140204310388927)) (node (node (lf 846763051944411276) (lf 704536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028272) (lf 1144039658134208598) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 828759099599880230) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277089)) (node (node (lf 8338730055520019054755) (lf 8412697168098940895260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098593321028) (lf 6125012663782550487052) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500755045) (lf 999907975236206660) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 10847144907794660253702) (lf 11543085096) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698537163) (lf 7305649320498383061004) (lf 14698537163) (lf 14698537163)) (node (lf 1117020816129425608) (lf 8560289163674697580624) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647199) (lf 105557411561483) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1144008871808516140) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 1044936278686892054) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7986798679)) (node (node (lf 1261025489527685140) (lf 15033171979) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11585104751532957843482) (lf 13422477384) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 936836688792551456) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 12819095703) (lf 918820090991149084) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 139653010145376) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 101166881472560) (lf 59930430971941) (lf 59930430971941)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 13690830888) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 8781415867995595816972) (lf 130305886871693) (lf 130305886871693)) (lf 1941613)) (node (node (lf 3288473613) (lf 11543085067) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 8412580091001303466042) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 6272631660065350516762) (lf 52232775720983) (lf 52232775720983)) (lf 141303956054201)) (node (node (lf 120409073868947) (lf 10469212184) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 1117004865827684428) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140202833862863) (lf 828755800930730020) (lf 140202833862863) (lf 140202833862863)) (lf 3293455)) (node (node (lf 87046201075363972919787536) (lf 7527109337371195686940) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 47833655337027) (lf 792723702625468452) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616135) (lf 111063023042628) (lf 61029942616135) (lf 61029942616135)) (lf 3244351))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 1144039658134208552) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 8191264172823892541452) (lf 7449731143) (lf 7449731143)) (lf 13503584176538181550126)) (node (node (lf 1543675923) (lf 1144019866924613643) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 8412724206189379584058) (lf 1466531) (lf 1466531)) (node (lf 53332287234073) (lf 7453340374375221149722) (lf 53332287234073) (lf 53332287234073)) (lf 1941693)) (node (node (lf 88521223397525) (lf 12885426200) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117039) (lf 136353133035596) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738600517712) (lf 891802890871013412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244315)) (node (node (lf 2886000675) (lf 918820091662532636) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 7305577262904345001996) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 972891881070067792) (lf 127008828350631) (lf 127008828350631)) (lf 3227975))) (node (node (node (lf 112710479126669) (lf 123151744958475) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 105564659515436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 828752501322055700) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 811059)) (node (node (lf 1946361877) (lf 119852807929867) (lf 1946361877) (lf 1946361877)) (node (lf 12819259559) (lf 1116998268757917760) (lf 12819259559) (lf 12819259559)) (node (lf 104576584816600607743361050) (lf 8560036935707285307424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1153061708850118846)) (node (node (lf 2214846487) (lf 1026940568519524376) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 16643981398) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 909828290939273254) (lf 1859683) (lf 1859683)) (lf 3260711)) (node (node (lf 3020234789) (lf 8412724189696705167388) (lf 3020234789) (lf 3020234789)) (node (lf 14564270279) (lf 693631312992616460) (lf 14564270279) (lf 14564270279)) (node (lf 66527500754985) (lf 1044949469739221060) (lf 66527500754985) (lf 66527500754985)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 981886979388424232) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 828753600296828940) (lf 44535388921925) (lf 44535388921925)) (lf 16040960203)) (node (node (lf 1302673) (lf 123151745089547) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 9371927868729675431980) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 7969885235038023893014) (lf 1794259) (lf 1794259)) (lf 17114783975)) (node (node (lf 50031738724379) (lf 15301640203) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 123158724870216) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 7674737335355692335136) (lf 69825498701911) (lf 69825498701911)) (lf 3514795)) (node (node (lf 1318945) (lf 1035913683047612444) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422340206628) (lf 972878686393663536) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3375413))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 125351037157416) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 909828289194442764) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1941733)) (node (node (lf 5436219409) (lf 981886979388424203) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 9150485882748046737466) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 6272640667264605274138) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153058410315055288)) (node (node (lf 8043618171440365453450) (lf 125351036780568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956063) (lf 119860458373196) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621479630) (lf 792723698934480932) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3227925)) (node (node (lf 106113677893777) (lf 102265050841116) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 118759604838488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365607) (lf 127555697705028) (lf 61029808365607) (lf 61029808365607)) (lf 3375425))) (node (node (node (lf 614411) (lf 3441021) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 1144050653250650152) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 8781650055176219508748) (lf 14966989007) (lf 14966989007)) (lf 17114718415)) (node (node (lf 10134659219) (lf 13422911560) (lf 10134659219) (lf 10134659219)) (node (lf 20669939748) (lf 126456320278586) (lf 20669939748) (lf 20669939748)) (node (lf 15101272265) (lf 8191264180520473935898) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529118)) (node (node (lf 103914386186389) (lf 1008916274136809496) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325179) (lf 14630469718) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 8560181053094384680996) (lf 123710025179345) (lf 123710025179345)) (lf 3375389)) (node (node (lf 11476967587) (lf 112160655638556) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 8191020978444014092300) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 1044953873154637912) (lf 135805189808295) (lf 135805189808295)) (lf 3408201))) (node (node (node (lf 112711552835717) (lf 139646432641035) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 8043681230626878980140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632368042000) (lf 7969885233938512265236) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023635)) (node (node (lf 85771907383428) (lf 1138774) (lf 85771907383428) (lf 85771907383428)) (node (lf 855785096216887446) (lf 8486529200181396406336) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245001371) (lf 7305703374689027883040) (lf 122610245001371) (lf 122610245001371)) (lf 17249067257)) (node (node (lf 4228112411) (lf 15033171992) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 123159932829786) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876195) (lf 1044936279760633894) (lf 1876195) (lf 1876195)) (lf 3408169)) (node (node (lf 6778298373) (lf 8486529180390187106332) (lf 6778298373) (lf 6778298373)) (node (lf 15638077641) (lf 8559982881516640485388) (lf 15638077641) (lf 15638077641)) (node (lf 57731139051561) (lf 1071978764487606340) (lf 57731139051561) (lf 57731139051561)) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3211615) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 9372062967922403770396) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175202411205714526218) (lf 720652910756888588) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835916005) (lf 8781623065464292442182) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046286980775231620) (lf 85767678558219) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 112161729380396) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 8559982887014198624278) (lf 114912724066449) (lf 114912724066449)) (lf 135255098540210)) (node (node (lf 10256777031044749778950) (lf 14630469639) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1107989973884518550) (lf 139650862661696) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 120410617757850) (lf 891813892027105312) (lf 120410617757850) (lf 120410617757850)) (lf 17248821441)) (node (node (lf 10805829787) (lf 1144039658134208536) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 136354072559706) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 828759099868315690) (lf 15504007331) (lf 15504007331)) (lf 3375405))) (node (node (node (lf 1597603) (lf 3178857) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 12885426216) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132727140421) (lf 828755799320117260) (lf 51132727140421) (lf 51132727140421)) (lf 16040681643)) (node (node (lf 1695883) (lf 837764092583575563) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 9371972904725949218860) (lf 16040452263) (lf 16040452263)) (node (lf 14564352149) (lf 6051252716781923729434) (lf 14564352149) (lf 14564352149)) (lf 206716307161192)) (node (node (lf 102815008792731) (lf 16643981323) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 126457259802696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418591) (lf 8560199065293870940192) (lf 69825364418591) (lf 69825364418591)) (lf 3260685)) (node (node (lf 53328528777233) (lf 7379472334386467536924) (lf 53328528777233) (lf 53328528777233)) (node (lf 1017928978064261315) (lf 666609718919331852) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 130307766132901) (lf 7969885249331675054128) (lf 130307766132901) (lf 130307766132901)) (lf 3522869))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1026940568519524392) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7453340366678639755276) (lf 5436465223) (lf 5436465223)) (lf 15906480301)) (node (node (lf 1319057) (lf 1144016568389681163) (lf 1319057) (lf 1319057)) (node (lf 864788446912544912) (lf 9150503897146556252218) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 7305676349792728727578) (lf 53332287348809) (lf 53332287348809)) (lf 1007675)) (node (node (lf 15944730714125) (lf 981879282806915096) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 9150593979034708475980) (lf 12953575611) (lf 12953575611)) (node (lf 1144036915530023070) (lf 8560081973902582349860) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293463)) (node (node (lf 1008894837821505680) (lf 9371810766343270563868) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 6051198665889813790732) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608643239) (lf 1044943977549987910) (lf 128108608643239) (lf 128108608643239)) (lf 3547567))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 8264979109117012951084) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 7305604288900155785236) (lf 14966972615) (lf 14966972615)) (lf 1007735)) (node (node (lf 12013723795) (lf 1008918473160097803) (lf 12013723795) (lf 12013723795)) (node (lf 12416606375) (lf 8043681241621995257920) (lf 12416606375) (lf 12416606375)) (node (lf 1794139) (lf 828752502127362080) (lf 1794139) (lf 1794139)) (lf 141304358887647)) (node (node (lf 720662262378037388) (lf 119852807929880) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371810785588751483038) (lf 1117015860944044118) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345441489) (lf 8560262117887677497380) (lf 141302345441489) (lf 141302345441489)) (lf 3178785)) (node (node (lf 15235080355) (lf 10469687324) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 7010438364923710062604) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 7969885257028256448574) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 981879282806915112) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 6272631652368769122316) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425608) (lf 8560262138778398425162) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647185) (lf 1026906483658555403) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 1008900880974135340) (lf 7449468971) (lf 7449468971)) (node (lf 8265082710607389065360) (lf 7305703369191469744150) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121147479)) (node (node (lf 48929945346069) (lf 1144034160575987723) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 8412634141893413404744) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 999900283084193824) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 10671579287) (lf 774704900767809564) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 9371972933313251541088) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139264549) (lf 1044936280029069354) (lf 57731139264549) (lf 57731139264549)) (lf 3506477))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 981896874993221672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 7969759128750899150860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130857723052202)) (node (node (lf 927837191354318986) (lf 981879282806915083) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 35737416622121) (lf 9372062976718496792620) (lf 35737416622121) (lf 35737416622121)) (node (lf 1769620) (lf 7305631313796454940698) (lf 1769620) (lf 1769620)) (lf 136905775456441)) (node (node (lf 120409073885339) (lf 900805692213133336) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 981896874993303628) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 8560262115688654241824) (lf 123710025195727) (lf 123710025195727)) (lf 3211535)) (node (node (lf 53330676293657) (lf 8412490002516081475612) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940559313576148996) (lf 101165808181280) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129757741858980) (lf 999903583229689918) (lf 129757741858980) (lf 129757741858980)) (lf 3506491))) (node (node (node (lf 13422952580) (lf 3506553) (lf 13422952580) (lf 13422952580)) (node (lf 59926672416805) (lf 1117015860944044072) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 8560181039900245147660) (lf 6375989323) (lf 6375989323)) (lf 1648378493358686254)) (node (node (lf 14027071633) (lf 1008911876090232843) (lf 14027071633) (lf 14027071633)) (node (lf 483379) (lf 8412697184591615311930) (lf 483379) (lf 483379)) (node (lf 48934106505241) (lf 7453277323980437848090) (lf 48934106505241) (lf 48934106505241)) (lf 208915397443676)) (node (node (lf 10478164982626875817996) (lf 900825483422728216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575599) (lf 9150611993433217990732) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 999900283352629284) (lf 53332689952801) (lf 53332689952801)) (lf 3490073)) (node (node (lf 1335331) (lf 8265042150715703230492) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 828743704692031500) (lf 126457260597442) (lf 126457260597442)) (node (lf 128108608413863) (lf 999910180299456586) (lf 128108608413863) (lf 128108608413863)) (lf 3342661))) (node (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 7527136367765052981292) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 7305631310497920057364) (lf 1712209) (lf 1712209)) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 13690830859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 112163071557696) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825608357357961290) (lf 8560027928508030550048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140204310257855)) (node (node (lf 846764701413179532) (lf 136347495612440) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028256) (lf 15435874390) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564909216) (lf 855785095410728998) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227941)) (node (node (lf 1351717) (lf 8486484144393913319452) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 6272586616372495335436) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731273498697) (lf 1044943972181000260) (lf 57731273498697) (lf 57731273498697)) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1116987273641295912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 7453223273088327909388) (lf 14698504387) (lf 14698504387)) (node (lf 136355080093896) (lf 8781650092559614853200) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647215) (lf 109955994943499) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 8265123224305089069100) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229187940496) (lf 1071957876451164182) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114800375)) (node (node (lf 10330573015638421454868) (lf 1117015860944044039) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11585104749883086422042) (lf 1117002666804428872) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 972865486348386336) (lf 53332690034775) (lf 53332690034775)) (lf 3318163)) (node (node (lf 14966579351) (lf 981870486713860124) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 9372063005305799114848) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 891813893100847152) (lf 57731139018789) (lf 57731139018789)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 1117004865827602472) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 828759097855049740) (lf 130306155323533) (lf 130306155323533)) (lf 7315693645)) (node (node (lf 5435957261) (lf 1144008871808172043) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 105565599039546) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 7453223280784909303834) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273)) (node (node (lf 6862900449933387776138) (lf 1144000075715018776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 1144026463994560588) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 7453250307880231714852) (lf 140202833862815) (lf 140202833862815)) (lf 3326223)) (node (node (lf 106113677910173) (lf 8043618171436002656284) (lf 106113677910173) (lf 106113677910173)) (node (lf 47834058006599) (lf 909817292937314340) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616103) (lf 114361557975108) (lf 61029942616103) (lf 61029942616103)) (lf 3277119))) (node (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 15435874344) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 8560199054298754662412) (lf 7449862223) (lf 7449862223)) (lf 17114718439)) (node (node (lf 1812111379) (lf 918844280247222279) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 123157785346106) (lf 1466515) (lf 1466515)) (node (lf 66526963769369) (lf 7453376403172240179226) (lf 66526963769369) (lf 66526963769369)) (lf 17181802684)) (node (node (lf 88521223397517) (lf 1144019866924613656) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117023) (lf 139651667968076) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517664) (lf 972867685371641892) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277083)) (node (node (lf 3422871587) (lf 8043699236229295472668) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 7453151215494289850380) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 999913478834339920) (lf 135805726941383) (lf 135805726941383)) (lf 3260743))) (node (node (node (lf 112711552868493) (lf 196615) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 9150449846254446313516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396576851988690042896) (lf 828753600833699860) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 679987)) (node (node (lf 10182728842672787832836) (lf 123151745466379) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819161239) (lf 119859653066816) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825607806998102042) (lf 828755800662294560) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1153061708849987774)) (node (node (lf 4228128799) (lf 14630469656) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 17046683734) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 936849888703545382) (lf 6913040483) (lf 6913040483)) (lf 3309863)) (node (node (lf 55528357437477) (lf 123155772080156) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012103) (lf 7305604284502109274124) (lf 15638012103) (lf 15638012103)) (node (lf 57731273269289) (lf 999917870841004100) (lf 57731273269289) (lf 57731273269289)) (lf 3473751)))) (node (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 1026922976333217832) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928820162635) (lf 7305658327697637818380) (lf 59928820162635) (lf 59928820162635)) (lf 16040960171)) (node (node (lf 1433745) (lf 125353654517800) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8412724198492798189612) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 8560199059796312801302) (lf 1728707) (lf 1728707)) (lf 2089207)) (node (node (lf 85231410240267290920763402) (lf 15301959780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 9150593976835685220424) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690001951) (lf 7969885240535582031904) (lf 53332690001951) (lf 53332690001951)) (lf 3383707)) (node (node (lf 35736342749209) (lf 10469310492) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 13134550210374361710628) (lf 999900284157935664) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 704552) (lf 12550758563) (lf 12550758563)) (node (lf 129756131049612) (lf 936849886958714892) (lf 129756131049612) (lf 129756131049612)) (lf 1941709)) (node (node (lf 1187981) (lf 12482723847) (lf 1187981) (lf 1187981)) (node (lf 106114751766673) (lf 8043699252721969889338) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 828753601236353050) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531562716496056)) (node (node (lf 8043618172539877081226) (lf 327704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705567) (lf 9150566957436944203852) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 7305703376888051138596) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162391)) (node (node (lf 123705863938193) (lf 7379562406379015110684) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821732469624815622) (lf 1044953869060997208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 909835988728627270) (lf 61029808136231) (lf 61029808136231)) (lf 3408193))) (node (node (node (lf 1155211) (lf 3473789) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 7379535393577343860780) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 8781695091172493295628) (lf 16040730831) (lf 16040730831)) (lf 17114718383)) (node (node (lf 10403094675) (lf 1117002668079775816) (lf 10403094675) (lf 10403094675)) (node (lf 20669939732) (lf 136351925076026) (lf 20669939732) (lf 20669939732)) (node (lf 16711950553) (lf 8560199061995336056858) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902529086)) (node (node (lf 103914386186381) (lf 1026930672914726936) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866543) (lf 1117012562409111638) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345490649) (lf 7969930278730879074340) (lf 141302345490649) (lf 141302345490649)) (lf 3391773)) (node (node (lf 12013838499) (lf 9150503880653881835548) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 8559955859918876213260) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 1071975470918910040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 774704900767711243) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 109962706092076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 8560181044298291658772) (lf 114912858317001) (lf 114912858317001)) (lf 2023603)) (node (node (lf 1237015) (lf 139646433148939) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270054) (lf 125357211287616) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 120410684874907) (lf 7674638256163890004000) (lf 120410684874907) (lf 120410684874907)) (lf 17249067233)) (node (node (lf 6375596059) (lf 1117015860944044056) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 9150593986731289870426) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 1071957877524906022) (lf 15369789635) (lf 15369789635)) (lf 3424553)) (node (node (lf 88255274378863047984037892) (lf 125354795368476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 8781343810401557757964) (lf 15638143177) (lf 15638143177)) (node (lf 66527500509225) (lf 7969930297422576746566) (lf 66527500509225) (lf 66527500509225)) (lf 3440987))))) (node (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 864785690750451752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 7305631306099873546252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608659657) (lf 8560289158177139441734) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 139275) (lf 981870486713761803) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 9150503889449974857772) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 828753600967917590) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 10256777031044682629126) (lf 14630469643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 9372062987713613070400) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 909828290536620064) (lf 6510321755) (lf 6510321755)) (lf 1157564758855778496)) (node (node (lf 10805829783) (lf 15435874328) (lf 10805829783) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 139652607492186) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859779) (lf 909828291207708714) (lf 1859779) (lf 1859779)) (lf 3391789))) (node (node (node (lf 873787397950750852) (lf 3228009) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1333122667058085924) (lf 1116998268757737512) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 59928820162629) (lf 7010528436916257636364) (lf 59928820162629) (lf 59928820162629)) (lf 15235375275)) (node (node (lf 1433759) (lf 900814492802809900) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 126455380754476) (lf 16040583343) (lf 16040583343)) (node (lf 1769682) (lf 6272613645666841002010) (lf 1769682) (lf 1769682)) (lf 206716307161176)) (node (node (lf 120407194837147) (lf 16644137080) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559227) (lf 9150620998433449492552) (lf 12953559227) (lf 12953559227)) (node (lf 105784551419033653416149022) (lf 8191291205416773091360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293453)) (node (node (lf 53330676293661) (lf 7527046286976412385308) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 765688910721662988) (lf 55530505183301) (lf 55530505183301)) (node (lf 129757943210210) (lf 8560289146082511536176) (lf 129757943210210) (lf 129757943210210)) (lf 3359035))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 14630469672) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 8191210129628363997196) (lf 6376005711) (lf 6376005711)) (lf 1957999)) (node (node (lf 1450129) (lf 918839882200645643) (lf 1450129) (lf 1450129)) (node (lf 105564995960976) (lf 12482953274) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 7453250302382673575962) (lf 66526963769431) (lf 66526963769431)) (lf 1007725)) (node (node (lf 18143888187405) (lf 11543085080) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 9371954907919625748556) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 891813892295540772) (lf 1843297) (lf 1843297)) (lf 3326231)) (node (node (lf 1008911880453079196) (lf 7527172387765978988572) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007486189767) (lf 6124985642184786214924) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726957799) (lf 1071965575314260038) (lf 135805726957799) (lf 135805726957799)) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 102266124582956) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 8559982885914686996500) (lf 16040714439) (lf 16040714439)) (lf 974947)) (node (node (lf 14161207443) (lf 1008918476045942860) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 8265042170506912530496) (lf 12819308711) (lf 12819308711)) (node (lf 52233044189259) (lf 7453223284083444187168) (lf 52233044189259) (lf 52233044189259)) (lf 141304358887615)) (node (node (lf 846764701413228692) (lf 123151745466392) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581121) (lf 1144037459110920278) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 8560289139485441769508) (lf 141302345441441) (lf 141302345441441)) (lf 3211553)) (node (node (lf 12013887651) (lf 1144000075715493916) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 7453160222693544607756) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 936857579513495620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 1008900880973791272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698520779) (lf 6493992581253686394892) (lf 14698520779) (lf 14698520779)) (node (lf 136355080093924) (lf 8191327260602071187536) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385035) (lf 10469212171) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 11543429164) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 7674638250666331865110) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800679)) (node (node (lf 48930482233367) (lf 1026943867054456843) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104751532957909034) (lf 112163608428616) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321693) (lf 1044936279357980704) (lf 6510321693) (lf 6510321693)) (lf 3227907)) (node (node (lf 12819095707) (lf 837755296490520604) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 126458870415456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162520133) (lf 7969885246033140170794) (lf 59930162520133) (lf 59930162520133)) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3260783) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1008918473160097832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939107644646129676) (lf 8191120057635816423436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 129757540335786)) (node (node (lf 1187857) (lf 1008900880973791243) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 7379562422871689527354) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106587207) (lf 7453205266386399789082) (lf 48934106587207) (lf 48934106587207)) (lf 141303956185305)) (node (node (lf 102815008776339) (lf 85767678558232) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559197) (lf 1008918473160179788) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862875) (lf 8560289137286418513952) (lf 140202833862875) (lf 140202833862875)) (lf 3244303)) (node (node (lf 87046200935750735069642768) (lf 8486276978811053899804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940561512800755716) (lf 972865488697360416) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 129757943210148) (lf 1044939579503476798) (lf 129757943210148) (lf 129757943210148)) (lf 3522875))) (node (node (node (lf 1638532) (lf 3539321) (lf 1638532) (lf 1638532)) (node (lf 59926672416781) (lf 15301640232) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731147) (lf 8781541968785162420236) (lf 7449731147) (lf 7449731147)) (lf 1648386740299874350)) (node (node (lf 14027202705) (lf 12885426187) (lf 14027202705) (lf 14027202705)) (node (lf 417827) (lf 119859250413626) (lf 417827) (lf 417827)) (node (lf 66526426882073) (lf 909828290133966874) (lf 66526426882073) (lf 66526426882073)) (lf 2105581)) (node (node (lf 10478164980977407000588) (lf 918839882200645656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 9371972922318135263308) (lf 12953575583) (lf 12953575583)) (node (lf 53332555735073) (lf 1044936279626416164) (lf 53332555735073) (lf 53332555735073)) (lf 3162395)) (node (node (lf 2617548835) (lf 8412616103305648078876) (lf 2617548835) (lf 2617548835)) (node (lf 126457663258823) (lf 7010429357724455305228) (lf 126457663258823) (lf 126457663258823)) (node (lf 131407143526599) (lf 1044946176573243466) (lf 131407143526599) (lf 131407143526599)) (lf 3162439))) (node (node (node (lf 95117487743109) (lf 105557411430411) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 8043645201829859950636) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 7674566191972782178324) (lf 53331750395977) (lf 53331750395977)) (lf 1007667)) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 1026926274868330560) (lf 16577405095) (lf 16577405095)) (node (lf 104576584825608357357961242) (lf 6494001599448057430048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140203773386943)) (node (node (lf 1302559) (lf 139646433148952) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 1117019159478976598) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564843680) (lf 101166210383910) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211559)) (node (node (lf 2751766563) (lf 119857237147676) (lf 2751766563) (lf 2751766563)) (node (lf 128107132035271) (lf 828747003226963980) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498665) (lf 972891874627551300) (lf 57731273498665) (lf 57731273498665)) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1144008871808172072) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 7969732107153134878732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080077512) (lf 8560289168072744091736) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81605370723245044590002182) (lf 5771689995) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8412697176895033917484) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 972859988790247446) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 1261056276323049492) (lf 1144037459110920203) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105015911276699) (lf 119860189937736) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 999887084515262496) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 14966841503) (lf 1008892084880736284) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 126459138850916) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 909828291610361904) (lf 59930162274341) (lf 59930162274341)) (lf 3309873))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 1144026463994478632) (lf 11611234467) (lf 11611234467)) (node (lf 129756332400842) (lf 7453277316283856453644) (lf 129756332400842) (lf 129756332400842)) (lf 7315693613)) (node (node (lf 3288604689) (lf 864793387331960843) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 9150449853951027707962) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 7969732114849716273178) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410315186392)) (node (node (lf 8043492070650799079562) (lf 94560953106456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 8265123241897275113548) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202699612367) (lf 8191120070829955956772) (lf 140202699612367) (lf 140202699612367)) (lf 3178773)) (node (node (lf 123705863954589) (lf 8264979100320919928860) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 1044925281758674980) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 118759604551748) (lf 57731273252903) (lf 57731273252903)) (lf 3309887))) (node (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 16643981352) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 8781559983183671934988) (lf 14027448523) (lf 14027448523)) (lf 16040911055)) (node (node (lf 3422724115) (lf 981894675969933323) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (node (lf 66526426767385) (lf 7969885237237047148570) (lf 66526426767385) (lf 66526426767385)) (lf 2089087)) (node (node (lf 103914654638235) (lf 918844280247222296) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325103) (lf 9372062994310682837068) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600452128) (lf 7674737337554715590692) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293467)) (node (node (lf 6644097059) (lf 8265060165114212745244) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 7674512144379207122956) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 1044949475108126800) (lf 135805726941351) (lf 135805726941351)) (lf 3293511))) (node (node (node (lf 95118293049477) (lf 196619) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 7527172396562072010796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292496) (lf 936849887495585812) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13651140118577370775602)) (node (node (lf 10537312403) (lf 125351037157387) (lf 10537312403) (lf 10537312403)) (node (lf 16577454247) (lf 123158187999296) (lf 16577454247) (lf 16577454247)) (node (lf 122610245066955) (lf 828759099197227040) (lf 122610245066955) (lf 122610245066955)) (lf 1153061708313116862)) (node (node (lf 6375612447) (lf 1144034160575987736) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1144050653250650198) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806307) (lf 972878685722574886) (lf 6778806307) (lf 6778806307)) (lf 3326247)) (node (node (lf 6778331173) (lf 9150593952646429409308) (lf 6778331173) (lf 6778331173)) (node (lf 128107668971721) (lf 7453178237092054122508) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500738633) (lf 1044953867785797700) (lf 66527500738633) (lf 66527500738633)) (lf 3178841)))) (node (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 12482723880) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (lf 15906463915)) (node (node (lf 1695889) (lf 327687) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 123156845821996) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 8560226081394077073430) (lf 1728659) (lf 1728659)) (lf 2023655)) (node (node (lf 85232590831888008332066826) (lf 1144039658134208523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 8486529204579442917448) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701903) (lf 8560181050895361425440) (lf 69825498701903) (lf 69825498701903)) (lf 3178765)) (node (node (lf 18143888220177) (lf 1116978477548240924) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235342531) (lf 139653412798566) (lf 15235342531) (lf 15235342531)) (node (lf 13134568224772871192612) (lf 1044936280431722544) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 136347495612456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756332400780) (lf 999900281742016524) (lf 129756332400780) (lf 129756332400780)) (lf 1941677)) (node (node (lf 10805715085) (lf 12482723851) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8265060181606887161914) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 7453232287984164061210) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1153058409375531192)) (node (node (lf 1286173) (lf 136347495235608) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935505438) (lf 8412724216084984234060) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1144037465621479582) (lf 7674638258362913259556) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211543)) (node (node (lf 123708011454621) (lf 7527136358968959959068) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 5534689831825006821388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 936857586492899398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440961))) (node (node (node (lf 1269899) (lf 3506557) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 7527109346167288709164) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 8559964871516177481748) (lf 13893198023) (lf 13893198023)) (lf 140203773452495)) (node (node (lf 12013707411) (lf 112155958018059) (lf 12013707411) (lf 12013707411)) (node (lf 169328146415636) (lf 139650460008506) (lf 169328146415636) (lf 169328146415636)) (node (lf 16711885001) (lf 8560262112390119358490) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902398014)) (node (node (lf 88521223348365) (lf 13422362648) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866527) (lf 1144034160575987798) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025179297) (lf 8191291207615796346916) (lf 123710025179297) (lf 123710025179297)) (lf 3440925)) (node (node (lf 15235063971) (lf 9371864809538799108124) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 8781316788803793485836) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394278) (lf 1044957171689521246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195211))) (node (node (node (lf 6346382602072256233604) (lf 837755296490422283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 918828887755554860) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 7674755343157132083220) (lf 123709085573325) (lf 123709085573325)) (lf 1859795)) (node (node (lf 10256524826167014998022) (lf 1008926169741606923) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989974287270038) (lf 9371972915721065496640) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122060489244874) (lf 7969786161343779700768) (lf 122060489244874) (lf 122060489244874)) (lf 17249067201)) (node (node (lf 4228112407) (lf 1144037459110920216) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 125358956118106) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 891803990382641190) (lf 15369789603) (lf 15369789603)) (lf 3457321)) (node (node (lf 125905692565667) (lf 9371972895929856196636) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874766045382) (lf 6272613637970259607564) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13282196222757368004680) (lf 8191291226307494019142) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490139))))) (node (node (node (node (node (lf 548875) (lf 3293535) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 918828887084204072) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 7453205258689818394636) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 7969930299621600002122) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253969) (lf 1008892084880637963) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 9371864818334892130348) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 828759098526138390) (lf 123709085524113) (lf 123709085524113)) (lf 8523817079)) (node (node (lf 10604437650) (lf 14630871130) (lf 10604437650) (lf 10604437650)) (node (lf 16644571321) (lf 8043699260418551283784) (lf 16644571321) (lf 16644571321)) (node (lf 6241869901) (lf 936849888300892192) (lf 6241869901) (lf 6241869901)) (lf 3162371)) (node (node (lf 12819112095) (lf 16643981336) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 9372063002007264231514) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 936849888971980842) (lf 1859747) (lf 1859747)) (lf 3440941))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 1333122667527872548) (lf 13422362664) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 44535388872717) (lf 7305676342096147333132) (lf 44535388872717) (lf 44535388872717)) (lf 130857723248842)) (node (node (lf 1695903) (lf 918828887084204043) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 136350985551916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497235092) (lf 828750302701420570) (lf 14497235092) (lf 14497235092)) (lf 206716307046488)) (node (node (lf 102814874558611) (lf 17046683659) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 136352864600136) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424664121374) (lf 8560226086891635212320) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326221)) (node (node (lf 35736342700049) (lf 8043555121041219354652) (lf 35736342700049) (lf 35736342700049)) (node (lf 11953832472922519257092) (lf 792710508485935116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062977070778040484) (lf 891817192172601406) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3391803))) (node (node (node (lf 1179780) (lf 3449251) (lf 1179780) (lf 1179780)) (node (lf 59926403964965) (lf 1026943867054456872) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449747535) (lf 909804095509397516) (lf 7449747535) (lf 7449747535)) (lf 69826438291535)) (node (node (lf 1712273) (lf 105558888153099) (lf 1712273) (lf 1712273)) (node (lf 105564995944592) (lf 1116994970223034426) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348761) (lf 8560054946807259938842) (lf 53332287348761) (lf 53332287348761)) (lf 1007709)) (node (node (lf 10477894764999764770828) (lf 1116987273641295896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691405471) (lf 8486529206778466173004) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 936849888569327652) (lf 53332690018385) (lf 53332690018385)) (lf 3408153)) (node (node (lf 1008911880453079184) (lf 900805693153017884) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 113263121064130) (lf 6272559594774731063308) (lf 113263121064130) (lf 113263121064130)) (node (lf 131407277777095) (lf 936859785516154954) (lf 131407277777095) (lf 131407277777095)) (lf 3195205))) (node (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 9150422824656682041388) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 828750302298767380) (lf 16040845519) (lf 16040845519)) (lf 974931)) (node (node (lf 12013756563) (lf 1026932871938015243) (lf 12013756563) (lf 12013756563)) (node (lf 12819308695) (lf 8412616123096857378880) (lf 12819308695) (lf 12819308695)) (node (lf 52232909905947) (lf 7969732118148251156512) (lf 52232909905947) (lf 52232909905947)) (lf 140204310388959)) (node (node (lf 846764701413228684) (lf 125351037157400) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356162593) (lf 15301640278) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564909264) (lf 828755801064947750) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244321)) (node (node (lf 15235113123) (lf 8265123215508996046876) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527527676485877828) (lf 8559964867118130970636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 972886377069330500) (lf 1908841) (lf 1908841)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1026915279751708712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198019) (lf 828752500785184780) (lf 13893198019) (lf 13893198019)) (node (lf 128108541542600) (lf 8560262142076933308496) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385031) (lf 1144000075715018763) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 1116987273641639980) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 936849887629803542) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800663)) (node (node (lf 48930482233365) (lf 15033171975) (lf 48930482233365) (lf 48930482233365)) (node (lf 11585104751532957909018) (lf 1008916274136924232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241755165) (lf 891800691847757856) (lf 6241755165) (lf 6241755165)) (lf 3252619)) (node (node (lf 14966579355) (lf 864776894657396764) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 136354475212896) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930430971973) (lf 855785096081817648) (lf 59930430971973) (lf 59930430971973)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 1026932871938015272) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 8560054939110678544396) (lf 114912724082829) (lf 114912724082829)) (lf 130857051963562)) (node (node (lf 2214731789) (lf 11543085063) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 7527136375461634375738) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 8560009910810986151962) (lf 52232775721031) (lf 52232775721031)) (lf 141303956185273)) (node (node (lf 120409073901723) (lf 1035913683047514136) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 13690912844) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195679) (lf 828753601907441700) (lf 123710025195679) (lf 123710025195679)) (lf 3260687)) (node (node (lf 87046201075363972919820304) (lf 94568469331996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 1044923082735419424) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 108863999754308) (lf 1892455) (lf 1892455)) (lf 3162431))) (node (node (node (lf 1638544) (lf 3187075) (lf 1638544) (lf 1638544)) (node (lf 59926403915789) (lf 1117018059967332392) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 7969903243938975268876) (lf 6375989319) (lf 6375989319)) (lf 13503584176538181550126)) (node (node (lf 1204243) (lf 1116998270033264704) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 9371927876426256826426) (lf 1532083) (lf 1532083)) (node (lf 66526963769417) (lf 1044936278955327514) (lf 66526963769417) (lf 66526963769417)) (lf 2105533)) (node (node (lf 10478164982626875768844) (lf 105558888153112) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 17114341567) (lf 126457528238156) (lf 17114341567) (lf 17114341567)) (node (lf 53332287299617) (lf 8560145024297365651492) (lf 53332287299617) (lf 53332287299617)) (lf 3195163)) (node (node (lf 2885984291) (lf 109961632350236) (lf 2885984291) (lf 2885984291)) (node (lf 126457663250626) (lf 666609715228344332) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143526567) (lf 1071967774337515594) (lf 131407143526567) (lf 131407143526567)) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 119852807421963) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 8412580083304722071596) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 8560009907512451268628) (lf 53331750363153) (lf 53331750363153)) (lf 811091)) (node (node (lf 1677893651) (lf 1144026463994478603) (lf 1677893651) (lf 1677893651)) (node (lf 16577405079) (lf 12885606464) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825608357357895706) (lf 828753601639006240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153061708850118878)) (node (node (lf 2214846491) (lf 1008926169741606936) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 1144040757645852758) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214162190496) (lf 891813892429758502) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3227943)) (node (node (lf 6778298403) (lf 9371927859933582409756) (lf 6778298403) (lf 6778298403)) (node (lf 14027399367) (lf 7010456379322219577356) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755017) (lf 999913472794427460) (lf 66527500755017) (lf 66527500755017)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 864793387331960872) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 6272640659568023879692) (lf 1679437) (lf 1679437)) (lf 16040960227)) (node (node (lf 1187979) (lf 119852807553035) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 119858310889516) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1044917583901917206) (lf 6107619411) (lf 6107619411)) (lf 2040055)) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8412724213885960978504) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 1044923081460056096) (lf 53332690001999) (lf 53332690001999)) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 1026906483658653724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 136354743648356) (lf 5033746499) (lf 5033746499)) (node (lf 13134568226422340206660) (lf 936849889374634032) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3326257))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 123151745466408) (lf 12550774955) (lf 12550774955)) (node (lf 114362968260748) (lf 101164465553420) (lf 114362968260748) (lf 114362968260748)) (lf 7315497005)) (node (node (lf 5436088337) (lf 102260353220619) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 109963645616186) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 65426780905495) (lf 8560027925209495666714) (lf 65426780905495) (lf 65426780905495)) (lf 1153058410315186360)) (node (node (lf 8043618172539944263818) (lf 109955994943512) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956091) (lf 8412697194487219961932) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612319) (lf 828759099465662500) (lf 140202699612319) (lf 140202699612319)) (lf 3195157)) (node (node (lf 123708011454623) (lf 8412553052910864777244) (lf 123708011454623) (lf 123708011454623)) (node (lf 98530627489893313900199942) (lf 101166210834470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 122058139484228) (lf 61029808365639) (lf 61029808365639)) (lf 3350935))) (node (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 17046683688) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 8560262104693537964044) (lf 14027448519) (lf 14027448519)) (lf 16040911023)) (node (node (lf 1812127763) (lf 13422362635) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 9371972912422530613306) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438467608) (lf 7969903251635556663322) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 69826438225983)) (node (node (lf 86322065875085) (lf 109956934729752) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 1026940568519524438) (lf 12819325087) (lf 12819325087)) (node (lf 12986944727638820388896) (lf 7969885242734605287460) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326235)) (node (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 7969660049559096819724) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 999917876880851032) (lf 131407143297191) (lf 131407143297191)) (lf 3342663))) (node (node (node (lf 112710479093893) (lf 1138712) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 900814489246040108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 1044936278552674324) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023651)) (node (node (lf 10537312389) (lf 704523) (lf 10537312389) (lf 10537312389)) (node (lf 16577454231) (lf 9371954901322555981888) (lf 16577454231) (lf 16577454231)) (node (lf 122610245066907) (lf 792721499911225376) (lf 122610245066907) (lf 122610245066907)) (lf 1148553160883421374)) (node (node (lf 2080595991) (lf 1026943867054456856) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 8412724223781565628506) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 999900283486847014) (lf 15504023779) (lf 15504023779)) (lf 3375401)) (node (node (lf 6778363941) (lf 9371954881531346681884) (lf 6778363941) (lf 6778363941)) (node (lf 14564335817) (lf 8191048000041778364428) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 1044957166320730180) (lf 66527500738601) (lf 66527500738601)) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 1116994970222805032) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 8560036924712169029644) (lf 42336231399437) (lf 42336231399437)) (lf 16040878283)) (node (node (lf 1302667) (lf 327691) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 125355869110316) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8560262110191096102934) (lf 14698569923) (lf 14698569923)) (lf 2039929)) (node (node (lf 85232590957989897410068490) (lf 15435874315) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 125357748158536) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451415) (lf 7969903254934091546656) (lf 69825364451415) (lf 69825364451415)) (lf 3195149)) (node (node (lf 35736342732825) (lf 1144000075715117084) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 9372063008604333998182) (lf 14161633475) (lf 14161633475)) (node (lf 13134568226422339960868) (lf 1071957878195994672) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 139646433148968) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1044936278015803404) (lf 1695823) (lf 1695823)) (lf 15906676941)) (node (node (lf 11879456909) (lf 12483387450) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 8412634134196832010298) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511432038389123694614) (lf 6494019610548032061466) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1040507)) (node (node (lf 18143888236565) (lf 864785690750451736) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923834398) (lf 8486511192379956658252) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9371954918371161129118) (lf 7969786163542802956324) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227927)) (node (node (lf 123708011454609) (lf 864776896133988380) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 5682263784414951669772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 972886383511928902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506497))) (node (node (node (lf 1400971) (lf 3539325) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 837764094462738476) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 828747003763834900) (lf 14966972619) (lf 14966972619)) (lf 140203773452463)) (node (node (lf 14161191059) (lf 981896874993221643) (lf 14161191059) (lf 14161191059)) (node (lf 20669825044) (lf 9372062984415078187066) (lf 20669825044) (lf 20669825044)) (node (lf 136904298930377) (lf 6125057710773940551712) (lf 136904298930377) (lf 136904298930377)) (lf 14093884496544365527102)) (node (node (lf 103914654638229) (lf 1117002666804314136) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114325167) (lf 1026943867054456918) (lf 17114325167) (lf 17114325167)) (node (lf 123710025113761) (lf 8560226089090658467876) (lf 123710025113761) (lf 123710025113761)) (lf 3490077)) (node (node (lf 11476983971) (lf 1008892084881113116) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 6272568601973985820684) (lf 48933703852101) (lf 48933703852101)) (node (lf 8781695141208057757862) (lf 1071978769453793374) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244363))) (node (node (node (lf 7526974222789667537028) (lf 864776894657298443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 8043699245025388494892) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 8560199058696801173524) (lf 123709085573321) (lf 123709085573321)) (lf 1859763)) (node (node (lf 84023517438318590189256710) (lf 1008926172627337306) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986675349635222) (lf 126456722931776) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122060489244826) (lf 8560081971703559094304) (lf 122060489244826) (lf 122060489244826)) (lf 17249018081)) (node (node (lf 6375596055) (lf 15301640216) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 9371972930014716657754) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892579) (lf 7969885243834116915238) (lf 1892579) (lf 1892579)) (lf 3195179)) (node (node (lf 125905692565637) (lf 126454307012636) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 6493974566855176880140) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 8560226107782356140102) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p32274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213c3a64fb384f202fc1624fb183ea38ba7d7c18501553eb604c809d0a851dfe3bf822e9f5700e47434fa98072012a397c3d108ed025639780949dd300d47744fa7807220027d2c3f300953e8e066845701553e860668f9f88b202aa595c4b516553e7600a80469f370a641624f99818205aa394c0571e3d1c2604a87090e513e5e20b848c9f2b3d3c0d84f93872e10127c8c2871dc53e3e0668f8c8fbb21443ee4f8d80be0a4c0554ef3812a3bcc07f4f8b817e3e2614a80aa9e5305e402a8f289f0f027405482c09f0b11642a14f83813a0b12399c73301293e0604c80a5058139262a58e488f670254397882f0f660cf27bfc0950e5e20bc3d983409efb1ca404a4f7b86160d02104c209041d20e642b88390ce93de6185833c9eef0d9c15b4f758a9611da7b9c36505893bb641787b28e17003c04a8eed0e151e0640487809ee3041c0c882fa9edf152c2228e489edb064c0834f6b81b23d9a3e4c83f0f913da60ec82769ecf061408347d78f6e1f5a789cf130129098601e82611ecb0764100472b8e5602527b1c37d060d392604a84771c921ca27b0cf3f06dd0af605f82bc9ebf1a7c183422b861608aa7aec505092e144c2764f5b8a262e2a7acc18d052e0d8a7a6c0a51e993d5e02b822a9eab036c0b5477b855a0dba38bc7170ef53d4e19b83689ea321943d3c8570f4d3d3e39f87669e9b02641624f4b806e20027a4c0371d0d3d1e35983069e8b03241624f438fde1edc3934f41852a0b1279fc8450f791c5638a87ee84cf099c1604f3d8d463cee365884310ae215279cc79f0efb20d43be4f3781323bea79ac4930aa53cce34386a29e6321943fcc8570ff1211642388448e631cc404a4eb785960b6a3d2ceb70f493cbe0de838a8dbb1a3c28c86dc9e5b0b2c16c4f2b8bd238ba778c0bd1de1218643188611d8d3ca606b8f1e9e4f116c0554f0f81763c3a76fc099013e3b7a78ec2cb1e393c96116877f812a3bb43bf4e8580723a12791c1d10b76084a790c83f0edd03f602080fc9e3f010404a8ef302093c7616c8eab061d3c6e43187a49e330b6478bcec50d451e463bf879105651c7e428871e9c673b84159472d8cea1b2c71988368e371c6c36e470f812a1cb4387876f04213c56428877e9e0b010c7824f138e52213c38e4f11816209241594f0f80b600d403e4f0d935a07dc4fc4f0b8fae1c5604a87150e653c2639680949e0f02541dc872d0fa320fc3e847738ee620243ea4f0583a2083a781c15d03813c061cb84b5077d3bfe01c8e549dfb1c7c3c8c8510f213bee01b80469df3018477bc45501553bd677980948f2b1e5404a473f907e1cfa779c73f107e1cb23cac72f1cde03f215ac0950e620ad4389c7130f293bc602d815d1dbd1cee427873a8ea720bc3a94eef82ee03f23a7c8510e9d1f3642787cc9ddb21443954eeb86ea0d8a09bc05d026d3ba605d80468e831d0441787708e6f214439b4ee78e261dca772c035008d08263b980950e261cc2101c203002a082209dc05d02753b8e0e8820c8277038409d4ee1812a1e3c42787289dbf00ec03e4edd85423b6e0eb821a95231a2c5484ed9802e008c100471b90c21c6c429c8530d953b5e06282c09dab017409d4e238d0e388a769c0a706c53aae75587a483c307840f186829d330cb474c4ed189ba3b3e30386b49d9b14340d085529d9701c421e4ec982320522763c6871d5d3a8675087a49d8b210c3cdc8570f353b0e15483688e131c243f284729d831a441da84b89d7f06541b18ebd8152150275dc6970e020c1435c4eb99cca009275bc71b0f713ad601e82049d6706ac1b54eb1834a0daa757c6bf0db91e763ce836b0e2f1c5c3de4ead90c23aae43187989d530b6c733c6cb1cce1e7241dc83b0ce91fde3fb88630eb13a9e34986f08e971e8408a87198e321d2a752c7fd10261eaa751c8630fed3a8643188409d3f06f42b747f190c61fc274ec75d1d37211c3ce4e99837201c40b34e97853a08f23e2c63f08691c1e1d3800f0f8a213c3834e958c763a4e20684349d231a84407c55109272114423880e8913122404e84929d1f1be435b4e8d83b607641904e8b83b2097c11e4e8986920c72743c0c5008d3a161fd804c9d07037407c4e438732390a740cad90be2287273fc6ff0d7939f607c801f040d39ee19383209cf3026404e853a8f5f213c3d74e778dfa39d619586d29ce7027405381c28093030c0244e718fa639be41787409cdb028c0124e6b8b3e39a636588191ccf211c42c4e6583b607743414e6388ba0f1a730c6930a71397e06583f70091397623380aa9cb7062429d4e598d2a1aea72bc0c3030a070a400c0c3008d07264278800838b072404c81c49cab0fe40254e538d261ae2728c55f1c9f11642484e4d818a012a725c0c906fa0b12724c84f0fc9391e34986990c15391614c86609c87018422e84148a7b1c0c36945398a7a029c29c4e3b88ae38ea720c45707de0f2271fc4571c7b0fbc1e34e3b87de124271cc32f0da538de19686d29c6b13ac36587f71c67218c4294e3183be08f2717c6a30b32210c40bc857102d38b636085070c6e094c715c6cb0f1220d442d4e298c861b4a713c6810cf2062c0c682fc9c4b11fc24380aa9c471a8c36d8e219082387e43188609c3b1a2c26686a49c3703a409a4e19893612740124e178a0a1b04289849709d5) (ReplayFast.packedGroup 6 0x1ef2853c343214b0b3c18d50a380f605aa850ce1f0db141161999044a13f15cc2cc48698aa62044434509d8e021b4a84dc0db0265420684084a4a1331264252509789b6422a84ac4670cc1424e1cc83c8a1230304040508f8a2a42362828552a117126425350898a3e13ca843c4990951421619b8310a10714642628552a10319f42d2507f8f523a6c75b507d846e39ea83dc51109fd41e62bc8626a0ef0ccc18e5075881a13f2839c80d0aa141c609584fea0df1454277506d8d0e1a92835c29d06c541a63e387e6a0cf210c35250658356155a82fd05f05b5418e07b84a8a0c315f42bd8024a0931434824505f8cd21a9282ec49909f9416e19386d2a0b33cfc1b55057837606d40555055892e13ca829c2370c51414636586630d49413e11b831aa09b0b2c189504b9e761a92824c05500a6411e0d2814a8ff73d7482187faa08b06641c45043908a1a92820c0430faa1f447738f09000a083a81fc059089a204a81ec05b017a02aa81dc01304013a6674c832d0156016c0b350398da210d281bc03f040d40d638f87cea06706240658f9e907f010425a883f1ce20412818c57f0c4d1ece14183670f6540be3d8833ca05b31542dd8c48a05700d403f50298316038409950278c8610ea812c4f71c35408e04e857f1f9940862d8864aa03f036c0c1815102654076059802d084e01a27f2c6391fc9406e099813701d213f2807c03907f6012a781c0c9201e3c0a80cc3f7009d405e2588104a02b03341604fc18b0e3f02809c4e30a75404622c85408b9b17342e98682a01f3bc4135837aa01b0e741cd86828eff015c144830b0efd0dee1c1837b0da5402e40081850026041a804c3f10095401e06682c486eb03241ba5005888a204a801c01f01f10dde1bb86d2a00318ec3164fff8cb21bba7fec013008d3fee2bc85a49feb0d8c1948ff49ff3141441b437586ea0b127fbc30b02f2046a7fac2cf06410d1e1a380aa9cbb065472e4ff38cc23fc62bf862c9fdf153c2384fed87260eda7e3c1911f8d1d960d680670e3e1d927f5c20f001a0ee27eec4671fb93fa623183ce9cbb0a9472e4fe788c60f327f2c5790c593f8e39c87209fc315fc2f04fdf88c60f1a7eec6ed1f993f6e165830c9fb33cb4755830c9faf109c0334e55818e39527eacc490b6a314a7e9c457078d122e2e383ce84df115c245426d84de09b43694f4f8a9212c40d68f4f01fd3f46107876d0f8e0eaa7e7c4b502093f3615286609f273a341004f7d8b5e0f3a7bbc039008d3dd62da827587260ee2138c2750da209c20eec20103ba18b2794c7e508e13c8e37685409e3b18ec369459d9cd21672780c63d04ed1e4613f87909dcb1b2c3e0836a9cfb05ec4094e53888e11ca711c6f91ca5218e13f82410f23073c3c8822c90bf2164408855090bb036479b810690b70364083453d8d66184a180c03b02ba14f217cc2f90cf60c023b9c7730771082602182088e1f010c387471b8d7e1c6a3b7c0430edd08ae02b822a90af11147ba485585063dda428c0591f25213e1468f28908f0114791483f88963c0241dc6bf1c4520d601f8e7c9067031477248318d863c72279c6c109e513be36084ee89d71b04275411b80aa046a106c043041901a60298068845b015c116411d80aa047208fc055023d0eee02283ba877301141dc440380b2100a1dbc045076d0efe02283be877b01141de42138086084a107c043041d08460218210820b010408240ff808203fa080c0410201040e020810288030164200406780a6019a117c057045d101602c84048db31afc36c430d8d860c32278c6c109e113b636084ec86271b0c18943118d860c42187c6c3061d1b6e35f86da8dbf1afc36f482f908e20ea3a4c8470e91206642388189057215c42a478590ae1e123adc8570eb51c3641f870c904b20fc412476b907e1daa39cc83f0e71204e4278f7c8fb7213c41547c3909e1f6a3e0c7c30f811eb63e187ac8f471f0c3d1478d8f861e323b0c7c30ec1204640988108ffb204c3fe47e390261f8a3afc8130ebd208641a8820903720d440d471190c61c4240fc863103d1ede3db883290531edc41447ef8f6e1fba3e5c7b70f9520264048830904f20244134805905e20123b4c82f0ed11f1e42887c68d97217c365485990ba1b2a42ac8550d9520f642d86ca906f21643654675907a19d2388c8370ce9003e388800e8e1b1c340074fcb861605e4144833c9f23010c7c84eef81ae01047774f5d8d823d7236ec6bf0db93b4634a8ed09d2f017c74b4e83807e3a0a745c05f1d1538ee0638e3a9ca3032c728441580c21052041c05b0105020602d8080847b017c11e4e3180be38c203fc05b00fd01f602d807c9c37017470d413580ba04d2099c05d026504e602e81389cc70e647314e4d8072393277fc0c71dfd3f2637d86d29f8f0a947934fc58c7e1b4a7e1c57b07453f062c280249f7f1c1436942a78cb60a9a3c4c79f106a1e2229ec0bd00b601fc03e81c10a7a190c19582728a7b02f402d807f00fa070c0e0864304da14f2158c283016a0d9c1584fbd8e060cac7144fbb843a0aca7dcc1890aba070a7dbc55d03893de62ae8ee3831215023dace730a811ec640487b4871b0a3402181791ef20e34771476f851a05e41858ee306820e363b7883f0f610e161c686cf07093ed628c8a888fc31edc3f0474d8e3a)) (q (ReplayFast.packedGroup 6 0xd24378520b869e4572904c5ed03e618d484f52078bda07cc31a9205844a427c40b8778a407007c0098206a40310547f251ff8cfe17828fec5790b5143168628628a3f71a0417f51f987260eea8a9c1d122a547de37d86f2973f1a44345868f173d47d606680c90ad1432634e85770bb52c8606282c4963b2c848648b1c89ef03a427b5151806a0fe48a851f387ee45a2815c0bb205547c624c84fea137063c84d4ec98a123b228f7c583004947b61ca84190801459e2e39166a3d703a427d8ed4a3d30afc1498278a3cf030c8bc51e580660f842c983a8a3c7117c27c853ea3c318ec2c2840b0c4d26ae8f081f103ea26aa8f0c98b03ee265a8efc23704e5477614a821aa3b70f7c213802d08860e4c8ed916f0f9e1f1c1d351db87be109c01680b3098e47661d3906908e13c2e02a8045095e05ec785916ea3af03148bc51d5809e013404e91d3802e0f1a8a0c6890ae64504351516b8c6638ba41cc5730bd21a8c421881710721b142cb476b8b7645aa0fdc7210ed607ea8e8c15300fd388636c8e210d491d960148764a2eb07348ba51cf86ee0c1a860d0c10aad47362ac9012a39713e409a51c98ac61b4a8e3c8110f7d47160bf84b501fd470e0b086d2a38305140578066a37f1ce43a8474d80621d323b2c1450ec932ae01480af195546f62d28f038cfa12a2180cf031de2099418051bb849201a238ac5770b490dde1bf837688eb1c5423a51b9865204d28dbc7a305bd46d634586a4a3671a8c76282daa363074410451af8c6a07dc16f91070b3d3c161438f04a35b218479951ab849238ca8bac21d22e946a634986b4a34f04ac167831ca21f443c75b41d58cd20b6a0e9c1d503a61c428d2c7d30fa239bc784800301fd468e30a86130aee16aa8d0cee70419467e3ee876ca33b138470045e38f360b7a2efc5e30cee177a7f1c171177932ae0a28fe2980b46746558143180946760a2813f17e5466e34386d8a333103431351978c8601ec21e5195866e3b1a8c9c6790d020c0a8c8c32906c5463e1cb8400a31b210c8c5c79b05b146260fa8f2ca227444c3534fe380ce3f8c07951878f3a3ada747c6931d1d447631a911ca24b1a5c1829124a30b441c16c51838cfa12928c0c2130e820412850c1c7065a070a405d0a1101545fe3e0886aa1470cbc851517d8f360b6a8bdc349064a0e2a8bcc3fb009d45de31186250bb545d61408208a2e70b3c8b8c3270639457e0c581068e9b02cc0bd814309d23f5c3a6915ea2df0e4c1ea83b6a2db07348b5c28f041d45a601a91508fbf1f243ef516788ca0f228b2c0a7013a071a8b1c65522c315fc2ed515f81a6050c08e515d8d361bc227bc4f71da9456e19486d2a2b313a408f40d782ee035c0825157808205fc39843a187421a0a8aac4f91c85454e1438212a2a302ec025514f8f6e192a8a6c03f0b55451e82c86a693c706fc242856c91f30cbc0b3816b01b63b52333c6fb0d121a2c3428b6b0cce2d6429689e28ccf1a243458b6b0df619a434286670cc6451c199835f06c20d6456288f9229a1444376857f229e454431886cb10a61eb4751830d09d608a41ff862ea2a315fc3348667206218a41ff822909d63a94186514f8a0e3c74597514d8df61a144f1514ba0ae15b247cc6fb11f2278e32986ee91f31b4419988f90a2214c437680ab0afe40c431483ff04520c343d587fd09e613ac08c850713c62cbc8a4c071090a10f28a3c68b0d0a1a245b591458df6450e32986f0a14f0c9485351419086205c2cb47f78fee052a89fc3250da544f634c86ee9ceb1c0c73a513b806e013289cc6970c1e1ad289bc4dd094944d633882dca1eb1a6c1a790f49e5f1b443668f2ea267061c85e51318d0e1a82897c40d087544b62bb9120a25715e41198628a253141428a84eaa24f0cbc321807b04ed3fc6030805f1fe1449638086b6a2471fc425d51218c0a169288fc249184544760f9859ea23743042a95119890215ba88bc63b0875445632286da98bf319c62f81411795444e421879b1d6d444616d910f8f462134352510d80b6017c13b82710c8243c2885c4d9094944262cc910790361e7a87ec32d00b6017487e51059cce3cb2881c84322031e6c796489b83e207dc44d50ff80c201742968500a1fb06f40b350fb80c2017487b50f980b601740b350f78932140a87ac6fd0de517062e08682a1e720f440d8596a1e3004400d8206a1df0b2c754482f905e219a876c6a11086205c415866b0b3143ae14d81df043543a614a8eda8cdf199433784b8849f1e6c415824f05bd439e0f281e70d0543963fc880d0aa5438e2a090e18132123a704c5bb077934862a385289a27344c2a3854f1a29344e6f9854b1a25347e6908e090a96347a690c5470a9e348286fc68d0db5437606490db830e02aa86cc0c921af062405550d588ca0f32869c2930581434622b848ca19f0a4c12c90cd83b208f2865c5f5164543262f785e9163d21864308840a18f107420c8bce9e633cc427650c58c5e18ec20a50c389d21002860c81110b142fe01880f2a17b017c14e80aaa17718ec31450b981a2035c5df50b781ce3b52779c0411de542d637d86eea1671604858c69d0d0542be13f81cf048208b2856c4510b620ee2855c0a9013a086c00a804aa12711748494ef582e23bd408142c784d602fc04042bf858e026c15f50a99d36) (ReplayFast.packedGroup 6 0x4c6e31f912ca4db49b425453199cca0802928d2510f0d4c5e167835906394c56167835906354c4e3dd836ea623069497e814ea61f18fc2d5530d8a323b32985c24905bd4b360d0911aa56b1be495a46f5864a1bd437e92cca47348e4331866d22214c261798322a60f3ccc717ce2f108619c48c551858cd24612982c03b00f94c0e3fe863310b1493e92786a6a60306840a45223a446422a97fc75d0ec23a6c365866d05b94bf63ae87611d361b2c33682daa5f7441c84f52178a1a485a93ec51524f94be62858505166d4bde0fb81f514192cee59d85070a0a2d0a59dcb7b0a162cea97ac69d0b061a0a979c1f703ea284a978c51f0a2a2d8a977c07708794bb659e850716ed2d76343868b16b92dbe344868b16dd49360d2924c9bcb0f941f183dd1bc94bae33f831aa5cf4b9c16e5239a09620dc3349238a5d307c452352e781da12a2972d10905bd27d616783550635276e97289db0a1627d2972c50f0a1a2d0a971d2e30a1614344eb49958a1e2652971cb3d0a1e27c24eec9dd168a143c4fb49dd8a1614344ee52e189324b7e01f84a8a0ef3b1c08b9076a5bb0b3c96dc6970d0544c64079130a5b30b3c19152b785524ada96bc635105528160fb81f514094a3e94786a0a5a71e8c96952d590321ef25afc51f16bd4b4e33482d8a5a33a6c91152cf896a2f62966c34924514b2e41387d4a59345d45e252c7906e3a6c95852c583ea2852961c5190db14b06097835d09fe19e4379481f903e2102795c5730d123caa761c3331d854afe88382dea18306ac86052bd8f821dea3a4c74902294aee27d8682a57342a416f52b783320dba95ac6930ddd4a8634492a0a56700f404143a1873e0e828dbd1b70d954ac60fb82dea55f1e8c16e52ad88c202aa955c325059e0d0c18e52a9807a01fa953c1a51dc90db63b087c1034a0c9c73d831b022e0ccc823836d00c60aa413b4ec59d8a1a82952c67b17654a8e031827aa54317a4351529f86b24a7634d86f2a5370b3c85952998a32446a914d2290de54a5e167929586ae0c6a949ce7b25230c6c0c681349cd339a42cc528f90861fe470b528d88aa1242945c5130d82446a944d24f0d494a1e70c84a4a50b144c88d52838d1e147c38d527fa4fe4a0658b84d512ed49fe26784d312b5124e2a984930d4149f628c8b56a0871a1c821527b8656427293cd01f0ad549de37c920aa4eb468c2d651c18d164702939c29d24e306341b151c7a38e0dba839c7f920e549be08b904ca4db03b416d526b890602aa934c6ff0da53d867b086a4a4cf19cc16c526581da045c0b452638246059a92fc35924bd498637d913ca4bf1a6c37b4eab9d563f6a877c6c321dd3a8619b8f331d423f6a92eceb71d8a3cca92dc6990bc948ee91d88669d5b3ab436d52598316038409a52578196124292ac1eb231b463435346f586921bd291ac6bf24690756415883710863a6c0ea86a2a4a706940a747158c061c52928ce9b05bd493e2f188429f6317dc7d8524d86de3cfc351524b802e081a924c1830715491e15d827a8deb1bf437a5245814a071a921c4930d4d49068268eab1e59218643086a4a47f14642a9523d83fe16aa91dc8451e6548e674d82daa46b20ac4218f329deb010477a522f866e20c2910c2930589485e0d281488deb188c37a520b8d261bca8f6c1a51601478e0ec8206a3bf19cc16d4f3b9e761a9a8e0c4c520953d3e0ba8f4e8eff05e43bf4f0b889e3c2a8a0c5e922811d960578764a377030c02751a981720ada871c45921c534862228d20907f05fc41f4f7b85123dea810c4512041456631e91dea25700ac8dd50dd82f6456280bc17f202d38262288e08a19717a48654fd781663f5a844c29721b941e624b9088a0df1414837422b851208aa42bc0b710ad215605a8854a04b112442848478516211a7d2c44123d93ad60c791e29d4f063c8e54e8980524702718c2991c9534d631e912a9a6703848af4cb1818a3e925d9c3251d112ea637e920a974b18e483c44f7831e13da46bc6f923511f8e0c790248f1b1be4753478b853638c2216c5050a16237a215c63100b2014c02b863d0c7222c448c81f704aa1e345d2842b17521b2a215cba50c72246490b805300b218c402b863d116207dc12a878b0fc610b41d288d70f063c6c91888bd1d46105c02a8bb3198a34cc215803d0a22020c277812b12092ece5d286391232014c02c863100ae18f445881f704aa1e0c78d9231117a1e3411d8eb517661b2a5d2c6391232014c31880570c7a22c40fb82550f1a18746588ba50d9532c630e86391232485c02980590c62015c31e88b103ee09543c587e3085a0e9446b87831e3648c445e8ea30da20154215851109de241427c8cb11d1a3ad2215c05900a618c490b8057116209543c587e3085611ac3c18f1b246222f43af878d082e48bc9108d35246a241436086ca9a6b01540298057111a020c0a5803d0a9634d291bc12b0a0148d6368812b246713fc3408320a463015402b904ca45f1b3490f522d88ce48ae14f80aaa45319ec18d522783ee0952910c63100a6015c31e8639115a24340fb82550f0e1e0c74d8ea324424896254922381da0b7a910c05500b2125424c84f111f9487e26c8566a43b06f42b6521b825647c290ccea309e1485e31d88eaa42b0b3c17d521389b61ae2908c68f0db1483e26c9098a41b))) (q (q (ReplayFast.packedGroup 6 0x4d04a0354358a164702a19c499093a3b52a18d06b030e06340b35407a80e00922d3c57d03fa169a922c09b248950be0c18ed4a85b0094093934aa857146442f4ead866e3ab4796541d85965072a14c3071b8550260f89408a0e714148394acf8d821b0c5675427893612a2a12c18727f2071aa11c05d00be0c8288fc6cf02d5360e6c1911f1a61508629f8eb5283f065418e541d866e0c3a9f7c12927dd506e2a08500a83303b4927541785260a643144fd7805a3f5aa0ac18d1da940ee00f903aa82715ec2d5541181fe000c409540f81a203fa9e5c39f08293dc67b882fe824b15e40924b7b89324d425add2f116b614645bd479d8f3a0b625cfc6810cfe4f2a5b6cb9f16d95036150821aa8170cdc1b55409a6c242a47964da99b52375c36b8ddaa80f03d40939334961f12d458754058d3a500e9fb8682a68706ac3bd50c18a1643024abc957268550061568250a7ff07c479653fd85fe4fee0728682a7f3026c04c8362a7ef0b449fb4125824a18a29fbc2d300494fd6151821a9c431a1c7104f518a1611b42ab4311866e3abc7a883109d83125c28f8ec0a7e71a0417d4d099b5236641b38d0892df0cdc186496392c625bc28f896492eb25d44b6c51312d94fb634b93e681bb037406f8682a7cf0b4c17d53e39e5a0cdc75553e1a2063cca092c63d0af2169431e93e3024a18f419793e10e2a3efa9f0c5790c7a18b4230866103fe07f409285790c7a18b423080610c8a029414c93e10826009409484a10a8213fa9f0c63d224e15e43168415073e18f419785e724664f8436986ad09491dfe0e8877ea7c307ac9f38ba1171e2e0c56d8b9b0a2a3cb434693e0824b15e431e85a50c7a15e4316846127c648cc0ff81fd03d619142f393ed02494fa62839282824b18f4197926900c24fcc0928b8317422b6c5b88f2d0d1e4fa29f9c06127ce0496209832f20ae0094092812927e301bc0b348f9a0ae02ac03788f8824b0494055452f8d1628fa092c1250a5e00949f7c4a109fd4fb631e93e303fe4fae04d8046a7d3147c9f04b6f8d463ccc5b753e7a7ae1a8c421879b1e5a2b349f2cac515ba147c91d53e3865e09e4139806f1f354f863cc87a31c3e213436c86a3174148ce19785790c7a08dc31493df27c204ac919831f054a1bb40ca8ff4a7c315e431e82370c5218b423093e3082a0e7c9f053e3a7be15e431e82370c5a0184314832f00f648f4893840b04f20a640fe82c5019200940938166a47748ec8cd53e1846e0cbc167931521663f3418d53df846e429a1a3c345068d4f7631e8e74a7b70cbc03782bb04ed4f6614c86f0a5cb07dc97253d78d0e4f563458b72a60f07dc98353d38256140a5b6c68d16d94f46083830705f14f3e30a85daa79b159c2b7853120ad4f2e1d19340a79317ac5cd53c78bea17dc51353c58bee288a9e1c52d20e14df61568d3e9d9f4df442948218d2a3b3a3f9c8210fe53b3e37f84df1d9d3cc6347851f092e3cc436c53c18dfe137c88c435d86520d74091831ca23b0e942fc911c890b121423e80aaa77f13142698966a30b46142cc53bd899a25e29ddc67d09364c7a8f7c58123dd4ee6095831ca0ef147c83b53b781da12aa83bc84310821fe470f907709d94e769ce8f5ca76b02dc38448618d0e2182821c6dd2086219a891d1231081489674d92248ff713143fd44eb87fe13aa9d9c12b25554ec67a18470a75f02e42395369822e4da2129c22904a54eb63f88840a7574df43cc53a9a65202aa884d10911ad4e9e34784970a3e3cc475753a5821212ea5a2cb2d0a3e2d12520ca2d0a0e29029d1c6f924164e3c29d53a180ee05aa962c1f725894e7e2898b72a73b045c0b2480b9016154a9cdc1ab098e446a9ccc4c70a0a3d7428981ab21c93ed628a8fb492c7145428c8962a4a307dc9288254a72f4af45135395818605aa9c9ceb3272342a416d47478f361d1a9c7c6f90f1a119c905538d87820e8a942c50525094e2e22f853aa4d711ec93553898bd6427a884c2d90bce442287bc12b21ed4e1e0fb8a96a70b04ac99a53838c12235a3fdc68b0ff5250e0d58942a703119c29d537f8d321bc295ec1ab257a1b2a39bc7370f9d4df675184eca6f706ac88d537988da2ba29bbc51126eb0ccc93b50c188da43029b9c2e506354dc62bb936f8c7e16929b6d34d0a054dae04e85408dbf20ac43286dea6d303b40b253678aee16a29b2c5110de54d26275934909e1203e40786a4a6c705940b480bd010142c62bb90b0a0a341443d182d90cda19a48255361855a0da29afc54108b2101c21a535d80ba4d2a9add34106354d660658ecaa6af146428a8b58a6ab041c17c535388be118495a5349822e4d229a8c4e109494d3e27084aaa69b117c2a0533586524cd418e818702c94d2e18e831f00be4d029a4c51125494d1e02e805f063d4d162338e5a92af134c26284cf12ad4d0e9a184cd09aa2c3a9a1c959099225929a0c2d505ae009299fc05d00b605a299ec12b06524c5a99dcf8707154a96952932ea6730d241c45337898a134c4b4533582ca05a405e81c6a0a32134828533386364cc63108682a65f1bf41a486f2a0e7144c8398e16a65b11b458a50c189a243028efd1df09d94cae30186baa65306e41c55327898212aa992c4950ce649b2991c1f105b1484628f9210a643147c8cd531f8bc2177498ec465078d) (ReplayFast.packedGroup 6 0x239626c84aa91c323fc472850511c123fe283850b11fd54d626c84a6aa670c1c17e55318a26217aa0dc0a3013e018402e941aa8470c94a1149098a0e2422a97c63d1fe154b63218e38aa573a9427855298cf619fc2ed52a78a1a4a9aa93cff30c554e461659390aa4b0b1488655238146027c87d84db0a75548631f943eaa3f0b3ca11551d865e43e2a8dc05f00ba0b3c73d4c639e723cb2602cc0518c547fe33d91feaa332f0c2c98bceaa2f025c0088046aa2b1f441dc55138146027c2a0551180be0174a87c325063d539634c857f29c954361628270921343ec484550b89ba12aa781cf03261d542636494e38bee538a9d4c32f275126d6285850f1369541e2bc8021046e0b5c8298fe51cf611840988414aa0b017c0308fe4a47b190491e5503846e0c9c8ac950184f202fc03f54ff8afa07f498754fd84b63c3aa7dc2a50c513f362308fcca9f3144483a518ba31619c42cd52f789f2396a974c6331c5d04060688100933f27f40fa899e95374bdc9748a9aa9ef19c416c54f58f9a1fd2a79cee902d54ea615d93a8a9cf18d4a734981837a15aa4bac1f71301258e4b1897512f93b8605c8ee0a9e31a7418154ef8c7a53b62bf8628840b08dc11d8204a66707d49f047e3a1ea512c5d4431986321f8c9994fd985963f62a75c2fb05fe06449fe8106a9d30d241c3509b8a06426c27e54e783ee38baa72c6530bb5538e0fa8e2ea9c3194c5d454df8186070aa25c4672895537624c9074a9b7194c95a5237881a48daa0fc18f283d536634c86530bb906be2a581aea9af1b440b353078d0e18d4983519b8a2a466a748c68b0a263a423efc39508061f7c1d45439806a50e26d2c60d2992369295dd2bb0641534e31e8237063e0c6c33f80e71d4e18b2653c03f1d0603e4098831c9803534c6538c00a9ab18fc2d654d3828a3002a68c145027e2fa29f9c67927e5331e02b8055198d3e6e1be8f9aa99f115c1e654cda99a35346ce821d1af15336a668223043e35a2a66cd37044234ba654c567019615aa601c6ff09b61ad25f8cbf1028604fc6014bf197e205146544c6398c62f42635cfd318d3005c0254c6198c205046344c6398d60504631476b979e2f145e88451039a0e4c1ea876a9803300409f8bec994f050c6534c6f98de2f6c0a08c64a993532ca644caf828a050c65754c9a9922952509ca4f03ee284aa65d4cb149a17a452954cb8be217dc5ca54c9972e17b45cd41fb8bf22e5a015c02b049207ec89554c784360bb40f054c581361232a61c32d02cd439e873823ca037063418b901aa983077c2e4821aa97f138c09a54bda1ce3a5aa5dc69f0c2952e604c80a7091952de26d8ebaa96b063c09954b385e60bac1c254b180ae01545f54ee1850a3b848d44f9582e23e52a57c171295a3e567ca80fca95b04245e547cb8f961c9a80cc0c7203152ae01c8207040219042d254a9865e18f493451e98d6a1b3436791e905893d060618185038d2bde37f856e93ef03147a049c38186071a4dfc45d07320f3a414c5b322da1dd441485fe92a741041dc894f800e0034104492d929e06ac0d2892c929f253c0d089be926724cc57b89530342270a499c93313ee067c4be49338356069449954a785323e0c7224fef87b23fbaa52c453088e1542a3dc63928f5528e2298650a943103428151858a5a13fa74ece9d1d9138be7178665230938be71786a2a11b144c846549f888211caa4ec50d2235410e2629042a93703b425350eda1da19943318e68905f20bc75754998a4a04743a78802a13b18ec84e5497869a0e12a4ac50f2469524e37f84df0d694dd6288937506d552462dd85b31b85523e31d915a9def060c02e80cb1ded00ce1ca8033001d3bae0c38eeaa91b055c09a51e588324792a45c44f22dd522622184b322dd521e0638f9f832a3e7aa42c0c30add520e02f829b015552062248397076d51fe069816f023951f611e81e70c4d3f3e0bf8fcea8f715e43145469a8d21eea9b2c33326c951e6345910ea8ef03b484354758f920ea2a39c57f20a551c68bf940aa8df142c415546d86520c72a35c3ff0c4d51a63d3830e9ebb04647ae46f58cf21bd427e430f85960c3aa26c4d32899519e3d3830ca8cb1b0c1658710a8c71e6c36182cb264a1c42827c327209d5186320945f9e0616aaa2ed053046e4baa829c63d20a5516e2eb93f4a3530a148d44f7b82f23dea989c10926254ce637e9338a81f01ec813521d8e064872905c643247945661939158a25702c4895512f8c7644ba8d2c6f92415169e32085a6959f1afc567479580821e523d9c1730f651dce02091a4875700bc1ee83930b260eaa3b5c5bb0ee61daa989c171281d4c2e01c8eb8849f4c2c126c6c5049a093c989530b905620dc3dd8e9b26160dba15dc2bb057202aaa2cc507106d511637d9444a4171a4c37782a52415515e0788eb6a8ab00dc025465f8d32197c37854539d92514674e8eb6a0b34164351544f859651360789110a8970a6486c544986a60d4405554478df60d4437882991e5d5116296856ca6730c9499c5391a722502aa21c1a50a1a154a923c06f248d5106314878b0bc950fe02d8061087550f616583370f3950ee33c867b01d54d76194805d00be027c0508ff526b950e605d80808af715ec2d24b6d8d0e2db22eac5d50d0550de19681bd02d5178634e85e0a80f)) (q (ReplayFast.packedGroup 6 0xf74ac0945a84df2f7422983dd2ada2f3436b82910a222ef40be85fd17ae12c42ec826f08ae555c5ea426f88a60f74ab68bcd0dae0a444138bdb2a2e030c7c494830c9e20b44028d210a522f542a283ef04de3ea4a8c94d52afd17661ee956d014a560410d85d90dee28fa414cf910eea1f5c25991f887bb2f144138bdb01860f745ee8e3117923eac0278bc307a2087c4144e31904e2f6c11080c3009e3e9c1e88bc31053546441443dd978a209c5ed8e31179208841ee8bd11f5e39465e38fa7178609c41208a1087bb209c5ed82210bfa2f5c5e7839307ba16d414080c3008e3e9c0138bc32a3207347e845fd904e2f6c0619019009e3e9c5ea83f1178617f45e84e31853241a2413d01717a23d8c5ee8e3123ce2f5c413844f08862f645ea83f91ca1209e5e790af178a3d8c5ee94c1104e45bcad087d48bfb17f45e7501787e646ea7d7c4650186017c899829f179a02ac7d7828d0312060c5de8bd92172405c3a195a19dce56840e6820d043a38c65e58e311791405e80b8bd707e2012400b931cab433e9c5e1559f8152029436a86d717b215042a2855f0ab22f045eb8367021a06c2ab3c29b178e015c14a8bc905462f74020827d0172111cab3559d82fa01048c08f091e3e3c840048212a303000c0029180ab3709f414a8bc503a2035e109874101ad565e0b89596ab33090415953fb81c64feaacbcbbd02e60bce1798bccab2b2f4c4df8bd0aacb5594ac9c0c517920fccac98bdb044255b45e2559381862f041f88bd7021a24eaa08c7e90fca1cfca08559187e6172c85583c8ab1f0314055558d82e60a0c409558b80ae0a247844f8f85020a1c5e48f8f178d38fe8068e3eab0b0bac5e250ad877242b42d785b517ba2f147ce93f49fdf02e41e987e9293d3926abb8fef1c922f227f7d58517b2431c5e780c5016e11048eb804717ae004c7f787e90fa252247b68bbcab0b431c05b84410a9611c43f487d1290212bc8eb8bd69c93110405b804500b25304ac28bd902ea3922ac2d5852b1305c40b79587977a34cc5df5585a982011402c8441016e1cac3ee88130fca561405b954b17ad5616220805907f63a145e192c917a256142a2804f179e026404e90131f494b267f385af0b964b22a60c27d04fe0a041428bc7178a53045ee51a1843a07341408443008a02e4233846117b22f4c02c91a1178205d42a588132b0b1f94abb8443259f431c23851a1888655dc8d08397259e0ee42da8bdaab07111c5ee558183ae2f0cabe8f9caaff2f1c5e18bc904e20904abf557d83c6077c5e381eb013a03145e48271048255f41f98bdb0b525464abfc223141d55f601183c6a29f113c8a78bd8a34346843ea50af9ec62f7415185c9043600544004f639ec642bc5e44f63979e11447b191e717ae45bc3ea8ee71f562f0cabe829520d155f65e2828f0b76073410950af8186011c0618bcf1ec6114401c8bc32afa2f148f3804f17ae0f441fc916f17aa1f3c3e880b91e2a1fa4239847718fa151c5ec818908be520c8578bc6aafb0874aaa85bb0faa3b9c8b6557997aa0fe402750699e8a0df45e54f63a0d212cc25a8f6317ae2f648eb8459179255e45ea52cfa902479c5eb84b320d1209e4138f6320d3402c5de4f63896612d45eb8bd90aba421c72d4827814e119c5ec84af096a2f5c5de83fb020e004c02445fd872655dc22195170bfa3d8c2c98bc901724b2c2da8bc50546209c1db92cf08c22f4ca4f906923c94b3e0618faf01562ef40c492ce904f164c1c987cf0f8e47944138bd2aaeb088c7b18bc8904f1f5441395770bfa3d8c2308bc90bfe16c45ee85b5178a0a8c3e895170886011405c9575018602ac0b681871e120a0c5e652cba5960ee27b1cbcb1c6217f65e783932aee2f7481085b1215a2f243ea8fab104e54642fe869f1ec62f2aabdc0b908ed55e681091e717b555de1e98bceaaeb01645e98057178e40843118bdc9f7709047dd5573977a55c61758bcaaadf16c45e7951907ae42b4965d2cb0bfd55b61728bcaaad70e545e7555d80861ccc10487e1001a10128d8c05723613bfe110821d17b62f0caa88eff17a955462dd8451017240845ed8e851f4e2f5c5e0954b07b255743f45487816a05d4ab4514f8892110c5e98bd500c2521a814d029178e453c782502988c6065414e90bd062e030c27b8bc102e22ef481482f72aa2439aab4c5b304420a04ab48005041e453e8a78774aad30a0402195678e6220243255565977a558e1738bcaaac3398c5e9555f9daa0ca40b5555d8fa255741dc50218b620f6c14284432aba0ee43ea8809204155761c98bceaab7087caaccfab1785555e3278d21100a20b2aaac5bb072611441df5553a0fe0c3a2e0c5c50b815546197806f02d54d869b090a92645553e2a7854719d133ce2a58cf298bf18d43198a869803300462f4e7b864e39ea63ed54f18fa107c5ea554f884e10645e94eef816a218a1f2c0b7021a153c1f284770fd21cfc777554d872642b2081c1710966040aaa5c4430a9e0f6423b5549802e0f22aa3c419293e55163f395438fba100aa4fc419293d550623283ce9e873d0c239553f9de61dcca9ec00b076d39ee73d818d0635506e29f941b015554ee0738132a8ab031ca2a4a21940a2882a9cc63704a9471e0d591c70aa537ee1f08dfaaa6f03140274ec9834a3b2247fc0f12471) (q (ReplayFast.packedGroup 6 0xeec5ea8e0902062f441048bc502da02640868bd707e23ea4a9b8bc322ea2f22004c3bb17aa38246908e3f07ba2f040818bd104122f14021816d014e026414680950ed200245de819317b2152c3ca81b11f2206723cac099014a0d941b382c5179106760c9819d17b100261048bc500860eec5ea8e091c7e05b41468f091e42040c5e8821300123e6c3ca8e41821a2f5a71fc3bb17aa38240818bd104122f14053805900aa02345e98bbf0732062c0c6818f177a2f345ec959d09620f1c1f88bd69c631fbc42b4e09816e0f3a690c5af02062f441dd8bd504de2f0469083f1179e2f5c2a7810317a226fc1dd8bd517a631f41ca954508e134860818bd1014e0f324ccc6231c61040e081893887cb0f4c7f6410387762f542218103177a062c5df805502da08245e28043030a2f0405b8191179a0a3404a88051e121f440c98bd9014e02941e887d317ae12bc69083bd1c121b542d7866117b9040e1dd8bd5088608245e2804302da040c5eb83dd178202dc1f284b517b206540c78bcd177e0a3402a8f090fa224e43e9c3d107f62f6c7ba8bce87cb0eec5ea83dd178202dc2218209178a010c0b680990fa62f340c68bbf00aa0f944cc8f090fa20ef451fc3d1009d26661f283bb17aa0f745e087d3179a06545ec854b088602dc1048bc5051e0a1c1408bdd178e2f24a9b83d1077a2f3c3e887e908e2188c63e43e582062f5c1048bc501320f923e9c3bb17aa0f745e08443016e040c5eb8209178a0264146959d07cb16d48bc8bda87bb08241ee41038412040c1ee8bc082070eec5ea80b707ca040a1ddc209178a26645ed83bb1792556c1378bc11ce22f5c3e98745147e2ef40818bd107de38fa081c10d020528fe1dd8bc9147e26645ed8209178a02640c88fab179a2f0c023828d039a005c720820e9ce30eec5e483f72a6d28fe3ba87d38fae38fc4cc8bdb04122f141e883f707de2f5c5e88bcf0b6a47e425784b3147e2f621ddc99917b609bc5e08209178a05b41108281016a39c41e883f707de2f5c5e88bcf0b6a0e4c4a987d3089e1dd45ec87d703260eec2598bbc9c8316bc2da8e4117a139c61048bc513322f6c1108e3f81323ea44cc8bdb2a3252e4a6a8a4c947f064c5de499987f224e604c804e8fa7024c1048bc50b6a08423d7c0b5079f09bc5e04209aae22ef404c826f1782082473883ce841308245ee893901322f6c3d78bd10b623e743e947af84122ef402080a52b02086c013869d0ba22f245e58bdd050a09bc5e080b5127205b405382e505c62f34806868306ce21543c787af207e0cfc5e986d717b2209c27a8e3f0c3a10f472147d3879e09bc5e0820917ba2ef44cc8027179202d451f8800879f08245ee8bbd013202947d78bd10fa616bc10d801500460f3c0254faf814a56042e5821a841324e404c80a51332086c104945b0b5e17245e88f9d97b62ef41378047009e2f0401c83d1021a2f3ca8c8bd720320e4c5ea844325953e6e05380991f230fc4785d1d30095266604c8f9c927355cc49c85af04de2f0404c89990b92172c5ee8bd10fa639c6086804f07f62f5a3e9c099179e09bc5e0957908a20e4c05b83d3147e0ee45e687d3031a065473790b91f9e2f624ccc21701f62f6c0138bc904463ddc5e14939813202947ce821a879f09bc5e083fb2b220fe45eb8bcf17a22f540818e7129110826052821b0b9202645ed804700724d9ca8c8938833b2f5c1378bc1021a2ef45e5958517ae09bc5e0810d177a062c5df805502c602640238039178605b414681cd1e162f6ca8c821f079e08240ce899726ce26621e7c09917ae011c1378bc1021a2ef40c58bbf051a3c2c5ed8017014e16bc2da83cf17a13c2e5e7804f07e60fe45e88bd5016e3c2a7b1c39b09513bd61f58e629ca312d41de4e319ef62f1a51fc16d0522114451f84b517b2063c5df90b900aa1e5251fc7731dea015c4bbc007178e0efc2d790ea84b30964160482789ea4312403c5d72a812006ab68bcc8ed7077cab8802687fb09fc1458bc917ba033422d8f88804f031414a821b004e011a1f2d54b0fde1d12013c69d177a09bc5e0959717b6009c01c951926ce2f2c1728bcd0ed62f3c5ed8bd507c209bc5e080b70082031414a804f07ca0fc45e88443072642b43e787d10f8e562c1d48bc722ee31f21f2cbd517822f6ca8b8bd707fa153c08685d7078a25dc5ee80ab0ad2111c0c783e5177d1dae5e785af04de2f040628bdb20322f5c1f1810d009e0fbc5e884b3020639c48fc45fd88820e5420145d984de2f0405b83af07a20fec5eb8bcf0ed6552c294c393016e110c02287e90fde1f441dc85af21d62f1c02b828b2b2e1cca137c52904de2f441ee882717b617f45eb8bcf07262f2c7d388012a3200541758bbd096617649fa956f17b917669b38a388a532f2c2948bbd04de2f441ee956d179a209c5ed951701863e9c4008bc32a320054111957517922f5414a8f9b203240cc10d82ed17ba2f5c5ec86f7219212cc36b8b6884df0f744138bdb018609bc5e58fa7009e2f0c1f8822317920df417691e9060d09be1378529aae20f72137c3dd018609bc5ec81892a2e118c7c48bc929063942137cbbd0a5209bc2d783dd2ada2f345ee86d702fa030c2fe8bd7096217644038d2117aa19361f78c691c81176640483dd0a522f74229956d179a1b5c148864c8a53) (ReplayFast.packedGroup 6 0x12d45ec80410e621ec4395874f1fee0c2c7e5813d0f660d947db8bc08b9b05dc14d82952ace2f1c5e48bd52b3e3dea04acbcd022e08ac5e8808b003200242f385cd0546025417bc43f08860bdc0554095811608ac08b85e70b9a0a8c0d185cf0b5e2ef40bb805517a2010404980cf0042004c00c80090e621ccc04a87b10fae39bc7e78bd908ce02ac17b83db07720e5c5e989990daa3e542a145cda87654a42ed867d01d5149eac980c707762f542228bd88457022c5de804101260084115843f08c6117422b8bd917a62f540bf80591c121ccc3f7852707960f44a4f8bce8a4f08ac04e8013078a012a117c49d095108ae01083c7045e1d143f783d104de0fbc1f88bc117aa2f3c5eb854f104a17fc5e4822b1c7e560a117c08b177a08bc1fec171079d08be0458bbd019e03f413783f11c822f02115c08b177a01040498021045e0a5414b8293178a2f345e3817d00ae08ac7848e091c7a2f52177c74122a508be00c80092b1d08ae7908f7d22a508363aa87b10f021d4479081d1045608341568fca8117022c102c01327d5022e0458179aac62f32071c43f08ca119c2308bd117b208145e9408baae22f1402180e1177e015404981790116068c071843f08ca119c230873317a22f645e987e1040b13a442840e38116068c0708bbf02f255c45e2805501ca038c0498019001208142d785cd0b822f445ed81b1045e2f1c177862317b22f4c22784e92ab908be04981d106163c143b68f15045d06c6004822103610bbe31086230d06140c3a942058116068c0708bbf2ae22f1407280e300420814177852717a50bbe010808b05de55045e881a301c22efc02a809302f255c45e2804301c6039410287330fc20e5c0218009080a138c3a986830c420ff23a9c6e70a850bbe04581a301c22efc02a809302f255c45e280430042038c07282050e661f845ec875317a613a4202839705dd1d4e5df85278086188c1fec77f178d08161028bd9089e0bbeaa08bd0840b55045e8820508922f4a102c6610c3e1b9c34141a3803200240568e090156116c5ea408b81c22efc0bc9571178a024c067801900122f7410280ad1c1202ac5ea845708b22f445ec85bb0dae022c41694a2811738245ea845917b211545e984e901161d4c402811d0a4e04f42a281a31ce62f02102cbdd07fa03845df8055012605e4ab88bc50086201c39987e10e622024010820517b20bbc2dd85b317a22f6c4df8f7517a62f542748fae85df1b5c04994a2840b201c0108fe917a22f2cab88bc50b76010c0708bbf00aa024c0bc87311dce0394071801305de454c109870f0d062f1c0e68eff17862f242bc8205219d201e228844d2b290ff634e80e501c615fc34142f7818e2f52049ceeb17ba201c5e882f70126033c00c800905a63e742d785c90ca619542ea8bdb01ca12845de854317b23f3c41f874517a61f5c3118e51178e0f6c1fe8bd49f3b0bdc13e8f8f803e086a775c2911dd62f32403c2f710020bdc0108291100e2f72775d56d05ed1d5e10d85d58b9e175217bcbc505022f24004801904fa563c5e28f8f17aa0a1c5e3828117920a345e6828f17ba022413e80cf0012119c5ec8f9d0eae3bac1b182d317820d941b886210a964ff417b94af17791d5e1478bdd08c22f4c2338bd91f1e2f541438bc7051a2f340678309062e2efc27490dd0eae1f847d7cfa5179d3e76147865917b93e3e1478bdd0012116c7c743fd87fa0a1c5e246e98dd24cc27cdc17f02f6561a7cac4a128093e460838bbc98fb111c2358bd318fa20941ca95449edf05d47b74f7587da3f4a06bc28f096a16ec06b4f27853202ac162846721e93c2e22382911e11215e00481068a532f441e88f0b0b762f1429488569e172f441c9844307a20ee43e887e910ad39c65e78bd10726110c022806107a23824004845f1ce22f741378bc1018a563c7c48f8d052e2f145e38bcd0b7605cca8a958a9ce3117c0048e558532563a2ffce090bfe552c5e845ff87a217fc42b8bd88bff0fcc1cc83d10a9e3824abd8479088e105c5ee861f1c8617fc27a8bc32a82174c73294aa904b38242358bd318fa110423845ff87e62f6c111951703d60f445e795190bfe2f34ab28e5c8bff153c704846b10aa1e4c3cb88250fde17fc23c85af137e31f271fc46500120a64a8b958e9a430a0405a81cd041e1db477387c71a422f6422291571c630164ab04d2188ca3f9c73183c70b8e2f4c5e7839123ca2f6a29ec5af0b6a2f6c1fd853c99630fe4066804e91a70a64793422d851608b23cac773076d0f76063804e87773f7c00b83bb17b6395400b8cb1179253041378bc1016a0e645e98059179e0e6c0108bd5086e31f422083dd17ae153c1ef847111a61f9c3f287dd102656347d2816f179a138c5df8fe7253650521eec26f178202d4ac492c91d0a2f0a1ddcfdf07322f3c1dd843718fa2f541f08b0c87773f7c0638c688413002413e82850363563c5e4416d843e08845e18e4d1791040e7739152801300241e8810317a2029c04c8f0a80130eec5ea800908822f4c0818bd102da2f5c0cec3f11cc505b61dd8bd5001211145ec8195179a064c5de81891782063c85c8e090a9e04343ca8f9480130eec5ea8e0902da34841ee8bc100122f340c8818d032a2ef485c8bd9033a06c45eb84b101fe38c43a241b182063e6c5e8419d9c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x16d43e88bdb076e12bc8078bd6812b2f243d7821b03ae077c5e18bc70446218a049c5790b55022e0138856810f03344694027804208ac5e88095177e039c0748027087e1144227844908862f745ec8bd317aa13e420a861f0d061b9c75a848107b9009e1e7808701ae2f74075811f17b2068c0718027178a08ac5e8808b177a010404980cf002605c410640d78026035c7438bc881af08ac5e88027178a16ec08f8bd9010e068c071808b177a024c77f83fd01ad021e0718027178a08ac5e8808b177a024c043817d17ba16ecace8bcd052e0a745e48bc71dfe3c143ba87d72aaa2f3a043c0e3004e2f141158bd101162ef406780870f5e2f2414c8293020a2f745e387430b76040a0bec0e301162ef404980cf054a0a7c5e68bc702fa1ca2071c027178a047c5ec822b17a2022c5de800909662f5c0718e090f5e068c5ea8bc90152156414c82930a762f745e385bb22a6467c17740e381162ef41fe80e283a73d5c11f82be81c708ac5e8808b177a12cc5eb80410126038c5ee80eb1e121f440138bc504562f4400981d281c708140138bc504562f440458bbd0082024c2dd80e31e121c3c7908eff04262f240e6955881c708ac5e88027178a16ec322811f17b202545df80190012015c02c891f178e2f4c22f84f901563eb4312925a804f047c5ec802705362f1c02b8093052a2f243d7808b177a01041508bcd02fa1ccc3f082ef0e621ec4054800901c62f041b3817d0a861b5419f42ef812a2efc1158bd109c613e48128bd281c7009c14d8bc700ae024c14a8bc90f5e022c5de804105422f340be87330fc202a408f8bd9012a2efc1158bd101c612cc5eb855d05ea396c5e984e32049038e013829517921ebc0458bbd05422f340be829b178e015c04980e2804f0bbc17b802717b90bde04a8bbf01d2039c00f8756804f02545df80e904562f4404580210026006400f821b280a170c5ed802720422f2217ac45f25ed0bbe08f8bd9003200245ea84590b99068e00c8009015a3824055845917a9047e08f8bc503460a840458bbd02fe08ac5e884b5012a2efc07480e70126033c1778f1f00ae01645e38bd30c4a0bd434142ef803e0bba0d1c11f178a007c0d187af17920a54177c6510b5e086a0d1cbcd034608ac5e880cf01162ef40bf84b5012a2efc07380931e3e03ac5ee82fd0d361b5c47d41a384562f44067808b177a3f3c3a287d70e7e047c5e2817f096a010404981a31e3e562c4bb41a3812a2efc07487af17920a54a6385af0ca1047e08f8bc904562f440d18bdd0b760bbc0458bbd02fe12d404980cf0ca2460478f42ef84562f440458bbd019e0a4c5e382ef1f9d068e08f8bc901162ef40bf822b17a212d404980cf0532068c0758f1e823f022c5de817f04562f4425a80410126033c00987af04de2f0408f8bdd01d608367798733021a1f5c5eb81d38fa6013208fc7af01162ef40bf822b17a212d404985bb1dfe035a075c05700b22f1c3118bd281c7033c78f40d7a082253c1df409581c62f3406b8bc901d608ac5e8914f00aa02545e2808b177a05dc06b8bc90f5e047c2d79175178608ac5e88093019e3c7c38784b304422f5c7428bda81c7035c0718bc881af035c5ee801900120a640d1958f01ae2f740458bbd02ee01541158bd10082024c21f846108ce116c3998bd317b22f543eb8397096a55dc1db411f979203ac1158bd101c62f348a78bc901c62f343d780d717ba022c5de817700aa08ac5e88093019e3c7c25a8fdd17b1038e07587af01ae2f7404a8bc501162ef40bb805504562f4402080930032002408f872b0e62213c2ff87dd0f6212d42598bc717b22f5c07180ab0c462f4c1cb840509c63eb429d86d50aba0cfc1b38bc0823f08ac5e8801900120bda075c7af01ae2f7404a8bc501162ef40bb822b17a2024c067800901520a9414f8bcd178e0c2c10685ff023e113c2718bd90cb6150a06bc0d717921ebc0e940d781d602a41158bd1012a2f142dd808b177a05dc067800905260a5c5e38bcd03a2566c18580d70966211c0e98bd917ae1db4704874f17aa473408f41d384562f44228808b177a05dc049805500821ccc3eb87311dce02545e285bb0e1e084c77f800d039a2f241dc8bc307a23932075c22b17a2114404a8bc50b76022c08b8bbd02ee01540208093019e00640048ba305a603ac24a86510e621ccc78f870f1dce1f5c25a84b71dfe084c5ec8bc9001a07340e98fa107721ddc5ea83db044d19461158bd101162ef40678019001202b470480ab17aa116422a8bd9107e2f4a04ac01f012a19443d791dd17911946328874105360a8414a8bc7179a17fc5e44741812a3e3a328c22b17a20064004843f08a2110c5ee8bd50546173606380aa812b55b404a411b8dda3eb204ac09517b6046c70487af17aa32c45e4411b812a2f6c2e4822b17a22f74228808b177a05dc02a8093019e3c7c2598bd70236475c5e442b59ce22f4a08dc08b177a16bc5e6809517b617245ee804104562f4422881770126015439887b110261d8c2e68809003e17fc5e3811b061208f411f865104562f44228808b177a05dc02a804101260cdc15a411b84562f440458bbd00aa05dc06780931e3e12cc5eb84b517b2010439887b10e561d3c3d9833d02362f041b2813d1f6d17fe1158bd101162ef402a8177019e024c78f84b317ae) (ReplayFast.packedGroup 6 0x5b45e3804b17ba38fc5e4808b17b6175c5e28221050216bc04880c717aa1ebc1378bc110aa05e41598bcd177a08fcab281d31a422f0a0e9c0391ec905b60258bdd1c7e2f240458bdb0bae2f1411082810b5e02443d7826f17823c14790879310aa05e45e68bbd02e2149c8d8409180962f7471f8bc908ca022c5ed951704de2f0400480ab04fa0a8c14f82a5178a2f1c5e6822103a202442d7820f012b3c843c98854812309bc5e0804b17ba0a945e68173053e2f1c02b8e3f1792022c5ed82a3178a0884021827d0f5e02545ea88550f1e204c2208bd307325502025c08b17b6545c01380910b5e16cc2d88bc517a202545ea8e09088e05b45e1803903ae3b6c012809b07220e640258bcf17a60f44aa3416d81162f6c04885b117a216cc5e285af02da026cabe821a82db022c5ed80910b5e16c45e8809517aa111c70485b3178a43ac5e3828b2a2e09bc5e0800900960f441f88bcf17ae153c23b8c7d0fda11743898f891792088cacc404b809642acaa44095818e1932048c09517aa02445e8845101162f6c5e783d707260ee43ea8ee702da2f1414780c701162f6c10891530442087c5e38bc917860a4c12c416d83a6247c0488bd108a2022c5ed809517aa2f3c1eb839307721f5c063804504de2f048758bc70516565c39987af17920a54874821b02da169c16041d38122022c3229517004e177c0e9803903ae00942c0869d0bb5074e322808b0122177c5e8845117b62f3c1eb839307721f44022826f17822f0c9b3816d0ed62f243d78223113e565c1428f0882db022c5ed809517aa54645e1809117a211445e783d707260ee43e78f15018e2f1cabf81cf052a0b0411f822c812b02445e8808b17b640845e4953701222f440458bdb20422f241ed8e0904de2f045e7811f0a521f445ec87e91ce2527c5e9409181162f6c048845708ba2f545e98095179205b41e28e4d179e10dc86393672a320f84585416d8122022c5ed845717aa02545e481d304de2f042318bd90a962e342b483f102da42ac5e241d394a611745e9845717aa022c5ed83c51c9a546421b90c726ce28ba04ac09108ba2f4c02c826f1782118c5ec817508ae2f542a58e09087e0a1404a889d218e11d204ac2a9013a02a40458bdb0442088c5e28bc3012a0f147d4409181162f6ca8b80270122074c5e4822104462f145e1803903ae00941ce94aa83a702440458bdb2a2e08241378bc1001203147c6958f1f122f1c14b8bc500ae07445e6804302da05cc1f78bd5042638247908f0a8123545c0048091178a074c5e480c51f11074e0488bc504de2f040e98bd92ada2f340b9836705362f542238bd5113e227477041d3aa2e08241378bc11002114c36b88550c9e1f6c3c74091aa2e08241378bc101222f640ba81d3179a0ad45e487af0456215215ac09117b2074c5e686d72a2e082400480c51f1a2f1c78287750f6e528a0e9c45301162f6ca8b826f17820024a438bc9052e563a048d517041209bc5e081d3012205cc0b78bcd20522efa0e9c08b17b6074c5e487af2ad2111c5ea829b87de0eea115c0432a2e009c3c9878f1e4240fc107916d17a6072c5e18399007200920e9d517041200240628f8d2b1e2f1c14b8bcd1e0a1dc4776876d0fba009c004829b03a61dbc115834083a70d94782876d1e2a074419b81d28537009c004838d067a08ae5df83091daa138c27c8bd3089a55ac202417984de2f0442a817881d70a0422183db0b6a55ec3f487d11e423faa045c0eb17ba022c5e883f302fb459c081c0170099022e0758bdd04562f24a60820517aa38241378bc101162ef40b88041088604145eb83fb02fa52b47428bcf17860f4c14d8f090fa2040c08f853d17890a6e02b8893178e08745e2820d8b9243aa0bec20517aa09bc5e08e4917a6022c5de8027001205f425a8bd9041a01545df8ea709f2557a106c26f1782022c5de820517aa38241158bc9298204145eb83fb088605c40208f090fa2083449b81031d0a2f1410e8bc2841b0814abb8bd482fb09bc5e0808b177a08145ea8e0904562f24a60844302e205f4abb953e82fb08ac5e494c101162ef41028bd5088609bc5e081711c12001cabb8794820b110c0b8810d07b212cc0be80072a7d03ae1158bc9298208145ea8e0904de2f040458bbd02e20104223820d17a203ac5eb810d2a9612cca0840eb97a208145ea8105178a3bfc075417d821a0f640be420d87e638c41f9820d040a2f54704844701162ef4020822b179253041378bc102e20fcc2a584752ac208148638bd484eb0fcc2e590ab079908aea8b827504562f7213ac20517aa09bc5e080091c7e077c5e88e4917a508aea9b8bcf040a2f541378bc107e62f442948e49056a2f62106c3bb17b108161fc83dc83bf118472a41a384de2f04013854b1eda2f620bec17109661e5208fc44307a609d2082c3fb0886475c027804d02062f2404d80150faa0a1410d88090b5e192a075cbd120422f6c0758bc52aa216ec5e1916d1e421e4c8d483651e8e2f2a075d02117b60fec07587930fa2040e221804f009a026c5e7801507a60e4c10d85af077103ae1378bc110aa2002071c26f1782110c2338bd92aee152cabd40d797a202745e280d7178646845ee902117b6176402740d785020114704843f013a55445ee846108ce2f4c5ec8059072e55dc7cd89531e12)) (q (ReplayFast.packedGroup 6 0x134c9218ecc92a7144490d494f83720e3a3b5c6fd0ed524de79a91b491a7393c22c80990a811ed60c487b4913b43ac18d4893a4124b543bd4863842e07a242bc68f066e3d4c8bf8eae90ab136c253485189b6039608380d901ca129a427d1230d41211e28481191d9d20fe2bb930e907b190c82d41b188b606c2416c19f1c3a3cfca0548298c064492412d2a11086518c42042dd8b32441c16e482388b61242405c0650a1e38ac12b48098ca640c4317863d0f15201e3168627100b0a7c330437982be0de40e2480180ae3c920e3c0c9038d1fb611d81e885bb0b2c16e47e18a1a4b323edd2bf213d1f5617e82ff054200223e9c4db1cfd1dae3b586f28f970d243b5932e812718e404947b783ea1e5a186c33306191ece37e832529d11ec62218472874f00b41d387cb00cd1e5e41e86cb10361e8c3cb47af8c6a07dc40b879b0f2f53dc2cc45718ae2199488a86288f2b083c33e94a08f1f440c836478990d63aba3c0c4c523691dfe19b86dc8eef05ac0b1832928651dd63ba82a5032a1bb43bb877f065a119c1a184f704561c0c7ee869d20461a0c17080c5071d1dfe15281950dda1ddc23383630256150a3bbc167298646423bac6ed032a0a942338e5d217a0174a618ff48ee7043c85f46758ae61a4433a4771881a426a3b7c6990a621974377476d8bd21a2478c476b8dfa0e241c3944b0de1090e03182431b051d5e80683c68eab1c0c89f4753889e152425783b729ea135a3a8c4550829149622585490a491d0e22590c28e83029c870473f82ce00ec0b24729807e00f40b4466b906e19ac2cb470f864e08dca8392332525194631e927a8c9f036c09a464d9812107c68b464b81b6060c09a4601817a00ec03f45ffa01a0f2a2fac515101517be282851521ca13b22efd32d167117665ad8b9281c7038c2ec85f50bde2e522ecd3c9172d172e31d91988b87008c11e829f23c1169e2c3820e8b030c5c27b453d80720132294c63d046e0c9c13c4527902e1e6c89a8598896f07d41658f1888eb0d249c7444da556429c1a180e121d60c0a186c229061910fe0cf9146880b0cbc0b241138d4e044c38c884a879f0f3c5ae430b9b5a362c1858cce87fb4b648dc831a879f199c5bc43bf8042005c07c43bd80c20a8c95643bb80c2117c86b43b981e228021cec48108790e3659c863316f90d065bc935717090cfe0c194de867b063c9c542f7831e3b5217ac32d02d50bce16790b685df19e434082fc856f4fd43144133865a0c9409942b58afe15e430542b38d2e0a6e69982fc852709443c482d8845b0b3c116426f8c8216aa12dc49720ed08b6194822c84b318e47fd422da0e24f4ca0f934c845706542a042118c7a08dc316420f881a40020efc0c100f9073603b843a839719fc33b82fa830311140c0881283630a9486d41a381b652320bcc32d071505b62748b2a81d702dc80240e3963a432c59340d78cc211843164095817e096c86940918812022e31d90308097157417a40278ab2393a004c1e10435001e06b85af000e00240e58bc88013001c06b85af01222f440258bdd01162f6ca8b8027001202545ea845b01562f3c151829f07ae2f145e3901904422f5c4148f90812b001c06b85af01222f440258bdd01162f6ca8b800908860f6c04a82a3015611840718bd30fd20e5ca8a400781ae16bc0488bd100962f740458bdb2a2e009c06280c717922f5422183db01d62f14003822317862f2c01c81d705c600942ea8391073e2f3c1dc8bd30fa23fba003c0eb178a022c5ed80c51792031c5ea809117a20f6c221826f1782001c5de81a32af61fb4389885505e5001e0458bdb018a2f240638bd501222f441ed844301ae16bc003957b0fd21f4408f8bce800f035c0258bdd018e2f540628bc9015a02742d7809117a2022c5ed826f178200245d185450a962f6400382831e462f32003c17107b6110c022816d0f9a204c00383b882db05c41ed84430f1e1f9441182b7056611cc30081ab0c6e50d43b983bc81d702445e8808b17b6031c5ea83db088603145e480ad013a026c06b85af2a2e09bc5e081b1050205e407540d781222f440458bdb2a2e09bc5e0816d178a16d406b809b013a02b406280c703622f245ea80eb0502110c1ed817983463f8c4a940d781222f440458bdb02da2f142da804b17ba545c1378bc1001202540bc8bc8812b2f14048804b17ba022c5ed95170012088404a80ab08b6035c5ea409581162f6c110809117a216d40258bdd04de2f0414f82a5178e2f3404a8f04839702445e8804b17ba022c5ed951704de2f040048179810e0a640ef8bd501562f4c704844307b6119c1cb8bd90772152c3e887e9259d05b60258bdd04de2f0415190eb27ea3b6cacb8bc7002a2f0c023805701222f44022808b17b602b406280c717922f5413f82410446110c719409181162f6c0258bdd1c7e2f2404881791786088c1378bc103961fb43898855179a05b42329565079905e60b6808b17b6012c5ee8e3f1792024404d846504de2f0476d8bc50442072c3f6871310aa05e45e68bbd2b260f320e5c16d01162f6c0258bdd1c7e2f2404880c717aa1ebc108954082db022c5ed804b17ba38fc5e48091018e2f543d79517004e16bc2eb8bc5050208840b687930f2e3c843f7820f039607345e18039004a08461cc8bcf17a608261f0949e82db) (q (ReplayFast.packedGroup 6 0x11ce329913c86eb14b437d856a85d71b0c55b428da85e05aa106c6c11c6906be0c181510381037e07c80df09490606222901d084e02cc39387ef03020f4c2394181841a326480e87270fde1c9438987230ed21c74059842700a60a346bf82eb0302368c7a480c518f2402c68d8175028a3dcc0d74181851a35fc021820d1932407438e80b300a60a040c08de305ce36fa175c043088a026c054827d1cfa060466a8de3177a0a5c1528d8d1b46380c71583d11f763ea46ab428d841a32641758dbe841b407439387ef0e3a02cc213844500a601040bf904110260a346bf83751c96368c142827f1c0608346c64e4b884e02cc80e87270fde410438e817f00a61114020881304fa03147258d1b0a9628fc2384e4b9c9636fa1bac4451c020f84239428d84fa0a341408de31b4611141ba8d1b0a9611c41e89536a08312d4820519f8c7a417c11b82110c5619fc73d8086819303249105199a7f6041a8c8c0ed2365376e6df8d750b76376a8c7c63322a546066718d4b0a96351a8bec63d0c5145e631e86d2a2ef190473a51758d823cf28b7d23513053e761998f9ca2db0ca48d3516789c610528abc6411c71454e3609458a29f131449b513f865e01ec321827aa26b0cbc3209268a2671bec9bf51238b9619f483a5115899a41b2883c1b927e1174634085d1220708ec1904fdf859e41f23e5c4991c3517961928349268e1f2a15ac699056a194c89e8fdf0bc94396a24876aa1c3189c316829f21cd411e31f91bc981f1b4421e45fb987e051468641fb83f64f1c58f85fb149907ee59381fb14a909061208c0e9bf70f5c6fd4f6f9bea38041e98e0e84eb09d429e4f078e3e40725fac05300b22fd2691c4f508be4f2a650c2f3193b0ff476a4c9b82324e9a554caa9055a2c0a0b6c41902d919363268d22992f0ab45534c8380ae014c02c8c2898bb38642544451808a11447834be7816e3dba3a6c6fb0cbd1746250849f0049173e64b8c9d17ce320c62e8ca10e9a326a13ac039008e026c76d81d704ea17242e794aa84eb411c13a85d0a08f00e4023809b1db6075c82382068ba300e4023809b1db6075c2e894aaa1bb190c1ce50db95f64f145804477888e11da86bc039040d434e3048258a19715bc0c48566a19315e4792880683631bec8fb856b0362159a863c1f5255e19d2862c21108c2414a861c03d040d26562858994a15742ac57450b989aa13244b450af899a444a776c98707722b6c5808eed174142b656a8afb232a2e62855cb2716523a8455b4adf8d7e1b0c56f507b97122d9c28c8b98a0ef2ba44e781a5163141a631e8587046a18a282fc327046e3c02782cf0513b214345a050478c0a4322104c0b9041141061f29035203940fe02f922c9cfb015473e502987a211ca812c3f30799408e0c683152a752e2e04c80a709212d7e5af8b8aa043440c35050178692403e192831aa00b3db41814b0b83e2287a4e6cb0b0a1e27327fbcde1292235e278fc6111e3d2c6e066849092bf255c58d84c712bd309e02b8053184d3fd637e834902f13ce679c822696974bfc0a74b1392ae25ac58984d116c52c9633d867f0bb92ae655c8b4b0c6e2a8255cc6350c662a12541c6350c662a0a514cab9164a28a47f7c1f5231217b497d4feb83d63cb27f1c32f14013f4634d852d23ed3f3e24e80f89f97129433e930e9f6f045c7bc4faf846a161c0f44f9d8d1a14547574ec981e23b227cdc1cf10013e560c781369d4b3a948374ec9a8a23b223a3c1a101e23adc3a384d102293c46a0b90069d8b3b1475b4efda2563bf47884f9186de3d843dd866922f93e3e37988110a22510a657c65320610c363d3830c981332bc604813f17f117c634485f10d453e2e19b8f3e9ef720343dd81ab1ef63aca7c4cd491b3208746ba4f7d84463d4a186c6cf0ca6457418694ee9ef74d942a94f79a8d20daa7bac9c101e225427abc46108293d3e15283629e7f0dac79f8f329e8f07d48804f35958218cc56a4f258cae40c2791c11927563ada78fc0e31bb13c5628481490eba1d6474d8ea323bd32a665481c10ad53a7675b819f1d393c2e1b587bb0f7a1e6c422905e9e1303c47764abd957a14344d843b98772261a782c50b0a1e27ca77fc67f0fa93bb60cf93909dd7406421e4ee78c4a1a0a144c28d0512359a770c97912a206944984eb9971e47b45004e7f83d648ba739c13f281539c619b88609cab045c83d4e51892e147c25c4e4f8d16125c28986a1275a12e2724c68b162120265ad8b86889b15fc40441b1819606c2169c2d30899041605b81049c831a3c9614e3f864e534a71ec32d265138c62fb93329c57111c9d74e09865a491a6c5c63f087934862869046999f11248c745fd883217f2411c0cd10452606381898087cb110c1f243cf8a8a0f3a658c4631ef131f602d8f8a97bb15fca6c4bdb895e522a5e5c13f28fd2db636a8b6c8edf00745e546018df61dba0aec15d0c012f661fb94548c9705443254bd780a652c209dc18b02752f5622f942097a70ca4a164bd185a64ff241cc68910712f3e31a9226979b18d49284bcb80224d725e4c53725812f1e16892f493c71c0c4f14bc58c4e18b4232922a978702f48e8433d89f20cf25e0c03f1d712efe05891aa977b063485e4ba3821a3d3a5aec3d72a992cae33c91fa963b19dc33f85fe933303dc07a91ee92ef) (ReplayFast.packedGroup 6 0xd3c3b543a7874e11cc20e8419186d11ce6d8842718710dce1b9878d271e196c055444d851e05741a79276874f30ec6e3841f1b650ad6147832d0952127424c916902d90a361638b7a82bb0a3c19686fd0da618ec0ae418194521bca0b6c28d02d1057614784e503021bf49a78489027a13843928ae30cf21a0424c849b137605740b680e30c160f2c7078e011bea382c62b8419072602cc1d3416d9396113415a415d8e4a138407b80f5051e1bf4244815702ba020404c809d020e1d5c29d8473161e038c3058e0f193e38047058cdd02da38520c0c69b0302126457141818dea03d4076823f09ca1224147832d0dfa1b4c3188ae30cfa126c251872517ba236c0c094c3282a13dc37941818dfa06e40c0865d8de64d1437841818dfa0dcca24818108c61bb49e78f1e83031bbc98e865d0301236e46d88e124710606071860b1bea383c62b81811c292f76147832d0dfa1b4c0ae826b16f70d3c0bc4ae389ca4d42514d05d28291bd69a784e5851e28a434d832d0dfa1b4c0de84e501ea03dc5bd86f50a662b8c76a84a3298642442b74ae38dea14cc87e8fc1065a1bf436981bd0d0642dc1a78ae296f714b43d9861920b92b8ea6182c71e5d1bd60de921d23ee4244a0a94c289cb43f419686fd0da6511c37a853109c91bd63778b7b0cb21bd2272c53309c928a614786fd065a28a436948f98a6214cc1a888f8945343f41a790f51e5e14c429982ba8b9b0ca4167835906ba4ee49d1428f851e173437c889ba2b60ca46d145cd851e28a458f8ae9164e257453d8cd50b9a2c645ee85050a162c545568b0c8b9b0b5c37d85cd0cce523c44d8b10955b103487b4a29851e0ca468d489b962a2c342668507209520e607684328e9b0b3c1ac93171a6654ca2e6c49927850a3e57485cd163e0a3c37c8ab712ba2c640d5874d2a5a29ec0fb8f2d0f361eec3bd8a268e9b1a4c37c82d71a262c34588850b098e20ac7bd45cd851e136c37c874d0a6214cc46c91390dd6173464a474d89b6236424246eb86be1d32242c69303624ad21c8c5051d210a3e0fd828f0e4a0e4425580ed156e444c593445183564a12219d0a3256e44fa1c8c28f09c10c2e197883885e33ecc139428f83f61bec44d9517051e10cc29980f522ba0bc415193d085e310cc44d9517051e1854296853301ea3b54083853111f20c1c17c8dad0f160bc41858aac85e3415c6868367057e3672147c1fb086614cc298852d06be23e405590570dda226c07a8ed501ee1bec30a828f0cfa128c2b7848501824f2ca6b947d0c590a3e299853106be02ac05690570a5a23e437686eb1daa041ca5e8cc705d60bc41708b2527ee34346bc8c911bc23f9c1c88171051e52442288dc2914b1304252489b886614cc8dd84a922d21dda272d33f0952415ca19816488671bec94e8433065e18540fd830704063534272889b1149139637d869b0dde0d7c0d884c109ca40648a544e586661bec300845b01c615b40cc8f98886744ec0fd86fb0c2a0c1c6ee86d3086618c41998b1f05ae4cfc34d835f0dde1bd40d8860108c2116c2608a2920ba37342b68f3b033213948a38ae29f332ba48a38b268deb452c82b8f99015510ce04f80a5014e06340c38b7b229610cca6b42d38dea1a6c95590f505a614cc09a4f7386921bf499793810de1392e37e89811c6a15bc29894c49c8f06fc2b747238dfa025405f9017058219ec3914e35930232542998fa08deb14b437a4e2ba93a4ddc9534e0399aa20f46894df3833e0dba6f1c7b7144d368e1ac93150c361e326c6cfc120a535fe28989369a3708dc98a4d138c662c3266ac63514f532662969074992b1bec9e64c79833e03c48c34bdd85ae4e5a587cc951bda37cc6f38d13161d2dee05394b922952d2e3218e76962f01ec8519197281e3bdc0b44b1386d208a4154912696130b5c79d4ae78c8649ea572c57f28812b86196909c9073190c03d82788b2b1a241658f190b2a20e24a7c65316450d4e3b5835321ca0aec4a749cba9ca2f74721844c937719e49e58d231ffd256e32c92b492b308dc975821092ab18941904083810600f404942bda82e0af216bc6bf05ae2ca24a5c94b062e52824a5c63b081a083c315857f1fb91c4e83a92370cfa1c4a495c4670a811c763c6861b063d1c4e206820f20361402363c52d0cfa19dc27e861f0f650b5e389849905ae12a2175cfc10d050b5e3898b7b16261a4c37c80ed0e3a0bac36386c518f2130464c82d7007e00ec049912f0a5229ec495895513762b945738ae100ca06844a549558d8e19b436282db0f363dec4e58b17161201940cf894b83ee2d2a495c6c70d8a24aa16bc71316f63264175869309320b5c34180f90262140c3128359064524ae4a5892b12b625544ac806503ee06945a542d785ae03e264cc713267a0baa63cd0990e252c4e34984db16252dee38982eb16f62eee29686fb253d2dee5bd8712962714b487f81b10f65257e32994728f6714b485a472386b6196c378471d8e3a1c8c29687128e471b0458a871d05d614d43d983050e451ece1a495110bca1ecc99c867b21b208e480b472385d60d2439186fd09c21c945dd895f0c72182c723914292bf0bac19286fd0da51c964af8b128e470bac1a487230dfa1a648a147238bce449417583250dfa038c31c86d28e3b0bac37a87138d822c5237ac6f5265d)))) (q (q (ReplayFast.packedGroup 6 0x1e3e21985f71492266c51d895f098a1a2c2fb86a51082387ca708a570dba0ccc3c78a1d255645b408b87fb14891e3e262868b0d4a2104421878f0b16518a4afc4330bee1a74524893b098a1a2c34f951721b638740d5884b102242345228499210e03b44cc8683059244424a7c681105b418c9fb480ba66e4ef45b044bb892e12ea219c69f08665322276c637101510ce416843329c22e6225dc5091e4510ce4168b67097610cc34f81fb12fe27ec9078b7d0a12125c28f911510861fe4276811702324aac56a482d96ce25fc34e84bb13f610cc57d8e1d033e21343e0836b0666451425d8b6708661a7c0fd89fb15f625fc5cc882d15aa0b3c26684d9241e2df42848afb149a41b412d8327153e0afc10181f126f917862848c9a897b1a7424a867d0d02178418183af01f612f2430cf2d21523d4a25dc69f097653220d8c6fb036112eea8b843309761bac30090570d3e07ec26c893689772d9c345869d08661a7c2f38b9903f612ec4bf84cd1c3a21043f884d9130214447108645241e2df472883af22c112ee526869f17321a2c34e897f099a38744208e1f0fe2253c5be84970a3e218485684bb06660b3c07d9532929f25fc70e884d0f8213345cc894f22da0ccc4a98860929f2bec5cc8ad51efa1e3a49bc6fb192a15ac2998e24886710cc5c448db859e0ca498b8359106b34cc1814749842e1782219ca4d29961d242f38b670d16131441a878115aa210c420884b0d860b2c887879b0fe2204416c80ed264607ac1118a9f08662bec4bf88db20f6421c5be8497274a423246dcb4b1cee2d24318943488670cbc3c0884d0f82210470f8ad50d861314345877f1ec20da42198b9903320ccc5a494350c6232bca72825d22aa059241ac2cf065220d498b946d17320ccc8214835822e04ac3fd8b7c8ee303d462e4749971227ec2868771106a3d7c955811712fe134c07881a102921d243ae4835a9961a743b882cf106a0d0c14d92aa906b27ec5268afb034a25fc0e284d301e2319c7c888350446338a3b8cb8913f62b541658b670d161dc2423c34d0155209628c84c51c411fde4088ecc8ee351344bf4723864e51722b8c3330ae10b1e4d1850f14e90ad616382b513911c767d88a268def01ec0b346f58e0606f40bc4595845215c2272ccd5163d11d632a86570155117632a916308ba40c2239c2771cca430a226ce1b0c9e12a21b9c0f11d890d4e2628d7e85bb1254a4d428f8ae61a24412428d8fee13c20a8c28d06a61a4c0a888d9163e273c4ae828f01e20c141a78ba9224a17943b585e7156e0cac53d81f705ba15cc4a74353851a05441a989cf0a1a142458c8b150a5a43d21a9cb1f051e05445938353139d0a3e1468cd506560a3a1a9c95d11fe0c362668b10851f0a3437e86310da50a36186828d02a20b5c14786f911ae179c1a98b1f1632273c701850d1bc50d4e146828f11ae0c3434986f90c1e0b3c1ac929f22ba14cc2e4885106050a3e186828d02a20a3c0e28b1f139e2c9c83b8b1912ba134c1a98cd512be038c3058d2a851f0544186828d0df60dcc1478b1f1c062c9c4ae8b11162a03c4266850924710dce37d8bc90a5a32a2186cae9051a054416b830d156e2c7c58c895d139e143476482cb01e22c54754849921161dc4689430d851a0c340a8837311b22adc4ae89cf162a12140cf80f10232144478a430d964e2c7c1468151061a273c83b8b1916221434262844c861b054416b837311b22adc58f8b270cce273c5888b15092e11cc3188d131f9211d41658cd50d461654421830d164506c60d886ee88eb179c071860104c911ce28488471e7a144407192610d3206c2226c2d7238224dc68985110a26537458a43738df6126484591850a5a49e2163c5090a1e2c1a146cae9051a2c7c16386f91c06136c0a884c105ae0a3c83b8e2b16310b1e16384e086a72c642868b2703f62c22163c28f163e0a3426082d70df62c9c3338e03209614242878b15161a126464c42b58a0e2712147c151139d0a3626081510d360a3426d8b1f15d2273c37c8ab716322574513850d1e8e3dea146c4c103f62c7c55b8b270d4e210c3cd9189144d099632991e1078e539212ec6990ca61bda0aec09d014e07020a8c28f02ba1bf4a47828f02ba09740a88ff50692544419686fd0da6426472584ab01ee0b1ca6181230d363dca0a8d09906921bf40de81b9036609940a892a51766543c33d903f0de1099625386791ee50976147815d06920cb437e86d304ba11d43c6927709b609947fa818105320b0438e809902564e8a0c0cff5069254440c094c304d7048c15d4265837206cc72d903f0256543a12ec28f02ba0d24a88832d0dfa1b4c12e826b04ca05ac07a80f709463f0434d83492a221bf499786f10d06194c30c8fe7173d09ae13287231fe909760ae828f065a1bf4369826b1fea097498a426b851e09960de84e083030d2413582651fea054ca87415d851e057475d815d051e060426d837322d2530c146833d203210da146d0f5051d06060ae828f1d760a3c0ae82b5065a113487c80f701ea1a4c37e86d309b6128c14694c308e60e241a8941503020cf4376853506a6439c7e0862e83031a4c37e92b50c320602239c28f060a0572146c2b5089a03dc147832d0dfa0a34369444d82ba0a3c75d8373889a0a3c0ae8693036606e4196952306e6) (ReplayFast.packedGroup 6 0x318626d8e2297e32fc46308006a1b718a43158585082904de09b818d031e1bca86cc63716a13eb66fa803b0a51317e5c4863316811c96392831c969b317c5a645c39f82170c01241c19f5a0702856d0fb215943562338806a1872b5431a8a64a16b18cc3654b4d969a18dc5514b878d7e1b045c35093a1263f9c82e50ad9f821e3a802c03b210117762bf90bb0f16177209cc49d02713dbe03c8024901320245534963a0ba258a792c6351539070686581c10add185e2c386168587505c1614e6d8afe3c94866862c9bf74a3421d46179f82185c02f896a9be304ac24f84130a0537b634090049bd742b45cb4de78b0a170e2e190229bcb026c04e86608c2f3f043108617014239b21e0cde71bca0f046f883d91bd5379e7b78dfb1bda0f6c6f343c187be0f546ff439987320f0440350ad8c662d42854d50104e5426e31d900116c6189a840c48120ef18ec21e504b8dfe1ae2820c9610c6625fa59ac50d16693d6e36086c315992dfe7ad8b7e847b08f47224e6d8b0a25ac7368660a047102c800501d88be18aa80dd43902cd405e9b684fe87070e0ca614a8395062a7c31b8b4896b7405c4a248098c6a2e5a2eccb5b0bb220242898b74a02f18d44bf4fdd8a262cca4abc40b1fc91c9669982f889a31c944ab84d09b8b3f742d985b51b893f766b785b11af5391606b862896c70a7c11e497b92d6391406b85851cd925ae314862b00c23f020e1c09b014a070a268c97b09a2130c4b5497b92f6132c5b143419fba0d02802c67f07453ffe7f390d525693fa62368b5086832d845c8851f06813f769ab939f0681123e065848e8ef31de41134fbb81ee421a40fc81f0d453ece7d6856893cf142c283850f13cd3ec65b484cd13053e8626a84c912cd3e6682b873e9efb3df42878507134d3df64d2850914fd3dce7b9850f0a0e26ca7b9cabb0a1226c24e8c68b079e142428389d08f671a6c3d94f6b93f604645be49d58a12141c4ea4f5fa16647bca024e73a83a39cc75b4f518902465a7a3cf4728c119ae3518843108a205c3354f4f9e0653fc7a3c1ff18b92dde368945e91c343ec47049f196ee14244f84e55a886395490b4f2f8d3214b43414f238c7e468ca6a4e9f833e3892748c2ad1519396e85180c9a27e03241854e518c263762727c4e11bb1392e027916922764e52723c0f701ea4182715c50d1e75344e08b921693a7344c4e94e25938206ac4f94e21876a370a096c3cb0736129200cc0190259368e3688da29c1f0cac8834477817211da705c68f1ca119ee2628e4e873f117c1cf4391898a0e42296c67b0a592fd63818e9e92b30c9c4ac4a758df629d2417c05517e90c6618b831885670c1415945f78d7e20ba1b6c50d06d912de2fb84b68beb14142fa4e0382f65262413c63f1ff5090e15482428a4b05d429240eb82ea03aa1cfc39f104d37d631e9502806701640194de38d864412092c63d024937869a3935a9b9b36e46e183d31ba9371e97c92ec8a5b1a042969184977f014c5df4db192e614144bc4d9d8a0a14344f44ae384323cea3b8d5170bce15ec5718771004935fe36686cf04e52b465b0850b165d275e4eb850f15a1346e31f90809a2714144ea4d0d8a1228aa4cbc9970a1e28ba66ec50f13f533565248cc7898a28ea64fd3bf1711326e01f84aa939749f44e54c9983260644379412f825e32642808681283d32660978502825b0c9c010801326b64d2c118812d0155297e2628a5e932b2654516850d13212d1e1e2853a93f327e42878b46960f2c1c139430d861a25724ddc9bb2115254e4a98a44992b32444ec850713d932462878509167114b62968c908adb3eb42b64c91a04647da59bd46710c9275e4f4850713ad2b462848b36957f2b442858abe98cf1a1c36d4c57aa823fa43774c37a8f63f9432c8414852b43ac14a4bdd8d36401487a4bc9857606fc195838a976700f401f816a973f03b462e4b5f8e0638da3eacf4b0ade121c77d40d9a6de411c33b867f0cfa1f5406c8107014a06445af429584360a541394b7b813602a424742198432179c12c4ae380262b8c2f3857b2a2e169433e867726150ade87582b696bf15f410d81ca961f06947a84b09831a3d3a583d2a904ed2b8e2f385ac94eb1a6c1b085330de5290e19b9282945318cca3742efa7fe290a004c2ef0011272e5af8b76939306cc1c449c5a8fa18aa4ddc4992135268e04c936a93331a7c270478f89321a0a2c8ce1928090d7e1af80aa8b170d541ab80aa897b126c252443384e6430c13b42dd8d0e141428a880e84331a7ca6484330f1e24dc2fb869f2a2e179c34e81fb1476086449d84cd09b20b7452b906d1332483c52242dd8e06180437590f50a66389472380aa843310cc34f81fb0f1e436c2fb8a3b12763874421879b1082133449b869f060e136416e8a1d0432266c90785910a12291210cc2cf09b228ec49d8e1d109a1f0442087f1099a1a7449b95170bce483c1948a45097a08644cc8a570c02162a4ccc8410fe2387c9908e510c8a0ebc8c185da897b1a74a8b85e729d60bfc25e89991a6605924afc51f232924de33393d68b17415c49b42dda21e0b742c544bd83320dac19984bd29e23dac253458b9e5a162ca32478f8d3e1e3ca6448ffa1ea119c5d443538a0a0d4a3c7c4330bee1e3c4058a49147624ec286868b0b2303c447f85912511)) (q (ReplayFast.packedGroup 6 0x3b40a8908711ca450c52f8a629317086431994e713421b0c4fc850f131527e6a73923515223cf24d0c9a1292a29a24c7c9f9026e285c3618219131e28e63198a1b9e7613049db81d4942b138c7214a0d845225ba335c66b0cca198c8794a07a9ce3df48ba8a7e93ab07dc87649a5a9ce26924e9d09913a50dce4fe89831f620dcc56b41d583aa198c33691b293a73ccc91a88430f5e3df23f6c5870fd9265e4f389d292970cbc58b422d8c7208b2431c58310c5246e28289d4873f19f41cf48db8b0a408a419c09717910a36284828c849b1b2412647e3869e2f72389c69b11b514be87e8e348633252c389422d815243220b2d33d045904de0b28ba906320a6447f8219026e0cb4297863d10661f8c0d9903d00be09e2419cba905321bf41a788ff21ea54749d4818f10663d240b1452f82ca0c645d482991dad0c660b28219026e0d3c37e8e3d175205e40d99517148104de04981370a5e197c48d899527be0c6479e868b1475246e0b2891b026d14be0b28ba9026e024c29793df29c63cd432981f505961db48a5491b865618f48f2805f002242a2297c165026e024c29792e327be246c4cb8663193e3cea4cbcf3d0d862b5248dcc5f21ea14444fd8977208114be48d91e486331b0c50e42d3846e38fc9144137812604dc54194e329ce284209bc165012604dc1698a4d01262a0c9718ad51bc607c454f42d3a1ea2ea434d8325214e0c64955413781262a0c16981371436265c3618f3d0d1628e209bc2d30126059434f86fd069e1a6c7e8852f026e183456a8a9f1ed607c465b42d382ca0d24169852f8ca644ca0b2c21902c9096e2978f3c82cb096c0b2826b29c6295a4ebd4e3146909ae3198b5284b705940498b9882cb09ac049816514ba096c8e989d71461096e1358165140e2b4c7188a4882cb024c5a48a150a1628341358f331096204442187f90f36096c195809315aa3adc91a80ed2082134ca3b8b7d211e0b740cc841b02ca045c8374a15940e024c5c4426b941a096c31e91590a52382402d807504d60d1c862867f1f82049c83e4a0d8126281c50a8a5b141a297631989d70cbd296e971923518be410426986871e6a513c4fd4a47846e37d47d68013002e421c507867f22aa41f250ad3df04b5283e10890c50829283691a94e31329281e9ee825a93af38c456049cda83e1502135c23712b2543c391846104d5167e31e823720a639ec23a8e4484b7024c4e6825b169a0864a7394e31429149ea738a8684b7273410c8093260e096c4eb8527140e2a047188a5d25564ecc08b859e8a4f024c12d8219260e149c9108a0c8a4f024c4eb8a8304324c1c79988431c6207d429380ed14ca12a433c832d04323ccc424877d068620d4105822493af096c10c89d7141d167e53f87fb14f9096e10c93071e66210c5238a8304b6281c71881f514ba149c1a190a701da1bd404a943684b70cb410c930714224c1c7998843102e542471881f50a4e167c07683a5210e23942548a7914ee296c340825a948f4c1c52389d7140d291e983863313f252544c549f98c66538a4ebca8329c527360498b990432024c35f86871e66210c3cd89cd153e27e454f869d04323ccc421879b0d0e1afc5418f3d132e275c99182c9145f15fc3c749cd84323ccc421879b0d0e1afc0498a9f139a27e65418a2f01263ccc421879b13f128be51793ff1e7a2afc9d98dc693f329340f882df01da50e4a1b49cd81262a7c10c8f3310861e6c34386bf139a2a0c90e8f3d09b2265c4eb81f1244527360498a9f04321a1c35f869f0c222a0c79e899713f227344eb81f1212635641da8b66941f26545074a2f948e28bc910c50b141d4876971882a854b0a941c5520986524c528fdc1f11a6d46d673c903e906b0b3c41a831c852b46d414a51f98c8a51aa8fbc637167146665608e7313b12a663608a989a47348c3134effa3320bf2769c0a91da5391e33e8e470951328633e8efe86fb004c07b816c86e30cb41b8837d298605ac07a8ca0a3df13848f6c4ab01ee4a1a431c2d110c547a69f38f6d05f1085610a8e44a3cb1c0c1a78ba911fe29d45e48a408ed70d3c34d876aa3bb1bf471b51d38a1648d28e8ca490a1628c28e6c637246942e63208e76861b42e418651c181e225028dec40d0b96201c8dcc45b086946d6875821505e146c63228ba4a35743ac9b9498f8a1e263a8d4ca5d0a1e2682507c6870d7e3ccc79e8843141e4b5c3198a06a34f131c9864a0f941e18dc5174abd9d0e53324dac9b51579441e8838a64992f325c52a484f8d16213a8d1c097014254920f4c1e90d05468602f805b012e0284a8641e983d238628c3c65328f5461601e807c9dd71b447748eea9f573ba47d58276a307335449e8a3d098e292a64bcc9716010a9e1ad8239054d458620480aaa2ab39ec09a513d8e524d8a520c65b0cb202aa515ca2b14812d1e34c913d0de2176c0ca8b46a20f18dc560465fa20e29321a8c6fd06a2197a8a5cb4f0c662e528a2c3ff1fc93cbe24c86c71e5d450e7ad8f3a83e707cc73446e3881a5284280867d0dc6172a88ac67d0c4d44463198ac0a21f06941a951078c6628c2882ca110c6e28c2515c5050a1628aa6ced0d9154d27c66ce89f09e4b3c945c44dcda8aa373287dc2a9254534261158d08838307042b350f78c5a189c32d90cca1cb1a6c17e8f6d0de5) (q (ReplayFast.packedGroup 6 0x2cde59b86da983f18e45af4bdd83d6024a27ac4f50a752f262bc8e448ed70cb43b54bbf89324b8498c4b6d963a16925a6c1d7056d0a6e167829b063926763bb84a892f7505c4bd493d927a292c52c899d234e28f25a3c327262d2cd643586dc962f42642608e5495af389ca194acf89a2358a50dd197281e11ac50d4abf8dfe484a557c65315c91c6e28c868f0d7e4a64822871a953307dc0fa8a1095233dc476e8edb05fa02940834a878d021292540cdfb091129fe5708a8294fb18d450840098d2e002417c4a798d7e4a6249ac1f703ea24d21dfc3bf1ec529de00f82d121c90ace167834305664aaa538c3bf284d29ae36686d1071d29a65b68eae94c723fc29d90f494bf14e42ec8489142e13442708e0c94bb103c9c649c9a7da4d5223ec63b081211f421a434d865a0d344e44a5b971e142c5a84a478816503a0b2c49902c928e635f942a945f0b3c82741df807a077a50dc3ff20e528662bf8de7263d26ee34d89ba942f2e3c7f48b2693cf0b3c1ac904e9237279c48d4a098d7e2ed40fb8aaa940f553c6ae49f98932405a4f7c63b20ea103437349eb859e0d0c85392ab0246049c9aa90eb0d3a15fc77f4997881a426a48dc99712362cd24f0c4091389275631a89d493bb190c134825a93af45a47d489d3818e10f221bce3b086d0df603a837c93a306dca4b49c780f243724dec2171ee126ee1ac9214936b12947e784aa93630ca431d92ef11d226b631d840b086923e63cd87a713211b9e86a86268dc7102c01245cb80f618ec185913f0466401c21e412f8dc60ca447c867d025d04a631d8499155a103483194a120ea04a47e085cb0dce4382371c63b06521b4c09586e2934f120c76543c38c7610248dc439987860e624d2c0f727410bae70c82ea9343478485d823b004924ae23a852e91f310349e9452f8c7642ec313823922c104be20685cb246e04bc49542b991f20ae429749958046492a4c9d3db068d23e60de90fd13021bd41ba8ff511f1264675b9369061d174609590710e7e1742474c8e917a5263e1fa84a49317080c09b4967881a26ea0f9c63503e5256660f85bb18951b1e84c84d90d8d25360f58596928314a42cb8079268123a611d8de08fdb194c2bf8b4686930f0c6f642d386920b4a3c8c7c31e511bbe8cd91f922510c66206821112b219f418c46c7881a18ec24c905d2942063c9af466b8cd6141428489f28cd72de428689ec8ae31264a7c452d846e15c2293c3ff2251096e049825b1692024c12d852d25c6086429389fb03aa03c44bf452d8126096c66e809304b60864293866b0d8e1a2c79e86c103aa03c48b78b7d0d3614b2363c21903aa03c44b3466b843248d44f089fd0d163cf436086c313d22eec4db453185aa1fb2293c6c70126096c10c89fb0a4e1a2c35188430f3619ac56a452784b6024c5b3437396d21a2c1b9435f908621343cd87a70f8239ca15ac6fb14ea1a6c52086ef22ba14c41af425b8432096c15a94e70f22149c52389a5150214340ea80ed210e25023c8c5270d8f024c3c8452784b60ad4293821929c61b1c361899514351b1e4da898b28ee0752293c25b056a276412d813701262bac2938c5f071a443c59745278d92096c10c80931e6a317c4748b2f034a1a2c3c084c5229e49344219021228e144428d85170eb607d419a91f1177e045c69042b5856a096c10c86c7129a291c293494d84b60ad4363821929c626444a6869b0a5a262c3618d0d1435262e7b98a1b0d822aea4a6c25b056a1b1c4eb4527a9ce149c34d852d128329f43458a068d8f024c3c8809313b208644a086a310861e6c36349418cce2d4a363cf350cd7515c82042b584323ccc425871904b604dc33582b50d8e291c4a694e713a613044a091c1033e04524a6d4e714d51b1e10c825b0d8e0ad610c8137134a539c52382b48cd7024c3358791948e2a0a335c25b0cd60864363cf33109a1f0442187a70f3604dc8cc8aaf24ba03c44a6466b8c6a086409b82b5148e26922cbd04f1d86456215acf33109a1f04421879b137a26c47a9940b1d4238c479680b50f21096e12d82b50b2e142c287869b0432291c33594e7135119ae2968c948b2f18cc10c866b056a024c1d2815103aa03b4472908729ce538c12d8a47135e165c36381a5152e0d4c50446c795162a4c34591748b2f04dc53842c78186290215ac25b0c66086415a850f0a0e539c1639141059e291c4d389ad0d3a28ba163c21929ce141c287850b074a291c4d389a9241e0b1a15ac25b043218cc52381d501da421ca739235153227e2147c0f1215d096e31994e304b60a3c2878507132a1a6c2968992851f18cc10c81d501da0ad4361828e856b08640ea80ed210e538c50d86c114310a3e9938f3a84b70864319898f1c5e538c363825b0a1e141c4c5828f056a165c4f789eb1d420cdc114883b0c8a53ba4c6c57f2809165e31994e31316143c31e82190126426426086a71086210440b8e1f0b2e267c2cacea1066e165215ac50f074a0ad44ee89e728ee497215ac2cb131a0ad44e8919111c9263624c9099210e442c26080ed28f2271a4c5c50f1319096e31994e3043248d40ea80ed210e2b3c12d46c78c66538c4c5452d8d8e14b43c7498b8c66086404994e71c5e262c4d086c3051e28e4285850f1efa26a47978f0c93430864a738633012646a433581d5074a) (ReplayFast.packedGroup 6 0x17967558eb68b2b08649f081eb261d0d362bc920b064e0c6411b90530422255c6f093411f9a41f473d8e1b13190cc616b8b270b12054410c8b291e66210470f833116320d346338ec70c8a144489184e5962a147c588434d85ae16240a88b2716520864a738a7b06664f745178b4686630b5c2c48151164e2ca410c8f331082387ca738a7b06620ccc517859486630b5c5938c671d8e1914288851522462c5216bc76d1632257416b8ae90356272216bc5e512ba1c0416b89cf291e0d3455b42d78ca22574078876d163214341988b1f05ae29ec27292c68bcb1db458c8b0d06622c7c2f28b290c020b5c5148865162d27262f28b290eda2c643008b2306d526c6078895c8c030ccc4e48ab7145e0b3c2f282b315d225745dd8b1106622c7c51381f51652236453d8203057e0ab430089cf065245b4091831b162a08a428f8e2d1a822c347c289b097770b3c8b9946d139e1806078819f0c010cc6198895c968f2ba419b8ab694ff1a546f643318bca2ca41a68ab714fe2c641598ae906620ccc7598b238f72387c58bc6dd16210cc61a68ab706621a5c7068697059e0bf490a8ded21d6382253fcabf06630cc453f4601944e29ec30081f1257129fe2f2830515d225745138b2914fe29ec15681f110c22adc58b83291ec6273a58bca7f162e2c6431c9268962f0c1457485e51652289c53d82ad03e2218455b82cf1646257434b8545035618043dd87b90f36387c16f80ed01e2273c194938523562c547ce883494ff25741828ae90d2e17945948b110eda2c640d5894b156e0c9c7be83331d6645fc36e460386d645fc86f45e593922adc349815106b20b3c2f28ae914fe29d45dd8c0310a2180c1818d2121d6007c1fe45e58d260c142f24a7f92ba2c644e48ab714fe03c42e689ce94ff272455b8151144e29fc0d582df0f421e6c3af87bb1dba40145a38d13139d29fe0f889e714f527264ae834d8eda2c6458b8a7b069a273c28681a101e2514c75b8b150f4212643af9301029e045c03294a116190d3658b8a7b05961db458c88d9069a2ca451393230f361eec3b5934315d11dae182876a869b2c5c53d82cb0eda2c647e88ae90e020c1475d832d09822c441a68a7f0e36142c78e8b0c869b0c145888701069a1b5446c88291c8e289c99187991c3e1b741998639042a272258bc76d16322c5c7fa90051652455c3808fe8a00b1be48ab4ff58eda2c640a88b290ca23fa65748fd18356252c5884b178eda2c644e781a101e2514c75b8b150f421d7c4088b1702a22ca49c8865115d12c5e24c89cf0c8249ec58b8ae8929751c43bf476d8d2e1c7660184db1d9514b60a88b29163e1a1c10c86a3108614b459185730eda1c74586452d82a2086459486870d46210c58f8f6b14f623642bf852d161a01ec7e881eb27c2178c55b80ed145e431482f90892145165655b8e31144d14b658f815116523dac53d863d04321a1c35188411c3e210c38e8595156e14b45174595963e0b5c0a8863d165216545148ae927ba2c6238ec6330e391db658f815116523dac53d82191fa207ac9f0876d0bc62adc16480ed209e0d544a54fd180f605445948687163e14a455b84b7144d3f3e1928f7c9f6307ac09b4faf81e20684a294fad90863e0e0f591009efb0b3c8d588349ee70ccc5174f71932a283a7b5c219260d3d8e07892b91be53d2610c92349bcf379c57d43bd877a479c2554935926a25fa375ca97055a2912300cedd144d0ef625586791806459424d84990d0219f426e931f0eae176c1de9165263e071492b843d082a18b4300832f06521e2a300ce270da50ef633c8c030d02071424e84990d9a1b4435b816902da060c30d82e507f90cc6301825884c7180453a86eb0155057e26c86fb094a12042b784ab1e3a420434085672196401481c815f066202f413682631c320e7c1de8fae9e6b1f043d187ad1ce53cbe0ff81fd00493ca634b83069e2f289450f833714b129be15194c705c61752510c6cd0879281654d81ab140a28840f88a6e9e1b1bfc0cc82050add3a7e4d581a11535389671281a11d3e2bd267dc6cf0d9a0afc7a68f8d04f12dfe02d80610871272e5bf89cb16d133e6262928e991b41f433f8210845b3f9411690cc9917045c89e46ef8e063f1215bc84310821fe470f86ee842b43ac10a82b68f630f4c3d84bff862a42da227c73b0f9a12d4227953d23892dfe4e58b7e927f33e45ff893e9913061c0c4927697ff0ab44a24be197fe322c6468be123b632225ffc10d17fd33e6156895098af403462b4cf7898e28ea5ffccfb17fe33dc8ed8cf8925b24b44b2426984d20afa77fca3b1d233a445774edd8ef629ea76bc0a91f053b2e027820501862bda761c3a1082938fe02780c729090a5e14b878c98d30f341e5809d18d138ee34b904a9c6b0efc1e54e278d9e447c0b4818313853836367829a9c130b3c69993088cc3116c3304dfb9e2e0b7a4bac3fb0949251e4ba89469beb35bc2278d7683a3086441d4043808607426f6c6030d6d379e52682ad153d14fe2be8cdd22150e6630289bf073255045d2428788be14fa0e8c1d1050e20026e3ce470b49357626e8eba9a4350349fa878c9a1b43aca06831a8afb19042be81fd0b55337633e923d1c3132de37c952c88fb120426c921f219611f42a14c9f937e533c21a4c4b81f60bf255fc697157d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x306405f957b1ad1000600080bb1831100e02480c72af635ca000c00102fb030c677400180a6031c6b98d77088a06640be87c301d600042b48d71083a100a2b4c0c71cc626fc1f883f30ad235e472c8219122505f602480c71ae602b43f28471084e35b2024c0c71ae601246ba83df1ad905c66398a091ae101260638d73009235e41f08d6c8093289c1e8817d1af6031c6b98447144e0f44056809d0132398c6b68d71078e016420c8021002e012406280bb020e33bc6b48c19190a284c142804102e23c4a513c0c71ae635bc1e98d6c942744ac7428d2e941304f40a08cbb01b6472a4f7c6231acd27ae65d89db9a6632124e7c6f9291d27260b4822924dd26c60958fde90730b2c3539113231a20e442649ad843246b237bc19911f10dee10182bf1a8506e67128ee081930cbc1bd8fa701920cbc0dc837ba1461bdc06d80932a0a291c79741b98c820dec0dc81b3224e08cca078ef9232d0d36919834c932306943e0876106de43ec929495da82e2c1a41cc1eb0f8220e24a3c94701da3adc3cc879b1e361eec5898fda928f01ec19790a302d206647db493d83322642495c33700f624ac3dd879b0f4e3adc932830e9257502c7a9819905521bdc89f81171cfd21669359196906b144c282885922361ff40cc939c901f08a48a284f08f6b1e6c3fc91de8e4b137c24246e7802a400a2e8d06126dd15b62718538889b13a470143c5837202aa0dfc6e709f901ae03586390af216ac853823b27be1132035c1bf27be080c09b806b064a429c11d82cf1a1a08e4a1192ab06863c7437e83c50606464c33b856d0026036c62e456d93de15b409a8f37095115b68318025134219844d643c59a664aaa0dfc325214e08ec167806b1a1a4f7c1a182b30ada3f3c33b869b037e1b4c3aa837707020f149d985390bb217442d58601976608022e8d4c90c1a080c6d28d811aca087450943c58ba253243068203078a46f429c85d91a5a18046b245d18b56113601c8200878b276c6ce94c90c1a080c5cb8a09105620343db893c837f0d0c0358325214e08ec1678d0d0ada3f3c34d8679255608e4a1193df05661b3431c861d0ba20f140df872509fa1ed499d8540837f174422684fd0a5602ac0df958f07150f161a182b327660f14392c2030c1a53245cb85390bb22a646b246019d3e251a2b6c343064a0b3c392406ba7be1a742bf806b101e429c11d82cf28461a0c2b68203026e18ec3008f0f0875180631d81cd1c3115b634e8343064a2e9412c85c9106901ae300857f0d3a429c11d82cf28464aac341806b0ada236607b8e188adb03a479b813480d74aac167869d00d6203c36690310566538430093df068615b492c83030b9209644d8456da5560b3c40786cd2062508c192812308ea06e4a79406b864a0d0c95593df0ba218042bf869d059e01ac70d868280d70d0c9ef860129c2429c11c806b078b1bd40de82c1019a15b2035c32506864aac9ef85d1101e15fc167942300d618ec045892b1c7a01c4043843880d70c941a192ab27be1744853806b0c361b4a035d4e10566203c300857f0d3a429c11c823b059e508c19286830a72297c70c80f709560f1405581b900d605aa1e2c3c522c60fd4234480fa14e0c9430e86d30c020b3c2bf869d0d064aac074895d026a029c9e590a729c21c0c75a861d07fe045c9ef82b311b2203c5d083b91402261c5c18b8f0342145478a480f8cd608641a089c910164f5c21e84a308d62e2c407912d04062a6c6b048d98c02257438192ab059e15fc34e868301d2429c11d9423074200949ef88d929c20ffc08b82b3007a4c1404989b104322726335834109561304353884310961fe440884ef12e627b47668b7893631c0c3358b870772202429691b692bb4aac167857f0d3a1a0c07490a70476508c1d0802529c21c0c11c93df11b2188c30e8601064a0acc091852f015611742f389eb07022ecc09b80931b3a2cec5c38a550f6e2e5a296d2f30a592366300857f0d3a0b3ca1192ab06860c9404c809d0d060e849e58e1b11d206e44d246018afe1a74167878e8ba33e04924452d949e07c455044e5865a1bf47e24331832a42f2186c69526550b5e16b8b2704320b5c593830d156e0cc40f58f2d0f46213472486a286630cc4594809302a10c3618689cf06520cc4594815109ca18e47e444e586622ca418689cf05ae2c9c99e8b1506524c5c08b8b190ff62c42198c30d139e0b5c593852d06622ba416b8b271e66210c3cd8845061a273c04981eb1e5a2adc2728b0d0ba22d7c318915327662c522e8c4e5161a0b5c5938f3310861e6c04981eb1e5a2adc18689cf1632142c91991cd14f513961988ae905ae2c9c79988430f36024c0f58f2d156e18fc3aa8b190c7e210c3cd8f2d156e0c344e782d7164e15e40978b1524ce0ada198c2d7164e3ccc4208e1f10861fe419884e506660c344e78337156e0b3ca36811722da2c5416b8b271622125c99086450dae2e941ff84f289cb0cc418689cf06ca0b5c59386d511b220ec8d68f3f0c8a14440cc947b045242ac19485d109c90cc616b8b27061a14b44e7430d827a0b5c593833104b607ac300895d01e20c3492749578d964b4c79e460185ae0864593433185ae2c9c10c8331163e0b5c593809303d6180426084ab162203b43458dfa8c030b5c5938331163e024c0f589b1249d) (ReplayFast.packedGroup 6 0x2f6c20085251ade105c02590d0810f034c09f84e90ee646fc5e54033804e0004019804b010e31ac6b74087804e02b425780b3096a050c6ba404b87de0fdc6b784af1ae900ce00c8d711ada0e54013800d00660f441f783f71ade1d4c6ba4033809632140568c730066033c069915f197500ce0258c85023635a47268d2f011e02246b6802702ea00646b880ad18e6003400080871ace0a2414581cf1ad635ec0198fc710461da402e805b0a8a53440d640878096321408d8d6904fa35b401380191ae202b4639800d00be021c6bd82911ad606447d18d6f023a03fc6ba91f31832475c20f8d791d1240d45ae411d815a31cc09e814529fa3062043c0191ae2009c22580ad18e6021c411818b0a8a32ec09f844c82370004141827f050a35ac6b38d7b00be3f1a025c0191ae235b4013817d183245a40568c7301a200646b8844b001a0f441f783ad1add00ae0568c73003235c40068c8501a245a460c841f1955009e0c28d770056009c014c0290095009e6bb802b0002009a014c0ad18e6051401440af815e012e8b48c188057046c0568c731ada00c41e880191ae2012c6b78397089200342a2855909be35cc05b841908e21fa41fd87d10f9235e408f802b0751046e1fb804b07f635b400c8d711ae6106405b83d11ade35e408d8cbb031e1ec43f487e70fa21f7408f8fa51b8a138c9c0411b803235c46b98419016e02b46398031089200345db813f0052306408e811b1a5e164c3ef411d827e05bc0698419016e00c41cb804500b21fa43f387eb0fa21f24386874f0ed2520408f83a9059a15d408e84970d22163c0d6854d0e59046e00c8d71083200041048e531ad235ec14c826680970fc423183c7015a509a00cc0191832012c67780ad18e6051401490190309006600c8d6f033a061200cc04b19de006465d816f00aa05040b8811b085e35cc20b8d6d00c2000419f827d015606546b582910ad20a2219fc3d3088601149da40198282046c21881850032056c369855b067900660b8800100c205040c780ab09f23a9c7ca801300fa00641ad85428283046c2178d731ada0f4c221804b19de02dc20b80ad18e600346bb814102ea152c0d68471027e1fa465d87d101660f920b8c11b085e35cc6b683d30886012c67780b7082e02b4639800d08be101c6bb814102ea152c0d68471027a04fc3f28cbb089e4964642411b823606148159439065e05c42ad917882e350e4815811b009602b419e84048237012c677811b1ae602dc0068d7702ea152c0a0833f035905060c284030ec605040068d6d0ece1f446bb804b19de061405683e50166113c0a1c171190905066b683d107a6398c6b7411b82360612025c141030a02b4639804b1976050c0bfd0190051012e0298d6d030a02b4639800d07563214068804b1aee05fc1db8ef704fa10746b78df5238a12d43a28ef30fae02c47f68d6907ae475c6bc441d9dea06121dbc185075632140258d77015a31cc0688d6d001a35cc1db8403833a35ba1dbc3d308860eb68e284b50e8a1f5c7f643ab81c23d9a19fc13d2055061605684aa81e711b416b40299ae602b46398029001a35b47eb87210e7203cc0568c7301a2034c4f540118886109c1e9801082fb02b463993130e7a1c7c744841f1ad9046e22a800107ee123207fcbdb0e6e42fa059c4b513b5012600083f1009d002e3e6873b076e002c07f402b8bd2261a006c00d1ae640640068d73009233bc015855f1aee35d46b6811b07f20fbc6bc8d6f17b61f3c3e38f4b1f4e31cc1d58d2e80570124677802b1e9631ca015c0ed009233bc6ba810b190a395c000818521423ba46998168801b3ba40068d6c802302cc7a18066801b000451f8c19084e00b40be8011007200dc6978c73083a35e42c9833f1ad25334895802b0e420034a3a433f884e00b40248cef08060cfc3e483ac867f109c059804919de1c843f48fd708e204f40a18545067e32ea20ec001009e0fec1f98d7523b635ba201c447088a35eca258d76809300040248c8502123bec639417d8002011a024cd33000202b4639810f009235d20b8c00100933ff46b68cbb18e604fc7b68d7702360f441fb83f11ae637d405b854b009205067748c188237000402740ad80023bea024c42727623f5a000c11b1aea000402480c71ae602b404c80bb01863064677854f1ada109c0b8813d028a05046398cbb1412193c6b884e308821e447d24171817630640638d731ada109c08d8d75018633bc2a78049015a3f5c39387ef08f1046e00080c71ae602b40be8d6f008a110c05d8c19018633bc6b68427005a10746b5840307f635e43d887e90fce1f443ee871f023e05c46e284e3023510760618cef018a35a40298049018e35cc056828302e61c22201c04905ad05c605680991d12019c667817082fb01241f882d68003031c6b98d770002152c0be40019aee00046b780bb183205f40298045018e35cc0248be708ee031c6b98445009203146b4828304fe35ac6b384030fd21f9c3e887dd0c4635c41cb841d29021d0c20084b51976138c6428317027511de6bd8477018a35a223bc053008a031c6b98445009202b414284770fca204c73e817f13d515a63118d7a800335dc00085691ae203146b4828504fe27bc6bd4569818e35cc22285690fce1f740638d730bfa35b22b4c049018e35cc0568471083a)) (q (ReplayFast.packedGroup 6 0xd940e2819f028e1a5c1258a1d059e0a0c16f87a10f361d7c3dd921724a63acc08b833322e2284412786c117562ebc52286b321310a0e167850d05060dbc3dd875b0f36485c92982db022e19b4127907d14210a0e0f582a904924564508424b933614340cf814727223adc52b879b0df233dc7bd42498a1a09241259310828f266c52a80f104320ea4511819f028e292428684d30d4e0754889924f1f222134318824b143a07ac50883271321051e52a814710863ccc351866714ad051e511899b14aa1d6c3cd82df05b607ac334825b0d46416420b884d0f820dbc1418efd029e051c2848117148a1264a5043a994aa266c07882190756295c1c8925d108628743ad92ab022e0ea41d6c0f10a1a4c021d5ca551336086487a851112ee0ea6524899b14aa28ec26689370e060864350884301e23b143cd8a1d05be0c940f581371c523f141cdca9914990e5e0f5902087272f74796439184323cca09ad20302690dd608c952b210902262c58a2e8017194c34c800b0111030631d8e93018244ba1a8c5790c72005c91e8c370126433487b8347815210521a2c0cf012503e6240910b09b203e45108499260a3bc47d943439552295a19fc93f12750c2e76b8f4d019a401c7c689f485e745a44e9804e85133ce4796427d83ea0ab43d7877884ef2e8419b8b0084cf27fc2f589fa84130824843423192b2316a104c20906ea2f64a2242098f6629d487f82c6830313740c08b82839f1a6c193874c8303073c26084dd03022dc4282928a8303066409484d909ba13040e781a1035608247f18231160247740c08adb0a0a1b041658ea901da20d45b8418194c6029c0c0423183422802104c129039e06ac0d0819909ba280426e84c104120ca4118806b0a0a1b04578883725a220d2118c4dd03d6024c29642098a0a1b0441b8e9b09ba13641048a73156a4ffc51242098dfa298c1a78f8102f1073e26c84dd171d04a609484dd130d04a626081cf12d21a2c094820912fe0864350884310961d6c40882311262099c4b99087012624c426080ed094639544a883250686329a133c68b0d42210c3fc86c1015e0e4470b8961083638aa118c129098225a40e7820912fe0864194809303d6506443b8093210e12a4a138973093a02bc3fd8f2f19150826094806b098225a434581cf04321a84425881102520c24439887509b22544104893103721434a2185571ec2451c91f85170a3602e41418f7e8413254409482cf098225a434582190d4221343e0858929ce2514104823120810826a738945129a38ba094c9690d161304104897f0252419a104c94912d21a2c260821917ba4082094c2190b1208244a486c310ee073c26c84c1145225841188b5b1e7636c409486c6846325a40e784c11436503c20689728413252449881cf12d21a2c26082190d42210c3fc8f5d12e6421c0769112839f13644bc41c980d60c1c4dd41ad8dfa45ea0cec60504b106468978499210e023ca50415982b2528206fc8e509b200fc06f418b9dd210f20c2c6410e2905fe33c8681093a2a420bec68d0d222dd20bbc50f02eb18dc41b41719db23d94900414394ce2aac19b8a72828337147fb411fa58a29440f88aa2823b0d1c807411b8e0a38e2080c47528e503fe9b795211c8d03e626c909908f9035627d8e1a81130d4404440d184321a8a067c579042207f40ff950708260092059c32504620d1418f40af8d1608641c88cf908d60ffc3e240ad834a451c35383331f1e212a047c03b01b6055c07c40898aee18e48c390cd0b5500667c3801880970cbc03d89c906150126344881f0b7d00d603a827680670cdc0e8402b830e537a014c20300522a7c183802a805300cc0148203153200d40248615060e3532024ce2f0092210c40b879b0bc60b6433880d5059a012c2cd408781da2392025c03101da18cc02588e51e49012e1e888af11622a343839087072619ec54b40498d461a2c54640358052539c019c219005100ae15f8de723f62932014c2bf192e080c29683071a6d009e336910880331bf4160944927b100361a7838a80171bf49064001830a01240138cef201635bc0138cef0002321400584b5096635dc6ba8fb9027a3ba40bf8c188017002c00c8d711ade0e5c224800d2a861cf2006cc85015a31cc00681008017321400c8d711ade105c0148d731ada107c60c80ad18e6034400c8d710892009c677800d006a40ac5e18e5f027a32ec6ba817707aa12cc85f800b0e6900a600c8d71083235b2013c027005600a2013c027005635cc2a580b7003235c422580ad18e60f446b68031072a10648ec402b80560fdc00680ad18e600646b8802702ea35b40198545009630648f9802a8097107c3b24033805600cc00c8d71015a31cc013844b02ea016400084890922105c22b8d6f008a02bc395871f1d1247cc60c402b9aea35b400c8d71015a31cc013808719760224015808f0096138c92c813b16220f8c6bc8329033245440b54089803235c46b68027072a00341e883ef0ea635ba025c0271aea152400680890fea02cc1e8804b09ad02ce6ba80890fea02b463980191ae2009c6b680871976112c2a48395001a0004015808f0a4a135c40183d50fba35bc20084571f2d023e0c58511003212bc6b784571fa60f341cd90b309fa0bca044c0191ae235b4013844b072a00043e687c30392) (ReplayFast.packedGroup 6 0x197a125c6c30612098c08991d1015e03b4450816514aa1c043b58a57049618c471b41138226287405780ed04c6292475b87991c3e059452a83530e021be45118a570efe28ea1a9c11302ca295405780ed143a3adc3d182cb0d8628ec1a990d3226e3b4452684950cea294a1a9c93b14760b5c1a9811302ca295434b80af01da287475b87a11022098c52488a12a5a101c31f8e471c6e16ac5118bbf03561002203c0af01ee03d41a9811302ca295450e86c304c629245268a7d080e128c24c8ebb148a11445114407815e03b450e8eb70f3e206c53e8a992712294c4508405978e170a1a9c26319ee29220b2ca1d015e03b41318a490432331c8894113a91e098c035811314aa273c52b8a23149204be49d8cf704c62924057893b035603b409783331d664e4c3dc87bf0cd2387c4088eaf211e254a097c2cf065202bc0768263149245b418e8a45022e141428a908f0f6a2032089ca23015e03b41318a490d3e1c1449d830709a606ac7858333059e086434d8c4b022502be20280af025e421c254867d0936283a097ca3b04c629242028431015e4414194812f02ca2912097c6c1264e20d2057c40508620ca41318a49291e04bc52286c1015e2954a8589cf14760b5c52b8497098620d41a98a7d149a411c35684aa86a7428c03d819902d2045c2f740af84c629242028431025e29142828407043202bc52689d51422428c0cc8353147502be1318405086204bc5228a49015e28ea218c147080a0acc0e0c1c1144510161318a49080a28c42188a550882291484584dd05ae122449d846d0886266c0d080f118da07141828c74888710c452a8441148a422c49d84dd05ae28ec99384051462287436182631492110c51181ab2182252c32f9105200a295a221c26323a22924450876b0886295a220c43114aa2874220899b1476098c5249327080a474449d844914ae110c511844b8356252a221c701065a0c14221871a889324ec1318a490862295450e8441133628ec2899327080a474436188a10df2110c9bd876b1445110e3188e39220911061318a491f5e24ea218c405143a101c13191d104321b0c79d86a70cbe107e4218f830125101650e840514aa086420386a710861e6c3d38f2d03d63c0c5268a990096051a20ecf030051101e1318cd4880b287416582631492542c34b82d71476130c20281eb05b21e643d0879b1c3e20442038a230efe295c37c893b03563dec846850d148a266c65b8bbe880f0c145738203105205fc25444059e062934202830512762b9c54c8c7101e22b844cd44059e06293451184051cb607064cd81c1127510161318a49143a29f454c8de30a0a421c52244038cbe1c3c8824401a11a29120a3c147127509960488264868b54141a2411da846047201ac32f00690fde24d8a5c86fb0cbc1be43f18cee328215cc70305710fbe2c1874882fb1a240be43e5aa423d3a1f1c18d17fd024632a8090876f3bb450043a987a2373206cd37101b10e6e17191aa864715fc30b42f98afa3d1a15cc0991065098e49d81b513360ae451181c181e20702008c02d002106d613182d705f229540da8a5706460ae4511893b09aa41b44208e1f0fe20e6c522893b09aa28ec28f8ec112be26b45298a1d06661a74194829a87370c8c15c893b05f2295410c826305ae13541d4839b00520eae1978e4a875328ec16b8a530c26424c710439b89320864858809305924952131c2f914aa1364131909914890be61918abe84c728ec0da8a57092e147c19182b9144613640da8a571276133410c89ad150e39c44278333143a03ec17e82f906521a7444e41b591421bec0da826309b215bc24382b484c70ae41318a550cce0b5c1048a450df628ec26486a5108621143cd839b0c62454c51886430c7e00a21cdd15b1c7228741c9802884c70c8c63041b5864622840da81bb0736098c711855d14824ad2131c2d71276066437d82b91446295433384d50d4a21343e0836b0666098c2ae929c84c7295449d82d709aa228413182191ca10e6e49d81bb03321bec19182b91446228451d839b14aa387442687c106d60ccc26c869b14ee098c543915d27ea0bea1cdc4df1c450c8e19194a905720c1a191c2b914220c1c37f86971806179c1918a4d153229f41cd8a31075203b484b8a450d82141c3cb43a9a35e0b7c1d2879f05ae206c768909f14a50e6e26d863b0956452477d43238d2e300c26d86091d950ae619194b714aa0ae4260893704321a8442187a700d62874762902101da07ac09b8f0300960e6a15cd4b714aa0c8c10c8a3b1276133449b84ab2132129407686790d023b145af8a1d13022fd422c81bd065a1c0ca0f85430572511c80a917a864724eca5b814685070ffc90c8798849720ac754884305960e4450e82b314a907060a3899b033e092c37f84db050628741d49099133629142848283143a0b3c52b86bf06ca28ec0e0851f1e2a045c19183571f0a32a2191d17106462844114824f029e2f343ae92fd149a3a6c88282df03d63f2a1d4c4db11421a4c10488d7090a29142888533059e0d6478a88510f1a045c18185c921d60c8a141d39128a6295c1048a448497266c524850d033e051c34b83a90496179c50e82cf05060b7c3d0879b0ebe1eec90b92531d66045c199831d22e21b3c50886b5049e130435f8f7b14ad0ea64cd8a490a1a))) (q (q (ReplayFast.packedGroup 6 0xc040da805500a62fdc5fd828717de0b845f642878dae150c48a85131215071e18081b500aa014c02b81c7031e06544178beb0c461e3429c41c7860203340da938b1cc220bc76a90b709ee007c341853b00a60164054846708c615fc2d9891e819b0c040da856b139e10e40e382870199071e02a805300ae048c0e340cd836a01540298057019a071e11b8bea819b15aca4781b5027a0214001805300ae033418b9127185a308c0e382e70d622ff45ef8ba3185503362b580cd0472449c14c8722819b06d42b5919700a22164066905e887318ec028919f087115ae2fe856b060206d430e823717ae0f8c30b86971d85185e0da832f0c2d18760da83010bfa14a491987230c3e3dc230bd16502d517f60da805300b2015c11b8c288b6740b410d8c1c8ad70c040da85290aaa48cc81b45678bd6230a2afc915066e2b4a2a1c8c711f60cdc45b4301836a0cbc2a1830102ce47c40c489f88a871be48bc43d387a60b5a27cd231116911fe28f88f286030c04488446d80aa016402b88cd124e22f44828ea521090fb619182108603015402b812b119a249c45e9085066e23dc0ddc7ad16690406037807500f626c40918127046e45640808555064625ea0dac06f00ea011a0d7d4a90bd21bfc02a805300ae06d426f83ed06022bdc86581bb035e137c255430188da06d20d7c1af06022fac30e882e88db137c37f83f908da1ad21f6c5fd036a208426f86ff24d2159c23f855f0ad60fb40c783f90d6a235c2a1867709f2201a1f6c329104250e448f805500a6015c5f5882f0f16188c5f48bfb0b7616cc5f983ed17f1157e23f805124d21bfc02a805300ae157c8e1815520ae1c945fb8beb105e0a743118bef17f61b5c4934567a4d20ca448f86ff00aa014c02b8af70ace432c0dd91c302aa2fac417903f0f162fec302cbe90b7626fc5f945fd8c761bfc0da84df2232470c1ce41b589b617f4934842b036a49a437f86050c2e3f1484c88eb0a0e241230bc9190dfe015402c805300ae2f3ca47878321323a8c30b88dd11be41e46d188ee8c2f014c02b8bcf0f0e206428388d5223a225a302d48f114e426428388aa836b136c0da86048bfb0ca42fe860580a2015402c88a9114648c42f587ab01da1ff484b84a7115619e482a90790a2206c445945fd865206d645e805500ae49040f881b48bdf18f411b89928bd741fc91845e992460acc45e923105961ea474d865111624c8c44f4231923e014c02b82310bd6305c60d86230b623082118c91f0bd2014c02b8c2f0c4608c22f5c0530b6616d46268623184d17a602c80531faa30722e4c50d0a1622022e1c5c927e916fe0f888988b3b2324468820911950df633e849d0932126c2aa8a0f06fa00922cdc5890b1f1a7c01445838c7a00a22bac0a913c1152e31d8435087a01dc2a545698432539a1a5c34b108d11ce02f80610142028ca9340cd819a12243218a8084e711cc139455b9ed209ea2aac0230c7a161c2aa455980be14ca2aac2350a65153696f82068a97018437145338c523d5c316452da7c22aea292cd931b4e0d9c68144fb8d963aa43d182cb05be287c0f88a6683e715cc2f681f289cf2ab4095901a89af26142f6897e8993152450341a1953624d40d089aa806f12ac01b89b4896718fc179448d8312537a243c1f103ea2a7a242cee91e963cdca19816688fb07d42f687da88f317b490244778bca2522238d13b095511b633c84a4878f07d44bf43bf877e0f1a22ccf29180511460a884cf2501113e34d8327262e0d6498a929f031e46d4378444d9f420b5a224cee921010a5e14c829688870ab454e44419912270a111cbe119f9087e220821f19da088c678421f843e087467f444199c2337c1108cea88631b2c2ce87a329ed10a67968ad28843130c51c44078af245f45e48de512b9089e15681ab044e1c5c3bd440389be1bfc30486b51e521af20acc4db0dfe3c7484b849902b2259a200c7d509550d4e1979178869b04a494342d38cd20342125c9e70699075628285150dbd07060fa80ae82cb0cac7e2414f8c66142c3db4149902e07d48c540af828e04bc089899b015e03b41318a4905663aec50e84c11d6e1e8438c893b034204520a3c113028d033e089899b04c6292406781a11275033e0978113015e03b40678eb7143a0acc0a340cf8f46213406781650f4604bc19581131336098c524850d04b6295438081490cbe1b2c35f86c314ae0b4c50e4149825e1c0419586410da5033e05780ed0226266c1318a490a1a1e843af8149022e053c3d1884d10221e64751812f0656059451881c1019e108421485550a2247c452281190a2a139c50e934914ad033e51881eb1d36044c4cd82631492143445091531bc629140678a1c838302bc01f81eb04c62924089899b0a1a197c1038de31d1a28720b2c12f06562d2c52b909d07222952097c1c1022704bc08986f902ca226c50e4113825e059450e82630226474405780ed14aa0b3c10c933d08060752097c11314ae092c0978a550cbe098c8e88f48825f295c1318165143a2924159812f1445092e52b86bf04c6044c8e880af01da092c88288371d362f7416f424b82ca48cc50e416584c6044c8e880af01da1b0c165824b14463adc75487990cbe441478d816514ae283409241658612059452a811304c6474405780ed05961b0c7549105200a) (ReplayFast.packedGroup 6 0x15402c84970a12014c02b8375274e3cc414683330c8a067c391894882430c9c45b40cd811a17a4042805500b2014c066890b11a20694146849711f5033602a8059000e41243ac8ea320de02f64828085810a249c05e8209019a279c56940cd92461be434980cd017a17a4286842b20b622dc45a90490eb625242638f7a819b02f404289230006223c43e82090df20c9c44386d31c52172421540bd811a021449180bd019a245484b80ed0bd503362f5820901e221c205ec085017a41243ac8f1b246102f627180030bd201542ce887f24621eac3af83ad10d902162f488cd010a1afc02a8057011a143482487590ec23c6c84280bd11d642d445e8345123102f602a8057010a023482487591e36421418c88bc811b000c44640858c7a248c00185e900aa014c042887f11961bfc82d88b524621eac3af909702b203b4462850f0299021631e86bf1246000c042832706320d1493488e3121a18cc443850f00aa014c365876128ee0532042c8bd066e000c4468c7910e9001e2f488cc8007000c491400589b24a1a001c5e9035e0234001823b059e1a5c0288005280e00841754005800e000c34b808d065200140b48085062e4b7414d857f1ef90016046800700060b3c34b8121119a0014194805700ee00f42558093266a34cc18b82fd0d621b4c2158a2b085a22b447e8a9b11c6110c7164085811a001c2e681210a72000c194805302d605a41de8317010a0d0461e40858d2e3df2003c005011a000c0908007119a01640298ee9105e0c5c3258c43180e0d9c15f8c34800f0234001823b00a2189446c92dc80070234167869702420014194813d010a000c02980570642482494b831b017a0b9417380070346192c6418bdf17fa2f546168ba318561ac4359948f1d86390c8b18230800f0014003820321a614f2003c08d06520b3c18d8005024202f41728321024e1a5c02880071f8207a2003c08d06520b3c18d8005024202f417392970d2e014c02b8ee917be302c4e18c8300a6001c02b93a117fa3b0c084846128f624d205ec2cf06520c84904869700b2014c02b8d8518460e845ea81531b1204ec69880cd00ee1d4404980bd121a07dc45640cd80ae34c402c8d8500a6308c06680bd0b7e22b209dc05700b236140298c23007a033405e891508fe23f2090c08d000a45b41ab83291386139a05eccf31b0d0236046805500ae02f449388cd117a0c4434788f6819b10bc84840bd811a2444493851911ed02360469353019a02f493b92b5234a188c1b080bb80a202ac05d8bd6817b0334046800500aa015c0908bd70276055c65280bd248a0eea0abc05700aa330402a8057057e32fc1b388cc8277023400280cd02421bb41cf805700aa33240ca93530d26014429d8413027620b4341413b80aa015c2bf8587123e26fc66185bb281a32e2090d3530d26188c3c6819509ea52f2066c08d0d2600140668623256a1e342c094bc819b0234066833d0d26014c02b9277256a06348f58c2305c2187c34140cd8df2056c3698619067a4ad2046c005011a03340908157031a50cc2544121819a0014046869300aa016402b8cc51d2e52f414e801502424ad44e2863b0102126473c412180b2015402b8cc5000a033474b81d91966079c0f2878b197a1be404686ed0c36194c66c91c3057a32b4665821d199a048466b85491131048648f86f90d26015402c8c570d66334c2da8cda819b001404686f900aa016402b878d019a3314668878b16c6186c3108cbd03b2470c15e8cb3195a332c10e83671121033693b8005011a055c27b84a8811b1a4c02c805300ae30a4417808d24ee1e3427b861b0c424382046c6f90d26014c02c8057185220bc74b94bd03ca160462894db1872315c1738c49057e2f9425a8c351d222252002c05900a6015c0da8301019a071c0908c29105e001493b92b5282a0f8c07486e8800b0d8c0da8121105e014c02c8057185203340028c4327f22ef2002c0590242014c0da800518aa0c0406681c7050e3142002c1b500a6016409080cd105e2c246218363060204ec5f281c718a208fc2a184b5096231246278c47011a00140c289ca811b014c02c8057100a30a2002c05300b2015c6148005011a16bc2eb85c7183a314c2c9821318263c848678793186a08841588c070072030c8044363860203340da8121038e256c0298059015220bc09d8be518a249c4621836308ca157c624436380b2014c628828718a904860668301024202a4053935308c20d8c2318439216e47ac31292da8243071c0668301036a04845eb8463082a1a4c65b927707c63b0a20ac32f17ae11b40298057161230942b391271e9a10522b3c05700a62f5c09d8bdf185a390c613855f896a150a20aced50042036c7a290a3082911b614c8f0088c706d45eb81c7019a0cbc95a84631eb23c02231c053036a015c61881c7256a30b40668301050e3092090c697038e03341808623256a04848358439216e47ac7734439838e4ad40668301036a01540298bf717f60a1c5f74121838e033431192b5036a0cbc02a8053087250c40908bf717f605a45f786d701da159a090c32f23c241a40da8051030604840b58025007e172a21cc1c7256a033418081b51c8610547618021087204eca0a846308da157c465446380a631146208be3096a23cc47d851511e110e60e392b5019a)) (q (ReplayFast.packedGroup 6 0x142c6f181eb012605365be94e3025d015609a814d02a2052c10c8af3159a0b2c483815f16b22de434584c528f220e407689ed289a01520a6c135159a0b5c98d8b8104321a2420f86a2826b279c09a814b843204ea09ac1350c7e2bcc16b890726362e0410c86890d46210c3cd814b134e15e40498b4d00760b0c0f582a705b202ac164835c829727b498d8b810d120864351884d0f82210c3cd809303d61bac16f8df301da015209ac1350b1e024c0f58359059e2a5c59c8af30c6e052c1e78a7501a2210c3c2903b0dd6094c1fe414b96f2142c5ac84c520a104ee54b94e716f904d634f81ce82431be434986f314ee34848f4407da37601f206ecd830486091469b4011a3aa013c06180c71baa45a461f8dc3227631dc6dc85fb002103361ec82d681970f5416b40bb8ab6435a03ecee9065654dc29e8a6b04f5012e076804a80b303b48db4057a09e08dc199836d0f11015609484aa80a7070c81940518dce00fc183917704010126240856309b6128c31f91c9104e00fc309804900a21b9c74182010b82097ca774051807e5484a9680f51eca2f042e2947a809329c48ab8ed880471474323923a8007000c011884301a2012402a80510cd2014c02b8bdd0525015606680850091014602480030046210c068868b0432539c47a40498006008c42180d10d16012445480030046210c068868b00aa015c02889e7116e225409088f480a3000c011884300a10126001802310860344345839111f618e4001802310860344344891f0afe448400180231086034472480030046210c06886670006008c42182190d4e133c068868b11e5008e0248023000601644f3805187220144068405980461e9c00180d10d1648c445b40498092016445881f7123101263c2809303d6012202cc0230f36000c16982d880a31a2c47d4049819a014c02b88b1280202ba011c7a7246222f43fc879b0f0a015402c805300ae04d4011804903d60b7c16c80ed0ce6421c028814b04aa053446f405180aa0164453813b115501260118135000621143fc879b0f0a014c02b809304b64c940248157179e229c8c788aa80930ca40289087025637c407b80f52682440c01240238f36033401181eb05be03b416c8673026a1e140298057210e012403e88ab2802225a03ec7f90f0a015402c805300ae13c4364850904aa21ea024c4a9093a19f425594270c760ca48ad820301fe012401e92ef134a032c8e483f51501012601d83290c7603341b280030d3e01444d088e90dca162c8a48704807718ec20483c30c4d008e31d8135019a1e6c1b28051004600540098093264a00ec20680490652456c8f6854b01ee01dc8e48e2680931fe43c2805500b2014c02b804880771e6c992863b0ff21e1402a805900a6015c0e691170076421c024c07d179e22ac024887a80fb015402c89011116012628484f0804701443cd815b0c7601240118021093612f48f0840b0b0a0e8c17584350ba60fac64f404980a204d40ac80490476317402880490476009407a8f0f00a208ec01280db00aa014c4178bed0c4618945fd859101ba247c1768604809319c40288185017601f45eb80db0092009205dc05100aa016402b8cc52002036c7e0407d80a21024024802501ea036c03e8edf013602ea0c2c67100a23174024c0030432014400f85310b0e218c4d0820b123e19140244159826a0334001879b06ca1a7c16d80ed083904d6066884d0f821e6c028823702b2236c4a08327063203340a9823703d60b7c16c80ed059241f4827929506660dac0cc90a3026905663cd800302a60c9c31e88411c3e01440ac89b10da6096c0f592e105b219c4164866920fa413c0988333215a3634370864518ce086448e916b11dd0566066884d0f821e6c0ac81eb0b2e056e34082c924d905663cd81530ff20b64339815711d6000c10c92e882af015402c88e7027624020a9c09303d60b7c16c80ed05920f941a2870e829b1b24278414b80a6015ca9c413b8a0e13c2066c13b019a000c1c880d10cce249a09dc13b120a000c02a89110ff623da09dc14b119a01ac09d414b8006086406688cd29c21a8c344891e8277000c06683910432230c35385eb098203b4845412183ea4902066c8cd00d622f442187a72461001e11b824b080d000e2f488cd000e000c4584007800e02f60f880ae811b1e947a94007800e021615680ae800f0234029805704a21e1c74d82df01e221d2001c9230006016404280070df202f40668885110e220c2828e1708561ffc3d6923120b621f2066c007124602f437c80850bd2033447e88c920921d6478d9231089e22e2066c5e9119a001c05e89231222142402a8059209206943ac875f1d461efc9ba84ee817b014449180070d2602f426d81b10a221be40428003019a048441e8c94824321f428488b8819b248c001805500b248c42f587ab01da1ff442a849509e6033444240bd9246001c37c8693010a000c028805500b210ac26d905b0362144405e87ff09de221445c85eb019b03c443740bd800e10ac49186f920b6000c2f487610f5a13e4918805500a621f40a5819f1291001e0038003111e17a446880851216015402c805311f6125c146819f10f1001e0668911000e248c046805500b2014c02b80bd0a1204ec090908506ea1eac24a875f029a03b442a412192461bfc09091788277) (q (ReplayFast.packedGroup 6 0x212c40888430f4e1a1c56689ed12062d6433582cb24ba4f8419d84c52262124ca52813f016e3e6c18941bb8a8a092c5c180d110861e6c006806b048e094412d891b03d6084c0dd424784962e0c0068b85048e095654a8a611c62282a123c54504962e0c068884b1022210c3d3800d170a08647b589f1159627a45ab81bb059649749f084c5247e04fc123831284a301ac2bc824b170600345c285951599092e4b989ed0566357416b94b716f21d1c5664245a3ee2a5a07cc0f911c9083e2c3801f04760b540a8820f252101de1ac82cf2412024ca3680771ec9068e3f781a284870f7c16b424188ca122a119c487015d08c60358028844307d406741139c62044a0ffc233282e3c020f2c3371dc906f64e68d28800f11cc193800680af0b3c02b41ad83ea3d8a03ac4590fa501be0378075145e0b3c2c5907d218a049c7e0418f9cc62f142bf8b1c831306c434d809302be07f43098e190af6500a0bcc32f1255059e06888430f363cb4861405f8c7215e434f805e82a30b54881407780ee18ec09181270256017419492ef176610ec9ac8ef7148208e41ad852f0cfe327209bd3ff015d03ae06888430f36086404981eb042603aa038c0710359037605a81ae81831b0476740bf9b0603741208c3280e32ea487a81892a2e0b1a02fc6130b49003600690b9001a002c0688ba91086196c049879b03d640ec76d81c70fc5006637984670de10036006832d00be1bf434d88ff069e43d45d480bf21fa06f437a806b14ea054415d898b065a3e0400c8e9900e23d5417b40bf97520d3c34d800d00be1bf48ee80c1026e186c32e8ba9069e0cb437e90f902f23e0479380bf06e104de87a834f0d360cb402f86fd2a5a298c32e8137031e09b40b340c1801a0d3c34d832d00be1bf432e8388801b0034060844901a2210c3cd884500d6017c36a83d1004e2d2c02981e521862d6c7d789ab1e5903060688ba90cb6210c47f806b00be1b5400683d1004e1b0412d81ff0182080a0ffc25b03d61e6c48d81a110563cb488841a184b607ac3cd8f2d15a9040e26c840080a72a6c214400d975246ec0d080530cb2040c12d800d21e20aea006c05306561bf400641038cb2014c31e81a102061bf41958b7f057600320d0c6fd00a60cac04c8e291f52096a081c6fd00a60cac081815185320a92081c45b00a60304029832b163644340a84053a9761a7c10c90f503fe08840818053133213441018d2b0342358a0a8d0f5069e1bf4029838a8207040c0a894bb29c223fc0ff869f079213841e0422183fe017c04f8a6283ff545c53a8ba903fe031479341ff8dfa38fc4c5834f0dfa43d42ae8eeb07150306195834f14ea0ae4055910d13ba39da02fc6fd00be0cac714834f00be0cac11090f50a6e14d40ff82090dfa096c87882bb091a0e2a02fc1ff131643d429b8ba900be0304520405f80ba017c3ca4221844207fc8ee863d1315088619686fd1e39084e796910683ff024c24c92e121721a6c98c41f3866a06320f4c6092925079e631822483cb1b047fc41cd9e8a05aa0a4c1f70291067624d8fc2830b14f4049415f833a073403585770d3e18e42d283070d3e057c0c241cd839a024c0fe80d110861e6c0f58f2d117e33742bb869d038e1a0a0e6c19d01a2210c3cd809303d63cb434e86391cda398c5578ae50c8a2efc56680d110861e6c0f58f2d04324f920e3c68105924b9a0e1c53d0b5506ee0688843043220ac91a86c1170903460dd82190d4e0344333880a8377086479993d501a106d60ba8b52836307fc04940eb92ae198c3368f188007000c07541af80061c2a007c003001d068e0018732832b000c398418d800638ca0c2c69d0aee0b3ca75415f84ea024c30a415b9fb22b4a0acc5091e363a8c08c880f2099055e0dd8fda829318d43cb413594da250c5494121831a063c93b405580aa2df45c2813510520c141a78120826b25cc0138b85148a04d434983d115e6052454b86eb16b2132c0ab871d16f1055e37c86931ef6471c3cd851127fe4a7c566414992e6009c02a8b7d170a1be45ac84cb0292279c56641498596455c4f6819f01e21d2c16d413580aa2df401383d1026a2de428584b3167104d60138b850d260f4438e4055970a1be4013890700aa130426d8b7912e629142fc81f5026a05245668747051227b43b5952d029b1bac5794149970a01ac4f38af3044e2a5a09ac5f907a22ce42ef83a507d205243ec40559d762bcc02a8b79170a235c2f386f9004e25cc52281f5044e2a5c2278f5b159a053c3a38b39196e27b202acb85004e235c1e88eca804f2e1402a8b8305ae009c26f86f90801009e01390d316f9009e09a8b81004e3d6c56682cb0ae629148c48b590f321a443888495226d009e5bc8135170215cc37c84dd11ae179c52281f5004e053c59c8f1d291e0c9c33581f3152d009e3628026826b1be430387ec80ab015416b806b026a43d410c8511029a2de40ab89ed12ee25ca0abc6fd09ca2df42b4952d152d053610c8135159a0f3c4b98b59099a0a3c522902113da07c47a88a96826b2b3409a813702b22de209acacd079e08645ac8973026e13341cb4055826a015456682d702ae0f3c0ad814d012607ac79687a3109a03420adc90716720e3431b853f152d055e5668b7902ae0e34049815983d63cb43d1884d0f022d620abcb3916f2) (ReplayFast.packedGroup 6 0x4be19389f505e1044e26d81130186545c15a41138226235a094c26705ad012e7968eb703d6012a06cc32722f1014e1048026808f03640a38053008e00a426e803681b3014c06c404780a6011c06cd0d3060e0362023c147025e014c24180292a1603dc02340e599d2328c2748ce480a7014c25284ab006e01ac196848480a735740728147025e120423584c1025206440a68053026a0034404405380d6009c1a0805310123c9410c816705ba25dc4cf414d8322009c09784c101ca35740a3848108d601ac31d91dd00a62024792816705ba047a029c0270d82014c2828ae3004e141436085d910bd014e02987a3109a03445c7414b85c647fa072c12f0296039464d83f5104d052e7e583f529a90396097848308f654841a5863f2636051c100903b1eca0b440eb85d10fc60fd4252919301ca02945e440d9a63604bc06c83f5094a05fc7e54147825e40640978147006e129433e8643287e01ec19791ed1e22156a0a3c643287e0cac0358147094a38a40a5807b23da156c1bf8ad70705052e01b8147a03204ba09dc7990f42387c40886d91d9a280a00ec017004200741a48f5e826b00340c0412f8c76062a092c85b045e041a044c63d2a3628bc11b80891cba407208ace8b1c8901de34b86b680ab3f340df402780ee009c02a80df865a392a02ac05515e501de02a8af31aba01da031c4df1c75015602a812512e604540d580df00ee009c05781f70c6a0d94156877b0f761ef43c2879b0f5e489412b82df0bf2018c07682d7077a447c768412581be25cc02a811503562e044498365025d045602a8b7900ee136c06f823f06ca1a5c60185e7029a1ebc3dd8f0d06dd044e1028af681bf037c089811509ba01da08ac3ab004d037e08a8b79022601541108973022a037c36a853926ae04940d58b59098e3e9c69441259ac2131c5ac4113822a044c06f86d512e60d940138a95152604d429c8a891f6a131c4a58a61065204949c382031ac10496013807709ba392a08aca9700ee1bfc1a980268227162402ac113152e01dc5be8055226a009a02acb7d00ee009c0898a9700aa1b545bc8365024a48cc1148acd066e055c5ac411382262de408a85e7015e07c41138972822b09645be411382262e1411f80770d2e0d940138b7d03d2053405781f110c22b341948e4a82271b5406fc05500ed00ce799884d0f82210470f88430f4e50747508f8b232a3d4c019817b051602d4229880080ef044c5be802700ee2e0c06888430f3648cc04981eb1e5a2b3203bca9701be00a42bc8639029a2e0c06888430f0a01dc04981eb1db214cc122825280ef2e0c06880df027600a4421879b004e04545c28077036e04ba09dc0df15e504565c1802701be00a40a680d1109a1f047a9836906660dbc0cc8acd06520b3c18d823b0c02024a089c11301be0452002d063000904560fa812e8227044c06f858900522e0c06888430f36178c79680ed01be009c19791a30c7a2e04566857f00de417c0ff81cc8227009c06f858900520cbc5c186891e5604bc1c684b700f6465c566830b20bd037e06f8b83001a2e14013806b02262b3206fc0df00d62b3207cc5790c7214cc86683470459037e5c1821916fa2e0c0068b8517ba4f82067c5790c723f94299840f002e05c404940ab86520b3c2c5831b28da08e409180aa816f0ca40d99262815b21343e088430f4e502c7a98eef12dd009e4b980ad022a0b5c01386d5016e033c06f825a819f03e426c89c7136902de05b8af31706045416b80ad019e1a5ca49860916f9033e4f680cf015a02dc131814d0359033e5c189ed016e02b408a82d708062df405686ff019e16240788115004e02dc579838d033e20f49c88acc819f03c405686ff022a009c35f80b715e6067c9c88acd0d2e20f460180cf1922179c3db411582762e0c26a89ed01e202dc068884b0e32051c08a413b827602b437f83d11c7d051e0cf8af28277136c056c0b7015a2de4579866b13da240c56681a502762e0c09f81eb0126052c5be823f03ea0344425884d06be2d6440887c1004e130c8a785571d620dbc28d851708de07ca09fcf2d0f462134068413b959a02dc57989ed034a01544a58b58815b04fc05b8af316f227b40d2866b015a2e0c09d834116b2051c16b84c30aa620543e086eb06dd051e4f68973016e07145798b79034a0d0429c8b59098e1374694413f96f204ec5c28f73016e2bcc4f681a506d61ee470f86dd16b104ee05686d500aa2e0a056c13f13ce04fc36a80270d3603444258811016e08643358af316f227b409d84cf034a2c3c2a98557015a2ce4288846b0d9e497c3e28623262904fe5c280b713da2de4068884b1022143457981a521062d6205bc0b716f204fc1258b83001a2e1435f80d1108a08640a3825b03d64f840358abb136605dc5304147827e092c5c180d110861e6c0068b85028e01ac12a80d110861e6c7b58196828f18fc54b81470eaa06de9ff8acc832f0bbc565413980d61a7410c863b1fe2177450c86450cae48ec41d85110666278c23a82c1036e2744a598197027229ba09fc06b04962e0c0068b85043206ec09f825b03d64ba429641bb8376092c5c1800d170a086456589e924ba03c44b8413f9f7a04fa0ddd177027f2de405bc54504962e0c006834104962e0c10c800d170a48ec4d6829100d606ec11f854501a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5202ac0ad0066001c00b832f001a01e434f94c917322b5457d8b6f066e3e2c37b8842807f0cbc03d85cb0076480c103803f02fe05b201dc63d0b0e41a411a81ff01ad005e0068033000e01e434f803b002e03ac2bc80931f76085c07c403b81d6001c06888430f360864006803300f21a7c31c85790126085410b81eb1db240ec07c8f65093251ec5e480551bca0294040803b183e38dc21481cf26aa134c1c0941905e900ee31c869f001a15e40498079207608549e8400d8d3e003401d869b00be00a431c8579012606ec76c8f65177e14ca02fc03b001a1a7c0148033000e06ec7dd83508077001c197863d1f921a7c01d84e1000e00ec056800d065e468c02f844d00f21a7c1838f1e80bf18f434f8579031100ee06888430f361a6c003832f001a468c023837d007615e4049868303d6071a01dc007001a0cbc8d1804706fa418c34f83070d3618f403c80af0c1a3a1c13990eb046a081c55e40338066279c0038033001a01e434f80290c7215e40498b4d0e2500ce00380330126017c91981b70076074c067403b8af218e4a82803b229202aa02fc69f000e00cc31c832900d63efa019c007065201e403582cf2a3e05d402f803282eb1a7c035858280bf26c411b806f20fa27d482f81271c8a529c76b900706464bbc86d403380d6163a003c07900be00cc0ba89e7000d05d606888430f3600cc0e6817504b607ac06888430f360b7c07881ce82eb011c03c869f0c26209c019c0ad16ce017c0198175008e034442180ad001a06844f38ad508a2212c40887f9171227ec57d8f5d288615c4013417581a2210c3cd803300be279c0ba41a180be00cc31e8fc9064e0344421879b02be05d612d8feb038100ce01980ad01a201ac42181a100be18f473a80ad00f21a7c02382d70c2249fc64f817516ce02b41da8b9482eb086434f919c80670344421879b043202b403c8175036a00cc57c8ab115da3cb40f581c904b500ce06880ad00660d7c56a41c980be18f403c869f008e0b5c3088c9f076a50a2019c0d110861e6c10c805f047e02bc0568889136e3cb40f68032836b02b41b94175815a2e6402f8a2f06660c9c11b80d1109a1f04056863d03a21914834843305520da457d40bba2d2393405d40078c7a001a02fc05f01d70344421879b015e02b434f8029153e01ac9ff8ad480bf01e4057869f0af2089c0f8805f042e0344421879b1e5a2b044dc850f01d5017e2bc80790d3e085c03c8227015e07c406888430f360b7c07681c905b219cc336805f108a15e431c88e5210e3c1401381b502ea0adc5a041c98c7215e403c8093169a1a7c0e442278af201e434f821704b607ac03c80af154a26bc2f888430f360b7c0788944842f011c309936e84272a941568afe82bf011c179407980f2011c31d82f28123011c110407982be084c03c82cf01a2210c0af80ad2a5e0b443408ad503421e6c8318b9f1d6d01e60af80790122084e34f898b00510246023809082733a5401340918afe01e434e821902be02b434f809124fe1e3c11380290c2a003429c84e11c290246048869d0eae01e42bf815f0d3e00a430a813900d60fbc4cb41398c7601e40af80ad0d3e00a430a800d16be04e45cc40798afe1a7434180d110921df410c815f015e1a7c31e952f0426085c0488fbd093a011c24d86150eae4c7c1f785db04160bac03c843d08763c44311827103d60892117c683218a084411793ca842f54bc2bf869d0d0612743c7849b035a1554012803904b5084e0af8213042d08be1938211046e4aea10bc57f0d3a1a0c0688843015a1e3c24d81ad141e0682109d52f0c7a15fc34e8683092a034442187f902be02b434f8091093a011c3c78757004e084c4f8821705d6089c03c84eb204d089e0af80ad0d3e272c110c61504c9085e30a83ee8427011c34e832f00f613848f682170ab6473ca7542098c72070a0f9c04709c1073e7968948839b0e4c4dc404b9e66210c3d3879b27c2012c7d841c1815a2b520dfd2df263106de09581b68377011c31f869f13ae49d20dbc3290e523e4a0d6c499093619f431e855906f902b6056863329c602ba0cbd0b31319062e0768177a10e009a056c18b015a05dc0358aea82ef05dc0c58ac116a638c40574177815a062c0068aea815b05dc34f8365032e073c0d680ad031606ec0db8b330d1612dc51a41bb8316096c7d680d0836f05dc31e821903160cbc7e48b2f16821a2c26281c12041065e0c58b53015b08640cb8f331c620b2c05693e0832f065c0d6c18b1581065e10c818b02ee28bc19989ad10761914829867d0a22129459789610982147c21f8027243627620c5c04702ee190c4eb818a82ff05fc8978079040d062e0c580470432162434f8615060e065a0c5c06b02ee3ef402382d701a2210c3d3879b0432190c2c4869f0c2a062c025913f06ee2b4c2678e4e8317011c34f85890c2a05dc7de82190c86062c27084d1239e37620cbc1c11a99062e0bb8643065609ec0bb80791f7a011c34f84e11369060687891a082ff08d42d3417b865a3c720bbc5690b360344421879b153201ac7968a6482e313f40134167a3e2009a0abcd1f1c0d053624b8e411e62219408b87f90a4e323209ac135049e4c4209ac6c9049a494c3ae875f1d361efc16f824906dd00d6093823707da084431580350afe529a046c08d2839) (ReplayFast.packedGroup 6 0x3f041f68e4501aa065a010c2cf20fa08dc19389f50c7a11cc01a803d00260084098807300fe027401340738c7a11cc01e8021059e41f40748013145e08dc01a80730b16102431586450c7a11cc4c6833304ae08e4133403d846e00d4193803d041e236c7b7403d859e08dc51782e90c7a08bc7e0803d025d08e60c481b501f2067c3014231857a10d20fec2331cd507460fe81d08157238487780aa8367032412d90ee82a301540d0850f049a05448db84ed010e09120a8c6bf0d82014c07c406580ca0afc12281b2810709340d0805504b6054401480af057e091431c81f11bc602b40118189010601940d9cba709d9054612d824d00aa02bc0f8806b022904ae029826703fe3a72059c0a10c72008a02dc69b280500968c481748047008c05e80b2804702cc011825100d6016a011c06b0046016c01281278a0e068202dd15b0142016c2398705008e391c8a48fa90b5500968ad805b0e0a008c360805922b6008c050803500b611cc194942702564d8c0938e47004904ae72384ab0b5615945d9406180c20b02050c03504610096012823b12d618b404fc46122cd025e00b84a4804f459ca9340238256016c0118061012e027c05080a30ede009c5af941a80470ca436980230366054408082390d020acc18e8321004a0a747cc4239865200d401982c10ac20af480d41d58cfa19fc4aa82c083670adc15d802680470ca4369805b0366008c15d80270582119c88a41b3865208e4190831f0cfe53ea011c101065205440d9873f17a64d0401283210046268c19841b38e0a05ae0d983c482030ad415c82c0816700d402a405b86523f2498b835900b632bc19e825c80b70ca434d8359053100d64f38329006a4f743b78fdf024e040402583150c7a02cc1aa805b20be3d14162816b17663f046c68e450eea065c25191f482030ca411b90a4816718f43b781010a5100d601a812b065208dc6468353063e018415d85ef0e0900d607c86bf24660ca401a80b3046e41f418f867f0666414c0b6824b0c8a0752059c035291e1c140e780b2806b00d40b640b7808e47ba01ad233000e02dc01a80f90d7e14149814035822e03e483783ff0c7a01ac01a40b780ba0684a4780470e0a429c11d91ee816701ec05b86430166383c8cb926b15010cee66e84a4804f04ac01343358daa02b412f894703690c8e7518e1f0afe05b40e082f707fe189c65786451c8203e208acde30159026e18b8093062e15e431c8c1f06360c8c3778755022a0e7404d918486470c5c31c8c1f06361c0c36981eb010e0c94123824d032246da18dd177062d09be797826e863331fc64084e918c90c5e18c8fbd2992095c003808704920c5a18cc007049602bc12b808708f90c5e2b992e500a905660ac87988627021c31887550623062405684bb03810c2e1638d58810f021c07694b722d250dc0ff4305991e042468340e782e20b0407394b48603005ca4d42fd9d460bde0b68e1703810bd60fa800680eb52dc03a42f385c602ba178c45522cd074e0e980cf0a2603420cac5050a0e06520a4c1b101d61afc0a442ef857a426c1608171003e52d216bc3e705ad0bb61d882d685d70ecc16b42e787b60b5a171c5f305ad0b862fc82d685bb0f8416b42d587ae0b5a169c4cb05ad0b1e1da82d68587130c16b40278a02009a160c503004d0af620680268577104401342b98826009a15bc52b004d04c60988026825704ac01342b5893e009a159c4a1004d0a4e0cc84c880df15e4149405b80b601ba158c11308810a9e31d8574854b16141fb429b8d8220d214ccf7d05350a4e31c8398851f47248cb411b8c82046a146d20f004d0646147819105190a3e0d0850f03110a3601385090311014602382d70c7e16b48238051075108766a88d7d043a3682061cee9009e44ec06180991339003e737800e85170e9416b42898cfa348a143ce650a9909de0fb81b084e7108416b4135834a04d2003c007172d04ee003813a84e3001c5854267800e261a131c00709f5097e003827684b7001c52d4143800e050a12bc007173509560038f1684a7001c9794251800e4362127c007142d09360038d9c8497001c6f54249800e2022123c00715bd09160038c96844f001c1db4219800e3ae2104c0071571081e0038fe283ff001c1dc41fd800e24220e9c00725e1074600388ec839f001c49241cd800e24820e4c007119d071e00389288383001c5b841bb800e2b1a0dbc007156906d60038b008363001c54241a9800e2cc20d0c00716a106560038b428313001c500417f800e292a0bac00714b105ce0038a7282db001c5c7413f800e2c1207cc007174103ae0038b5481a3001c5ba40cf800e2e4a064c007158502b60038ada8157001c4604081800e28ca03cc007151d017e0038a3c80ab001c553404b862e49ca019c4ff004d008e9f78026802f1264013400d9692142c5c440078096005c003809303fa07ac31e805f001a1dc49f0400d802e18f40038e3900961a7c006805f0192024c0fe81b12a0a00cc03c8e81158222ec56c8ac516de212c408805515a61c14040850b0046410c841882506ca0d341488173035240bc0ca4081802e001c34f804b2a0a03241be935080ab005c02585792a0a015202fc04b012607ac0068033027e2b7202ac53f0411012e02a8017001a00cc0038079015a1a7ca648b990096)) (q (ReplayFast.packedGroup 6 0x1ae014807e8023014c0088337007700a407c4011875e00ec12b80470d3a01ac7f082e5002101ae00583071b5900ee02380b28053016c023803b04ae02cc01d805b008e182c071801d0c86327c014952d0df607cc2688e00805300a402d801d0076011c30580e30c86327c029806b001608640e28d1c80d704ac0c44029805202b2029c00b036900ee048805a8053016c023822100b602fc023800704ae182c0718e350ae60704133805b008e0b1c34882d31c02138437d805306b2457494f84970c8a14442de87f309710076014800b803a016c5a58047007609940058614803b01ac01d857f016e091c0558017003a021c02a80e9015e064417781f1026103a601d80ab002e007419690fd178e001472540b7a7ba0072055c01d27ba015400e80b70e0605ec05540b7803a01ac0c886c1010e098c0e0801d01f2147c18940ab8342141c31b86c1003a01ac043826280f704041dd406581f20704139816c803b01ac057801d00ca18fc320825b048e18c436587a3015a4ffc02a4065803a18c403d825b00c901ee31d801c80cb01ec08a401d803a019203dc2f5015d007605b807b049600740ca824700760c8c429401d80f6093c05b824b048e00ec34e801702ee03b4055857f0d060b2400e894f03223aa200ec2b90039019603d80b700ca005c452807b016e092c07482f500be02040ba817f0a1628e2074c0b700f6092c056825b1bc501961258247032a019417a811480cb017c0bf918300c9036e2b68dd2816f00ec8968577038501ee01d804700f6026e4eb883e80fb005c5e0817680f7011c30a81fb028e08cc10184e1159d01be00b9224807701f401d807b01360c6c05b806f04b101f601d809b00f60c6c2be832b01d2541466e809303d612a407680db1e5e067415c83ff00fa0b7a06dc0b70afa541466e84a50982099c076809303d61914023864104ae05f407a80db080e188c16f82c102da074c09d40e98076026ca8282f901360c6c01d807b016e15e48298ba501d2074c049947b04c208a40f595051a6a03fc07a8f2f054a05aca618117248202b207fc0ed062103a604981eb0afa541466e8177057212940768f2f04ce130407a80db02ce0b7c288816d0f421fdc0c440b78c82095c30982f316da014405b409b807603a4023807b0136191431c8579012651ec5d28ed91eca07648a6817722ce02a4035823c813703a403d809b01d200ec03d80ff01263b640f586391bca011c08c82011eca07740ed8461013e04740bb824701da096c098c24d236d0466074804700f600ec0498ed90af218e48a68177013e01ac11640ff807603fc049826128f503fe08c803b012603a403d803b0b42168c76c804728f62e947b2914d11ca05dc0e9856d05e2384c6fc8c59084e03fa08cc259007503fe02381a081d300ec30991fd04ae0bcc309803b1db20f2c02880e90166021c89d8c7a81d3095c1798613016f12241278dff01670b1c0e0405181fe346c02884e080f700ec02d86fd0c7e085c02381650cfa19dc0df92748077532401d805b169608cc12b80070ae6016c5a582490b3220743d18f2d01d100ee07c803b03221afc18b825729921834059832b000e15cc0e0816d015e053c17a8e69034218c40238c9f058e02ec6ac403b8d7e0c5c12b94c90c1a02cc1958007039e05b4057814f034201ec01d80b68167001c2b98233040609245da85991cd220740c887a301663cb40564101814a3af2074c06b01590386010802881ab0cdc35f86cb03ca1e8c3d6893c817f18ec011408b8c760af42bf808b0c5a19141148b3680ff02b4035802080e70af45d285790c5a0a7c2d582310876433401181de80e303bc0d740658a8a0654a98405b80e601c42a2806504b6016c36182cb03163aa2039c0710a8a019412d805b0d860b2c75480ed10a63a8c0e08f5d0312020c103829b098206b42534071834205b4029850700ca1b0c02d8e6700e2015409b806480e305b437d835302da014c0d0850700ca016c0ff90ee80cb01cc05681a100d602cc03882bf00aa02bc0c481f109da01949598bb080e30aa4038824480e7279c056406d822e14440b3405b839e092c126857900da016c05682112a0e0ae4137405b849a18c473b830900fe01b41258579049a073c00b923d00e6016c80f810080ff0b2c03f82db0f4220440da81a100da014c0b686c90382099c26381ab20ca10941838d0080ff03b4039c24b049a073c17c406d8342092c126863100e601fc05682cb0232081c7e4816d00da07042898579039e1b2431887990f423a8c40882f707fe106c3168551046a130419d407f8af20844193815307fe3f2403ec2fd0f3101ce0e08497049615e412686c900fa01cc108828302a501f61268631065e47747e481b502da4e641334073815a070424b824b0312056405682cb049601b65ee82d88033404c00c856c807b3aec35994b70e020f74774807d237644ec02791d70a7a01345358385013202741c78015002638dc192813309523a5c6008017017e26a44d59013230100d621981d71afd009e1e38d468043008482f8237064e27d45904021859e41f411b832713ea4a5c517863d08e600d4010801300da52fc2c580890b3e0aec33e8170804300d401082cf20fa08dc19389f50c7a11cc01380e901c2065c1f88e44804f0b3c83e8237064e27d494b863d08e6) (q (ReplayFast.packedGroup 6 0x2bc742802680ab014401080da80a7001473184db00a23f9c7ff89631ba501460288d0700a63744086810f191e217463a4053800a1374028913b009a013c63a80130132041c1824051800a46ec0318023000a46ec7a58ee9038a49144e18f411c4e061c03b86070011012671d80048083001401184db038a24cc26e8b91015e047c1018ce30d6633ac170898315462bf45b489fd034a143407884c7026a010433687a105b501160118203023e0d0c15f8d3e80831d7c40883ad28864234036403d858e2dca01dd13b02ed00c63b68004805f2fc460282d5181231ba015c68d0d1e2daa014c5191719009628f851513bd008e0028ebb09ba008c01e8005004a008c75d8e8509ba44ec5bb4025800a3aec01191d70d660094a5b8701071e00ac1c34025800a3aec26e80de804744940024021804225b44be40218a3e14544b2401d898e144c694401181ca0a4c0ab8d6109d232d2007cad313be3c245b2400b815e07d456a4007a27200160058005001e19040e7853f000e14f4a094007801e007400381ad000a003c2bc923d0016073c29f8259131a184a005c01d0016001400780110daa046a00ec00b001e004436a806a80230044010801d02d90086002952100b6071a00ec005001e14fc07c805b0df653fc1f28f2319ba09b425280491b1500460088047003900462a28005001e0044010952129fe33749a8402180b603aa008c4170039003e008800f004201540c480bd02a100860088082801f00140078092803b016c07c400f9db2003c0bb800f002e001401086390039008602e8060803b004402d8023048e07ac00580f501ee03b40078017000a2f041268f29048a0afc026910b1b8e36440d9898f1b2e108c0984011801e001431f8072801f003c318824d000a011c4eb8092801f001c09380070382016c007851f01f1003e24b86c110a6387c02d820d001e484407c400f87fe46c40024007800a003c00385e7104d003e002863f008e026a003c0050c7e011c64f861300a10016003802500a600ec002801d00fe0284007850704ee06c402f80c8801f00ec00280210a3e125c347800b003a01fc050808d00a61afc0088029000e1b2c42992831486083406087a30fe20ce40a1827105be382c25f80d3001d008600e807f014202340028025000e06a403c81bb0a0e07dc6f1400f80821b2c3d181f7256210c416c810b00620e54166800f01f90076038802f004a00740d6910a803b0cbc0058029004202340028053007600940ca80d501590016012824b003a005c0178025008a06440e880650102001412d4081802e2f1a032c257001600a401080ad000e3fbc0574045808a05b4146802e808b002c0148021015a014c01d86bf10a6387c3bf81c0805f001c02282e1005e05fc003804505c2009404080070c6603cc285802f00520192022c053004a00a4003800b010e008404580450c6603ac19b80c8808b00a400580870042022c003802f004a01140ca86c10f6e0952045c08b005200bc02281d3004a06543608011000e023442990f31c3e1fc43328eaf01a2033c161866e811b0094125408b810e00a40058021005e01140e98025032a014c003828b035203ac064868f092e290c19b82cb0b1a17da043c025041200bc0148045032a1b040038149051607f2022c01726a200be014800b01c200ec0178025015a06840298337004a092c00381c104a64fa4917806f022e219c022402f810e099c01d80ad004a0684012824b000e014c19780d5066e08fc008828b0a0e07040e6868f005e02343dd88650116502c36d80450172111c0cd8285022e063417a8830811b0cdc3cd87a711f23adca0e8301022e15740b3408b8d1e0b4c19b87bb0fb22194a0582d70db63abc05a819b05c20a14290818c810f00a412380250496064436587c10f46062407c8053004a092c014824710a63c6c73980ac80ff0074038c00b005201aa012c00b0052009400e806b8042089a012c01d00e200940bc803a804b0284014800b027e0cd4050800b036e0b2c014813f15de07240238011000e05cc31a81f704ce0b64169879f0f32206c3f88e0b002e418c25480f5080a01ac0034011804a00a4008800b003a1c141a94025805203e4045807f0022007419780290016099c046802504be095c0058a6910ca21ac3cd88f90f823adc0cc80ed281654d41638aee804b014c046808700fe004400e832f000e2f1c12580d503a2001401281c0811b021c00881ad0039021e03f8011003a0cbc00580470c8605e40e48aef058e095c043828f23d9022e045826700fe002c00381c1036a009619b80248117442c00b851f0381021e34e800b003e0b4418389bc80ff0044038c0a1015901ae12b80e3213d017e79687991c3e0b2c19b922f26c2045c02f80458d1e3abc288851f02cd0096017868f008a0bac17680251d5e1b6c288851f0a460a140b38117245e3de4aa981ef03f202d4038402f90ae0234288851f022e059a012c86510d61e6c3d387c11e5a3adc7ed830f281607bc01780ef04fe05bc06e4011801600a400e8021002206441258053031202b40038029048e1b2c41b8e9b1e6a0092008c01d0022011c0fd401180d601fc008800b00520084023803b0596182c0c48087002e15fc04582bd0d0a039c34140878bc2070203fc06b0052002c12f4011801600a401080110159) (ReplayFast.packedGroup 6 0x54022846127e6072c870403587fe10240004015805602fc0418015006a2cac4ba403590ba12aa015c0bf0102012401c8050802b00ac00a8127026631f200ac02b00f602fc04086cf0d9a020c0248015006901ee05f8083009243ac04a809100a100ae05f80490102020c36686cf005643ac048811b00a100ae13a8278803f033c028401581160142001c3f902dd000608680c70002438c5bd8741018a372a000c10d0052014405c8003018e032c013802b002a0004140801f0112268c0b68dcf00f6117c0668541020a064c64940899bbe372c30c861f0c46035a00fc10d00a202e400a80a50202377c6e5861f1f9a02fc5e89354802b043400a81010546377a00ac0b921d6086c00a801f017e020404186cd008a25aa015c10d0052014405c8003018e032c057802b0136000406d80ad0112059206dc101054236aa04dc5bb16d62e3426389848057014405c802700560334057810d066602240b2809b173a036c19b8ad9017e4852044c0510172009c01580cd021a16c42dd800101b60224071cddd0116080c09f8a991a95036e02880b902a602b2066c10d1a163414080845f001308ac0048540805702bc32280b9021a00a42a78b9116c201fc5c6802b095a0d9c22185b70b7641a42fb800105920b2ca06904f15a5032e6ca8d9b08be268c871807b02da08ac2a0802719ea367c6c781930522041464340c7800600a425780c71b2a032c0138455091e33d42a48b60818f014405c8003005212bc5b58157018e009c065c54716c1031e05c810d16f6198405683f9028102b68758edb017e35fc040400380a2000c0138b7b0e8202b46dd80c5818e3be2056c0ad0173024406f40ad87fe2dec086866107f2036c04186cd0cee189a001c029021a000c2a78547015a340a001c051015e364c05c810d17222d8403f890f0556000c68180c5088a148c0d1872e818b0434056cdc10113039c771400380a202bc6c9807f0556110c48780b9021a066429280031b82268c04480e28007111400187e50e5d014601480510912009c066824322d236bc73183a7165e0b0c5a04051a2d200a408680c500a2033405688d3004d03167318436815b45a406680cb004e36dc6c880c7095e12440ab8455204d01460148daf04860f74013403d895e055a014c029007a02f404086cf0d9a037c048811f1b3245a40288d4904f62a6409f403d8052037c04880bd010200e609980c51c9a45a40a34029821a00a46eb89a3020202b40b680af007a03d45d2805321d63e2401c91e281eb04344d1845f00f63422029c62b0c5e1b3433b8080807b04340148dd7007a02bc013856d177201fc0b88dd9027202dc07a808b029e02ca01ec10d13460404a8990111f3e00260c980088053043401e8b6b00522e7201ec1711bb200f4057810d008a379408c8f771f11011608690eb0b860a8c05f81e301ae1b34040403d8a2204340b98dbf1bb600f46d4940d03c602fc04086cd042900f60b88dd9021a00f402286cd00a50116086804500a702fc040403d811600f2022c6cf21d6011402990e9006905ce0b88dd9137e02fc04086cd204a36d46e4810d08ae009c21a841916822cbc28c8b5282e3179c0b7c0bf010505b6080909481e727cc07989d88037007c00d80151f8208ec314416b81aa050c06d4163804e357c0438d5a8227058c49a403f80ee0d4a011c023007d00160898004825f008c0974167804606020b2c0230425058e0118a0482bb07a4002407580ea00120acc0231da5055e0118efe8097008c0254153804649120a8c023056200120a4c023067d051e0118cfa828b001401183bc8287008c794413f8046379a09dc023284904de011837a826b008c134413380463b5a098c0231d2104ae011893e824f008c7a64121957e001208fc30d000900260048004823b008c7ba411b804627da08cc023294d045e6018004822b008c7a0410f8046270a086ce230009042ea498004820f008c9fc40ffa782001207ed383000903e6011933481eb008c9bc40f1a56a0012077d277000903ae0118f4481d3235c00240e780464592072ced10009038e0118ebe81c31e3400240df9cb2001206ec4df0009036e35e800481ab1ad400240d38d5e0012068c6f90009033e37f800481931aac00240c18d52001205fc697000902f634a80048177137400240b780462baa05ac023138102ce0118afa815b008c16240ab80460712050c02312a1026e0118afe8123181c002408d80460afa045c6090009021e359800481071aec00240818d72001203fc02315e901e60118b0280ef1ac4002407389b60012038c023156501b6869800480d738e4541406595ee0012031c023037101860028023052e2c8202fc51f0a262e4202ec0050bce524c170405580462bba029c0230529009e0298005004e3a3c1fd8e2280a7009c02e805500a6009a02ec0630009014e00284dd012d014605d8202804f009c6e8805318d2001402880270d2a1ae43678e4a80a30014011802700ba341c02886950d721bfc0dc4051804e01440968dbc80a3009c0288dd080bb008c00280271ba207140ae86ff0d721a541e680539b7a01460658db2804f008c002913b18ea014426d802700a636f40bb805522d20ac461d8d07028a016c254816302421dda02dc023125a0b1c4974027800a136c89d805102ee015437c8e8f14fe)))) (q (q (ReplayFast.packedGroup 6 0x1c0098b9516ce033c5c4897f0022112c541947315a9004e01a86cd1ff5004606786d50d7e25fc83d800d27362e22004c0af019e00c400f86bf0b1207d400c8009000e004405180e70036004c4b08b410356131c53c8ce70a0a008a00dc03500621b3422e914a80131afc05781f500321a3c2c480cf0062002475680a3003a1b245418c5f2222006c0a68023932a480c03e401d819e1afc05781f500321a3c00e8961168206ac72084c710ce17d4037401d8d7e02bc0fa80128033007c5978633007d002605781f50012005636780cf0051004635f8007002218cc0094011819e2d3c4b08b41003a112c0084013803e00fa004c68f1d5a0044319800880231b3c067801f0daa25845a08ac10356131c28c82cf0379002600f86bf007d001e0048007002200242f3808b015e004c4a280a104fa25fa009c0110012004c32380af0116121c101808d003204fc011820b0b7602bc0458487040602342f38ee9040a0fcc6088d55043a02c409f802d084e40a43f3871f00d2019c1568635027a047400a402388f2011c54140199dd208141f98c0d1a7a34e48ed8d3a802b121c3ed813e80270044004802b0c8e004c04580af011a080c2438d3f027e02bc01585e71dd208141f98c1502c6354c6ab80b1084e16ec81492071e0e1f9a009c009000f00d401585af030a001a008c63d001200d400a80a101b2004c4a480af0b5e183c4bf81f51fde50f4820819901fe004200ac009015e18f43468015003207d40194019803201c4057802b0bce3cb40f387990b72008ca324033802602ca011c4950949006631e8327046e3eac00d4015802a03b4004802b09550056057823f0c8e1924322801503d607d40f680190036024c005401b8c7a08dc0974019866e4e442f2819b034e08a4400947b122d005631e80af047e002401a80330056179c323801505be1e7c3d0879b0efa1c643dd8225041638e482d89b9033e04441b580fb06662a1c18140138116004a00ac86127c650f40f382af0336010a008c6d51292008c031943c801300f43228015001202fc05d80d50d9a01b403a80af0d1a16bc36a9069002200642f684d716ce41ec5c489fb0896015c56a401980ea01b400880ab00c602ec02380af0032006c6958b67098e2e22008c0bb008e004200dc0af00ea01b4023801901761afc0fa801b1682317c01f401b815e07d405f80d50d9e1b3435f81ab029e50f45978ac1098e08dc4fa8d2b01d610ca00cc6bf12fe25e40a7896080130054057803d0b5e0b8c12c81670a7a18f4004801912fe25a40fa830a803302bc171807500322d9c5b081f5035646ec6754019815e0b8c16391bb0186018c68e4015807a1afc0248471002a02bc17180bf0b5e121c09b801b02ae006416382cf0bfe0112024c075015e01b402380bb150601244bf8a9f1712003495e4049815e121c1018a830bda1edc09b8d6315a204ac2638442807f12ac25280ed002e141c8db403d815e02842d7803d05c6015416382d3007e005405981f523aa011629e8d58807f04b4700403d8c8a02fc08580a100fe02ec06a86cd00da011c02a80b30a32131c2f681f51c2a358c1448286804f009c5a240018736000201cc2e5000100d6069800080670324000403181820002015c0870001007e03b8000803b007404891ba803b00c4019801f003a00ac0558329017a1b4457240338002007401580310066052c055816106f205142ea4033817a3f82018c003003a0014055802b065204ec0a9801f02aa1b4407380bd196200c408a830323262c9487380331fe63bac50a4031803a02ac015801f06521b443c585d729d900ae00e802981563ba47a5810f030605a2013c5151fb9007e0008005003a00fc055401d817a042c8dd4011835a1292002cf4b0955000e013801f012e00a442d80ed000a02fc001833306b200ac33e849b286600c4008801f040a03a2008c01f01d203c4120800501a211c4774815100c200dc07e804729ae0d4c04f82030c5a08a423b801102262a6c00e815704450046008815a8063404c04e8efa8057007c2524029803e00a406880bf19320d848c984a48053000400f80e9017e0b9407085c303c2009c00b8f370005009e255801f8176000400280af010e02fc8dd803b009e54dc29e80c30132000c1728063043d000e00280d10005006e0008143010a007c54e801b02ba00c200fc149089604c200dc085027e46243cc8e1f00362a743bf81308037000409f82cb066e121c3ce819904061b5418480bf00ba006c04380dd1a9e041c027401b817e033c032820501a900660428a648007006407740018242000c00080c2802b02ec0c240138af2070a000c0bb000100261e6809d014e063a001c001015602ec8b4913b009e013480c803b0132004c01394bf180241dc07940018056000c00a8001017a037c0488081011a007a000c02b017e020c1f98015017e020c04585e7009202340138001003600240718d9a8013012408681010011006e00a8203005202342a38a9b1a8a00f469b4001802a02fc041808d00020b3c01a801b008a53ac16780bf0106011417f80810d9e1884699832080370b3c05480bf01021b3c3668049021a006c10d82fb08d2189c029856d0096075201ac0490069000605480bf01021b340248015011a00e44e282a707fe000201cc10d02b202fc04086cd0106) (ReplayFast.packedGroup 4 0x1604e804e800300ac25580050032001c072806d0056002c252800d22b60ca407b90f90002386400781351d1a080c047905e801f3864298800a801b00ac01b400580560012005c003001a001c081800d01761294007801101da0034023800701ca01b424a80170036002c00a8ad28017141487786c1001646da00dc0070c6201aa00aceb71d360b2c3608c5f22a628b45968b3f218e2cf2008c00d017612aa007c00d017600da006c3dd007646ec008800d002a006c02f8021001e015200dc00d0ada006a00ac00d0ada00445c88ad3002a017c00dc013003300ac2384015800e015451b833728120d4c5454013802638446f782d523aa37f2009c01305ba0b9c8ea8de8802737dc1e991d51c0900462a291bb08e200ac01d856d01860f7400980630021004e2a2805f0a2a008402a8ac91d922792008cd251a5a0b7468a400d800e01cc2b740098ada34b43268026800f1b340af800d002a0024057801301a2033c00f800716a62e645c8807904d607d40d584c7175a00fa003c00d002a3ba400480af0026033c35f8007016601fc05b81f5098e1464319850b0fc202d402c911e801b034402a800716e5002606880a11312001e06786d50012001c008868f002625fc83d800d17121b640d584c710d1004601a86cd1ff62d9a003c0090c8a)) (q (ReplayFast.packedGroup 3 0x5aa005c0bb02d5000e00184a88013000c8dd80bb0949000e000800b000e19e4340811701aa128c00180ab01f2048c08740038006001c000867901aa02ec49c4003800e000433c80d501760f7400380010cf2035405d916909461ddc3e5867d0a7a16a400b8117000615b4340800b001a0efc0178009277600e40099171004a0102004c007000219e406a80bb22d2128c3bb800d001e1f2c1df802f0cfa14f42d481290011003e00380010cf2035405d9169181e3c72004c007000219e406a84a30eee1f2c05d83bf005e049400b8117000615b424d916701e6002418c85cf1bfe042402d400d800e000433c80d50176) (q (ReplayFast.packedGroup 1 0x141e68009001e004468c82d51a21004600482dd05ce343a007c0090002349c68e83d31a2d0016006800480170004003800b0185003600080bb000e) (ReplayFast.packedGroup 0 0x180070002039489d4001800a000403a4005801a0f740058063001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32274 : (runProg 6 (evenMask 217) (s32274,get4 s32274 0) p32274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h106 h107 h110 h117 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32274 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5054 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z6936 u28 28),Z1893,Z1893⟩,⟨(R Z2691 u56 56),Z7828,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z296,Z4079,Z296,Z296⟩,⟨(R u7 Z1135 7),Z5261,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z7170,Z2067,Z2067⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z517 u27 27),Z4627,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1392 91),(R (R Z5650 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7445 u28 28) u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z725 7),(R Z4892 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,(R (R Z5829 u56 56) u120 120),Z1651,Z1651⟩,⟨(R u121 Z2547 121),Z7630,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R Z5121 u84 84),Z977,Z977⟩,⟨Z1934,Z6970,Z1934,Z1934⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z7290,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z626,(R (R Z4721 u56 56) u120 120),Z626,Z626⟩,⟨(R Z1498 u125 125),Z5696,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2418,Z7476,Z2418,Z2418⟩,Z3375⟩,⟨⟨Z771,Z4923,Z771,Z771⟩,⟨(R u65 Z1704 65),(R (R Z5872 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,(R Z7705 u98 98),Z2590,Z2590⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5165 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z7002,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z364 71),Z4416,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5539 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2242,Z7334,Z2242,Z2242⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z654,(R Z4773 u76 76),Z654,Z654⟩,⟨(R Z1579 u27 27),(R (R Z5735 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2452 u107 107),Z7519,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3427⟩,⟨⟨(R Z805 u76 76),(R (R Z4988 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1792,Z6886,Z1792,Z1792⟩,⟨Z2640,(R Z7751 u28 28),Z2640,Z2640⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5227,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z7060 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2876 u120 120)⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1368 91),Z5587,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7400,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3242⟩,⟨⟨Z692,(R (R (R Z4856 u56 56) u76 76) u120 120),Z692,Z692⟩,⟨(R u91 Z1598 91),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2490,Z7561,Z2490,Z2490⟩,Z3458⟩,⟨⟨(R u65 Z851 65),(R Z5023 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,Z6906,Z1830,Z1830⟩,⟨Z2663,(R Z7768 u28 28),Z2663,Z2663⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5064 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),Z6944,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2706,Z7837,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z305 7),Z4097,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5277 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),(R Z7240 u98 98),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z3020 57)⟩,⟨⟨Z547,Z4644,Z547,Z547⟩,⟨Z1447,Z5656,Z1447,Z1447⟩,⟨(R u62 Z2358 62),(R Z7449 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3318⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1655,(R (R Z5840 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2560,(R Z7649 u28 28),Z2560,Z2560⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5136 u84 84),Z1023,Z1023⟩,⟨Z1940,Z6976,Z1940,Z1940⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z332 71),(R Z4219 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5311 u56 56) u120 120),Z1182,Z1182⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z7299 u98 98),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,Z3104⟩,⟨⟨Z632,Z4732,Z632,Z632⟩,⟨(R u126 Z1536 126),(R (R Z5706 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2426,Z7483,Z2426,Z2426⟩,Z3382⟩,⟨⟨Z776,Z4930,Z776,Z776⟩,⟨Z1735,Z6079,Z1735,Z1735⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7737 u28 28),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3593⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3862,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1088,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z7016,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2843⟩,⟨⟨(R u71 Z368 71),Z4439,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5558 u107 107),Z1235,Z1235⟩,⟨Z2250,Z7342,Z2250,Z2250⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1583,(R (R Z5740 u56 56) u120 120),Z1583,Z1583⟩,⟨Z2461,(R Z7527 u28 28),Z2461,Z2461⟩,Z3434⟩,⟨⟨(R Z810 u76 76),Z4994,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1814 u67 67),Z6890,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2646,(R Z7755 u28 28),Z2646,Z2646⟩,Z3635⟩⟩,⟨⟨⟨Z270,Z3885,Z270,Z270⟩,⟨Z1115,Z5234,Z1115,Z1115⟩,⟨Z2024,(R Z7074 u98 98),Z2024,Z2024⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4541 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2310,Z7408,Z2310,Z2310⟩,Z3255⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5806 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u110 110),(R Z7578 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3472⟩,⟨⟨Z859,Z5030,Z859,Z859⟩,⟨(R Z1844 u4 4),Z6919,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2668,(R Z7800 u98 98),Z2668,Z2668⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1911 117),Z6952,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2716 u84 84),Z7846,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4139 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5284 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),(R Z7255 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R (R Z4663 u56 56) u120 120),(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨(R Z1471 u30 30),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,(R Z7463 u98 98),Z2401,Z2401⟩,Z3323⟩,⟨⟨(R u71 Z748 71),(R Z4910 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R (R Z5851 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2573,(R (R Z7689 u28 28) u98 98),Z2573,Z2573⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1051,Z1051⟩,⟨Z1960,Z6981,Z1960,Z1960⟩,Z2772⟩,⟨⟨(R u7 Z337 7),(R (R Z4243 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,Z5515,Z1203,Z1203⟩,⟨Z2196,Z7308,Z2196,Z2196⟩,Z3116⟩,⟨⟨Z644,(R (R (R Z4748 u56 56) u76 76) u120 120),Z644,Z644⟩,⟨(R Z1547 u90 90),(R Z5723 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2435,(R Z7502 u28 28),Z2435,Z2435⟩,Z3388⟩,⟨⟨Z783,Z4968,Z783,Z783⟩,⟨Z1767,Z6359,Z1767,Z1767⟩,⟨Z2619,(R (R Z7742 u28 28) u98 98),Z2619,Z2619⟩,Z3609⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R Z1097 u30 30),(R Z5182 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),Z7024,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u1 Z389 1),Z4467,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5566,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2260,Z7364,Z2260,Z2260⟩,(R u126 Z3208 126)⟩,⟨⟨Z679,(R (R (R Z4835 u56 56) u76 76) u120 120),Z679,Z679⟩,⟨Z1588,(R (R Z5750 u56 56) u120 120),Z1588,Z1588⟩,⟨(R Z2475 u64 64),(R Z7539 u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3445⟩,⟨⟨(R u1 Z823 1),(R Z5003 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z6894,Z1818,Z1818⟩,⟨Z2655,(R Z7759 u28 28),Z2655,Z2655⟩,Z3645⟩⟩,⟨⟨⟨Z288,(R Z4023 u76 76),Z288,Z288⟩,⟨Z1123,(R (R Z5244 u56 56) u120 120),Z1123,Z1123⟩,⟨Z2052,(R Z7085 u28 28),Z2052,Z2052⟩,(R u57 Z2946 57)⟩,⟨⟨(R u26 Z452 26),(R Z4591 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u91 Z1378 91),(R Z5623 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2320,Z7421,Z2320,Z2320⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z710 7),(R Z4877 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1637,Z1637⟩,⟨Z2507,(R Z7591 u28 28),Z2507,Z2507⟩,Z3503⟩,⟨⟨(R u26 Z875 26),Z5036,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1853 68),(R Z6924 u98 98),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2675,(R Z7810 u98 98),Z2675,Z2675⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z961 91),(R Z5107 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1925,(R Z6961 u28 28),Z1925,Z1925⟩,(R u117 Z2748 117)⟩,⟨⟨(R u71 Z320 71),(R Z4163 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5291,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7274,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z609,(R (R Z4683 u56 56) u120 120),Z609,Z609⟩,⟨Z1490,(R (R Z5690 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2407,Z7469,Z2407,Z2407⟩,Z3337⟩,⟨⟨Z758,(R Z4916 u84 84),Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R Z5861 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u58 58),(R Z7693 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5159 u84 84) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u110 110),(R Z6995 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u7 Z344 7),Z4391,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,Z5530,Z1210,Z1210⟩,⟨Z2210,Z7320,Z2210,Z2210⟩,(R Z3120 u122 122)⟩,⟨⟨Z650,(R (R Z4762 u76 76) u84 84),Z650,Z650⟩,⟨Z1563,(R (R Z5729 u56 56) u120 120),Z1563,Z1563⟩,⟨(R Z2448 u107 107),(R Z7514 u98 98),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3415⟩,⟨⟨Z798,(R (R Z4976 u56 56) u120 120),Z798,Z798⟩,⟨Z1788,(R Z6555 u28 28),Z1788,Z1788⟩,⟨Z2626,(R (R Z7746 u28 28) u98 98),Z2626,Z2626⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5192 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z7035,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4504 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5578 u56 56) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2279 106),Z7385,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3232 u64 64)⟩,⟨⟨Z684,(R Z4842 u76 76),Z684,Z684⟩,⟨(R u91 Z1592 91),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2485,Z7550,Z2485,Z2485⟩,Z3451⟩,⟨⟨(R u65 Z843 65),(R (R Z5009 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,Z6898,Z1823,Z1823⟩,⟨Z2659,(R Z7764 u28 28),Z2659,Z2659⟩,Z3653⟩⟩,⟨⟨⟨Z292,(R Z4047 u76 76),Z292,Z292⟩,⟨Z1127,Z5250,Z1127,Z1127⟩,⟨(R Z2056 u56 56),Z7154,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4612 u56 56) u107 107) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1388 91),Z5638,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,Z7437,Z2336,Z2336⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,(R (R Z5820 u56 56) u120 120),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7595 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3509⟩,⟨⟨(R u26 Z884 26),Z5042,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u68 Z1863 68),Z6930,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2682,(R Z7816 u98 98),Z2682,Z2682⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3752,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5056,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R Z6938 u98 98),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2694,Z7829,Z2694,Z2694⟩⟩,⟨⟨Z298,(R Z4087 u107 107),Z298,Z298⟩,⟨(R u7 Z1137 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,Z7186,Z2069,Z2069⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z518 u27 27),(R (R Z4637 u56 56) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1393 91),(R (R Z5651 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7446 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z733 71),(R Z4893 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,(R (R Z5835 u56 56) u120 120),Z1652,Z1652⟩,⟨(R u121 Z2548 121),(R Z7633 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3793,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,(R (R (R Z5124 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨Z1935,(R Z6972 u28 28),Z1935,Z1935⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z326 71),Z4199,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5302,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2166 106),Z7293,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z628,(R (R Z4723 u56 56) u120 120),Z628,Z628⟩,⟨(R Z1499 u125 125),(R (R Z5699 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2420,Z7477,Z2420,Z2420⟩,Z3376⟩,⟨⟨Z773,Z4925,Z773,Z773⟩,⟨(R Z1706 u98 98),Z6031,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2599,Z7714,Z2599,Z2599⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5166 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z7003,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4419,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1232 u120 120),Z5540,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2247,Z7336,Z2247,Z2247⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z657,(R Z4776 u76 76),Z657,Z657⟩,⟨(R u91 Z1580 91),Z5736,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2453 u107 107),Z7520,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3428⟩,⟨⟨(R Z806 u76 76),Z4990,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,Z6887,Z1794,Z1794⟩,⟨Z2643,(R Z7752 u28 28),Z2643,Z2643⟩,Z3620⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1110,Z5228,Z1110,Z1110⟩,⟨(R u71 Z2021 71),Z7061,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z427 65),Z4527,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1369 91),Z5590,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2295,(R Z7401 u28 28),Z2295,Z2295⟩,Z3245⟩,⟨⟨(R Z700 u110 110),(R (R Z4868 u76 76) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1603,(R Z5800 u107 107),Z1603,Z1603⟩,⟨Z2497,Z7562,Z2497,Z2497⟩,Z3469⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,Z6908,Z1832,Z1832⟩,⟨Z2664,Z7778,Z2664,Z2664⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨(R u117 Z1903 117),Z6947,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2713 u120 120),Z7838,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4099,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5278 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2078,Z7241,Z2078,Z2078⟩,(R u57 Z3021 57)⟩,⟨⟨Z550,Z4647,Z550,Z550⟩,⟨Z1461,Z5657,Z1461,Z1461⟩,⟨(R u62 Z2362 62),(R Z7450 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3319⟩,⟨⟨(R u71 Z742 71),(R Z4904 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,Z5842,Z1656,Z1656⟩,⟨Z2564,(R Z7650 u28 28),Z2564,Z2564⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5140 u84 84),Z1044,Z1044⟩,⟨Z1948,Z6978,Z1948,Z1948⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4223,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1187,Z5312,Z1187,Z1187⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z7300,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,Z3106⟩,⟨⟨Z635,(R Z4739 u76 76),Z635,Z635⟩,⟨(R u126 Z1541 126),(R Z5717 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,Z7484,Z2429,Z2429⟩,Z3384⟩,⟨⟨Z777,Z4931,Z777,Z777⟩,⟨(R Z1736 u42 42),(R Z6311 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z7738 u28 28),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3595⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3863,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1089,(R Z5176 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1992 7),Z7020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u71 Z369 71),Z4443,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5560,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2251,Z7347,Z2251,Z2251⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R Z676 u30 30),(R Z4826 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u91 Z1584 91),Z5741,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2463,(R Z7528 u28 28),Z2463,Z2463⟩,Z3437⟩,⟨⟨Z811,Z4995,Z811,Z811⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6891 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2649,(R Z7756 u28 28),Z2649,Z2649⟩,Z3641⟩⟩,⟨⟨⟨Z284,Z3886,Z284,Z284⟩,⟨Z1118,Z5236,Z1118,Z1118⟩,⟨Z2030,Z7075,Z2030,Z2030⟩,(R u57 Z2942 57)⟩,⟨⟨Z436,(R (R Z4543 u56 56) u120 120),Z436,Z436⟩,⟨(R u91 Z1375 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2316,Z7409,Z2316,Z2316⟩,Z3256⟩,⟨⟨(R Z704 u110 110),(R (R Z4874 u76 76) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u110 110),(R Z7588 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3491⟩,⟨⟨Z864,Z5031,Z864,Z864⟩,⟨Z1849,Z6920,Z1849,Z1849⟩,⟨Z2669,(R Z7801 u98 98),Z2669,Z2669⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),(R Z5071 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1914 117),Z6953,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7847,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4143 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5285,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u120 120),(R Z7256 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z569 u28 28),Z4665,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1472 u30 30),(R Z5678 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,(R Z7464 u98 98),Z2402,Z2402⟩,Z3326⟩,⟨⟨(R u71 Z749 71),(R Z4913 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5852,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z7690 u28 28),Z2576,Z2576⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1053 117),(R Z5146 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,(R Z6982 u28 28),Z1966,Z1966⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z338 7),Z4251,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R (R Z5518 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,Z7314,Z2198,Z2198⟩,Z3117⟩,⟨⟨Z646,(R Z4750 u76 76),Z646,Z646⟩,⟨Z1553,(R Z5724 u107 107),Z1553,Z1553⟩,⟨Z2437,Z7506,Z2437,Z2437⟩,Z3390⟩,⟨⟨Z787,Z4971,Z787,Z787⟩,⟨Z1770,Z6379,Z1770,Z1770⟩,⟨Z2620,(R (R Z7743 u28 28) u98 98),Z2620,Z2620⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),Z7025,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u1 Z392 1),Z4469,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5569 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2261,Z7377,Z2261,Z2261⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z680,(R Z4837 u76 76),Z680,Z680⟩,⟨Z1589,(R (R Z5751 u56 56) u120 120),Z1589,Z1589⟩,⟨(R Z2477 u64 64),(R Z7542 u98 98),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3446⟩,⟨⟨(R u1 Z825 1),Z5004,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,⟨Z2656,(R Z7760 u28 28),Z2656,Z2656⟩,Z3647⟩⟩,⟨⟨⟨Z289,(R (R (R Z4037 u56 56) u76 76) u120 120),Z289,Z289⟩,⟨Z1124,Z5245,Z1124,Z1124⟩,⟨(R Z2053 u56 56),(R Z7097 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z462 u42 42),(R Z4595 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1384 91),(R (R Z5629 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2321,(R Z7424 u28 28),Z2321,Z2321⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1638,Z1638⟩,⟨(R u57 Z2509 57),(R Z7592 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3505⟩,⟨⟨Z877,(R (R Z5039 u56 56) u120 120),Z877,Z877⟩,⟨(R u68 Z1854 68),Z6925,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2676,(R Z7812 u98 98),Z2676,Z2676⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5109 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1927,Z6964,Z1927,Z1927⟩,(R u117 Z2749 117)⟩,⟨⟨(R u71 Z321 71),(R Z4168 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5292,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7281,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z620,(R (R Z4684 u56 56) u120 120),Z620,Z620⟩,⟨(R Z1495 u125 125),Z5691,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2408,Z7470,Z2408,Z2408⟩,Z3341⟩,⟨⟨Z764,(R (R (R Z4918 u56 56) u84 84) u120 120),Z764,Z764⟩,⟨(R u65 Z1700 65),(R (R Z5866 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u58 58),(R Z7694 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6996 u28 28),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4409 u56 56) u120 120),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1222,Z5534,Z1222,Z1222⟩,⟨Z2212,(R Z7322 u28 28),Z2212,Z2212⟩,(R Z3121 u122 122)⟩,⟨⟨Z651,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z651,Z651⟩,⟨Z1569,Z5730,Z1569,Z1569⟩,⟨(R Z2449 u107 107),Z7515,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3422⟩,⟨⟨Z799,Z4979,Z799,Z799⟩,⟨Z1789,Z6695,Z1789,Z1789⟩,⟨Z2632,(R Z7748 u28 28),Z2632,Z2632⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5223,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z7036,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u65 Z418 65),Z4508,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5584 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2280 106),Z7386,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3233 u64 64)⟩,⟨⟨Z686,(R Z4843 u76 76),Z686,Z686⟩,⟨Z1594,(R Z5794 u107 107),Z1594,Z1594⟩,⟨Z2486,Z7557,Z2486,Z2486⟩,Z3452⟩,⟨⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,Z6899,Z1824,Z1824⟩,⟨Z2660,(R Z7765 u28 28),Z2660,Z2660⟩,Z3661⟩⟩,⟨⟨⟨Z293,Z4055,Z293,Z293⟩,⟨Z1128,(R (R Z5255 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2057,Z7156,Z2057,Z2057⟩,(R u121 Z2957 121)⟩,⟨⟨Z493,(R Z4619 u107 107),Z493,Z493⟩,⟨(R u91 Z1389 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,Z7439,Z2339,Z2339⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z720 7),(R Z4887 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,Z5821,Z1646,Z1646⟩,⟨(R u121 Z2541 121),(R Z7596 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3510⟩,⟨⟨Z887,(R (R Z5044 u56 56) u120 120),Z887,Z887⟩,⟨(R u68 Z1864 68),Z6931,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2686,Z7823,Z2686,Z2686⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R Z5060 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1897 u53 53),Z6939,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2695,Z7830,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z302 7),Z4091,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z5266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,(R Z7217 u28 28),Z2071,Z2071⟩,Z3018⟩,⟨⟨(R Z519 u27 27),(R (R Z4639 u56 56) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1427 91),Z5652,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2351 62),(R Z7447 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1653,(R (R Z5836 u56 56) u120 120),Z1653,Z1653⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7646 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3528⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3795,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z5125 u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1936,Z6973,Z1936,Z1936⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z330 71),Z4208,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z7295,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z629,(R (R Z4724 u56 56) u120 120),Z629,Z629⟩,⟨(R u126 Z1530 126),Z5700,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2423,Z7480,Z2423,Z2423⟩,Z3378⟩,⟨⟨Z774,Z4926,Z774,Z774⟩,⟨Z1724,Z6055,Z1724,Z1724⟩,⟨(R (R Z2607 u98 98) u122 122),Z7730,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z7006,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2825⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4427,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2248,Z7337,Z2248,Z2248⟩,(R u62 Z3181 62)⟩,⟨⟨Z663,(R (R (R Z4781 u56 56) u76 76) u120 120),Z663,Z663⟩,⟨Z1581,Z5737,Z1581,Z1581⟩,⟨Z2454,(R Z7524 u28 28),Z2454,Z2454⟩,Z3430⟩,⟨⟨(R Z807 u76 76),Z4991,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1797,Z6888,Z1797,Z1797⟩,⟨Z2644,(R Z7753 u28 28),Z2644,Z2644⟩,Z3632⟩⟩,⟨⟨⟨Z267,Z3882,Z267,Z267⟩,⟨Z1112,(R (R Z5232 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u71 Z2022 71),Z7066,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z428 65),Z4528,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),Z5591,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2297,Z7405,Z2297,Z2297⟩,Z3246⟩,⟨⟨(R Z701 u110 110),(R (R Z4869 u76 76) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1606,(R Z5801 u107 107),Z1606,Z1606⟩,⟨Z2499,Z7564,Z2499,Z2499⟩,Z3470⟩,⟨⟨(R u65 Z854 65),(R Z5028 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z6911,Z1835,Z1835⟩,⟨Z2665,(R Z7798 u98 98),Z2665,Z2665⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R Z5066 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1905 117),Z6948,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7843,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4111 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),Z7243,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3029 57)⟩,⟨⟨Z553,Z4651,Z553,Z553⟩,⟨(R Z1469 u30 30),(R (R Z5660 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2364 62),(R Z7451 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3321⟩,⟨⟨(R u71 Z745 71),(R Z4907 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1657,(R (R Z5844 u56 56) u120 120),Z1657,Z1657⟩,⟨Z2566,Z7669,Z2566,Z2566⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z5141 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1949,Z6979,Z1949,Z1949⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1193,Z5509,Z1193,Z1193⟩,⟨Z2191,Z7301,Z2191,Z2191⟩,Z3114⟩,⟨⟨Z637,(R (R Z4742 u76 76) u107 107),Z637,Z637⟩,⟨(R u126 Z1542 126),(R Z5718 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2430,Z7486,Z2430,Z2430⟩,Z3385⟩,⟨⟨Z780,Z4932,Z780,Z780⟩,⟨(R Z1738 u42 42),Z6335,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z7739 u28 28),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3864,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1092,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1092,Z1092⟩,⟨(R u7 Z1993 7),Z7021,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R u71 Z370 71),(R (R Z4459 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5563 u56 56) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2252,(R Z7356 u28 28),Z2252,Z2252⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z677 u30 30),(R Z4827 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1585 91),Z5742,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2469,(R Z7529 u28 28),Z2469,Z2469⟩,Z3441⟩,⟨⟨(R u1 Z814 1),Z4996,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6892,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2651,(R Z7757 u28 28),Z2651,Z2651⟩,Z3642⟩⟩,⟨⟨⟨Z285,(R Z3999 u76 76),Z285,Z285⟩,⟨Z1119,Z5239,Z1119,Z1119⟩,⟨Z2041,Z7077,Z2041,Z2041⟩,(R u57 Z2944 57)⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨(R u91 Z1376 91),(R Z5619 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2318,Z7412,Z2318,Z2318⟩,Z3257⟩,⟨⟨Z705,(R (R Z4875 u76 76) u107 107),Z705,Z705⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5809 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R (R Z7589 u28 28) u98 98),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3500⟩,⟨⟨(R u26 Z866 26),(R (R Z5033 u56 56) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1850,(R Z6922 u28 28),Z1850,Z1850⟩,⟨Z2670,(R Z7808 u98 98),Z2670,Z2670⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),(R Z5072 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1919,Z6955,Z1919,Z1919⟩,⟨(R (R Z2718 u84 84) u120 120),Z7849,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4155 u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5286,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z7268 u98 98),Z2083,Z2083⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4671,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1485,(R (R Z5684 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2404,(R Z7465 u98 98),Z2404,Z2404⟩,Z3328⟩,⟨⟨(R u71 Z751 71),(R Z4914 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R (R Z5854 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,(R Z7691 u28 28),Z2579,Z2579⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5147 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1971 u98 98) u110 110),Z6986,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z342 7),Z4371,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),Z5519,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2207,Z7316,Z2207,Z2207⟩,(R Z3118 u122 122)⟩,⟨⟨Z647,(R (R Z4751 u76 76) u84 84),Z647,Z647⟩,⟨Z1555,Z5725,Z1555,Z1555⟩,⟨Z2441,Z7509,Z2441,Z2441⟩,Z3412⟩,⟨⟨Z788,Z4972,Z788,Z788⟩,⟨Z1773,Z6395,Z1773,Z1773⟩,⟨Z2623,(R (R Z7744 u28 28) u98 98),Z2623,Z2623⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),Z7026,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u1 Z395 1),Z4483,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R (R Z5574 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2262,Z7379,Z2262,Z2262⟩,Z3211⟩,⟨⟨Z681,(R Z4838 u76 76),Z681,Z681⟩,⟨(R u91 Z1590 91),Z5752,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2478 u64 64),Z7547,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3447⟩,⟨⟨(R u1 Z827 1),Z5005,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,Z6896,Z1820,Z1820⟩,⟨Z2657,(R Z7761 u28 28),Z2657,Z2657⟩,Z3649⟩⟩,⟨⟨⟨Z290,(R (R (R Z4039 u56 56) u76 76) u120 120),Z290,Z290⟩,⟨Z1125,Z5247,Z1125,Z1125⟩,⟨(R Z2054 u56 56),(R Z7132 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u106 Z473 106),(R Z4599 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u91 Z1385 91),(R (R Z5635 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2332,(R Z7434 u28 28),Z2332,Z2332⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z714 7),(R Z4882 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5816 u107 107),Z1640,Z1640⟩,⟨(R u57 Z2516 57),(R Z7593 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3506⟩,⟨⟨(R u26 Z879 26),Z5040,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1861,Z6926,Z1861,Z1861⟩,⟨Z2680,(R Z7813 u98 98),Z2680,Z2680⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R (R Z5112 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7285,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z621,Z4691,Z621,Z621⟩,⟨(R Z1496 u125 125),Z5693,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2409,Z7472,Z2409,Z2409⟩,Z3372⟩,⟨⟨Z769,(R Z4919 u84 84),Z769,Z769⟩,⟨(R u65 Z1701 65),(R (R Z5867 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u58 58),(R Z7695 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R (R Z5163 u84 84) u107 107),Z1070,Z1070⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z6998 u28 28),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z4411 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),Z5535,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2213,Z7326,Z2213,Z2213⟩,(R Z3123 u122 122)⟩,⟨⟨Z652,(R (R Z4766 u76 76) u84 84),Z652,Z652⟩,⟨(R Z1574 u27 27),Z5732,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2450 u107 107),Z7517,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3424⟩,⟨⟨Z800,Z4980,Z800,Z800⟩,⟨Z1790,Z6884,Z1790,Z1790⟩,⟨Z2634,(R Z7749 u28 28),Z2634,Z2634⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z5224,Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z7051,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2868⟩,⟨⟨(R u65 Z421 65),(R Z4519 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5585 u56 56) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u106 Z2282 106),Z7393,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3234 u64 64)⟩,⟨⟨Z689,(R (R (R Z4846 u56 56) u76 76) u120 120),Z689,Z689⟩,⟨Z1595,(R Z5795 u107 107),Z1595,Z1595⟩,⟨Z2487,Z7558,Z2487,Z2487⟩,Z3454⟩,⟨⟨(R u65 Z847 65),Z5011,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,Z6900,Z1826,Z1826⟩,⟨Z2661,(R Z7766 u28 28),Z2661,Z2661⟩,Z3663⟩⟩,⟨⟨⟨Z294,Z4067,Z294,Z294⟩,⟨Z1129,(R Z5259 u107 107),Z1129,Z1129⟩,⟨Z2058,Z7158,Z2058,Z2058⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z514 u27 27),Z4623,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1390 91),Z5642,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7440,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z722 7),(R Z4888 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R (R Z5825 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u121 Z2542 121),(R Z7605 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3512⟩,⟨⟨Z897,Z5046,Z897,Z897⟩,⟨(R Z1865 u98 98),Z6934,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2687 u56 56),Z7824,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3755,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5062 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,Z6940,Z1899,Z1899⟩,⟨Z2700,Z7833,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z304 7),Z4095,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5267,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R Z7238 u28 28),Z2074,Z2074⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4640 u56 56) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5655,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2356 62),(R Z7448 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3317⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1654,Z5837,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7647 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3530⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R (R Z996 u4 4) u28 28),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1937,Z6975,Z1937,Z1937⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z331 71),Z4211,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,(R (R Z5310 u56 56) u120 120),Z1177,Z1177⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z7297 u28 28),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z631,(R (R Z4727 u56 56) u120 120),Z631,Z631⟩,⟨(R u126 Z1535 126),(R (R Z5705 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2425,Z7481,Z2425,Z2425⟩,Z3380⟩,⟨⟨Z775,Z4929,Z775,Z775⟩,⟨(R Z1734 u42 42),Z6059,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2608 u122 122),(R Z7734 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3861,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1083,(R Z5172 u84 84),Z1083,Z1083⟩,⟨(R u7 Z1987 7),(R Z7010 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2842⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4435 u107 107),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5557 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2249,Z7341,Z2249,Z2249⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z673 u30 30),(R Z4782 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1582,Z5738,Z1582,Z1582⟩,⟨Z2459,(R Z7526 u28 28),Z2459,Z2459⟩,Z3433⟩,⟨⟨(R Z809 u76 76),(R Z4993 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6889,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2645,(R Z7754 u28 28),Z2645,Z2645⟩,Z3633⟩⟩,⟨⟨⟨Z269,Z3883,Z269,Z269⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z7072 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z430 65),Z4531,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),Z5592,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2308,Z7407,Z2308,Z2308⟩,Z3254⟩,⟨⟨(R Z702 u110 110),(R (R Z4870 u76 76) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1614,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1614,Z1614⟩,⟨(R Z2501 u110 110),(R Z7568 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3471⟩,⟨⟨(R u65 Z856 65),Z5029,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1839,Z6915,Z1839,Z1839⟩,⟨Z2666,(R Z7799 u98 98),Z2666,Z2666⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5067 u84 84),Z940,Z940⟩,⟨(R u117 Z1909 117),(R Z6949 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7844,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4119,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R Z5283 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),(R Z7252 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3030 57)⟩,⟨⟨Z559,(R (R Z4661 u56 56) u120 120),Z559,Z559⟩,⟨(R Z1470 u30 30),(R Z5673 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2368 62),(R Z7461 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3322⟩,⟨⟨(R u71 Z746 71),(R Z4908 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,(R (R Z5850 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2572,(R Z7688 u28 28),Z2572,Z2572⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u53 53),(R Z5142 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1954,Z6980,Z1954,Z1954⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z336 7),(R (R Z4241 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,Z5510,Z1199,Z1199⟩,⟨Z2194,Z7305,Z2194,Z2194⟩,Z3115⟩,⟨⟨Z641,(R Z4746 u76 76),Z641,Z641⟩,⟨(R u126 Z1546 126),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2431,(R Z7491 u28 28),Z2431,Z2431⟩,Z3386⟩,⟨⟨Z782,(R (R Z4934 u56 56) u120 120),Z782,Z782⟩,⟨Z1765,Z6343,Z1765,Z1765⟩,⟨Z2613,(R (R Z7741 u28 28) u98 98),Z2613,Z2613⟩,Z3606⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3866,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1095,(R Z5181 u84 84),Z1095,Z1095⟩,⟨(R u7 Z1995 7),Z7023,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2850 u56 56)⟩,⟨⟨Z387,Z4464,Z387,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5565,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2259,(R Z7360 u28 28),Z2259,Z2259⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z678 u30 30),(R (R Z4829 u76 76) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u91 Z1586 91),(R (R Z5744 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2472,Z7537,Z2472,Z2472⟩,Z3443⟩,⟨⟨(R u1 Z817 1),(R (R Z4999 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6893 u98 98),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2652,(R Z7758 u28 28),Z2652,Z2652⟩,Z3644⟩⟩,⟨⟨⟨Z287,(R Z4019 u76 76),Z287,Z287⟩,⟨Z1121,Z5241,Z1121,Z1121⟩,⟨Z2048,Z7080,Z2048,Z2048⟩,(R u57 Z2945 57)⟩,⟨⟨(R u26 Z443 26),Z4551,(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u91 Z1377 91),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2319,(R Z7413 u28 28),Z2319,Z2319⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z707 7),(R Z4876 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5810 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R Z7590 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3501⟩,⟨⟨(R u26 Z873 26),Z5035,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u68 Z1851 68),Z6923,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2674,(R Z7809 u98 98),Z2674,Z2674⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R Z5102 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,Z6959,Z1924,Z1924⟩,(R u117 Z2746 117)⟩,⟨⟨(R u71 Z318 71),(R Z4159 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z7270 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z599,(R (R Z4681 u56 56) u120 120),Z599,Z599⟩,⟨Z1487,Z5687,Z1487,Z1487⟩,⟨Z2406,(R Z7466 u98 98),Z2406,Z2406⟩,Z3333⟩,⟨⟨Z754,(R Z4915 u84 84),Z754,Z754⟩,⟨(R u1 Z1672 1),(R (R Z5860 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u58 58),(R Z7692 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5158 u84 84) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z6993 u28 28) u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z343 7),(R Z4387 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u56 56),(R (R Z5529 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2209,Z7318,Z2209,Z2209⟩,(R Z3119 u122 122)⟩,⟨⟨Z649,(R (R Z4756 u76 76) u84 84),Z649,Z649⟩,⟨Z1557,Z5726,Z1557,Z1557⟩,⟨Z2443,(R Z7512 u28 28),Z2443,Z2443⟩,Z3413⟩,⟨⟨Z794,Z4973,Z794,Z794⟩,⟨Z1787,(R Z6411 u28 28),Z1787,Z1787⟩,⟨Z2625,(R (R Z7745 u28 28) u98 98),Z2625,Z2625⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2010 71),Z7032,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z4503 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5576,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u42 42),Z7384,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3231⟩,⟨⟨Z683,(R (R Z4840 u76 76) u107 107),Z683,Z683⟩,⟨(R u91 Z1591 91),(R Z5790 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2480 u64 64),Z7548,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3449⟩,⟨⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z6897,Z1821,Z1821⟩,⟨Z2658,(R Z7763 u28 28),Z2658,Z2658⟩,Z3651⟩⟩,⟨⟨⟨Z291,(R (R (R Z4040 u56 56) u76 76) u120 120),Z291,Z291⟩,⟨Z1126,(R Z5249 u107 107),Z1126,Z1126⟩,⟨(R Z2055 u56 56),(R Z7135 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u91 Z1386 91),Z5637,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2334,(R Z7436 u98 98),Z2334,Z2334⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z716 7),(R Z4883 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,Z5817,Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z7594 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3508⟩,⟨⟨(R u26 Z882 26),Z5041,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1862 68),Z6929,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,(R Z7815 u98 98),Z2681,Z2681⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,(R Z5113 u84 84),Z974,Z974⟩,⟨Z1931,Z6969,Z1931,Z1931⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z7288,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3071⟩,⟨⟨Z625,(R (R Z4699 u56 56) u120 120),Z625,Z625⟩,⟨(R Z1497 u125 125),(R (R Z5695 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2413,Z7475,Z2413,Z2413⟩,Z3373⟩,⟨⟨Z770,(R Z4920 u84 84),Z770,Z770⟩,⟨(R u65 Z1703 65),Z5868,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u58 58),(R Z7696 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5164 u84 84) u107 107),Z1076,Z1076⟩,⟨Z1977,(R Z6999 u28 28),Z1977,Z1977⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4412 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5536,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2215,Z7332,Z2215,Z2215⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z653,(R Z4771 u76 76),Z653,Z653⟩,⟨(R Z1578 u27 27),Z5733,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2451,Z7518,Z2451,Z2451⟩,Z3425⟩,⟨⟨Z804,(R Z4982 u107 107),Z804,Z804⟩,⟨Z1791,Z6885,Z1791,Z1791⟩,⟨Z2635,(R Z7750 u28 28),Z2635,Z2635⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R Z5226 u107 107),Z1107,Z1107⟩,⟨(R u71 Z2018 71),(R Z7058 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2869⟩,⟨⟨(R u65 Z422 65),Z4523,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5586,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,Z7398,Z2285,Z2285⟩,(R Z3235 u64 64)⟩,⟨⟨Z690,(R Z4847 u76 76),Z690,Z690⟩,⟨(R u91 Z1597 91),(R Z5796 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2489,Z7559,Z2489,Z2489⟩,Z3456⟩,⟨⟨(R u65 Z849 65),(R Z5022 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,Z6905,Z1829,Z1829⟩,⟨Z2662,(R Z7767 u28 28),Z2662,Z2662⟩,Z3665⟩⟩,⟨⟨⟨Z295,Z4071,Z295,Z295⟩,⟨(R u7 Z1132 7),Z5260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,Z7161,Z2061,Z2061⟩,(R u121 Z2962 121)⟩,⟨⟨Z515,Z4624,Z515,Z515⟩,⟨(R u91 Z1391 91),(R (R Z5644 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7442,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,Z5827,Z1650,Z1650⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7614,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3519⟩,⟨⟨Z909,(R (R Z5048 u56 56) u120 120),Z909,Z909⟩,⟨Z1871,Z6935,Z1871,Z1871⟩,⟨(R Z2689 u56 56),Z7825,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32274 ok32274)
