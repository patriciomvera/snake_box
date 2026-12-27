import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34066 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 9150449837458353291292) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 1008922871206674490) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9003074083391570215076) (lf 7969786155846221561878) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 3375481) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 15435874344) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 131956697071716) (lf 1728595) (lf 1728595)) (node (lf 13503584177088541540430) (lf 7305703377987562766374) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1220629) (lf 1105978) (lf 1220629) (lf 1220629)) (node (lf 100067571941522) (lf 9371972904725949218860) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 1103500666968145956) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1071965570347958342) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830093) (lf 14630469656) (lf 2214830093) (lf 2214830093)) (node (lf 140200686117023) (lf 1080987063388209204) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658228184424395685918) (lf 972854492306014220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211535))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 8265105201110486532124) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698537163) (lf 1144046255204073530) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 6493992588950267789338) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961593105864873607178) (lf 85763786211339) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 4228259887) (lf 1035953265466703912) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 9371954912317672259668) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718415) (lf 1071947978161913894) (lf 17114718415) (lf 17114718415))) (node (node (lf 30238650343447) (lf 85765396856856) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 119852807700532) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930389) (lf 1103500669115629636) (lf 136904298930389) (lf 136904298930389)) (lf 206716307046488)) (node (node (lf 2214846491) (lf 1008926169741606936) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 112162400469046) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161194702) (lf 7010483405318030360596) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195163))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 3892740136) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 123158993305676) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738601) (lf 7969876233336327274528) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187857) (lf 3892641803) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1144008871808237612) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 9150621011627589025888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124990128) (lf 999903583229689918) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143619768341) (lf 327704) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644513974) (lf 14630469684) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 7305577262904345001996) (lf 122610379350171) (lf 122610379350171)) (lf 140204310388959)) (node (node (lf 14966579355) (lf 7822194192156302082076) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8486466144289054965814) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 7969786154746709934100) (lf 123710025179297) (lf 123710025179297)) (lf 3457321))) (node (node (node (lf 145138219352068) (lf 3309929) (lf 145138219352068) (lf 145138219352068)) (node (lf 1400875) (lf 112155286781992) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 125358687682646) (lf 6375989319) (lf 6375989319)) (node (lf 130857051963562) (lf 7010555471708161441828) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1543675923) (lf 1138740) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 8855301941074556616748) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 134699570495500) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 122058139566174) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 126450682724376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434221) (lf 1026937269984591924) (lf 434221) (lf 434221)) (node (lf 15101304989) (lf 7969687071156861091852) (lf 15101304989) (lf 15101304989)) (lf 3482023)) (node (node (lf 106113677893777) (lf 1144000075715215388) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 14362001466) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 6493974572352735019030) (lf 15504007331) (lf 15504007331)) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3244363) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 119857237147676) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 981902372551442490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616103) (lf 101165136936982) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 1117004865827602472) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151123) (lf 136354877866086) (lf 5839151123) (lf 5839151123)) (node (lf 13503584176538181550126) (lf 882806693175001126) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801187861) (lf 116553870163979) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 954863182198259764) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 134702523826218) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 972888577166475338) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506840682651) (lf 16107044888) (lf 121506840682651) (lf 121506840682651)) (node (lf 1144019871287656622) (lf 1117018059967332404) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862875) (lf 6493929535256949604372) (lf 140202833862875) (lf 140202833862875)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 9371954881531346681884) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 125357211287616) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071983720075411622) (lf 999900282681540634) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433745) (lf 119852807421963) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1080990361923141672) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 8486511197877514797142) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762097385646) (lf 972878685991010346) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10256777031044749778962) (lf 954848888546885656) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 105015642742935) (lf 131948912001076) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006221012) (lf 134704670769240) (lf 136354006221012) (lf 136354006221012)) (lf 1121531563521802424)) (node (node (lf 2080595991) (lf 1117018059967332376) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 126456051843126) (lf 106115624206496) (lf 106115624206496)) (node (lf 9371954918370892693662) (lf 6125057704176870785044) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 116553870114856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062962225558880396) (lf 136353133035596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960227) (lf 8191327234213792120864) (lf 16040960227) (lf 16040960227))) (node (node (lf 5435957261) (lf 94561490010123) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 8264961094718503436332) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775721031) (lf 9150666050922397696102) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 1071964475802632260) (lf 974931) (lf 974931))) (node (node (lf 48930482233367) (lf 131948911853592) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959840795) (lf 16107044916) (lf 3959840795) (lf 3959840795)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (lf 140204243271902)) (node (node (lf 8191210140627843104918) (lf 85765799706652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 9150566945342316298294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095008) (lf 101165002719252) (lf 123709958095008) (lf 123709958095008)) (lf 3309867))) (node (node (node (lf 221195) (lf 3309935) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 126450682773544) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 123159932829786) (lf 14966972619) (lf 14966972619)) (node (lf 1941677) (lf 101166076461092) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 119852807651339) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 119858310889516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631447) (lf 134700107366420) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040053) (lf 7969885260326791331908) (lf 2040053) (lf 2040053))) (node (node (lf 8043492070650799079562) (lf 12214255640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 1144030862041055284) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 720652913172807692) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211529)) (node (node (lf 864779649745649808) (lf 8412535038512355262492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276495052932) (lf 15435874362) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139264581) (lf 6272631657866327261206) (lf 57731139264581) (lf 57731139264581)) (lf 3277119)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 131951865233436) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1026940568519524410) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 882787997316579350) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 1008923970718318632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 8043744298613848326220) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 972878685722574886) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 126450682773515) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091763) (lf 1026920777309929524) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332377) (lf 134703463465030) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783927) (lf 999917871512141912) (lf 17114783927) (lf 17114783927))) (node (node (lf 121506840682637) (lf 1035944469373550616) (lf 121506840682637) (lf 121506840682637)) (node (lf 1144019320927797406) (lf 1117024657037197364) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862815) (lf 6051225691885624573972) (lf 140202833862815) (lf 140202833862815)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 11543085096) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920104516) (lf 139650862661696) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129454243941) (lf 972862188887408666) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695883) (lf 85771235573788) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 94561892728876) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 8855473100950141190230) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 101166881767472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488019) (lf 1035913683047514136) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 918839882200645684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 5903624713299868942348) (lf 52232909840411) (lf 52232909840411)) (lf 1941725)) (node (node (lf 6375596055) (lf 10469310492) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 7896125297933001785398) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 738671708118220820) (lf 53332690018337) (lf 53332690018337)) (lf 3277089))) (node (node (node (lf 882795696851353733) (lf 3391845) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288670247) (lf 125351036878888) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 123159530176596) (lf 1695823) (lf 1695823)) (node (lf 16040878283) (lf 828753601907441700) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288604689) (lf 1026915279751708683) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446953) (lf 918828887084318764) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 1103472078054785036) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 1071965575314260038) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 954857684640038936) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 963882476215304244) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 6124994649384040972300) (lf 990912328639266970) (lf 990912328639266970)) (lf 1148553160883421374)) (node (node (lf 53330676293657) (lf 954848888547082268) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940561512599404548) (lf 8855473083357955145782) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 909808493958610964) (lf 6913040483) (lf 6913040483)) (lf 3244337))) (node (node (node (lf 1269899) (lf 3441009) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 12885426216) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 136354072559706) (lf 16040845519) (lf 16040845519)) (node (lf 15906676941) (lf 8191246171619522560036) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 136347495333899) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564880016) (lf 139649520484396) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804653068439) (lf 134700510019610) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817079) (lf 107759119499332) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 116553870163992) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 1080981565829988404) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 828753600296828940) (lf 69825498701911) (lf 69825498701911)) (lf 3326217)) (node (node (lf 1008911880453079184) (lf 954848888547131420) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687883331) (lf 954875276826345530) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603338648727339044) (lf 828753600967917590) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 8412670146501176623132) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 1080989262411497530) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526567) (lf 6051252716781923729434) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 3408255) (lf 253963) (lf 253963)) (node (lf 1062946280693858444) (lf 1117012562409111592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 8412724220483030745172) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735727) (lf 855775195645329446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116558232961156) (lf 15033171979) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091735) (lf 475188) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498008) (lf 16443179112) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2039929)) (node (node (lf 990879889489084556) (lf 981902372551442456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362477601) (lf 954863182198292534) (lf 4362477601) (lf 4362477601)) (node (lf 140202699612367) (lf 6051252713483388846100) (lf 140202699612367) (lf 140202699612367)) (lf 3277079))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (node (lf 10847144907794660253730) (lf 1008900880973791272) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 130305886871749) (lf 8855473088855513284672) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243881) (lf 828753601639006240) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1433759) (lf 9060122664) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 954857684640104492) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 9150621008329054142554) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792661942320) (lf 8191327243009885143088) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 963857191810515078) (lf 94560953106456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 1116998268757737524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 6493920523659648335884) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 69826438225983)) (node (node (lf 12819112095) (lf 1080949679992406044) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 8855392018564662329398) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 828753600833699860) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227943))) (node (node (node (lf 2751668229) (lf 3359079) (lf 2751668229) (lf 2751668229)) (node (lf 57727649128485) (lf 139646432870440) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 136353669906516) (lf 7449747535) (lf 7449747535)) (node (lf 130857723248842) (lf 747687705076613156) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879456909) (lf 9328607284) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645356941328) (lf 1008900880973905964) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311441748119) (lf 1103489670241091596) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 118759604551760) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 426008) (lf 50031738740763) (lf 50031738740763)) (node (lf 483357) (lf 1080976068271767604) (lf 483357) (lf 483357)) (node (lf 14832853197) (lf 7453160222693544607756) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 87046201075363972919787536) (lf 1026906483658752028) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 1080969471201902650) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 972858890352525332) (lf 15369789635) (lf 15369789635)) (lf 3391797))) (node (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 13690830888) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 131956428636256) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826572574823) (lf 972867686445547556) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 100064886734902) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 134700912476192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 1071964470836527172) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 1144019866924613656) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 1117012562409111604) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364418639) (lf 909828289194442764) (lf 69825364418639) (lf 69825364418639)) (lf 3260685)) (node (node (lf 2885984291) (lf 1080949679992553500) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511682) (lf 1026932871938015290) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130307497435301) (lf 7969741119849947774998) (lf 130307497435301) (lf 130307497435301)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 112160655638556) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1026937269984591930) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008066820014244) (lf 8191147084731138834454) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577771) (lf 16107044904) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 136354743648356) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143398363182) (lf 7969786164642314584102) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 1138746) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187605) (lf 100059450884148) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348821) (lf 134701181108260) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 972886378143219782) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329101) (lf 15033171992) (lf 1946329101) (lf 1946329101)) (node (lf 140200551833775) (lf 1117015860944044084) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658223678075989245982) (lf 5903633724897170210836) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244303))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 8265123215508996046876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504387) (lf 112163071557696) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 7969732114849716273178) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187979) (lf 9060024344) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1080989262411497512) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 8191327237512327004198) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830836387863) (lf 819740897712504856) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 123151745237044) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454570708) (lf 134703328591940) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775325369)) (node (node (lf 2214846487) (lf 1144034160575987736) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 116560447045686) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8265145767599913156766) (lf 7231844334202947633172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 105557411659816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886822541) (lf 125358016593996) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642281) (lf 8191237162221244547104) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 139277) (lf 105562176487464) (lf 139277) (lf 139277)) (node (lf 16040583343) (lf 100067101294636) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 8855473108646722584676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175186096) (lf 104465953521726) (lf 16175186096) (lf 16175186096))) (node (node (lf 1677910037) (lf 116553870016536) (lf 1677910037) (lf 1677910037)) (node (lf 136352328261814) (lf 15033172020) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 7453151215494289850380) (lf 121510733373595) (lf 121510733373595)) (lf 140204310388927)) (node (node (lf 12819095703) (lf 8412490002516081475612) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9150548930943806783542) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961569) (lf 792714905257377812) (lf 123709890961569) (lf 123709890961569)) (lf 3162411))) (node (node (node (lf 145138219417616) (lf 3162479) (lf 145138219417616) (lf 145138219417616)) (node (lf 90067113590792198824411146) (lf 116553870164008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 131955757547606) (lf 7449731143) (lf 7449731143)) (node (lf 1974509) (lf 7305703376888051138596) (lf 1974509) (lf 1974509))) (node (node (lf 1812111379) (lf 112155286732811) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 9150449846254446313516) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441649815) (lf 134702523645972) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 130854232637544) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 131948911951896) (lf 120407194837147) (lf 120407194837147)) (node (lf 434205) (lf 1035944469373550644) (lf 434205) (lf 434205)) (node (lf 14832804045) (lf 6051252709085342334988) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 123705863938193) (lf 819740897981153308) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964839618) (lf 14630469690) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859779) (lf 7969714098252183502870) (lf 1859779) (lf 1859779)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3342667) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 123155772080156) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1035945568885194810) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 7453367393773962166294) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 963886874261880872) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 139653412798566) (lf 14430150867) (lf 14430150867)) (node (lf 16175194343) (lf 891813892429758502) (lf 16175194343) (lf 16175194343))) (node (node (lf 83417800140907063963435012) (lf 117653516009483) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 963870381587218484) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 1103500667773452336) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130743) (lf 118754235842640) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 16643981336) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287656606) (lf 1144039658134208564) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025195679) (lf 828744804740546580) (lf 123710025195679) (lf 123710025195679)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 94561490010152) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 126456722931776) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108012517094375590) (lf 882790196339834906) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695889) (lf 85765396856843) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1117019159478976552) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 8855446079352376918102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1974385) (lf 882798992432857130) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238889312274) (lf 963856087935844376) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 135802505322663) (lf 136347495383092) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007638) (lf 134705073422430) (lf 136354476007638) (lf 136354476007638)) (lf 136905573990584)) (node (node (lf 4228112411) (lf 774704900767809564) (lf 4228112411) (lf 4228112411)) (node (lf 106115221553312) (lf 136351656640566) (lf 106115221553312) (lf 106115221553312)) (node (lf 9371950412022486253726) (lf 6493992585651732906004) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 117653515960360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 139651667968076) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960203) (lf 972865487422292000) (lf 16040960203) (lf 16040960203))) (node (node (lf 270353) (lf 94567328546860) (lf 270353) (lf 270353)) (node (lf 62126769446959) (lf 8412535047308448284716) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 1103463281961631756) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 972886383511928902) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 136347495235608) (lf 5972893719) (lf 5972893719)) (node (lf 3959775259) (lf 16643981364) (lf 3959775259) (lf 3959775259)) (node (lf 999920078253867210) (lf 666609717644263436) (lf 999920078253867210) (lf 999920078253867210)) (lf 140204243271870)) (node (node (lf 1318945) (lf 864776894657495068) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8486511180285328752694) (lf 1613893) (lf 1613893)) (node (lf 123709958062240) (lf 7453367392674450538516) (lf 123709958062240) (lf 123709958062240)) (lf 3391789))) (node (node (node (lf 352267) (lf 3342703) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 131948912001064) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 125358956118106) (lf 16040714443) (lf 16040714443)) (node (lf 16175177957) (lf 7969849213937586257956) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422773267) (lf 125351036878859) (lf 3422773267) (lf 3422773267)) (node (lf 1080969475564880044) (lf 125355869110316) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 118211661586583) (lf 134702523662358) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007269) (lf 891820485338775620) (lf 2007269) (lf 2007269))) (node (node (lf 981871590655615114) (lf 954863182198259736) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823350956091) (lf 981902372551442484) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 828752500785184780) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 1008894837821505680) (lf 9150404801462079504412) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 16107044922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 55531981545509) (lf 6493992586751244533782) (lf 55531981545509) (lf 55531981545509)) (lf 3309887)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 136349911810076) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175202411205714526218) (lf 1026943867054456890) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108203214782563847118798918) (lf 909809593470238742) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 1062946280693907620) (lf 1035945568885194792) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 8855401042256591503444) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735783) (lf 999900283486847014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85771907383428) (lf 131948912001035) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 1080963973643681844) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 16443179088) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 1071975465952804952) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 1080980466318344216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 1144046255204073524) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 6125012668180596998164) (lf 122610245099727) (lf 122610245099727)) (lf 3162391))) (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 918828887084204072) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104460) (lf 9371900858127027437632) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 66527500755045) (lf 6125057710773940551712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 954848888546885643) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 864785690750517292) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 8412724223781565628506) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129454063665) (lf 855780693203468336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 1080949679992307736) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 963875879145439284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 6051198665889813790732) (lf 50033349713947) (lf 50033349713947)) (lf 16376496348)) (node (node (lf 6375858207) (lf 954848888546983964) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9150503894947532996662) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 7969732111551181389844) (lf 53332689952801) (lf 53332689952801)) (lf 3326241))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 126450682724392) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 125358553464916) (lf 5436465227) (lf 5436465227)) (node (lf 16040878251) (lf 7010510435711887654948) (lf 16040878251) (lf 16040878251))) (node (node (lf 5436088337) (lf 100059182432267) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 954857684640153644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 1103473177566429196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1666396739890462770) (lf 111063023091786) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5972959257) (lf 1026915279751708696) (lf 5972959257) (lf 5972959257)) (node (lf 532539) (lf 981896874993221684) (lf 532539) (lf 532539)) (node (lf 999919527894007962) (lf 6272568601973985820684) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162371)) (node (node (lf 87045020344130017658339344) (lf 963856087936040988) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953940565910645915652) (lf 9150666024534118629430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913024035) (lf 7969903248337021779988) (lf 6913024035) (lf 6913024035)) (lf 3260721))) (node (node (node (lf 1400971) (lf 3457393) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 963875879145439272) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 139652607492186) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 999889283538616356) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 139646432870411) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863632) (lf 8412670155297269645356) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804116066455) (lf 1103472079396962336) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 8191327254005001420868) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 125351036928024) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 1144031961552699444) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701855) (lf 7969759128750899150860) (lf 69825498701855) (lf 69825498701855)) (lf 3178765)) (node (node (lf 1008911880453062800) (lf 963856087936090140) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1468220762757849154) (lf 963882476215304250) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1603336999258325028) (lf 7231871356900223533078) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 8486457122796149047324) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 1144039658134208570) (lf 13758980291) (lf 13758980291)) (node (lf 127008828350631) (lf 7010483408616565243930) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1026943867054456872) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 8486511196778003169364) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 882796793409601574) (lf 17114718439) (lf 17114718439))) (node (node (lf 954848892909928580) (lf 17046683659) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 112155286782004) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 134706147819630) (lf 123709622509781) (lf 123709622509781)) (lf 1693419988264484952)) (node (node (lf 990878240020267148) (lf 1008923970718318616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389105) (lf 1026920777309962294) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612319) (lf 6125039689778361270292) (lf 140202699612319) (lf 140202699612319)) (lf 3293463))) (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (node (lf 10847144912192706764834) (lf 1026915279751708712) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500754985) (lf 747685504442744864) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695903) (lf 3489988619) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 1008900880973856812) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 9150612004428334268512) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792259289136) (lf 972874283515314224) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 963870385950048390) (lf 3489988632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 13690830900) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 828743704692031500) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1720444884563640414)) (node (node (lf 14966595743) (lf 1116978477548240924) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 9150539923744552026166) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 7969741118750436147220) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260711))) (node (node (node (lf 2751668241) (lf 3408231) (lf 2751668241) (lf 2751668241)) (node (lf 7046766629) (lf 1008906378532012072) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 139652204838996) (lf 5302214727) (lf 5302214727)) (node (lf 130857723248810) (lf 7010528450110397169700) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 11879587985) (lf 105557411659787) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 1080958476085575724) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 1103492968776024076) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 12348883024) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 117653515960344) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532533) (lf 1144026463994478644) (lf 532533) (lf 532533)) (node (lf 14832853149) (lf 675616915288408076) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 106113677910173) (lf 1035913683047710748) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182403) (lf 1116998268757737530) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 828747003898052630) (lf 15369789603) (lf 15369789603)) (lf 3473717))) (node (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 14227767336) (lf 3288702989) (lf 3288702989)) (node (lf 101553901350691461298487312) (lf 136354475212896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897071) (lf 828755801064947750) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013756563) (lf 864791193073483830) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 8486511174787770613804) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 134700912672800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 909835981749305414) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946378253) (lf 13690830872) (lf 1946378253) (lf 1946378253)) (node (lf 106115691372703) (lf 1144034160575987764) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424664186958) (lf 101164465651724) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3293453)) (node (node (lf 2886000675) (lf 1116978477548388380) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 1144026463994478650) (lf 127007486173379) (lf 127007486173379)) (node (lf 1099008066820260036) (lf 747680008495218710) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 116558702215196) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575395639430) (lf 1080980466318344250) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 972878684648833046) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 16643981352) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 139653278580836) (lf 6107603027) (lf 6107603027)) (node (lf 13503584177088541343790) (lf 792724800862027814) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 46731190542357) (lf 112155286781963) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557072917) (lf 12214255668) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 134702523793446) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114800375) (lf 999910174259544138) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223397525) (lf 15301640216) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551833759) (lf 1144037459110920244) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195735) (lf 6051207677487115059220) (lf 123710025195735) (lf 123710025195735)) (lf 3260687))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 9371927859933582409756) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 116561118134336) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108016365720846534) (lf 828753601236353050) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187975) (lf 3892510731) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1117018059967332392) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 8412697199984778100822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203773452495) (lf 972868785957175334) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832447000599) (lf 85765799510040) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 125351036928052) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866687700) (lf 134703731245130) (lf 123159866687700) (lf 123159866687700)) (lf 136905708437720)) (node (node (lf 4228128799) (lf 1026943867054456856) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 117659958689846) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371954918371161194654) (lf 7969714097152671875092) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 426024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464516) (lf 126457528238156) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13282160193960349040680) (lf 882793494874718240) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2214731789) (lf 126452897726504) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 7822239236948668891180) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 9150621013826612281444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175169712) (lf 909834889216999492) (lf 16175169712) (lf 16175169712))) (node (node (lf 48929945346069) (lf 123151745089560) (lf 48929945346069) (lf 48929945346069)) (node (lf 16644571321) (lf 15301640244) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 666609716033650700) (lf 122610245066955) (lf 122610245066955)) (lf 140204310257855)) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095064) (lf 855785094202769428) (lf 123709958095064) (lf 123709958095064)) (lf 3195179))) (node (node (node (lf 1138699) (lf 3260783) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 123151745237032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 136353804124246) (lf 7449862223) (lf 7449862223)) (node (lf 1941733) (lf 7969786163542802956324) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 112159514787892) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833297) (lf 112161729380396) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415255) (lf 1103489670777962516) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 882809987549134910) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 136347495333912) (lf 120407060603027) (lf 120407060603027)) (node (lf 368669) (lf 1080980466318344244) (lf 368669) (lf 368669)) (node (lf 14832803997) (lf 7010483400919983849484) (lf 14832803997) (lf 14832803997)) (lf 3383707)) (node (node (lf 123708011454621) (lf 100066027552796) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 15033172026) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859747) (lf 720658410730946582) (lf 1859747) (lf 1859747)) (lf 3211583)))) (node (node (node (node (lf 548875) (lf 3391821) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 125354795368476) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 1080981565829988410) (lf 50033081294923) (lf 50033081294923)) (node (lf 61029808365639) (lf 882787995705966614) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1008922871206674472) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 136355548954736) (lf 14698586323) (lf 14698586323)) (node (lf 17114734831) (lf 909828290939273254) (lf 17114734831) (lf 17114734831))) (node (node (lf 83418980732527781374738436) (lf 119852807700491) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 981884780365135924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882073) (lf 134702926594110) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783975) (lf 1071975465952673872) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521223348365) (lf 17046683672) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019871287591070) (lf 1080990361923141684) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862871) (lf 7969669061156398088212) (lf 140202833862871) (lf 140202833862871)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 94561892663336) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 131954281152576) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720617126) (lf 84669375315994) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302667) (lf 85771235524636) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 1117024657037197352) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237843) (lf 8486529212276024311894) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129856913489) (lf 93465468338218) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777044239291973655) (lf 1008892084880637976) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 135802505322647) (lf 139646432919604) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007636) (lf 5534689831825006821388) (lf 136354476007636) (lf 136354476007636)) (lf 2007277)) (node (node (lf 6375596059) (lf 85765396955164) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 139650191573046) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7231862348601457147924) (lf 1843297) (lf 1843297)) (lf 3211553))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 119852807651368) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 117661971955796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960171) (lf 6272640672762163413028) (lf 16040960171) (lf 16040960171))) (node (node (lf 401425) (lf 94561892663307) (lf 401425) (lf 401425)) (node (lf 35737416605737) (lf 9150404810258172526636) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 1103466580496564236) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 999907981276201030) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 94561490010136) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115739) (lf 17046683700) (lf 34638576115739) (lf 34638576115739)) (node (lf 999920078253867162) (lf 8781316788803793485836) (lf 999920078253867162) (lf 999920078253867162)) (lf 140204243140798)) (node (node (lf 35736342732825) (lf 10469408796) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 8855446061760190873654) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709823844512) (lf 882786896194338836) (lf 123709823844512) (lf 123709823844512)) (lf 3178801))) (node (node (node (lf 614411) (lf 3375473) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 136347495383080) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 126458467762266) (lf 14966972615) (lf 14966972615)) (node (lf 16175177933) (lf 7969876235535350530084) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 125353654517812) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 126455380754476) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068487) (lf 134700241584150) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007253) (lf 909834883848290372) (lf 2007253) (lf 2007253))) (node (node (lf 981870491076804746) (lf 475160) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356211759) (lf 1008923970718318644) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 7969732107153134878732) (lf 53332690034775) (lf 53332690034775)) (lf 3260681)) (node (node (lf 1008911880453079196) (lf 864776894657544220) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276964839556) (lf 16643981370) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731139018789) (lf 7969732112650693017622) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)))) (node (node (node (node (lf 9518817198302440800260) (lf 3244369) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 55528357437477) (lf 139648446742556) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500821782538) (lf 1144037459110920250) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 108203214782563847118798886) (lf 8191327228716233981974) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (node (lf 1062946280693907596) (lf 1117010363385823272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 9150548947436481200212) (lf 14430134467) (lf 14430134467)) (node (lf 132507192058031) (lf 101166210678822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954848892909928580) (lf 136347495383051) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 1116992771199516724) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769369) (lf 134704671424600) (lf 66526963769369) (lf 66526963769369)) (lf 16577781943)) (node (node (lf 720662262378037388) (lf 1117009263874179096) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592289) (lf 864791188308705334) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612375) (lf 7010456383720266088468) (lf 140202699612375) (lf 140202699612375)) (lf 3211543))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 56628540203047) (lf 954857684640038952) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 9150566950839874437184) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 57731273498665) (lf 7969732118148251156512) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433735) (lf 981870486713761803) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 11543150636) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 8486511200076538052698) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657386792662138960) (lf 8191246178216592326704) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782210711) (lf 1116978477548142616) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 1026926274868150324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 6124985642184786214924) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2089087)) (node (node (lf 10805829787) (lf 1026906483658653724) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 7896161326730020814902) (lf 5570617411) (lf 5570617411)) (node (lf 53332287299617) (lf 8191093040436098662420) (lf 53332287299617) (lf 53332287299617)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 131948911951912) (lf 7046766631) (lf 7046766631)) (node (lf 5436465223) (lf 126458065109076) (lf 5436465223) (lf 5436465223)) (node (lf 16040681643) (lf 7305658340891777351716) (lf 16040681643) (lf 16040681643))) (node (node (lf 5436219409) (lf 100064886702132) (lf 5436219409) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 963864884029112364) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110882003) (lf 1103475376589717516) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 972888582535184458) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 100059182432280) (lf 1269787) (lf 1269787)) (node (lf 483381) (lf 1008918473160097844) (lf 483381) (lf 483381)) (node (lf 15101305051) (lf 6493929530858903093260) (lf 15101305051) (lf 15101305051)) (lf 3187075)) (node (node (lf 87046200935750735069642768) (lf 981870486713958428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940565911115702276) (lf 12885426234) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15504023779) (lf 972858889278717972) (lf 15504023779) (lf 15504023779)) (lf 3309873))) (node (node (node (lf 1663115) (lf 3482023) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 981890277923356712) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 125359358771296) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 90166933454884) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 100064618299446) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8486466138791496826924) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 134702523744288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 972885278631592004) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 126450682773528) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251527134608588390430) (lf 1008926169741606964) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909938767) (lf 7969786150348663422988) (lf 52232909938767) (lf 52232909938767)) (lf 3195149)) (node (node (lf 1335331) (lf 981870486714007580) (lf 1335331) (lf 1335331)) (node (lf 1468229558850871362) (lf 981896874993221690) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1603338648727093284) (lf 7305658333195195957270) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 8855392004271011168284) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698520779) (lf 1080990361923141690) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941383) (lf 7969714100451206758426) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 1035951066443415592) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 8855446078252865290324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 891803991053746214) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558702747780) (lf 1008922871206674443) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107859607) (lf 116553870164020) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043093) (lf 134702925938750) (lf 136903762043093) (lf 136903762043093)) (lf 206716307161192)) (node (node (lf 990879889489035404) (lf 1035945568885194776) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691389089) (lf 1080963973643714614) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699579599) (lf 6493974571253223391252) (lf 140202699579599) (lf 140202699579599)) (lf 3326231))) (node (node (node (lf 1409392645) (lf 3211615) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109426215) (lf 1116987273641295912) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 121509793849485) (lf 117661435084876) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642341) (lf 7969741125347505913888) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695919) (lf 9328558120) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1080958476085526572) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 9371972933313251541088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 8781623053369664536624) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386419851398) (lf 3892641816) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12886417590) (lf 14227767348) (lf 12886417590) (lf 12886417590)) (node (lf 122610379350227) (lf 7010429357724455305228) (lf 122610379350227) (lf 122610379350227)) (lf 1720444884563640382)) (node (node (lf 10671579287) (lf 774704901304713244) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 8265105215404137693238) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212121) (lf 747678908983590932) (lf 123710025212121) (lf 123710025212121)) (lf 3309863))) (node (node (node (lf 1188972293469110276) (lf 3424615) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 7046832169) (lf 105557411708968) (lf 7046832169) (lf 7046832169)) (node (lf 6375989323) (lf 119861129461846) (lf 6375989323) (lf 6375989323)) (node (lf 130857723052202) (lf 7969759141945038684196) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 96767761850508) (lf 1105972) (lf 96767761850508) (lf 96767761850508)) (node (lf 132503030849709) (lf 105564659515436) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653084887) (lf 134699570298892) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 999917876880851032) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 123151745187864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532525) (lf 963886874261880884) (lf 532525) (lf 532525)) (node (lf 15101305045) (lf 6051225687487578062860) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 123705863954589) (lf 1080949679992504348) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 13690830906) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892579) (lf 6051252714582900473878) (lf 1892579) (lf 1892579)) (lf 3506485))) (node (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 15033172008) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396716473473078771728) (lf 139653010145376) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826572574767) (lf 828759099599880230) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 1144014369970962486) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 8855464070661142249516) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 134702523777060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 8191264204709729747014) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888187405) (lf 14227767320) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117047) (lf 1026943867054456884) (lf 140200686117047) (lf 140200686117047)) (node (lf 105784551419033653416149022) (lf 972878683977744396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326221)) (node (node (lf 11208532131) (lf 1144000075715264540) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 963886874261880890) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099008066820260004) (lf 6494019608349008805910) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 117658213859356) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575865442438) (lf 1144030862041055290) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029942616135) (lf 999900282413105174) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 17046683688) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 131956831289446) (lf 6107619411) (lf 6107619411)) (node (lf 110621361578709332299202606) (lf 855785095410728998) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801155093) (lf 112159514787898) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 918834384642424884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603545) (lf 134701315325990) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130791) (lf 111057654382666) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 15435874328) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 1080989262411497524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 6124994653782087483412) (lf 123710025195727) (lf 123710025195727)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 8412724189696705167388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 1108016365720846502) (lf 972878684917268506) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302673) (lf 1138712) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 1144039658134208552) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 8412724221582542372950) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773452463) (lf 7969786166841337839658) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256632915856673923090) (lf 10469212184) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 100617327796375) (lf 126450682773556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570708) (lf 16442523728) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905708437688)) (node (node (lf 6375612447) (lf 1144037459110920216) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272032) (lf 123157516910646) (lf 106115624272032) (lf 106115624272032)) (node (lf 9371954918371161129118) (lf 720657311219318804) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 112155286732840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 131955086458956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13282196226605860044840) (lf 909815092638990368) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3288473613) (lf 139646432772107) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 7896026213243641315372) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 9150666049822886068324) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 107764488208452) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 125351036780568) (lf 2214797335) (lf 2214797335)) (node (lf 4228341787) (lf 15435874356) (lf 4228341787) (lf 4228341787)) (node (lf 122610245066907) (lf 7969660049559096819724) (lf 122610245066907) (lf 122610245066907)) (lf 140203773386943)) (node (node (lf 14966841503) (lf 819740897712701468) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764448) (lf 972878684514615316) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244331))) (node (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 125351036928040) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 139652339056726) (lf 13893198023) (lf 13893198023)) (node (lf 1941709) (lf 792723701350400036) (lf 1941709) (lf 1941709))) (node (node (lf 5570207763) (lf 116553870114827) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607889) (lf 116559775957036) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 134700107169812) (lf 122609976631495) (lf 122609976631495)) (node (lf 1108019663920054450) (lf 104460584615998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 711654513434574986) (lf 139646432870424) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 1117009263874179124) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 7969714092754625363980) (lf 14832738461) (lf 14832738461)) (lf 3178761)) (node (node (lf 123708011454609) (lf 7822239228152575868956) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026932878448541828) (lf 15301640250) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 6125057705276382412822) (lf 1876069) (lf 1876069)) (lf 3244351)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 126454307012636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 1117010363385823290) (lf 50032947060803) (lf 50032947060803)) (node (lf 65428391780423) (lf 7969876227838769135638) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 1117009263874179112) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 139654083887216) (lf 14295916739) (lf 14295916739)) (node (lf 16175194319) (lf 101166210482214) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108525670547) (lf 125351036928011) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 1008906378532012084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 134703329247300) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783959) (lf 130849266532432) (lf 17114783959) (lf 17114783959))) (node (node (lf 121506840682645) (lf 1026937269984591896) (lf 121506840682645) (lf 121506840682645)) (node (lf 9371810785588483047582) (lf 1117019159478976564) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862863) (lf 675621314945531924) (lf 140202833862863) (lf 140202833862863)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 864785690750451752) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 136352327729216) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 8191327230915257237530) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 85765799510027) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 819749693805723692) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 9371972927815693402198) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 972878686393663536) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777044239291965458) (lf 1026906483658555416) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7010591510958326464662) (lf 12885426228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (lf 2007261)) (node (node (lf 4228112407) (lf 85765799608348) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 7822338321638029361206) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 7305649324896429572116) (lf 53332690018385) (lf 53332690018385)) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 2751782949) (lf 123151745187880) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472097415308) (lf 119860995244116) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906463915) (lf 6494001601647080685604) (lf 15906463915) (lf 15906463915))) (node (node (lf 663569) (lf 94567328596012) (lf 663569) (lf 663569)) (node (lf 62125695672361) (lf 11543199788) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 1103469879031496716) (lf 52232641470535) (lf 52232641470535)) (node (lf 811059) (lf 108864000032838) (lf 811059) (lf 811059))) (node (node (lf 48930482233365) (lf 11543085080) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576050203) (lf 954875276826345524) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 6051207673089068548108) (lf 999920078253801626) (lf 999920078253801626)) (lf 140203706269886)) (node (node (lf 53328528777241) (lf 918820090991247388) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868503918561476612) (lf 9150593966940080570422) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 882786897804951572) (lf 1859683) (lf 1859683)) (lf 3211569))) (node (node (node (lf 1155211) (lf 3408241) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 139646432919592) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 131956025983066) (lf 16040714439) (lf 16040714439)) (node (lf 16175177901) (lf 8191237164420267802660) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 126450682724363) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 131952938975276) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976533143) (lf 134702523695130) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 972885277557784644) (lf 2023543) (lf 2023543))) (node (node (lf 981871590588432522) (lf 112155286781976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576148527) (lf 1035945568885194804) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 8191093036038052151308) (lf 69825498701915) (lf 69825498701915)) (lf 3293449)) (node (node (lf 8265006124671624773776) (lf 10469457948) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 17046683706) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339076) (lf 6494001593950499291158) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 8265096193911231774748) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175256455500754599946) (lf 1035953265466703930) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407143526599) (lf 972859989864153110) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 1062944631225090188) (lf 1008926169741606952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 9371909876321398472788) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735759) (lf 1071957877524906022) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116558702747794) (lf 139646432919563) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015777091751) (lf 105557411708980) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565912) (lf 134705074077790) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 16577650871)) (node (node (lf 990879889489084564) (lf 1144030862041055256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356162593) (lf 12214288438) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 7969687075554907602964) (lf 122610245099679) (lf 122610245099679)) (lf 3227927))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 10846928735012546469922) (lf 963864884028997672) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 121509793849541) (lf 9371927879724791709760) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642343) (lf 738678306798600224) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695879) (lf 1026906483658555403) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 918828887084269612) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 9371972930014716657754) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662138928) (lf 972874282441506864) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 819742003734659206) (lf 1144000075715018776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1080969471201902644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 6272559594774731063308) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 69826975096895)) (node (node (lf 10805829783) (lf 1035913683047612444) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 8265096208204882935862) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 6494001592850987663380) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211559))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 136347495333928) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 131955623329876) (lf 6376005711) (lf 6376005711)) (node (lf 15235375275) (lf 7969741127546529169444) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805715085) (lf 3892740107) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491159056) (lf 981879282807029804) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748167) (lf 134702523580428) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 111063023288394) (lf 2007267) (lf 2007267))) (node (node (lf 50031738724379) (lf 3892740120) (lf 50031738724379) (lf 50031738724379)) (node (lf 483373) (lf 1035940071326974004) (lf 483373) (lf 483373)) (node (lf 14832853205) (lf 7231799293808627335180) (lf 14832853205) (lf 14832853205)) (lf 3195139)) (node (node (lf 87046201075363972919820304) (lf 1008892084880834588) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289283) (lf 963875879145439290) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876195) (lf 8191327227616722354196) (lf 1876195) (lf 1876195)) (lf 3375413))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 1026926274868150312) (lf 3020251149) (lf 3020251149)) (node (lf 12396644407632502292496) (lf 126458870415456) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1957999) (lf 8191327236412815376420) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 100059450884107) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8486484153190006341676) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1103489671583268896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 999906876395864132) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214830107) (lf 12885426200) (lf 2214830107) (lf 2214830107)) (node (lf 96114251522628260181950494) (lf 1035947767908483124) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 882806691430170636) (lf 69825364451415) (lf 69825364451415)) (lf 3244301)) (node (node (lf 2617548835) (lf 1008892084880883740) (lf 2617548835) (lf 2617548835)) (node (lf 1468229559387799623) (lf 1008918473160097850) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 125909316706469) (lf 747680006884605974) (lf 125909316706469) (lf 125909316706469)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 9150539909450900865052) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 1117019159478976570) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805726941351) (lf 6272631660065350516762) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1117015860944044072) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 91266445082662) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 774704900767711256) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 117653516009524) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 134703328395332) (lf 136904298930391) (lf 136904298930391)) (lf 206716307161176)) (node (node (lf 1302559) (lf 1144031961552699416) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1116992771199549494) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699579551) (lf 828750302298767380) (lf 140202699579551) (lf 140202699579551)) (lf 3162395))) (node (node (node (lf 2483134469) (lf 3244383) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 1144008871808172072) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130305886871693) (lf 119860458373196) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454227497) (lf 747685506053357600) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7600842271574581133446) (lf 100059182333963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 1116987273641361452) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 8855473106447699329120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175186156) (lf 972881985465417790) (lf 16175186156) (lf 16175186156))) (node (node (lf 7896026205551422750854) (lf 105557411561496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 14362001460) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 7231790286609372577804) (lf 122610379350219) (lf 122610379350219)) (lf 1720444884563509310)) (node (node (lf 12819095707) (lf 774704901707366428) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8412679167994082541622) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 7231916391796985692180) (lf 123710025212065) (lf 123710025212065)) (lf 3326247))) (node (node (node (lf 145137145610244) (lf 3457383) (lf 145137145610244) (lf 145137145610244)) (node (lf 10920940892388331929636) (lf 475176) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731147) (lf 123159664394326) (lf 7449731147) (lf 7449731147)) (node (lf 129757540335786) (lf 828759099465662500) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1204243) (lf 425995) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 8412580083304722071596) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881943) (lf 1103503963892465676) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 118759604682840) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 125351036878872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532509) (lf 1008922871206674484) (lf 532509) (lf 532509)) (node (lf 15101305037) (lf 7010456379322219577356) (lf 15101305037) (lf 15101305037)) (lf 3449251)) (node (node (lf 123708011454623) (lf 1116978477548339228) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 14227767354) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 6125039690877872898070) (lf 15504007363) (lf 15504007363)) (lf 3522869))) (node (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 15301640232) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078755344) (lf 126459138850916) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826438291503) (lf 7010555472807673069606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 105557411708939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 134701180911652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 108858631127110) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830101) (lf 14362001432) (lf 2214830101) (lf 2214830101)) (node (lf 140200686117039) (lf 1035951066443415604) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664121374) (lf 101164465848332) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162383)) (node (node (lf 11476967587) (lf 105563585773596) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 981901273039798330) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099004218327990436) (lf 7305703369191469744150) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p34066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f567ea80a0a0f70a947d348079122201a83cc073056202fa3bfc0a10efe223c3b38061000a411a83bc2e5017d41d606d81eaa0e71ce42c14fd781423f5c09450718a360f92837c055056602fa836c06320d73fc40ec5065835601a483250698b5a11f2833c30b0f794196074830b1fd9418e05582f0a0c30c241c8505f806a01fa82ec45320b70ecc1fa5057a0ae028282cc81108f1415e3c190558ed601823c4c7890141414e39c8376a0a312e4292504f828e04a2826c30904853cd62d98f34a0971dac40a500f828e403a824c77f014130de39c83970a6230da823c229047140d681a80a090f3224c43c86d2a08b012c0895043849e00e402e50418ed61f4281fc1470196094414f87bca07b00ec02f503b872e0b5a81cc5b308f940de0cf80a701721ce434383750d563ed61c982f08f7b3f6c42187bd046e003c0028fb49fb71dbc3cd8fda9fab3f5411e50358f0a1fa643387e8a03703a40d4806b069e0c2c0ad901b20673f643d147c990861f22818c053038a137c09c502b835601a481547f590fe1fd2817c0ed1f51200e3f68802a05b06347ac502b86e6056c3f588430f4d40a61aa89ee8f6b1ed4050502783fe087a3c0c78101413f0e1a780a11f86056a79ac0a108fa3cd43bf5025856e1afa811c037019605cc02f878d02153f2e0fe8fca98330d5460c4fc180963f02810c0ed00a6070c09b501f818601ec02f901d8ed61dda80dc0e9024d098e1a78262a0332d3480bc35517dd40562b68cbc9f3301547cc5013890a1292808c06b04c51f061ad8b1884bf400c12f87c11111403e06581a303a6049c806cfd90f5d402e40d87ed0ef91dee3e488430ef5402606c828b05d13f9603780d905163f923adc75b1035401e15982428f8321d43e04f91890a144c7c847638ec620927ccc2b31f31401642485b8a0071bc438e5001913220de44988369fff19dc3134ffd8b72212438f4885910e22123c3c7870141207e449881e9ff707941d44ff98df615c439f4ff7837e0e427cfc6331e4d3e2e06b8f9e912b225c44a8f8a8f1b1e3444887689feb11c42d34fc183fa087a4dfc355137d3ea602981c31f511f160508fc10f891f0e44787c29fe721fc3dc4ff18f5e1dae43f876a9fdf051c0e94fed81423f5c0974feb81760e423e7c7c50f9e0b523bac8910ee93fa67d182d49fcf3c6c4274fad8da63eb44274fe5808e02227f1c8910f893f567ea87b89fa307941d547b58efe223c3b9475d90061d6e050875d0f111d563da87bd0eaa1d6c3b388011fa11ff63c180a08eb302843bf87830eaa1d643b387fd1fa33f440304fe190fe1ff27efc1fb04713f761d984d107f13f6e02e8003024d1f3e44887ce9fa73f4c0504fd990fe1e5a7ebc7971fab21fc3c14fd38f0a3d3409347d58eb61f527e8c00707e93e7e037818d1f3d1e4e44787929f9f00e406581471f9b01747d0c0a11f421d9a7e5c2bf00aa0c5c12147a590ce1e927d8cfb10f693f260d481269f8f223c3da47a191221e823fcc88f0ff13f160508fc38f423f0644887809f7f0e7c1c64fbd8f5607527ddc0d103a602847d087aa82d701c40b54fb9814e0ba27dbc0ed026d1e663cc88670f753ed6093805d1f671e4c7d8c88f0ecd1eb63d68faf91221e327d6c89710ed3eae3ad87bc9f530c6409b42298f7a02843ad87868443088400d822882df01c40b74fa783f608da0b7c0f502dd3e961698fa381421f347d0c88f0efd3e7e02280889f3b02a41c84f9b80aa0afc7ccc1fd048521ce44e86b70ec31d844394f1d8de21cf478e871a9f2f0074017821e9e4301c40b7438b8de23c821c4c38b01720e227cac6ed0a3a1ca27c9c20704121b9a7c8c4a7104a1c7c3b1c76311153e3e7bf87658eca22527c6c1cf0b710216042844e9f171bc439f4f8991061f6644987d88ecb1d94440871e9f0f1c2c374833b0e511c9637487249f0b1bc438f4f839e9600c27c0c821094d3dfe37e873e8fc3225c3f04f7d903e224c4234f7b912a225c3eb4f79890a129a187c125061d21ee43d86d29043221c4104f778e0a1d2a7bac81d106b225c41a4f73906a225c4404f7181b60ba23f1c1e50b991d7e3af87e3061d3dbe3698839110e21ea7b6c81d1053225c4144f6b85ce0b7c05f4f69857609b27b3c6670ab21074222486d8e761ad444a889710d93d9638d85b71093221444388489ec71bac2fd873109793d8624184a49ebf006401683e49ebb13bc27380fe9eb703c40894f31877e3cc27acc0ed02253d5e089802b04493d5623681c509de168a7a9c0ab017607aa7a8c05708061c4c2004f4f8ffe3d364338798816f02c405b80309e97080410186e689ef1c4c27b805708ce100a7a4c05708ce10027a3c7050e1216827a2c471017d3d0e0dd85a29e83114c23d483b911e20ea79fc0ed022907ce2af844e83db07cc05381ec9e7b19d4399472b8dd21caa79dc6e90e0a1ca279cc0db07420bc279bc4770ff23cd644788109e670adc3544f3180ea119c21244fd89fa1b7427b4f2f837607ac2df87328b4b015c1db84028b43169405d85a09e5b1b64795c5670e653ca6102826c9e4f1c742f8888310a3224c4284f258abe1cca791c6211e2d3c8638e8f1f8e7a3c764408f1b912e2252655c0fd02d1324e6498c9d0a0a32aa649c5090a1e324a78cc48f092200c278bc2050572092a78ac4870a69) (ReplayFast.packedGroup 6 0x45be03780d7017d45b600c821ea2d70edc200487990f218528b4c04901150dde1a78376a2cf012c11251658eea1fea8b1c3b322c30fd48afd08100c1457623681b509ce32ac2a381e30b45221e26888871e9e04ba8adc7930ee50dce150839706e545663758224a2af00ec066825d00c145562ee8658a2a70a841cb87870fce0dca8a8c5610339453e01d83f5229b420402f514b8b26124c2a55149837a03d40b351478cea1132655c5471955451635686070d05450e387874aa28306f409b513f835e0c2c093513d892615542c2854aa27703bc0da818502cd43961db84ef21c944e60648041085e01fa874c66521d142860b3816b01fa152a3e7c27103f21f3a81cc2a503f60d3c18590389e0b06dc1cf81f09dfb17948504efb9dfa115c2308efa9dfb3c1422a8efca26f00b407880f3081244d630b861d0dcd44ce06d8f8b031a0114146808b023a44c62b1912f8dda1cca896c06f033544ae2b28732a25316342e243c187860f04373512790060fca7e1c06b054e3f0a3e2c06b054e0d3c3e24fb19f6208e2892d07d07c940e681c8266a2471a5c3a451218ada075288fc2b70e9544760fb904322373ec411b511986c2042a88bc46d0811445622b884ca2271c3c2c6874ca22300d4217805f221f407403e510d838a04da885c6670cbd44263508748a20f0e6c1c351058bae17ea881c1c3056a0e6c18c8386a18b0a940fd806b0ffa3fcc862504d80a64132880c2a90ff943fe3368732a1fb0d3c0d5815aa1f719bc14b4f45838e3d1287cc6a921ef177432f50f5875e0fca879c68f017d43c63028402a1df04e40168400a19f11c486750ed853e1824875c6af0d053d161618f44a1d3175c32f50e79fe20752872c46d0801433e3a390cea1c71e7c0ae50e1885e01f286fc563097d43762da81d4a1b70edc1f250d9805e0f9a86bc84d0f121d9c401806121ab001c1f950d38dd21cca868c4d1025d3ef64268fbca0b3213482c50cf85861aa2866c4a30219432e0b8811aa193210c34250bda17a0e1a863c3b70811431611b8309070d430e263860508110a3e1478732a18311bc2d2504f819a413a85fc747071940e681c87c6a17b0b0c3a450bb86120cf285cc3af07e942de1ce833ca16b1c3c3a450b388de02fa3e7c29d0f9e0992858c6670e6520ae3a382c3071d1b4e41586d2a15f0e4c1c3507f876e0fa283ec3bd07761b9a839c047051e110c0465065835a213282fc05d1f663f22827c6b108b211e2824c70f0b1a1d2281fc84b0b6d40ee08c8565033140e67f9907aa06f051c7e443378e2e0cc2197c32f0dbe0cda3c1c0550f05408e2329036a03f116c83f4fcf83463f3a27bc4f709f1098e03582629fbb033c23b4f5788ae40e244bc2a12075224e036907c91231194839488f85564192443c45d1fb921fe071902290fb019c80f487b80963d5a43bc1a3209d21d60d1903e90d711541fa486980ce417a433c04b043d056e034815a80ff019c03f426580d609920aec06902b90586034816080f7019c03d441380da104a0afc06902bd10460368410882b01b420a407d80ce01f2040c067010110c623a843084cf01ac133441780da105a431c88710f52176443885c90a7221c429480d912620323e5c8930f9520be43f882e8f1f21fc3c7484d911e41223a9c88f0ea5201644788628fdf223c40247df8fde1f7a425c84d109520ae426882a904b2134412485f90ea217a407c875101d215643a88548eaf225c3ab4859912e21623f6c7ed10d521163f6884490671fb4419481b8fda206a3fbc7ed0fed210e421886890c3210c430484190ce2102418c86710611ec643387b0802b224400a47f391221fca369c87d0da51d5e43b86d2802b1d5c00a47538ea60052856c34f03560a9c1b94fc981d23f22851c1a12145401e02a90069f2b1c247ca4f6980e63da27adc04b1eb5109603a8424812301bc048408d80de02322fec6eb0bf93c8e02a8f2284870154121424b80aa092a123c055048d091602a824484930154124426d80e609b2794c0731e5112fe37684be8807015c201413780a604da09ec053027904fe029813e811701bc045408980de0222047c06f011d04ee029813a8273014c09c45fb8dd617ea301c6eb0c0517fe37585fe8c031bac30044c58dda1312260c6ed098112f637684bc89871bb426147278dd21c9a394c6e90e5132ae0388caa82d301c40b4416780e2059a0b6c07102d9101602b8404880f015c203440180ae1002855c7070e493d261df8f489e2f015478b50a98f5e074a853c15303a942960db8fb780a63eda851c06901c605cc0ad506d8b6a41b2850c5e30061427e3388732a13b014c0db8136a13719d41495099854203441cb82d2888b19d42225035803e00b420145758aee15d481a8376a12f01140895095837617040f550938b8207b2204c0570811424625b811c8e6f1cdc38f508f8cd20a527d3c68d0e9d1fae7ed87e790861faa3dcc2ab03560d3c7d383770f7221fc3f3480b8fda202a846c7730f3f223c3cf508b80ce031c13c803f00f542260bf81d4a10f085c793504d836e02fa3e2c7c504cd1e16236862e81431e140504c9187420cf23cbc4d119211e4643387908f0702843c1887f0f2e413409350858d6211e2841c06b1fd942063fc8766a0ff01b43ae905c90f321e442d500da01a076283ec3b3082d)) (q (ReplayFast.packedGroup 6 0x30341aa8b70943341248898a1906fa1a6c61c4a19a0921a6c5e8492f96c24a54497810714314a560818109131d2d864af89d9020a2d826c2cdaf1b6613346c2529380aa091401380bea523220c42885eea51f1a4c946c70d0e914a2e379871aa513122c943c7170dcd4a163858724a5071b3c18352818ac2172293fc71106fa1d327c4c4930a9646d427f46cb8c7a1b2c42a85f10d8e1b3c38e8f89060d1b2e3ed8889060e1b2c38e527d837247f293dc6f10e3549e63988199032e01140465277883a113293ac5fd0bf6013c8d952738e2e13d2938c56f0a6949be33a8087052943de03a807321ed49b61d28871858a1ada429c85310e13ec67d88075002e01cc01390e904493ec6465806f00e619a414b48d982020c1a467cfb100c1232e46588d9119d49ae05880af00ea01cc36d87070e0a475a706c2150be9356e03a80710ab6153a6abce0d1ab610a46ab4e0d885610b470652698e0e1c9a933c51f24b9232e1ab88caa4cb2094252525f8cd61cca92cc5670895475e32f86610cc61aa2476c55511d91c0e381834091970d54465503b80de01cc17192589cc31cc414a48b180de01c445848d986c2236272dc55d0a36466a729c45f1c9b1a1c70fc8430f0d23e66cc81751a6523b603a80710b12153a45ec6430e3922c62b081e503311c0e92f80af00ea005c03980270dd2090c3818e2107420e7445888f911b222f4726821f1196387c10a90e911d9387e0398e1e9c9b0e840398e4d23ad23e671083a10dd223e42b2873306c239341aa88ce9c9b005c01392650ce6089270fce1f1c9a0d3c72982511cc1393672d8de9061639326cac63f0be123e60378025002e01cc038811903361cc414a835506c2233a46ac5111ef122c646a88f8915b01d4038855724cd1c0e38188ad11611c0e1ac8d94861f1c0c1874f6d8e060494283810509a63db425348278fbe209a710c06f004a005c038903b0329387e037807300e2357470f82731c41499e2468550a4cb01bc039807105220a5c1d08731033145668ac8296a4b319bc14a516388b6458a70dc2971b43005c01382249acb124c2ca85529abf357c92c8da102f235923afc75f1135357e6af8e1a915b0d5445652638ade14da930c03500be407443448d586aa235292fc025015a04da3b1c763094d4976384872890c7218c44d525b8d1a1b026cac36311b1357e6ca817d1abd49660b981751a79359e0bc8d668ebb1d741f9525785720814122525584b617b453f5253a07a49467d98126a49f0acc924524d80920232106c20b041a1b9a925c06b053a1e1a924c1fd0489491e2e085a8a48b036c1d082e8a48718441fb524181d23f5a91fc06d08ba213291ec25d1d2948ee15581b30ff948e60229234a46f052c0964e438b5e1602720ce410b5e16d47214e419de616cc720523581b20a040465233837e059a918c6f90e7948be06d922d837202fa915c0db245306ec05f5227856209fc912c1ff04d9488e1cf83869b9335fc01e8dc8912b2254440521380a6484a910c42b085234fa90ad2150685487e35b921d8ec2222290ac709037248528a6d14d07e5486e6a3814b1a5948668008536a42f19843338424a42b07c428f833d0e51484e02b84fca42311bc3a4515f81ae351230bc45522be0fda1e1c4db07861d2430b8402a40f1c2490350bb873a42ea907c035085601f2906c53108211dee139877aa067038c81951ef828647ba819c1432065482e0258118a0231dcc03d477b80f61dec80852098c42092a903c51f0b1a13e2902c1a901d2056a901c2b505d148068258478a3ff407403d50cd808643328fec073057602fa8fdcf310cce196a8fcc2bf04851e36251878d00bd47de07d8f210b2a0e228fac0e101d234ba3c6c78d021947ce07d8f20a3e300543b451ef81c205e4819c1a902b640cc09451ed809e00c28f5c7150dcd47a614e81f904e209928f3c6b105ad479627191e3837a03d409f51e189b6477e2368406a36b119c8da51dd837e0aec1c351db851a0bce06c808c85d70bcc05482eaa3b30e9c0c78732a3af0a4c14a91d583220a3a7c7c3711f1d2e462b3808703392e1e5c38b9114ae18fc5c44b918c8618f45284b87972229543208b86a3a70ad41c851d1885216da8e7c5d10be147362418503094d472e30a8859109d47262dc91c79096227a8e2c8211135470e2ae8732a383157425e51bf8e161c9a8dec4930a9946ee0778166822f047400c8116a373123425e51b78cc61cca8dac3bf08050fb633586c487c70f8c00e83eca3670ee41f251b18e4a1b6c2fe51af8ade16e28d6c557091a12fa8d5c81f10a217bc36684a4a3530f3421a51a78dd61cca8d2c48d0985467e2ac86f10bae10742a5919f0cb1468e38b84fea343122c260519f8cee15ac39d519d8dc217f42fd804f07760f928cdc48b097d46661ee8600a32f175c32c519583ca0e9a8c9c559083a152a8c8c5db0061463e2b78538a31b01a403691731f0312147c08838a3170aec1c651898fe6204a8c3c5590dd6427a8c2c5db0bb200c28c1c50f094a0f2c2275181891a152a83bc2dd20ed1a6634c80be83c7078c0ee80bea2ff1994399517d8c961cca8bdc2e3075124462eb85fc91df23bc1aa8910a2f30b8c360517780da019c219c475086545d6442871ea2e7121429d4ff785763fda8b8c8011fc23eac3fe800b0471) (ReplayFast.packedGroup 6 0x4eae15882f0a753220c38d49cb93da272a9d3c341074d4e96594835913b94e8e382874ca743143c2818c64a73f140c4bf492586aa24920f7c1b503dd4e769ce89f786c60d544fb539d96460d644eb539ba73227c61aa836313e14e664e8835916394e5e6d28dd50b66375a4f6c35b06c60d544f649cb939627261af835313914e561a98a409397272c1ac8b16a7272cbc9c8c35316314e3e287851112c94e360da81eaa71727341ac8b18a56b033c95a4bd18ac22f420adc2a102b50f0e27083c29f1f1bf47c7519f8cce467a7e1c1ab1f851f160d587c4a0db033c836531b819e4d028e5c63123954a463199290a2b31cb48ac46138df2184a960c0cf25814a8e03392a2a3cf03548f350a78196429a721c4571c85185e0678616a3ef071c8fb48878362221a1bbc2a706ed45162319144a26f11bc89b501f819e407a782c0db1e094c56071931a807f00fc98a52a1835a4a8293bc55924ed4a263769288a487118c92150e181924382917c2b5245d3db62418f6ca48f06ec923511181924442131c2a704c53d5e0698f56912f034444b536b88b6224a448c1b3112121fe0a6887e90fb00d443e4207840e4daa731c4531cc54e260e0932aa63b00f498e52ef8ace4bba9c3c1b702714afe07a92bea70b18c48e7520985824822415c1c71055450607a9140922319ac4884869818621a28cbc665232d151e0e08546995707046554f2985723ca29c1c6110ea94e0623882bd017d4dfe23684db22d54df623a85b6a6f70d6c1aa88fea6f3237c334835506c22332468c6690cca2342940c1e525014dde39387250c4e189415f831708da136c8b585ff26eb07f41214d95842e3652939d27321494dce36e8724a54b0df495253718c6a08548e7536f856609229b6c02b003208929b5c313048d4da60fe8246a6cf213400683f2a6cb1094874423ba2c208ea9b1c6e30c554d862eb935f8cca17f290bd2170cb54d760a3862ca43b1aec90e8720a6b703343aa53599f66017a90ac39d24294d5e1d09304a6ab09c484c4755a2c21d529a9c471038e1d1c2d3529783f64a5a9a8c59523793876025811a9acf0d8c1b28abe9ac335846b38e1ca69f157425f534d81b6172a9a5c7170e2a10129a4c7150baa18929a3d3470c6e190c5405347950a18e464453459906190c53f5343879a29e272ac0351ca9214e42986b68a8f03f42a353418b6a11f299fc1f7055608da111c1ff04454cf6246854ca37707048dd51ff8bc200c2731c3b10852104272ac0c323fe01724ecce5504a2398a4e1c0f51f5126d64da89d9137a085c4e149d9842608544ec49b5935626d410c89aca60b036c0f481f105d20bc42b09304a57300741dc92b8a67703b418a8136a673070c1c751cb8ba2473c33c91caa66f0acc1225189885e01040648455075e462487a87fb1fc21fcc40a83cf0a2211da8c4c42f00820324283850b079e462423b53358a0e142c2868c9ea5231bcc2e892910e394bfe31992ff0e394aee30892baa667061c04553318ce21bac792532f903e211c2dd47658eca1cea996c66507cd4cae2a48168a653087c300532786124772992cd230e6535860be81731ac14c8e0d884d102514c860d88126a63f0d7416a4e63849e398a98ec17d018a01f298dc03d02f20432846c043211943fe2af90fea63317ec98bc6e1098521d61858874a62b09e403f53138cd64c462ea85faa5ef110497b475b8eb611ea987c1f7046d184e33c8612a61b1b9436f84fea6171bd438f530983f6411a7efc2a51fbd4476127911ca60f225480153058cde1cca981cff304714c0634d874aa5ff1d5c44052fd8ffe3f847a687fd001204a297dc5d50bf94be62a48f208c5b0aac83346298c5a1b6c31452f788861cca97ac793024d4bce378873aa5e3107432c52ef8cea021c22752eda00a1c82975c3b3082149060d49240a5d3155c3995161802600148b052e7884e0faa972c66b0bf54b8e01d805f07a21fcc3b452e18ba217ba96fc2e3075524061aa8900a5bb1d9c3fc83f2a5b7459403e52d98e160cec39352d7820e12aa8a7d0430ece08d44264de7899a379a740c3af229d395672a82571d014b5682082d4a5a737b40a38e34a5a309440a88daa9c7b37e40a38e3ca59f1c2439252cd8e0a1c92965c23f0f3204ba81fd03f113d230e2b2856707c922e6461835b11714b262ad87329b87370c12a8db6a58f1c143934e5f84a2093c72f52c580ae0154961c5d50c554b063b687ff07e6001c02f4373834a0dca3aac7550471083e37086e5041d4afe0de84e30271423606481ad02f214c4870908d254d4af62ad819ca5770ab411c52b98232044c95bc56509794ad623b9055a0aa20523fac7f510114ace2378402a563177433052af817602ac0f852ad8d3a177431252ab88764aa61dc8424a54f038c0bc815ca54b1c443a552a38546031c3fe45478a8e3c823bdcf930485056e1a782732546056c001800f0ef54a8e3d387a50f921de4131800500f54a862988160a0a706cc15790528ef70a743bd529f835203a4097529d83621e1a94dc3c70dcd4a662a48f30a52f0a9411f5295809a0f9a70fc18b237530e60d7812e973b1fb43414b619c3e1a0a50cc6f716c2163450c8b9d17b20d6c5944b9da4fe2e7250cc6f716c20d4c3798a18981b079c2e44bd1833245440778f2096e3078c9404b618dea))) (q (q (ReplayFast.packedGroup 6 0x17ec1dc88fb2592109247dc6691e5523d60298ec31d2a382418588f511f60dac47e4bcb9ef61cea52dcbcd179618e452d54eb9e4253aaa79c35517ed1f160fd87c499832a7c1198cc0a9e31baca7254ef83c602fc0418bd0a7e3126c2a653958aee22125edcb2b27e22f6c32194ee965753c45958643272a290aa78cb2906a62cdaa77c35b14bb0d5452e54ed84662c0a5cac355060e0bdc1ad8b94a9d7482c0ca54e98cd21cca442c88525e525e64bc8966a9cf19a4a72c5610e65538e15882eca9c331644c5850718c9253e5738513129d537e627850518b953763898626a9b718f457754d984f239523adc6b10eb5535e1db840495c3190431e8a82957b2af457054d5879a3122a69c33d0e4d53462b59280a99f201c4094af195e20d845a652198df615dc24392190e75533605585aa987f0f3461f54cb8b1e1d3aa64c565097d40ae071902aa76f3dac1d551ff8e261b9c2ef91fe94730d8451c4a2f86b60d8451751758de24eda61acff922ea226a5bccc3516f140062b7926320023dfaa63d00b08ed53163f78772a8b7516c05f54c3879a311aa60c501104a404aa5fc3cd188152f605088410af950fe9d194b50b4547268e4873e947f28fc1b0943e947f28fc56054bb8a065022a5cc567288d38060a18e00957b0d6c55e4ae195c22cda4ccc56f0ae2266249dc21512752b861b08ae0a96f08cc30a54b59eee11c49d154b388d2168a859c057216552c6017849ca95f2cf4a20c36115cd506ea0d9441165d506e1ad941aa95b0f0420454ab832e0664a54c0450231529e2fd804f043d5296626850b12f9528e62f85071305528605585a89e3f3c7c38f53778baa4ddaa4fc6770ad65062a4ec0bd057a450c2d1874ea93703e409d5499892a4ff2a4bc4950dcd487623a8643059e4872a4ac7270e561c2429254939072208480954918a4a4b32a47d479291b01240cd548b90964df2a44c88910be1852a43c6770e91521608388d4a90717542ff54818cd64beaa3fc66b0c0551f62b58534a8f7041c4c55479832e066c06b808ca8ef006c01783e4a3d71bac2ea91eaa4c712149315475a8ea262a59cc50f0a26260a571cae3167151d62888c7aa7430b3ca2a538f96864e3c59e533588d216a264ad4752742519c4ca9335192951d66288c7b0a0a317aa39c4010c5151c609c832e96f711d459d4b7388d211aca0c4b6b96d62dec2b68b7296d715c42b78b6aa8df290c1ae8a2aa8db14ac25e495b92b625742868b6c957b2af41ae8b3692b71454284895aa8d72d243218a44a8d311c47a154678a2a14244bf5465814602b40f88e20a8c7260c2868c5ea8c302ac2d1512d80e244b21e4c3c90061517e05e85a2a8bb04343d681d4a4bf1bac92f503f8ae2142481f92f2a8b707841d454598dba12bc39254578aee4bcaa2ad21f2005514e33c86370d6951463158627289f11bc200544d9e96087a29dc1550a75512e3388f2aa7cf122c9f35449808a0222a23c66d21a52bde1b08af695f70d8457d4ca58ade3292a17c219042e28e29f3c51d27cd2ce6a178b38a88b1c542f0c5e10dcd510e10c8217147951061b08adc994f15dc653543f842a2962a1ec7130dcd2a6e1098a9aa877155c246804f0096130a994c66b265150e633586bea2f319bc8bc5265a4ca215aa1bc219042e28ba042c56701093dd61e68f74a86b210c4005433820e129a571c35b15c550c61e691aa95c70d84571542f86ba2afaa16c0d7011150ae2af85c4a85313446a449d195720d944e8540fa81e215a51fc217147d509e42c8880a84b14049664f9f8ba21bcc7cf51918c0617f41ef9190a04b409436254238e2a0cd2a10c5250e49507e06d82e9017207a2a0ec107124d506e1ae8ab4a8331c143a4540d8de65032a0bc6770d814a6e1e2929aa65300bc00e9328a82b0d844e05329878e0ee4994541387ca1802a08c0470115503e41284aaa81b18cc38e540b879a4a42a04c3cd1ec1501e3898624a80b239c1aa8908a807500c1b18355115d500e455835911ad22ce1b188b2a80310f439953ff82124632939d27309f94ff638786e6a7f71c1c317538ba71640a61b19028a7f30d644e653f780ea3c6425e84bf0772043c01853d38c7a2d22500ca0127a54fce05d838e909316e4424871a9ee73dcc29d4ca58ae232929c9d3f3272545d63789174a7eb03bc08953f386b60d545ea53f186b62f661aa8bd8a7df06fc1c64bdb86aa2f6a8c1c50f23061c82595cb2b06a62ce24bcc35b12f14fb617b83069f23041c7c84c3386b630ca61ac35b18694fae1a28cfca7d300b400e8118a307159c441881f23054f9e38484f4a7cb209442b53e38e1a18ba9f0c3c7077217ea9efc63727962216442889aa51718dc94553dd8a1e31e29edc6790c6e3c729ecc1bd01ea05a29ebc6d1094d28061b1835b14014f5631e86b6a7a7277c1af8b38a7a3220c38e53cf91061c829e6c5d5278d3e067c093c4a7971be433c873aa7934e1435b824d0c294f1e3838624926f04240838936a73f14449cf51ef89a247ba9e2c48524e14f0e24b86e69eeb12148b98f7509494f068d58882a0b3035482c50878c82421a9dfc01d04494ef623586c097b70d6c5ed53bb85c20a629dcc8490e414ede44a871ea76b15c42dc53b3880218ba9d8c21d0c0122164429002a46319e491853af836a07a29d6c1b5017d) (ReplayFast.packedGroup 6 0x12342488f2080473b6c01145f78bb6086c2fe4023a73e19ac37580230e6502060da8f208047008c4a785f70ab61584607866b0bae23f404094eba44e1b02607d47f1ebe230c60792a929d5303e05d92af181d54565f183551681529ea53938ea92f1c5ca4b4ea59cf2093c75254eb8102465aa49d4932789529e1aa951286430c8437354738b0a46f2a09c35517f54fc61ed848f09854f0e345865aa50f1c4c9e14ea7837251d40f84d7580ea54726b9cd731d4e35d413a8e649ae74a1c13882791ae54a1e6b682731cb9497e759915a97af0d545eb42e9814602bc17452138c5253747a4520382ca4fc28adc493250d4386a6e9472929f253c92f4f71856209b24a7c3ed129e008c33590251ee1253e4a783eca05706f409c501b8bae17f48ad8fb9809e17ea75fc0b91f71253e488916d0aca008c2ad85f7129e029ca75494f8aca156c8b682e9017253aa18dd4752405008e33586eb29ca19ac375912b00450c4602090e0804719ac3758733004619aca8740238cd61b1401194130312063c0ed817107420e7c4a7839322da489c296831106120c6a754c6e30402529a18dce271d52371c8158ebe86233e6409b8e271d223aa46e38ebf1c0a050c80d40238ab617dc33586eb2a2a0b8c96f82950752175c296834106360c441bd86e722f21a3c9a980dd23fa007c01192130939547e0df8f20aa2b504c8b6920b282645b42b3855b0bee065479081bf0752489ca8a516d805645b2a09c66b0dd6504c399551d877200c2a89cbe50a1e2f7a56cc36115b1504e33585f72a26156c2b3951d287219ac2eb9259003600bca09551d8cd64ca42eb95152826109400d80bd04d93636a888da5028e3632a8dca8d0466326aa8cc0091099545e0708128aa2b175c335865b0cbe1a3c9948424aa270b8c14c5511828605346f14efb88ba3bea4a7d38f06c2253aa87c2e30d8954361e28424aa170cd419881c3027125de4bb835b12b1533605394cca0570a9c8155335a66a1542815c34f2055542623684028bef17dc33595018dd64b22a7dc4d1248117dea8094fb0bee19ac37585d70c02011ca838f2b011a02ac21255078bae19ac8cb865f03fe496249ec34f127953ee33594fb0bee51faa82c49701fd540e0b1854caa0319ac2ec85f70bf553fe2688c5ea9fb1c5475986e6a9f70a2c3625467806e017a72fc35714d9297652e8e5f1ca1518ea339462a9f32d7c600c355180153de19a94a581f21b9aa3ac0a9014e0e322fbc5f700920fb406c808d273f159c92f52c58e2e4f0a92cc65f0d2209b28adc5d70cbe409c2fe4eb385fa3aca80bc4e509b21b9a56cc35515b13b5e24994f4929f253c7574a5d84ae29722fbc66b1dae0a142fb88fd91fa196a759c2ff00613a6675982511d313dee160824496732ce44be851518a13c7e3788f1e8ecb1bc43b24ed79dae3b6e2b2925e9daf0124043866b1dab0f942ec85fc9d5f51d462c4dc982ca15426bfc72b0e160cf25edceb104a23a525ecc717092e0bfc37340818cd2020447e85d70bfa489c3624bcb97da2e561aa8b4a910b15ac4424b7993360d6c9c749a18dca0cc24cdcc2f184a143c61340818bae19a404085fc933326644d0857713352cae9cf94a49347268c2b6899e94bb397c73e48f5860241f2461c04d023122e60439258911b1c2c39e47df8ac2434a19fc0f101e61b9a040c6690bae17ec19f802d043a230c04087d78cd2434a040cbdb01010e265ec864314b9020619f802d003e23f4142821d04d609a403985d70dd619a41c4808105fe1c2c37380fd01e63c640ca819b0ac2159c95786a907ca4c42040c33d01010e261a2808191fa0a14913865502e209bc1c4846f01011cf617f8330871323f414292270caa09a40b8826f0d520e2430e80819dae3b3c1d98080871309bc2eb88fd04d209ac9138285067e1aa406f802d02e21bac39e8389048635fc75894511d863a5406384c7092e1b9c07880f71b92382403d830b22b630e239ec2ff23d603f407c80f3066606541ddc1b907190cfe47e9227043a09ac0398f7b077600c402a80b3258a462c3838715067e23d445c873784ba095473e43bb8cd2175c47e807304d2195491382851ef61a742fd82110cee1bac1dd87370c3e1dec83e83130e4e1cf42eb867711fa01cc13486550422489c1428f7b0d3a19a42fd86eb00460eec39b861f0ef641f4193831307b60edc33487d70e66156c3ef85a10a5a13ea3efc4ff0a46325476e8ed91d963abc70284d10d66318a3ebc1e32416454239ec5d70cee23f403982690caa084491382851ef61a7433485fb0dd60eec39b861f0ef641f418983b7075a05c413780808e6f0f6c1dd83d9076e0eb4011817104de18ac37787070e2a1c4c19f808116561cf42b081e3033a1cdc2a581010ad62e545e58eda8e6f158401181e3033253bc0e087368e7b148c64a8e911d5e35f476a8ed904a610ac53c47379656008c2b081e30b9606740cc8501020205545ca8edb06aa1f5c3ef8f1b111a1cec39e873716f13b6e80b8b2a81033b5c7678eb11afe3b6c22d80c70856104ca628080a433159c8a34c0f9e4206525bccb792432303a7bdc8fd050a087432a826b04d2175c33486a9017611c405b85fb07760f6c7bd94f58ab6152a7bdcf211ef602ec055811903e206527bdcf210ac2482c0cd48fd8bae1bac334865f08d6)) (q (ReplayFast.packedGroup 6 0x4f42840d0812aa9448e39791289f5b07942e34b899f5a17ba3f8c7f90fe1295e064955508564b6a50fc1af2a2d277e067903c935307fcab049a78d3241224d1c59d2245252e50f810713bd25064d189a71296144c4a0494b934e268c3748a57020e252a4d3c9a3134e1904374947b1695269e4d186eb0dd2269c5c481071351269e4d18513130b1bac4c249a38dd61bb44d18c530dd21bb43208c5893471bb453d49999332268c4d34fa381aa3e8aaf3d2b309fd579633485dd0cb552de38094b69d87198c34686be9c133a54704830b1d85578e0da9074abc3020c14c55df88164552895c6ed2255577626d8f48abb70e1409c55d9a3564ea2aebc325026d18be373862f2ba73e4cae955d58d36189286cc01b21b1574e15f832304853ffe1158ffeaba319cc7cb55cf8d364a92ae6c6730bf911267bb84492831572e2b183dd0979549ea938030ab931a4ca1c552d88e254b2ae3c69b28315716387859f0e99570e238846922a9189e386869b0c4d3a16249950c861b08cc1864e679d0a09441278e669d0b396412b8e8483af16cc0eb55c1819a0a7405055bf89b21deaaded59d04ae4102974c6ed25d14bce2b792f29ecb1bd42b68f64a8bb03840d1945c8feb0ec420987f507a156ee72d855d0a364f0e02684bca70717749e14da58ce2180a6cdc0ef01e615326cbc565098521b631886790df221b26c9c68b22a9268636e89a09993118c9c14cc781860182662d3bb0e99330e2b184c4955b351c6cb81751b492aae6c981751b352a865508cc5154a2ab43188aaa95532a9452b821914792a8e109821517112a866618aa9154618dc5504acb998e2c441098aca998f085c10a8aae955318cc31e8aa8998718ec3208643198533166648cc70c723312664c6350c7e3322acec0392b3956e612e8062ab6f00e402f47d383ae1ec43e955b5a2da044aaa3c1532a8d56ce1248245063e3e4aad8c02b022556be01a807aab5b03a409455ab867e044a8b3cf4b22cd44be2ae912eab5303a40ae55a7841a09b2ad2c4690a924aa2ad1c469255156860d181471201567e1068f68a0834104169559d84ae0172acdc3b308b60fd2accc03500bd565e37a8b3eab2b1bdc37a8ba4ab270064ac7532d805a0064333932c95b70d5456d5591838a04f27d1c2a31f46479aac7c02d07cd40e669e8d2d1a5e34d481c8d3691eb00bc01688f4a01b068c806558d83465634806d00d024d56360a08d3aab1701ac14e82711f49562614e82d68fef1fdc3be55878ce617eaac2ca15141615bc50450dd81a64372ac1c2050572090aac0c1b7032d40ae07a902aaaff119c1df8408a4630034009904690e719e4918863905a221ca831c2b720c63ccaabed4350d0555ee23284590b6d5536332954caaf3119434455778cde0a4aabac5550b121532ab9c0ed027555c61608248aadf070c09e53518aae4d4296ac0cd25aa0182ab6c45308f1089e0278226aad71c2428e8724a9031754a4093131f2e013ca2895698482087a61ac5091869218e2ef83fd0c551cfe431873eaacf156c869526d88d210928e7c66721a53f9e33c91cf1fce21441b3886f24d955962ee86268af315e405053bda77a1a3c32c44238846152a9c2c63720053f9e9188fe72709558e06a84571f4955860278d74a6b7165476b4ecf8c2218247674f7f853e4d6a182c851103e17d418284a88ebf1bf43af8f7e9f7f06e47df555f89da139c106555d806e038c0b980cb2a3b0574a8e805e840f081c20494ad005e0c7c123555b8362132ca8b555988c243d2aabc3bf23f61774204555588b60ecc1f9555381c606840ae55518b62069c853554f81ea4e223c6c0370f1943460d890d09b1305340a38d88aa9b175c32d554b8d1a196a99ec557267955261be8340aa8f051c6f65545819a018237dc6fb0ebe3fe2244c0e10912134a7f8c40b0cb10c3617d830c9203032c0e98ff100bd237648088dc9ffb143c7fe55438926165427f55418ec221c29e4c05700aa3a2c2688e92a3e347c403047638ec61c6a44ec4d12299226e346919690bb174444c889b113a214442e876127914e8632193a0aa7f18847bd51cb8df2472a960c4552581479e15191e686ef06ac1bb5537828254faa39c7092a6d3bee2b58efaa787198c9e15219810e48628ccc671233127261ad89c8807f031c01f52778cce49da9bbc55528e5480e2ad92028bef19cc2fb51b98aae46e295cc0ed270d0f161e292b8a0470abc8114e5380da394a8a9c1a522a54b4612792d088931c1c9bb444788921cc4223553f8346545aa9ec7bb0eda01740028238a29b051c9608f4d10ee0044001914ca48301a4920553b85c20b6c05f4edd8aaa3b72a9cc04d1ebe0452a9bc51f0e491a9e38686a70e9554d602683e4aa67079c9dd46998d2e1a62a98c4190a9554be9dd874b0e9a0e9c1d2952d856e48aa9ddc38106fe02fa93dc37f0e960adc7fd51ef83ce0ea276ec5890b9138166e381431c09225644a927a9d9715bc7bf4e2781064eea6bececb1c0a35f47138dc723de3b72a95c65b1e5218ba226c06f00ea1132a94c1330669549e75992c48d2b1a5436155258dba1b7c07f55238bb20f6c2fd415b818e056a607c55b181d3b5676a8602aa430dac58c551d8f421da2a7ac51312fd4e7e30f86e69db707948a84c0fa9ea15448a581c1017d253e38a862a91fb) (q (ReplayFast.packedGroup 6 0x337e618881b028611e4675845120993376061926099af1ba41a28cd699ab0b8c66a4cd9868a343a66ac6e9068a344a669c0450235333e21490f9199b204c4038412889f0b74171844f0196030c6799009199d113e2278cbb0dd61bb416e82e304de333467f8d1f19f2402413f804f1cce33745d292e724c133362278cbb0dda0b8c1378cd1199a334c67b8cd91cce21f40b8817d1c3a3392669c6e905c638cc375804f044a07f40fa80210dda09fc5d283eb084e32ec171826f1cce337c70e926119aa334c66582a5006e017c3b387c304c9337e37586ed174a0fac213872f04de05c40cc887d19a6337c40a876b00c609546704cdf8d563d5c23c8cdf08a2070467e4ce7809a046a66dc2e31999113e2278cd185c60a2c666c6e927d5113e1718e4f00760f2c65d872f0dda19bc355844f19ce3374668827f1cce2e9402f877110363d5c66f8f6d08e243e466d84250a5e152466681990342557470e8ccaa1f310a4ab64f6d8dae196a673ccbb05c609bc37493eb00761bb4733805f10fa1da40b8817d0eea387489c8ce69ccf1bb40a6920b1861393e3748e33868a33d270dc7391895370e529835514d1357e15682550efd33f637582e50cde41dc83c806f1c35338e0d48f4d0f4a1ec4094912102b932ee17186e9068a1bac9b68cfd005a006437683e91a1e495468c4c439f863432618c6e9068a338a5edc0cf08fa2e0e825805e95f3128437486ed15f22e0c281850916cd2e0e57c86e91706448a57cc6eb0dd22be489185051976085c54f4af98dd61ba437685030a122be25c1c50517052eb68058478975311947e74ba5805e00748ac4a778dda045c0f4834519ea05346714a1b8e0e1a2cab249879fae4bf44b4c01107e5235646a8e69049e3a5246ac25504b6394244fc9311436041c4ed473b8e6e2f6a2dcc25b04aa38ca2d3cdc321f209446de454181f6059a29ece4f1ccd1356521943714ed014633180510e4a1354374873325d215747a344d591ba198c35f868f204a1b14028872524d648ac384870b0e5615ac76186e90e664e4c7b582e307360b9c0e281c10a823d1cab38559022e023c26a853d1416249c5958d8c8a83157c3ef8117011e135429e8a05124e580c503453d955a357c29e8371174a2e8c28389688a7b25b45f0850717bd135662d8c67175a28547b6898c80a3198c02885bd21a501463318ec300a21684974852480a3198c29e91050a021afc345868f0cee1b14812856b11ba3b0c28e80510b4e4d4c91584d51d86150463e8c5b18e62634a5c8a15020a3e347be88d48a83198c35f868b0cee15042dc898318ee31a437c84850e76226440f84a7020a52e450545b98cc61afc34586771752261c4c086f9090a1cec44c889f103e20dc42584a70a6e16e40b994b9124d2ea66188ba90e7530c644c889f103e212c7c694b9141252144e6454198aa31444be86f90e76227c4258f8d2972281226ac4d518aa314462d897d18a61be439d8899113e214442585b903a230948bd8ae726e229ea26ac4d50a8230c462583cd190930c662183cd186225ea621cc6b188631fc37c873b1132227c41b884b23a24f12618cc3f079a311437c873b1132207ca428b3a8a8352fc63a44d5ac1a583c61896110e7501467d8851d0a7a165c33186c50e121c9c26f84d5220a1afc347902511ba02fc83b8f6b01b2150419e82210cc61ba439995670a7e045c92c80510dc6178c2f280ff00611506331854121a5496633186e90dce0bf492c453d8a7a16f4b00453d91ba198c35f868f204a1b14b05922b0796140434586770ad63b0c29e85a126a61474b06961118621cec44f960f109631442dc81d1184a45eca574c3198fa316c6399013103e211c2dc81d1186245ec5785611975231f462d8c731916404c380881f175a211c96c85b903a230c25d4c6f90dfa2ea496c8c2b06a62fa2b07c899103e404c2558107168158364c3897d131a260437c873b238b4714809453d8cc6434cb0586630d7e1a3c36288dd0dd212d42ac853d0a4a0f8c384859726c2175c37390771d51582e00b80292bd257ec1f45609a4ea0f8ab03d22721d1581621b853f2b45580e2838d8cac03198c86955ff815e028c037807305e20a522ddc4750b7557f62418505094d358633895fc955b358455655fd8ac60f7422650fb80de01cc87d52b18ad649fa87cc25504ba36da70cc07500e64ac26ccc6df0dc618926c8d0f90cb923e647c8d909ac7358c70c81791b3157ee05880ad115a148428e85a29c9f095412e825b1c9d4d8e36f9362abf334cc2f68d3eabef16a4afac5550aa1475e05880af00ea01cc8eb547382ea07522d3c0b1015a169ca3985aaabab1c342ee95d4abe7124c2a951918ce24642af8d1b5089557be017802d060157b633885faabd719bc86953178ac60f7498b91988bc31c342f044198832161c2a551a78ce6469aaf4c07300ea43a29d8c67307c24ec2a7ac5db043646629e8c595216925ae37593d092ab25544b58109124551ee07081b10251516e0b88a56a85f15247a14ca3873a20aa57ccca3042e2a3a527ca4f16fa085455d4a9ba85e2a6c57c53d185160882891c6eb0dda32645468941842e2d7a250c15109421ba44c544a192b21bb42508940930b54eca2d494186aa25c2250d4f50942128c4c2894127a214043768b39224626329e8c6f1060a) (ReplayFast.packedGroup 6 0x387412d8d331a760c747cc535381b641329a0c4530762104a98fc403076e34fa984c6051a8a0ae469b806b056634e41608d4d0536035422c86b116c121966a686b108b20354302829b017a131c4328d2d035e003c69a82b91a6e492c4218682801f06bc18592cb0ffa3fb47f9800f047d4b2e004800b25954c1615f926b9a2e34d2432c3fd10c941663589058a4c333fc6a6482b9a5a181426381fb1a8e20ac69e82b51a720b0c6a682531a9520ae14d81af061608fc3dd8f4d246d185e6a580c10072096c03087670ede185c3ea8d39053a09c416a86b31a89185e6a2861708aa11646a086211a99185e06d8d311a8a030405580a70f261fe401c860500d6332c9308d410c2e21ac70e84c700221db43d8926b01360a9c1548d3d1a9a186430f93051a5a051c26881271a920c243a3882b0b520e4c2d681d8a60b0ca409f92e781ee5292935cfcf109a34b40d081a51a5e34f419491e2a4c3036c6988d45018202ac01c806b0c4235341548fcf109a387469681a723a2181410887670ede3f1c43092611a6a18846a68d4b04b61ab4322916b2bf149860fc82a5049e08e292ccd4508a6115422b84591a8635046a48d4d077e13bca27506981b634c46a280c10152496469a906924c20912834c0c11a8a036c69892591a6a02a48348d4124d60912834c0db1a62051c0d1806b1a8a030405580a7229a1344adb84c71a921d9c3b8876b109a206c85d82a91a7a353486787470d5641a42d4526b805e02ac20152619996114c22a84571a8635046a48cd12afd4966035814703460a94127911d1f9e18b4184845708b234ec69e8d491a9a49561cd882aa443051c8f6c1371a5942be14e8271215e56f2733c4c709a2399a8f3c7f91abe3c8c78b8d410c0a0fda8e8c4ef1a913cd622b8f34a2b3071c3a386552bee16aa8a2cd3b1f9634ca891c60b1a9544860b88166a1db0694150884ca17701ac15387fc99eb025c04e845508a6115c22c8d411a8635246a680752afe54b467a8d38a0cf34ec18e8d34a0ab41f48f650339a76402618e8d2c9fdf071409c4fe9a2be095c7b6c0391c393abe1cd8d3a9ccf04fc6964e4f9e8a50a2719c1b92609387606780609ba30354359847c9b9b09c412682d49b070c7469d4d5f862e34ea6aac789208e202c00984169a9f01ac9844d1f9a6e346e8ee8d2e9a2f34446a24d138c22118c7f08ff307ea004c95d4d1181aa0ab41288cc89a1f06ec6a44d0d88aa3512684c0d51a89094e30482531fbe1efc3f690ed19ff11646a24b9d8d5e1824129829f19fa002c11c8b9d0f7d33f614f90471fd207d40fd826f1ed234da67cc609119e357a43acd450c0a0a7c4678fb1058a1dfc22a845908ae35046a68d4900ae33d469880dd1e8a34f443a8d2d09de3d22467c0010016233a67ac6050c4234d46a5829f04a6351467b8cf51a8533de03684530efd33d66a586211a6a094c14f95dd1e9213bc6968cef24361ef469e90bb1a7533be696921b20cd33ae66c8d3a99cb495c69b4ce184ae34ca66fccdf19c209748f34ce184ba337c15186b101aa4c7a66fc2a30f9a20148a24cdb8e8e0e4266cc19f19b234c484e80f5027a34bc0d58d3d073a4854054838699b306848a08d2e90cb0abc22c84010806131c27784e30c0a35246a3873903661a1c721884110c91f4e84c8397034a1f4a041c0830339335e336927899ab1a643604c9996723aba496c929125a143c49a4b178a26145464c435d86ae0d7458b44e189c2135c3734cd189ce13b47c9444f8c4246d42274cbb829605440a98d829887032c7f749c1938209d41388d549383353c1398dea937b13cc37344f98e2e13e24a8c9511886270408389bc9887040c0828ab892a3254448f8109129930c62ad9502974b48846e64af995f237442168d4495f310bc2148d42889f198c2274a77869e099a4d3c0cf20aa43e22e4c1470259113ea9f82090cbd0fae237953f0c4200bc20442e588aa4d0216ec6e905c60d14227828100de0fac65d86e90dda0b9416e82e30b9224bc6188d09134e33ac53b81ed03e22be40b88187037234546778d0d0a4e0d3c263903294ef1aac5d285ad028600e43978d13019e29dc2e28bdb2456115402b8d10974b16b40a180390d5611445ed8d12934f34240378053209a06dc22892af03d204e40b88187134e344c677838d019e038c6214a778b5a170468b845714ee1d9c4088ba5084e11ea53bcd17036203840358793109a545c99182a7054a0aa49e48d111a1a346c237922e925f063466945c999a21cbc2e686ed1976113ca5482e319ea30c41f58cd10b5a1cbc1728d130b9240c467581a3029a032c37586ed0d5656dc3b687710f62206c0ea847f02e2109c53b892e99a3113c1f58cbb0dd21bb417194a918622be42968d14974b1bac376903d07c6343a53bd1691a1e17b468c444f85c6335c53b82e505c609bc43e81710dd21bb41a28117089e30c253bccd5019e0fac01c86e905ca0b8c137834519ae29dc03d87770ed6018412d8d1894ef1ba41a286ed02e229dc08b8c3102fa050c67a81b719d5113e0be817919ea4ebc67743eb99a20b8c66b8cd519a2336c13f8ba50dd636842278cbb05ca0b74171826f0d560fac66f842f0dd2336266fc0cf0dd21bb493088690efa0d149058cde87d7033c37586e90dda013c1f5842724c221a43be83451186))))) (q (q (q (ReplayFast.packedGroup 6 0x34b23f5c2a5249109c60598d35033e07140e381bb1a5a09c469e45b18caa350a138d35d1a6108f68da8d4284131cc436241c98372070c0df8d310fd634b2059c2710172332c0598209047a353469d831d04924f1430f95be816702cc13881b71a62032c0e28d49038634f40e4819f00ba1dac2d895831a6e42ec463c4571a8916c66c18270816709c405c80b3015a332c01c803b1a6634fc0fe824504861c54193813120a909c60e48d2d04e235342d8820914ee231a30bcd5f1a7916c61388d4d1a5a07240cf8209118e032c30b8d470b6248dc227cf4d0eda018a138cd2d0172113c12189452a7e0c246a081471a6234ec0da81bb037234bc8fa8d491a7a09c4868444f889e34c479c8d0e889f34b40a38617089e351a79cc1fd1a6600e41028d3700d607240cf8d31037234f41538d45019e115c82b42718f2a1e747f188031e7207d40fe82051a6634dc131826f04e2491469c4f39848a54fc3028d41127b11847ed48c79a6206e469e81bb1a9206d469780b9118e091412189450c0a0c246a68fc908ca0abc3cd95f90fce210c0668f38918f34c40dc8d3d036a34bc0e48205127a34da30bc1c90196051c81b8d4d128a07f4699803900ba1d9c3c988c7033e06fc30b91f5025140de0a380cb0392067c67c8a77206e000400180391fa634cc15182a9249334e484cd2271a6d40de0a381c914ee032c0cf903700ba00249285037841207240cf80cb14ee417c7e68d2f055e06fc69e45b19a8e08f42658d490b62352a0e4c1c91a5a02e469d8a87063a4dd20e4c0b9206e0c240e48209028e35346988a87036a06ec0fe924923ea3524a9f86051a824344268846120c71e7440183f6a06f02e412181fd150d408e0e0874c8393352c05380b904b609746998d3b1a724dd4924831d062e34b40e48d3107424914178827f2705251605c82451a9654fc6a08243061218140cf85b11a9211846c18d2d09a23f6c7a7812c8b6307140e381bb1a5a0724698444f833e07f46998039150e113c69e81b9038606fc0e38d311a5a47d46a480cb099601747d98128889f07f454382051a6e113c69881b5127a34ba227c2051a6e0a9c1b381fd150e01ac6998039033e032c02e8fcd0eda1dbc3d887d526aa34e42278d491a9607140e48d2c889f067c2d8894508c235040ec862107d6113c1c9911320c52a1e699825b1a9508f66a3921b02a606dc69842099a9608f469881b72436082469d423d82a634ec6a3820999f219dc05c823d1a6a2a1c696831d048609249e2820909c6501a67cc46308ca117c6a08d492bba350a11ec60904aa0ab40cf823d1a5a06dc69880cb19f108f6156819f028e34c40da81bb037234bc6a48d3d00d20c2c11e8fd50f761efc06687e90fda3ce68118d38950f051c69881b91a7a06ec6a487391a7619dc79c874f00b62a1a7edc4d107ed3ce60dc8d3d055e06ec6a4873908ca06d46978069033e02e405087890fd21fb479c86870c0a092492b830906ee34da79cc0b90d563ce469c8ba98d62351253bc3090172090cac181fd1a6e34cc03582a91752231e0e48d4a86e7003469b83f90c0a495a0e4c0cb017207246a68373118e096c6999375249e580c18486051a8258046a481c11a5e40dc3ce8f4d10061db402f800710d63512463c373039235340658d3d033e02e446383091f3234cc01c95710486560c02e862103ea34dc3b3876b1a820a9c85d87c308c235240e08a771a5d231e0e48d4d0196067c4638d330072417c02e8d2f0ece07043c98d490b92131c26883eb1a81231e0e48d4d0196580c6a0960100c635243b381c10f261fae81b8d2e86e707246a680cb1a7a067c05d80b91a720a841cb825d118e0c243f58fdb0e6a1f9c3ea837321320b5c13786ab1e521aa469b8621069e3504697960103823522463c25d1a7a0e5c15080cb26ea34cc01c95bd04e234dc7918f171a82181432a91631a8507260658d3d033e02e4ab681c91a5e07046a48739118e34e4357825d0fd6225c18487d126ea1dacace8d32918f032c0e48d2f03823524232956d033e02e405980ad1996231c12d8d331a7607f49ba9601249e0c2418f83131a82186c37380fd20aa34fc81e92532a321d9a463cd4908ca231c1848f991a6658367e7960bab0601ac69b48c79a7a352439c84650cee032c0cf8fdb0fce210c81186050e9e493c4638fcf1a651fae065839704ba1fac1ba560381721884924560181961344230914d1a89393e13f82ec839355b40cf80690392350430384630eb257e412d81fd1a6507260e5811f02aa0724034956d017619dc6659601005e08240fe820519a234cc204825b0c463f3c7c9845f1c9e350ab00d56d19fe57e60748069033e02e43c1556d8176029c05c80b3012a0aa415782a31a6e34f469c820524fa070c0df8d311a5a34bc0a392271a6600e412d905f2acf0c24121425380ae3ec405f91fd057e0ad469b8d3504a634e2ab2c2ad04aa114423684670d0e35246a28d43019e33dc2b9847ca0d3033c82b4ba98372071c6988ba91a91393e2a292168c2f081469b81fd1a66009c01090690c42185c7278d40a0d3081469b81fd1a66131c0178027004252a46a084d1099a35246a384711e8a1d1c8349503a48e0372a54c46f081150a614e8d390c2e41a29f5c1c3027d08ee12a860b04754f26ac18d36a78b090c015813aa75f) (ReplayFast.packedGroup 6 0x13cc69e82511a76440c69c44159f7e13cc69e84151a760c6466c441588a202ac2798d3d0eb234d407a8d2f00d202543c387891086202c3e28d4d082a119c6a086111a2e34e434186ab1d5e0bc220ac0f51a5e01a404a84510eb234d43c4880b0f8a350c6a6845100d202543c4880b0ffa3f848cb84150a6235242368d410c22416a20ac451005a006420b84150762109c1f38d3e8f8b1144237847108d635046a487c51a8513ce07a8d2f00d202540d58ceb1f7e13cc228846f08e211ac3c48d411a92350c40587c58a62224a279cceb1f7e03d469781ab0eb234d403480f901ee02540598ccb09e6181489a8d411a9609549628d370f8a19546a48d4308c214c46aa52c5812a07ec1a78fdf24a71edc88bcfe304cd1f1632986550d361b9c38995f7222d13ce6758fbf01ea34bc3ac8d3501f203dc016924909e6494c6a144f3805a33ac27991f51a823efc07a8d2f00d202540d587591a6a03dc07c92490f12202c1d980b31996105c29791170dce194c3e251178e8213c42d544f399d63efc07a8d2f00d202540d587591a6a00b407b80f924921e2440591170f4a037c6658d49258a350c29892a1069e34dc32986e7082e0ecc6a084f329514b1669792538caa1f163e28d36a493332c9248d4908c211746a08d43137b52a432889bca49347d4922cd0d1a8147d627794a8a22f33ac7df80f51a5e06ac03480f901ee02540168ccb0142445c6a48d4508aa114c6a08d4309de44d4abf5117999611846a09135256533ae6758fbf819e3512675cd4d01ea34bc0d587591a6a01a404a8887113a02843fe88411fc233ac2638fbf248635027dfc4c701ea34bc0d584ef09c635246a387391c863512675c0f51a5e01a404a81ab0eb234d444e8787108600b46758d491f7e18442028d409f7f1ce404a957899d7227401691171a8256443ac8d350c2203d46978069012a06ac3c38fab06124a5c11f8d3703ee345c69992271a71227607b80f508ca118c22f8d491a82350c7ae957e910f02cc44387130e2a04f2443c0f901ee332c2ee86e68eb3360c44346238c36188c37342a599960a946a684630c0a01a46758758812b0a6c015809504863efc6a6889d1a82025404f80df0166332c18482ff23ea181430c869b0d3a0a9496280f9093634b42d58d4921a21e744018fdaa3eb025414d913f805609127dfc095053600ac12182af1f7e34f244ec095113a185c17f8095005a332c15782a71a9a34dc3108653258a52a27dfcd5f0129227604a829b110f00ac121438d910e34b2152c619273d025669a829f1a7202cc012829b071a0aac69e801f245e34c405f8d45054a34dc1568d4d013e0254016802b19963da432982e1070e462c17f92c50e8e410c34d8d4901f252a4696889d1a810e3669a8d45054a34dc14f8d39055634f41568d4d012a0a6c06f80b3199611c46a4913f07223efc1c6830905fe34c41c9839b0ca616cca7b832d2b1a34b289fc2ad0d423532821c7430ca61b9a4e1c29b08ae15ac0598ccb13860c647d48d2f027a03dc24b84c709c613946a086e72086350c29895550ffe21042c187350721410e18c829b208634e41cd93390ca20d0ea0c8342a0870a8c14e8d4d201b195469b4f398366336418c8d3c9e6b02cc09c4ce5827234b2671c1a71e692d8630482ad04aa08e43df881b0fda5592010c02b016647b422c80cf0c0a338c0108d35040a34dc6a5806b05521ab45b0402199c6033c0fa8027004202cc1568ce500d601b469b8d43056207fc2338d33017e036c1278d310472051c7e38767208533961568459019e07d405987fd1fe608fc1858d3b1a7a0ad48834ce3804e00840d881a3035e35246988d3d08da48ba435c1af0ed6033c85d8d370ece1fe40048011109a0aac69a92570c0a18844358d4087d706bc067814714ee338c3b3876b0ff21e4c2e48127098e002400889451a9a0fac6a0845510d642ec3028ce499c7033c02f4a77835e033c0008007000600e40938d330f3a3f6492788030c0a21ac6a086211a9a251622c82af0ff911fe30883f4889f0944aa2432185fe03e419042718196054c02f4231855209920bbd2fd07e502ce6a2817708a6350c22b8d4914ee350405995dd1a8d02ce0598d351a8a05dc22b8d49038e34f40e28d2d061606ec69881c123ea29dc6a084531a860efc22c8d4d019e16d40a4913f201a1e74118881b0d5611fc2138f310d16165ca544231814e02e41c9839705e234e20e4c4c7080105de1188d311a8a033c0598d3502ee01a400080091a5e06f40df8d2d1a7a051c9ac913e82ef08c46988d45019e07240598d35033e352c12a82710efe35241558d3d038606fc4a28d2d1a5e47d4031876d02ee338a11ac81b08ed08c66a280cf039202cc69a819f036a06e46978d3d00d20aac81b877e8393181453b8d41016634d40cf80bb0392100c8da83b71a8634fc036803b206e415a0e4c0b31a6a0aac11a82311a7a251422781c894ef02cc69a8a771a5a070c69e82ab1a8a06dc69880d308aa3ce43aa903784aa352a79cc0b3224634d253bcd4508aa02cc69a819f14ee34c40698f3909a235240e381c11a7a34bc8fa82ab061601a40a38fd29e73351453b8d311a1f1154069914c94ef351422a80b31a6a06d40dd81b91a5e352469e80cf09a2223a1afcfd90f5e43741af81d8928b06e40e18d31028e)) (q (ReplayFast.packedGroup 6 0x90c3cdd0371a69025e3cd809700c51e6e016845101be027402d8d2d0ece1e4c0e4c1c902510586016816108051e6635586b1219e35323bfc03b019e269c23c8d43084e4a620b0c12b0612016c696809501be00b401580bd015611442368467049635246a18d451a6a06c403680cf061634f469d81611fae101490a8759828e34c20b0c02d098e1012095c05b1a5a025406f802d0256114423684671a92350c6a281b100da033c7f684c7080a04ac2368d4900b634b422881b11a8a033c06f809508ce350c0368fed0f12206c3c3884308de35343028d4b0d5a11f42b886868257351401684030c0a100402d8095019e1d646a484db0efe04ac90d8d390f363d340b08fab0eda34d402f8005047d1dfe01684010eb2352426d805b02563d3490d876d08bd1d66067802d080618142008497098e016c696809501be332c0d884571fda01a49658d2f1a6a03ec311445f9a1256e46a5416180560584159845e89e713cc030468384a2113c279c005046d04ae02d8d2d01be131c26d921b0255098e12a88cf1fa9058602d8d2d01be00b40b082b3056a0ac469a8d3d1a6e100420184c70c0a30e4129c799252d058602d8d2d012a037c00f8025016602fc06080db1a62051c0d181271fa63d34000876d00bd04be035805b1a5a025406f8025005602cc0d7812f1a72058469a82b304a641bc06d8d31028e098c7e9845f99fe3534310824484c70acc130c02b2acd094e0978d3902c234d4159805b1a5a06bc035809500561144236846f01421e1c6a48d4d0fd2210c829873906121a24302824a82c3016c69681af00d60254185816108a211b423780a11a9235343f4905282b3036c6988d4b028e09543de412f80b634b40d7806b012a037c01682531a86056469a830b04c204bc3fe84531a890986228846d08de492c6a482631a9905660ac8d2f01fa03ec02d8d2d035e00ac665862304c202f4228846d08de092c9258d491a9a0c24131c7e720a5098666581591a5e03ec07e86232069094e0ac8d2f01fa03ec0168ccb08ce094c69a86230805094e233816180b634b40d7809501be00b40fd830b025e1f1c133412f9fb23fcc09790c3252d056602d8d2d035e0d9c13080df02aa05640b0852f04c6094c69a82512071098e23684671a9214c46a1425380d6025402d8d2d035e09840aa826301423d349258843005a00ac1298d4d08be18148758d4a88bf016c69681af012a037c016802b0812131c166cfed054b0c24123425385821884129426380b600b4015845104c6482431082ff2a0a1022131c4511a9a119422f8d491a86555c8fd86e31eb9056602d8d2d035e01ac04a87a30f4a3f6405081591a6a098c160926084c7114402d8d2d005a00ac129862124c1094e12584090612131c94f41598f4e1f9c3e487a31fe607ec1858263046e0b34856405b812a037c0168ccb01ea03dc07c8d2f00d20564129805b1a9a0adc16182bd1a7234f469b8d09069e221c1528d4123ea35244de8d43254211747e242a582b2016c6a682c11a6a0a9415e8d3703f6025415b8d3904a2448c11c42a582b2016c6a682c11a6a03d469782c31a7a0af469b834f03f60254929405b82b20a9469c82b1056634dc69a84f30f6e016c30290371fbd016e27987b702b20a9469c82b31a6a03d469782b51a7a0ac469b834f03f6094c0348095113a1e043418d410c224aec02d89748d07056405e903489e703d46978159054a34e415a8d3d056234dc1a782b31a6a07ec04a9116854b056405e80f901ee00b40158ccb09e634d41528d410c4610240998246854b13cc69a8d090d0634ec07a8d2f01ee03e404a802b063a0a94123468384ba352a279c2511a1213cc6a4846504a603d46978069012a1ff47f087871f5602cc3418d410c224aec7ea801306120fe4263813c8d07094c07a8d2f00d202540ac80bd0efe415c302858380764c7a279ccff1a12094c07a8d2f00d202543fe8159017a00b42798d131a81094e0ac80bd015203d4697801f004a06b40d081ab1a9234c469e8f45245e0afc6a68d391a6a094c20acd171a81094e05982531a95056607a8d2f005a10542c18d4102b206b46a484f389de10020acc025003e02cc20a80bf112634c48af81591a9a4d4c69c86b108b21a0c06084f31a7a1d6469a80f51a5e01a46648cfc912705646a68cff01ea34bc0d08cc902b23534012801f0166105405f80c100d202543c3884311261a22664c5831a82105401690f0912703d469781a1082a160c6a0802d0e6a43c43ac8d3501ea34bc0348095004a007c0598415017e030434184f31aaa34f22c1c1591a9a1a0c012801f0166105405f87591a6a02540608cc882b31a0c012801f0166105405f80c109e634f43ac8d3501ea34bc03480f901ee02540168ccb0b06416c6a18eaf112649243738653072234dc184813303f641ec3db8ff31fc6201c3fe826702b233aa449c0b309e6224c69e4eaf999602cc07b80f909e634f482d8d430c0a44d47578d40a0b7194444986e69d5f1a0c012801f0166105405f80c10eb234d404a845b0ea935568308fd48b07009400f80b3082a02fc06084f31a7a03d4697806901f203dc04a802d19961cd43a187470dce35240d686511a86117429880a10f1221044058583098e33ae2ee841729520ecc6a04cd984a234e2449c743065a0e42341c7591a6a) (q (ReplayFast.packedGroup 6 0x34e403581af1a121e2440583f906ea34c416684c7099a168c2e08d46859b0b34302805b1a5a094c1598d391a12025415c8d3700d60afc69e81af0ffa3f8404b83f71a810dd6129812f1a920ae469b806b012a0acc69c8d0900b634b415f8d3d035e1e2440583f9109a1eac3c387e70ffa3f6405e80df01660e5c1ba8876859b04bc6a48253057234dc0358095056634e4684805b1a5a0afc69e81af0f12202c1fc884d0f561e1c3f380bd01be00ac05983911a620e5c1668375835e131c2d185ab0b5a1cd40ec812506e90fe60958d2f012e3504297854926d6350a1c8c253057234dc0358095056634e4684805b1a5a0afc69e81af0f12202c05e812f1a9204ac69780971a820e4426384cd1a8e17041a18f431a8614bc9b5439184a60acc69c8d0900b634b415f8d3d035e0ae469b806b012a037c01582cc84a7094c04b8d4100b634b406f802b227e18141fb87ff1e9a090c1848c390c2d094e6a2812f1a9204ac69780971a82016c69680950056131c2668d4704a6048c0a38d310b820d0c6a18261203d094e02d8d2d098e35147df809501be00ac1298783035e34f4015816086e711c43a39246868711a4a174253825e35240958d2f005a02cc03680011a86017c2348549084a1dc42d18427103616b423b412f805604bc69a8253057e559c0978d3504a60afc02d8d2d0362025c6a084d1025634bc07e80fb012a037c0158ccb21a21e744018fbf1fda01ac036800d1a6e350c1fc86050496195c19586e684c3181412242539a7a025c6a080df00b634b412990d10f3a200c7ec812f1a6a06c426880951f7e3fb485d837284a704bc69a830900b634b40d8802b048e4c24121412f80b634b4129830b025e34f2129c0971a8209846a6861100b634b40d884d1012a037c7df92cb1fd904be0978d39012e35041308d4d0c22094c2b580b3061234ec1cd8343071d094e04b8d4100b634b406f82b1056a34dc69e830b04a64342130c12f1a72016c69681b1012e3504268809501be02cc15b8fbf06d23fb41308309061634c49118d3c86d301ac03685b11a6d09867df805b1a5a06c404b8d4109a2025406f81471fad04be684805b1a5a06c404b8d4109a20254128912322e248c41fc412b825e0da46a6812b1a6a016c69681a900d2025c6a0809501be007c01280b3056e3efc13080bf01b634c46a2814708aa34eca7d8fd31a920c2418592551a7909861b48d4d00b634b40d48069012e350404a845108d611c43c48d431a92200c1d984d107e504be69c8d0900b634b40d4809500d209843c48845025634d40978d3b061634f418487b706d235340598cdb1a920e4404b8d4100b634b426881a901661cd42c08387073a34c42d98d4484c3016c696812b1a6a04bc1858d3d061234e43db83691a9a025c6a080b308c2336c6a4412f812e35046868d39025e34f468483691a9a016c69681a900d2025c6a0809501be007c0128fed098e13442668d491a8e11c47a287472a0504be3db8d0906d235340958d3500b634b40d48069012e350404a801f004a02cc13087810f0e223c09788070fce131c26884cd1a6e35246a387c5017e19546a183b3082e14bca6685a30e6a17041ba83971a611ede68483691a9a04ac69a805b1a5a025c6a082c3057a34f469b830b1a1a04ba1b4c12b1a6a025c6a087d106d204ac69a805b1a5a0ad469e830b1f7e1eda1b4cfbf012e35040958d3506d21f4668b8d3886d3016c696812b1a6a1edc69d830b1a7a0da405991068f6f025c6a0846300b634b40d4809500d21e2440187871f5604ac69a8611047d0da604b8d4108c604ac69a861100b634b40d48069012a0c247df82a58f0e1e247d58803047f08fc00983f4825700ac09582a51a124cdc69c42a582560984015836905720afc1598d371a7a34e4152812e86d304ac89f4261812e4912095c02b02560afc0b0cd5f048504be04b8d4100b634b403481a901be02547f684cd1a8e13446a487870fce1e043d090fd069e42b40b891530726424c698412b9a7a025c6a08d0d00b6025c0aa812b05823efc30c86051a5a06a40348d41012a037c0168019003e009401580b319961e1c3c480a10fce200c7a6826121a24a7c6a484c708e20fd41d98d43025e1cd42d5849b29fa090a097c377201904aea928d990c4a1b8407f409782c21814095830900b634b404a801f004a04bc69a830b1a7a34ec04b80930362068c0d481211a9234c4697846d073a47749178d371a7207ec12882391f8e07263b38062812f016c696812b025e34d469d830b1a7a025c0b0860506120254059836903921e9e8838d388393016c696812b1a760c2c69e81610c0a025406f802d1a1209443d3846f0f6e0e7469881472a7a3d340e447b782c2025404b860500b634b4095830b1a7a0da418480b3070d1e9e04a8d09012e058430282511a9e34dc02d8d2d02560c2c69e83090f6e33f43d380690726346a3dbcba91a991e9e6848cfd05ae002c98187d086d30ad415d8d391a6e34241288d4e825f025c0b0812b0612016c696802b0c42401cac182431a9a352c69c8d37057e1abc684825d1a7a06bc097924b06d21f54ac4409782560c2402d8d2d005602cc3d380972436051c67c8d3b1a6235349048d35061634f4161839d070d1e9e228812b0612009401580b30f4e02a46a5825d04aa34e48378d348f4f) (ReplayFast.packedGroup 6 0x34ea02ac05500420b140598d4b1f6202fc12c8d4b00421acc12e82c5071a350431086c315050e360108cdf0d3a3532010cd390042352a194cd3d059b0c2c8f642639e7206c4696423b8076269a05bc2b11c9d02d61298d3080b348846984021803e02cc7d880210c0a0e3402c8d35059a493c7df8d33007202d46a086071a9a018423584710ece350c6a487f92aaa34ec26890091ccd02d6159832880b300847d880b30c12182c6a68d4100a70adc85940218042015469a8255118a008402b80551a6a0954029936300b21c5419a80531a5a02d40598ccb07e2228a02ccd3b0042016402b80550c5202d4059925507360e3c94782f080b3015469a825500ae35047df8d3d055634343aa40219f62007c0598ccb0476008412a825b1a6a34cc69d906f05663e640fe831f1f9611441898fbf20aa34fc02c8d411d020ae49ab8d3080b334fc69e8d4d08da119c6a48751088e2be470d4021847635347d880b3082a008469a8629055a0fe483c80bf1a6e3efc15a8fdf1a7a1eec7e388410ece018c02c8d2d243606bc1858cf904c5008620a823b1a9a3ec4059906f004235046cc8d451f62007c66580cf082e34cc7cc81fd0e2a415469f83690076200c3b88e1c8043114400f846d07f60ffc6a28d4909e600cc05b8241004113ce6a286ad019e38743b7877110c2206c323847d0e3216b42d7852b1a8d10567d884151a6a0b34159924f1a663efc20b8d4106530ca46a2445f9f26091220bc03908a2007c059916300c2350c3b384690ff235241fb8fdb2066399a20ac23b1a9a02cc15683f920f234dc7df8fdf1f8e1d9c20a8d4108c61d5220ac58300c10fe615684511f7e1d546a08d450d5a2d840fd8d37244e07dc699423b9f6202cc15b8d45017e033c237846b1a82350c82e88011f5608ec1c69163007234cc9278d351fbe42621c6c25504b634d49278d32847702cc7d88d4508d6350c2378d4120ba200c3b888011f563f8403684711a92114406782b719961a9411d8d350c3e0e349d7805f1a5a34ec1f8d3570eb10e3600f8ccb000600ec01c8d3f1a663e640fe905506120c9c1c6423b803e02cc12a923b0476018c69e830924420e3c1cf8d3087d747446964399876e0efc69f90f91a850dd615187fc829311540d18149099a0dd4006898686eb05241ba4391803e3cd21bac1a3099a05da1b4c4552171096669c86b31a1209140fe82051a6634dc12c87ce865304b46a48457019e332c9278d3300720ca423784671a9a350c6a5825b0d5a01844d387711a7e206c1db847d0b5e351c20284d72b6634ea194c2a501664a4a096c0b308da04b415982a5252504b68f0846d199634e41948409098e13bc6688d2d2436117c3b38793048e091418482bf025a06bc69e4329819e00bc1d683b7077e34fc6a184531ef635343588cce859b02cc152906e8573051c81942a5a6de036c6988d4504a734ec184831d062e34b41f58d3c847f00e4060827100c234c412b80db1a7104fe00f80b3098e13346968329027d08f6280801f24363ea469d422d84a20a7c684801f01661dac7f980630d06486c1848136845337446a541ef84a20a7c684860519ee21d46a141659a7e00ec1288799134e08f20b0cd2d035e33ba097c06d1a8504ae1cc8a70812f48cc6974059803e02cc09c8137098e13bc1848d490e7222443dc852f00b10256159816080b719a414c40599e4234ba00fc0971a8234346a2801f00b234c200fc0971a82094c69a8025003e02546a6812f1a9254b469c805b22463dfa02dc0951a9a094c69a812f1a92007c01280591a6254b466c40599f7e016404b8d4100b6453469640959f7e016404b8d4100b634b46a28095229a34c204ac12b02ca34e402c805b1a5a094c69a8fbf012a025c6a08611001e34f41cf80db05e2490c355957c82cb025c6a0825324d504ae02c82531a6a025c6a0805b1a5a02547df812b1a9a18440078d3d056a4c1469c412b80b2094c69a805b1a5a025406f82c3057a34f469b81af0616420a02ccfbf012e350402d8d2d099a351c26382531a6a04bc6a4812b1a5e007c0128059034606bc6988d3d0b820dcc6a681651a8a344469c922b073e4aba0b2c5c1015202f49238f4306fe05940f7405984a634d404b8d4100b234f411482b5058634e468b8d4c8453131c114836905723532114c05b1a5a094c69a82291a76049418480591a7a025405987fd0ed608b411f82510f4d08fe1298d35025634bc04a802b1a9e411c69b81f71ed24774699922704de0e4c7d28d38845b08cc0314229812e350426382531a6a08a46a68369224608fa02cc0971a82016c69684c704a634d404a80df061608a46a683690ffa1e047e9876b1fe608fc1f884f304a634d406f822d00b2005211fc0950ffa3fcc7f082531a6a025c11f8d40845308a41298d35012e350404a8611054a0ae604b8d4104a634d43088677025e35240958d2f003e0094059806b00da23bc69b8d4308d2152405f94cd0cae4f8a114c2531a6a04bc6a4812b1a5e025c6a080b3017a08a4035806d1a6e350c15e85491a9a16ac32b861127c623ba114c2291a72094c69a80950ffa3fcc15c8d4d057a34dc128907a8573025c20a422984a634d404b8d41012a0adc1588d4d1a6e18440358229252d094e0978d49012e350402d8d2d012a02cc12980bd05720afc1598d371a7a)))) (q (q (ReplayFast.packedGroup 6 0x351400f806b1a6e08140368d4300420294ab08d3300d234bc00480010612004c69681af018202ac05a8d3901ba07ec90d822d0ece1e4c61c84c722d635048688d49045f17041a1422d84ae08ae01080c100c107ee0938fb32b3907be0b2800900020c240098d2d035e008406081ef1a72036c698814724a2017a0f7c16500d234bc0358d3700120c240098d2d0042007c05981ef22be34c41cb9121201d07be01080c103de1dbc3ea8d4b04ba1acc16a826f1e5105960098d2d035e0084060884d0ece351405a81651a7234fc0f7d1571a9505960098d2d035e008406080a50146007c66580b51a7234ec189831f025e34cc01c825720ad04be0fe9054816b008406d80b4801f004c6968d3d035e0084060800f00af40dc316400f8612004c6968d3d035e008406080ab028e34c48af80db1a72094400780571a7e45ac6a082630002002c88d844e80af00ec1fc90570ece002c7e38236801f00840098d2d028e34c490d822b1a7a06bc060801f0166131c38b888f001e0ce469786050dca059c790855b00ae136c7c440578042036c69c8251002634b40608d412346098c2a4812e80270084060801f01660e44263801301b634c40b287f924b2015c9108153057234ec6a38d350632138c69e8d41034a0aac9b3405780ae34d40f7925902ca008400980db1a6203040fd824f1a6634ec18c8d3d034a0aac426806b213107ee0fd839300ae34d40b28fc703de0c2483d8d371076008400980db1a6235141c884c70182489c699911d267e496404d82ad1a7a3534a3a87470e6a3524114c5b30b0107ee02b8d3502ca3f1c0f7830920f634dc1c887170042004c06d8d311a8a02a4665893f05c23dc4ad381f509b208dc6a3809b20d907be0098391004207ec69a82a50e2607ba0fdc0210026036c698839103f635042778d49034e351422b84e31a8e16d49a68165018229f45d38919045e21320fdc1650ff235141c884c708aa448c1fb41ef82ca1fe401080130722131c0548ccb054a18143bd84eb1a8249641fb41658042004c1c88ccb02ca34d4152871303de351c26c8f93200e059483341ef8722008400981651a6a0a94389876701b634c406080a50146007c6658153047e40f46998d3f1f3207f4193905482cb1d9c81b80210026036c6988d450722131c06081651a8e138c26f8d411a9211540d38055055634ec4e18d3c82cb054c03140138722004c6a084ef1a92138c6a38d3900ae34d411688151a8a115c2d7822880270e4426381650ece1fe469c80571a6a0a7c01082511f8e007c6a280dd08aa0fcc0098237061242720b2c01f016604dc69c80571a6a09441c884c70042030405280a3003e332c184871702ca352427484df1a8e08fc0308d3300760e3c7a590551a7d059614f82510042118402a81a71a62457c70e8683000e449c3df40558042030402a8d4480af007c0598d83026d015686b80011c3900861c68d4103f6008423682591a9100861c68d410042015469a825103f608f469681af1a7a02cc0d48d2f00e2015c0d88d491e8a35346a286b123fa34dc0b2829f1a1207bc3b3876f1f8e1f547ef82d51b9a18141378d331f2e102211ec165072107be0b28d45071a350401080551a6a09441fc916b1a7d05961c68d4100ae008402a8d3504a2342405982671a7a47f469b81650c0a3f7c7e3876703de138c6a3823d00c507be02a8d3501660e346a0805704ce34f48fe8d3702ca07ec69681a9036234bc6a4807109b620ac05f416584ce34f40fd8d45071a350401080551a6a07bc69681b11a9216940b241ef9a8a07bc1c68d4100aa34d401084e309de351c6a485af045a2054114426783f60e346a081af03660faa0fdcd4503de0e346a080570042015469a829f04a2342400f80b303f634dc1338d3f00760fe482b876700da002c7e38d43046e119c18491fd0651099e1c68d41076e07ec69b80731a8a0e346a08057004202cc133840323fa02fc2008d3d057a2192133cd4503de0e346a0802100aa34d41288d0908de119c6a68d430d6201b413384050c0a0b3467e8d3c84cf008468480551a6a0a7c1c68d4108ce350c128846d1a9248fc3e68d4508de353435882d7072607ec69b80b3098e099c69e836b0e6a462a1b5c02100aa34d414f8d0903de0e346a084671a8601b43c487ed1a8a11bc6a686b10d09099e01080551a6a0a7c68481ef071a35042338d4300da1e24422825108da352491f87cd1a8a11bc6a686b105ae0e4c39c88970b0234c42d692ae83f735140f7838d1a82008402a8d35053e094468480b300d607ec6a7924b0ffa18143e488430ed60fe469f83b72566100c6a680bd0d623e8c133868507260dac8628d3c87f300ec70e43f1834634c2166c1ef0042015469a829f04a2342400f80b31faa0c24166438f803e02cc09b83151a7507be6a288c71a92008402a8d35053e342412883f103de058469e838d1a82015c22c84531a9a350c03a8f4483df0e3c1c68d4109b6351404e838d1a82008402a8d3508a6350c0f7957e87e30e346a0801f016604e4277838f918e3522090c309003e02cc09091ec8247007c05984c7024633921c6cd450042015469a829f04a2342422a91230ea9098e42687fd20ae435c3b38ff3000a018c092823680ab01541608d4d0042351435882c51a961b0c12e8a8280ab01546a2425984c6) (ReplayFast.packedGroup 6 0x41c4eb41f783ee041408389dc83ef28740818b6483df01d4234922883930704a59416f9c0a052c0a88d8a82cb1b74372833282c33dec32d4159837a05ba09fc2e3074904be33b954c821b1e3c086412dab06484a091c5052811048633495e5052619dc43840b58cd244aa059c56528d9029636a873281332b241b08b0e812f0d5c591409583b6062409e95248107071c2d4405d883a442a02dc6751171016622b81b31099015e161922c80670364023808d1e563f92010c0d106e9001e22b80c9085614c40ae87a90f4a202c3bc8411000e01f200fc5310f2d004e0699114801f01246ba400b8d5211ac32f40098cce4552002c00b0612003c69a80131a5a001401080091f3234cca1493c88013002402d400b8012008406e800f1a6a00140098d2d0042015c69e800b1a6e50a469981fd0129002e02b8d3d001e34d400580131a5a002469881470042030400f80b3040a0154697905f006600e4699827f043d015e0108d45001e34d400580131a5a00246988147000a027c04d80c1055e29dc6a6805d0ece21ac97a4055a4663da4790855b0105003e69d80131a5a00246988147004203040078d33007200141558d3d053e34e41cd800b003e02cc19e830920be34bc91992bd1e41003e002829f0fd5002e3cd80091a6200140078d3d054234e46a2825300b10026002802101b634e41508d3d053a34dc1518d4d053e34d404f80131a5a00246a0800b0ece479c263813f09a2351c1b98d488017008406d8d39000a0a8469e829f1a6a3fa48a24009800a0a8469e829d1a6e0a8c6a6829f1a6a357c79140058026008406080a5000a34346a080550012025c8af8cf508ae11640058d491a9a34d426d81611a76328c69e400980ae34e412880091a69025e02b805b81ba0082004c0571a7200140048ce080af0154002809d002634b401080c101b633fc6a28d311a9a115c00581471a9234d469d925500ae34f202ac005013a004c696802101820c2402a8d3502b2001418480551a6a351422b8d491a1a350404e80131a5a008406080a51a7203741288cf50f7a136c90d40559a8a002e6868d4108ae11646a48d4d0c4204b2004c1fd004202a41228cff1a8a353422a86211a81001600480051a6a002c007cd5f1f362a1a005c0051a6a00240098d2d0016051c69d8d31062e42da005c0131a5a003c1f8800f03de1d9c3fc87c30012001469a800b02ca34e402a83230656025c6a080991a6647a469b820500b63da204cc02122be02a405280a3003e332c0fe812f1a7e09841b440978042457c0098d2d036235240d48d2f199604b48ae862280ab008400780131a5a06a46978009000a34d400581651a720304054801f0166015469b90af2289015691981e123b9003e00480051a6a002c0098d2d004203047e6800300723f4c69983090169002e00f80b3199601ac03680691a6e350c69782051ed23c8433485430e65001600480131a5a007c81b80051a66003c3b687b11a76002c1c9839d1a62068c6218fcf02e201a404b400b8166001469981f7004203040548009206e003c3b38fc7046e0c2400581c91a7242bc69b8239002634b404c91dd229e06a4697400b802634b40028d3303ee40dc00787671f8e08dc69d8009004203040a381211a6221341ce800a801f00146998039206e08aa002d037002634b401080a5003e003c0a38d3122be07ec3b383f91a7e00143df8ff31f56200c02a806b00da34dc4d48d4280ab00840098d2d028e34c48af83f91a7e486c06087fd253a048c6a4937f1a82435470e4005a06e00840098d2d001e051c698915f03f61d9c002881101b634e400480c1047208dc3028121024a01546a58d41173a1acc1cc92b31a9900160028e1c83f700240098d2d001e34ec0a38d31073a40dc01080c1003e332c7e3800b109a04840d4823720f634bc0fa8d3724663da40c482870e65002e0358069001634dc6979327046d003e81b8009002634b401080c1039234e40078393045a1db43b781fb0f621f5469882d303460d94621422da06e07ba0fdc39d1a75003e0e48d39206e00240098d2d004202a40598099001e06c40d18d491a62457c0f787670ee23f1c40d81fb1a82344485f8d4c83f700840098d2d034634c48af81b11a9206a4697903701560294051801f199645740fd8d3f0efe1acc6a541fb809e0edc01881f51e9608e42768605218d07be01080c100c5003e81b800f004102660098d2d004203040358069013234dc69793270f79072681b8009002634b401080c101b634c40d187bd1a760c241cd816500d601a468f4165802634b401080db1a62068c007c0c1109a0722004c0131a5a00840608d3d035e003c69c80db1a62051c00480571a6900260098d2d0042003c69c80db1a6200247cc8d332c1a01667cc8a86801f008406080131a5a34f40d7800f0ffa3fcc426876700b234d4185868280b3002402c80391a6602d60fe80210152090a02cc009002634b469e81af00420304007884d0ece02a49ba822d1a65003e0048d3d002634b401080a9014a007c035806d0002002c69b8d43001e34cc0ff95611a7e02d402c87671f8e05949ba8d3482cb0c2c11b40b5804202a412882431a69016601080c1003e02cc1fc805d22be0162007c009002634b469e8257001e34d418588be801f582c004cd3d001e34d40b281ef1a7e)) (q (ReplayFast.packedGroup 6 0x1a6c2244d178ce20f742b19318970b1c9436d85fe9537091c2edc5db03fa17f2527c3852b8928a6215886894472a6c52748f9970a23e2510ca23144215dc5144d138d5a1acc75e4d1180e24eb25c2cd6302fa05cc6ae4b7596d62e145ba4d0d992a34a2570c36316892a165428ae1268a3202542cc8d268a18fc5424d0987d20f9433892fa930f0d5459f4177930e00340bb4cff8a8a11a4a864cfda0c604a200fc429003d118e23183f68d0f116415186b10d0d1f9631d87e485af0b5c7234cf988a610ac23b900b00fd33de78c84c2983b525ca934b8d899a132c75a48c780d2231a3f2cc1d06aa2e321bbc1ab06ee0d3c3f287a102bd33d60b8938899df1b9c24cc49b093200c220bcd57082e35642178e1299d71d2c2d54a918a0a143c5484ce588b21ac423e42ef81b60e7c1774ce1888245a266fc6690bca09ac32d4cdb9386459489c4cd980e64e0266bc06920c93346265886a997b06fc2a04b85970a15dc5b64ca7994e32f2633c56f0ada319a667cfef067126fe1b089be93f73b8c7678e94926707dc499810912c527166b389fb06ae2712665c45920b11abe78686af1d6d33260e181b7074e3afa663c74b2a5a1d32651c5dd09c131966328194992f06540ce855b2a3d319695e8158989b01ac14e87fc9317131ca318c7b0a16262a621c3cd281e08e261cd46318c9308623592a8801310740044c0f87061a9a606d5cb0dc246625d4c1c102d52e7638783b715e6100a5ccc4750d752e4e34d915496cf3acc01885e525112c0e379863b0e39278e2358424823700b400e811a81ff04cc07f469f8d3e45524cacb0313c604245cc4965891647024a5c81f1ef124d649a894b020a040c5b34935932a24d4084896496c34f4c5a54b2b9b4e050c6f246bd89261af42a542a785560a9c73d4a0b93fe074450546bd89261af48de4b238b2a4f449a8870f22921a6c7c44b0f8d1a4f424fcd3a506aa0d8c4fc4af38b3a4842564c0f727d52a1e34d921682db05b42a849f38dbe1d224e9c9f3163e0d644e949f386c60d544f940c5834203123ccc5dd0f3113ce0d084f286eb03b41ba414981a605222e4c1a30b910b9606982e494fb01acae04a7b819a56e253bc6632779228e05c88a282b706ac0ad4a1d84a248f24eec45b25d5275e21493409387115487a42378e2608da20cc5550831189e2ee86269383030cacc49bd85c655da4d4c035198d218e3898862828b0514aad49a7899255624d1c1732aa5267e331954a9323157c60649758aae4602169c18d05a50b560c282d492c31994882493f8e1e268a48cc6631b25233e24595ba918f1184a7d48c58926303a45fc2ff29ed22e638393b291470dfca4e489f8aca4fda44ec15320d91dfe3bf94e091270bf4a22489198ba31cc2b88c6888973d24225488f81ae45a2443c0d72665188e23391b51e92135c31190e0839315240e4487580963e0a062c0c528e521c60898117009a46e2435c1a92b5900ce145803290cb09ccad7485d80920ee421d83e684b700e412d8e1c90a706cc39c8e4c90570afc12444d38ba218cc28284d290530f3428795d8901714549dc8f8c90034f0439043bd8a3a0ef47ca47ff8cde44aa3fbc1e107551fb61b893da861b1c0418647eb848a493c2ed85fc8fd31a4c95247e7824a1bea3dbd00526151e3e38393cd25864bec160937489a71edc7b0410b89061bd4287871f1ffa220c440888b103e20a442595fd1ec2134c24485b70086068c0a0810b01a61e3c85447e38ab2511a37dc37105f61bea3e8c67910ba4f2a3e7d21f0e391f362b087e28f8b3d2422247bf840a0f9a3dec5611f591eee2e894b68f730f34a0487b7a7ca17ba3d6c589283113ee38984fa8f5342842a747a7981e108405f879b8b2e30c2131c2cf04c51e6634d91550cc219a479447978e220cc4aed83348f1b03dc1804787992e144c4cf47838cbe196415e86a88eff1dfc286851318991dfe4be850512fd1d6659594a318a11d562b184bc881310244e08d528d7b452427b46a58baa50f2348c0db03e11a1671c81471be1113e227874c877b122c8cd84bd009a0f9c01683bd076e13d427d81c5026e4cec94446838cca180a32bc1ff1ed118b622a84788c4b01041e787f700f9187e0838af28c2f137c81545f1a986315a2efc35514d516c61aa8a668b53397c51e45a597260d54610458b97d6160e1aa8b488793044425c83c88b03068c0ea45438d7a1cca279c14d2ab913b626f959089d71c342c786a50e91113e1d383a52a5a1d2a0b6c16702da07042a544179aae382a20ac04d27d20fa2204c077138237a413c8dfc87ff032401a92db20b90fee1e0840087f32d141f8cb3b079a2cf21f5ca7f268629ea1ccc89f073204140848960873326440818b628723035c047438f8d1a4a921c6d0bd0e990dd6ab9902f2b8a04da0a7c14f21ba1eb4866437381c61e321b5c45d24190d0e70e845525b90cae025804703350ca633792e8863f03bc0b442d79ad210b472242d581de06d40b442d381ae0b36022808a857302f415b82b1242d0ab6540863114fd0a962c58c30850f199c97842678cde335a131c63f0cf2214c9b8426188ea1ad212cc8510fb24a0c2f842538cc624440279104847f19bca87423d8d2243ca11cc3cd0bdd08de2ef83fd0c4908b633a829884570df48894205805a007408941fb820a) (q (ReplayFast.packedGroup 6 0x347457683cd086238aa1a4c353185230bca058c2a855b0f8c5f38bdf17c62fb45f483cd0de6134c326882917c238dc5f2950d0d424122155c2ab0e620d2415685dd17263cc423f42ad95c233c41a485e5079a0ab44078c6e855b0d242f283cd07c60ab463686311a52215c41292cd0a023d8462e851f0697266c63442ad8bca0d2c31f82ac8697121415583490bca0d441e683e3078e102c9668e2b0a020d2c8098eab103a195441a947d28310f1e1e683e3259a38dc28085bd20263bc4411847510aa34a463b4351879a2f8c5f58be91a52215c412942520250d26155872f0e620d2438685dd0d362e4c3a58f310c5d0d265708aa105560d445ef8c5318aa0d4c61283491e62315462b8359140a158462884751c5a3bfc1a583471d5a3b9c32a837d1e1e3c5c3088e9e8693316462785d10de6315c1ac8a050ac2314423a8f071c5a14cc1a492fe86a32a841f183511e6228341e68e2b15ca284424283cd1a4a055c56e8431078d28366358be707d731fc6408c8315420f8c1ac8a0d0ac231d423a850f1eca3bc49458c610e1e355c1f5435195420f8c1a883cd1c561c046378a1197d6323464381570de62844414856118f11c063808ae597c631c463686f310520d64634856114111c061e68e2b090a38dc32681570e0210c456eca0f0ac231dc4cdc4751de110c62e892e10862213a380c3cd078e0d4c61543c7a5c20d4c42a83c7185e2224945443186920d1c3ab8ee50de61c041be8baa878f266c2b089fe86a32a846358be7190631fc1a8856106b228321a8cc8118ea11d42878f071c5a4a2c298948b11150aae1558f3106a21ba43828b73084a0f1c37382f508fe10c45ee87d715c911fe37487050dce1a6c9fd95d31eed10c6678843117c61f5c23f443188162b7457583cd0862203e64392cd0a02404c411885525c218d46f44431879a12143eb941b259a14047ba901302ae208c40e8855101e20d469484310a6a283ca688c7695d71f5c5754add890a2f9c5f58be9079a18c42e88d291712215c3808825172e404c280928486a32b841558f312baa0d422f8cbe717da2e5c5f286f710510d461558f3107c62a841a88be318d6313c6388c6d187e134c3798e2b18ba20a41a58c691d561954824435199e22b7455083e3090a349c5f58c8d190e32042f886f30ba238ac75583511711349e56e8aa107c617941e68e2b1d560d2c692c3cd17da2fa432684d31a522f8442b870f298213d256ec64f15ba33c65ef8ae986aa2cf256ecaa107c634942f242bb879a2fb49488be885570aac15d87d71c661f5c57486891a3a52bc1e68add17d60d5c5774adda59a1404809882310aa34a45f4835715d910361ab835315b90aee15582bb1c660aec34483e3081a2ba2344c5dd0d361982206caa11a3a52bc39a8485079a3aac71b8e2b1dda1034326834f06a23b943a386611df2173c2f182a917125424775860f0d12566a326c3cd17da2fa4379882909a62f942c68be0857719a432f86d70e650aae15d82ab0dd23ddc326873285570aec67882ab1c652b961ab8ae485570aec67882ab15d32f8c23fc35715d10aae155840f8e1a4c02155c3e315423474a578f290e6a0f347728eed1c6e3a6c206840f05564c94326874b1df21c3c8ef8eeb0c2211fc344d4350d110d365f58c8d190e0d3437985d1171134765758be699e319a45c98aa11a3a33c45ee4d1d8cd22e4c55083e31a3a19a46938cf117bd349e3348d25879a4c9268ecaa117ce33c63998cf1068e347215dc2bb0dd21c143eb959e95c32f74396c355167517965f385e186aa2d1215dce1305763914693826d041617842f28e1a8bc317843968b928bcb0aec13685e504160f8c5508d250cb21cb4ad387451c6e2b841ac8bde9a4b1d1c8218cf11a4a14c46954d279a4e39161ac8bdc9a4f19a41f194e90dae196434d8aa11a4a348c2148d269c370d645f14ae1879a2b82709c2bb07c6384c39686692b4e09b4377870f0e1a1c143a2801b1542386c5048a05141a280c1e68e369c3751e40808e1b1c672b941b08b3a9c37545455083e31c3638dca208485079a38ca71bcef71dda14c47154e3398c2320c28287629c372d2c59e8b4707f22d142698b3e9c27434c1f187330dae19643a3869b154234946788d2b1a4614c46358c3f189d382e62c94d51905108e46e8499084600c2702ce010dcd10c664384311889380646e8efc9bfb16242e24c398b121d224c5c98b187137a61568a829bcb198c92d4de38a521c3c8de91411f1137362aa85890a0217126dbc69b251936ae040819c9b4f06d40c281e89b3323740378cd300623c646c9c3d70ea9362e1cf8e329b07036c9d54d7381da04e26b4d2e70271359e2ee86690cc23ca49fd4827904e4fb26b1c6311fcd357e1d783ce9abb1d84ab186b49ab315ac3de4d579116212c44487610c8635569be82610ad6521a6a9c4290a69353e2848f649a9b39dc1278ea29a9719a432d4d499b6e093c6d54d47820a361a6a2c5572349350e7008dc09a83093c6f744099ae6052c2044d3f8b7238dc1278e3e9a7b11541f94195811a065269dc673225534e60928de29a6f14243db422d810e08b269ac6730fbd34ce0d381d49a6312e44614d2f8ba25222696c55d0b8934a62e886310bdd347e026948c95d70d5c57542bd8cb2197c15e95a69a372f7423a8bea8893) (ReplayFast.packedGroup 6 0x464240ec8dd113d203e46e927c8fef237483c47c191ba48aa3dbc8dd245d1cbe46e90768e5b23748b741e391ba078a349c8dd1e891a2646e8f6a817f237405f403191ba00c22f0c8dd1e3114de509836316951036084810512b10fe62f19498861f15b43db42ab8556178216ecb47055b0d8c50742ab85ba0aac1568419292216543e042ad85560ab418782dd0ab657ac20642dd855a12941fc830f05ba14da1fcc3f90bc3129415643f9a7260c3c155855b07f2124c3878595251e49fc9018c31026e3e221fcc2ad0a660aac1879393055a106464a85230ab60f8c33787331a420d541fc44198b124a02187c30f08320aac2ac84d30a6f14cc1564319863255ba187c2ad15d20c3c3498419055a0aac39785950b36178496383e3067614dc3ac8525027a18bc39683cd0d12383c4c4812518c51cbe20c872f055a0aac3e084a48d1318fc1aa868916851f06a0c855b0b7a4d6a397c419061e5242364ce0f1dde3bcc7748e4129fd16f632590d2861f1a4c20c82ad05561624187928106b22812187c7bb0a02178439685550b7a261c38285890e9a0d9c93f9409103a1f8429b82fb06aa0c3c4ac469388320ab415586e906a610341ac89ff0ab653a220cc2ad172a0ab42c186c908320ab4155869327261f042b58595192a0d545748b430e5e0df495286772b2e18f438d88491112072c3b083a9058a4f52397d5950e5d1f063e0927f06aa2ba439786f716091cbe31e871b094a14cc44191ab07964bba349c2ab0d9215642c488ed27262644349858924fe378c2e246c98d922ba415646c987c61cbc3648c49191a382c63d8475150a3bc2364c72f08320ab43648c4718f24f7454285ee8d931b243e0c355271d1b261aa86c88e5f106415587bb0a021cbc6238c8d14322a1433647bb8aaa37f2397c2ab27261064156835506b22d2c2aa85890d92140428291290f7a281a364cb3b069b18f41a6469391ba1c342758cc488331784156c2ab08320ab43f182ad08324e4c52f82ab17be2f9c5ee86c91632085c3978635259a2fa434993d10a491cbe3648be5079a297c2fa884f10ae216441294bb17c2165493f872f172d1eb636682388e5f506494786770f762fa2364c68d0f590ab620c8bdf17ce0aac5f582ad17ba156458c84d30d8f0d8456744d38cea434a156c2ad09a62f94344851112d91a261e691ab108e21bc9be949f04c1134e1e685890aaa16f46fe8be10a023d8441188551a52571c5f444198832134c58c8361159e0b741b189ee89a70aac5f3841927262fb45ef8bdd0d122f7c1e68bed0b121554947927f17d2134c5f08de322511a265f295130bde17c63208a5e8bdf0f3441486c70d9249942f7441997da2f9c1558beb07821a242f88419172e0df493f92a50ad616242ca867717ca544c5f086f510921c6c0e588892a820ea220cc55917be240c37b8b190e3a0d844418acf10a219d41b1873313de021c20c8be523061b346ca8a5e8833237436a86d90b1210644c88cc48be31a245f68beb07822f7c5f382ab07c62f741e685f124fe16242ca8be52a26148c23a8eee8be32fb45f385f1172e1bdc6e6866da8624ea21a8c51306990aae32482ab06a20b7425282ab06a211fc16ec8fb05ba19b492d453b810e48640cd840b0a751c062ee952a8d131f045ea464d8ace473a1a8c3510c9314cc240462f86aa29122dec51f225114de1aa8b048a670d5c1aa8ab489032b3c1b08b1886a30d4437482ab11f61204252c35527f1120637488fb08ff27bc218c36316310d466788a8506a10f065f3863d17d50d469c982ab07822e54155939307820d545a0835906aa0d5c155848511c22ad44e68675010e23ec36a835123062d0a1a8c8dd06a10f065f688dd17c612144818b1906c20d8c56789ef0cea021c47d91830daa2f941a8c1e517a2029c05d859119890aae76182aa869719043198a808577237422783812a5e54ec3fb42ad8c7e297a155c3510e5a0d4457482ab055a0aec0ac83e307820f342188c6f18da18c46948857104a4b3428084a52812120462e9207069510c61e083cd05560ab415d87050dd205640aa8485259a1404809881d106a14dc2b5941927461a84a8f81bf005a03ec07e816b08061b9c27f86490fbe14921e0c5e106a30aac15682bb06a22f7215dc7050dd2571c2ee8547038247cc37342ad86922b841568ae905560ab4550815902aa0f8c39a82bb079a3844299847f086231b464483c104721b1c4148c770ac20d645074533879a31bc64383c125c111fe0ac83cd1c220f34691843106ae1ccc3348aec88630f340aa87351a52215444483c1281a31c21e0c857104a213c41a8485202614dc25484cb036205143ce88451c863bc215dc5e1055b2f9c15d8bde85570aac36c86dd0dc21b9415683eb0862571c34d8b930f32103c3448d670cd23da41e0955f08da22e2218cae1055a0d4457482ab055a0d4424085e1079a10c464392cd0a021294411885525c218d45414431879a0d449668501094a208c42a8d2906aa2d1a1e3c02b29610d465f3835117bd0ab61a482ac869b50c49e74349abaa189c7988798855b2b8455082ab055a2ba41558aa1055a1b8424083e306921cc41e383cd1c560fac380865918de0d3471b87471dc90fae36e950d19fe44221e3c3eb18d50d261558aa1055a1b6424083e315420d5c1a487330cd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e14445884b03963ff48d7856b0ae22f8c5f0855b237a124c17b8ed689ef00242b084f70eaf1bb48db47458a021f3227bd393001216e425284f703ca15843a285010b991d16a688f8e89ef079400f8be709ee0d9c2f8d17b090113de27b85f1103913dea689174894b007c80c43c1912215bc2bb8c5e85ef14b48a084fd09ee0ff48da4009a71600242b28bab0c9100265e5801f2726192417b84a506aa2d3459e8b4516922c143788b6106e21d1433687ed1e3a0f0459d8b470cee00245a047458a021d149c743c1890a1bc433688950ec62cec2b78101010e3b6c5a142f78c924e4c00f8be717be2e5c58c8bef07821bf41b182f7200627bc44188810eae2f8c43885010a0a544c5f085850f7921c633691ab17ba0f2c04392768eaf20dc2428757060a17ac1e583cd04b22f74080853a903b1404a898bef0e8b3564983453b8ace14ea364c69d255a119c8aa453393620d8c52242ab86c22b0a00fc6c90a66007c36482ab0ffe1292364c47f003e0aac3ff8480861f142418746618c7631fa2dccb050b230d545cb443193ca0d8c582401f803e0d64218401f803e163e25289ee8a8f366c43843bd836e04f216bc59d017d066eaa38e350296377206ec213042a2d1200fc01f0c9a03720cbc39f15b9037600f92cd05564e4c00f819703363884088810f0e0a15941de86ed0e6614842588547033203741d3837f2a3e0b5c0e487470b320aecad38e010cc10b5e38294190c96164206ec2ab2726007c3828565077a066c2a38199205614840cb84b10972388408786ed0676459c2c781c903823c842cc80dd1eee0ea415b899b0ef62b8420b862f05ae051c299896c85af16e416b40dd873603744c8458fa7461d141cd80dc8a8f0aac0cb84b1003e066c08893930e0a1594376873323b60ea41bf837d0ef6459c248c53d0c5d0d261aa8a5e83370aac00f87050aca4e4c1de81e503b6066c7c38f3b172a0e74246943e833712449c9801f0e0a0aac0cb82d303b6078425c95fb06922bb45b98ae10336151c21584291aed151e762842f1af10d261ce8f77296a0d22248d393003e0aac2b281e128324e8c3eb86a10b1d066e6bd8ed3085a3b1a0cbc01f27260aac2b2819b091a124436481970a8e547c9d146c985564e4c00f8565033612345c485210e0a0ef40ed943f073a4b1a0cec96d06aa25620cdc7050aca1bb43998d970336067402483e723b623f20cdcd972b262e242908565225a1c141de86ed03c21b240cd8745010216645a589910d463dda3a2c70528321a844ff46c983b61c1442e8049030e15441f38745287d007e15585650dda1ccc333801e8b232b3c3a6458f91962642113c5910e9900e66d5819a803f4e4c15585650dda1ccc2c78bd11856043c088801f091600e4614870f1f622fac700819927fa07840ed82270e9a1d2c2ce83498d4602fa113c9910b3a1a844f9403989161c3c088810f0aca1bb4399806f03160b4c04691db1c024d4405480ab07520eac9fe95a706fa40bcaf79217150e1d1caf3401f8556163c5e88c2b02e2127c295898b00721b74372848d091e0fac259801f06922a842028f0b1e063bd47848d8108520ebc0648624803f0aac4c5852b0222043c376818b05a6023405380ab02720fec2d18db70d922a847858e171e063c24718801f1e2100e62c782ab27262f44615898b0a5604441c980b321b220741138a312ae62e543868aa11e16385c7848e79184a05c40c582d31c62392c0d0814700722402518d39306fa4a942078f7b150a3a9473c8a7f14622912615cb890a56159437687330916365c996948f17d630a69ad864b27a12e262b291ad097e1314248848f07ce2e240248daa984b3604215897b187a04945d04c1d8e9a51a43a54bed875255241d54bebaa3e57147904acf92ea547a47ec3a90e8b0df447a458fa7260aac2b286ed0e6607945e8858f0dba23f40878edd0e891b1e1aa86c68e8b079494085910e8a3c847fd819901b249e247ec1e51db6365c92692811dba02a405380ab11f9163e2b286ed0e660794567810f02222fb42c784b10b99163e940859111623804399927b03ca569c373858f2bde47cc1be8bea97db162461c864b12e9163e4588e0103ca4a042c78591242e47cc3a38beb8332476c7fd4acf916249ec567858f0b122faa567c7490d422b3a5f5c59111f92f561a08fd097a302d41554bab8dda53a25cac5650dda12fc25e811111ea0f9a518c21914612e2668f83e68c5f18bc52f43c187822fb25b8d5ef07f523f62b286ed0e6644b45b881e311fa065a5b8c565097e130c2e09151032e110c024958f1e41284e206941c941316643a742e785ce1a2434c94ca940f0d8c50149bf937e0d8c1b28ab4937f26fc4e64927942627345038a09124e1bd47c848dd91ba33da5b3c8dd19b12d2e46e8d1095db2374a974aeb91ba33ba24cc8dd09312ba646e8c1c95cb23745b3487591ba21d256ec8dd198d1e9e46e87a6889f237422743c991ba0f220f7c8dd03dd2b3e46e8b70950323748ff423d91ba08f2007c8dd001d286646e956080af237402b4a1191ba33524c2c8dd1309283e46e94fc941b23748c249ff91ba33124cdc8dd2a75264646e93ba930f2374a99469991ba1a62462c8dd2a5922e646e88c4913f23746ba485991ba497a42bc8dd1d65213e46e94ee906b23749db482391ba) (ReplayFast.packedGroup 6 0xf1601683c480ab06fc02a4a4188e245623f5c2a319951e9e24987a68fa318fc3e842b385661faa1ffc42b07fd0dce0a8837281a303448764013834e004a114c1a704511f4e06887d2800f06b400341d7834e075a518c66520351436286850517c114364b8850d17f928be64a8ede942f050c70b49ed96ca0d5460249e9945e51ba2ced1430b3a2642357cd130d5d14ee1e5853a85e70a2c17949e58b1a444c1ce85ca934b27944d28bb693cb143c2848bb493930d8ca0a49b78a1e14145b649ab96220d8c4f4479b994a1e6a4d2c505177925fe379897e931f28c44d583611359214e58b898e88cb119442949858a26285a4bfc6f50dee2f024b2c35517d1253e5428292924f035c14a416d82da46b2427c341232917fe2ea84aa871323d41f2434b8e322de2004c71900110d260ed917a846f28ec1b08a5081fb0d2c11b8711069203f43328ec307121d5a27dc0ed1fdd127605c945e871317547d895230bf65144120861a864f0f64af64165aa9a43a43508424822b0cfc08a40fd846e03f41be838881fb17fc3ab894f0bfe0d2411b871106961bac7d885d501fa13ac60782270e9a162405f8165064e1104427897e8883266c8f74327a2da3e5c24e8a0e82cb08dc38880fd0e9a1624113834b0baa253c2ff8019043a013c2fd8f210e620cac19340fd8696253c2ff8349046e1c6427d898501fa05941c4c5ff071105962ea8fb102ca17ec388844f0dd64494189896482cb1c44339874d22da3e5c10f88570482333a07ec5270baa1c443758fb10ce257b44b283d90482283c42b821f00622bac07980fd01f205941a288cb24fe3cb479e8f4308822ab46c6892712f926161a5804f12c10e261c4898506a629043218b28930b290c3218b3687130d6c1c4497f93da27e44e486431485253e2ff894f0ead25962ea92c3076e51424a7c34b0baa4d7a1a4c23706923b0c3ab4349869208dc1a595c928d50d261a487570bff3b0c11b4349846e1c441a586eb1f6217545ec83490916224c2ff861b87b627922ffc5d5290617ecae8896489570f74af643498956190c1a444ab8bfe3ec411b834b2b920d6c30d8a7111960df493f95c50d4e165411584ab234e233e4c285688c370d2c37585d517b23ec41ef83d9006217dc32445ff869617542fd86730c9112be24c854a89570d8456d4237934a1d5c4d28237095617fc2ae834b0dd63ec42ea866512c2186ca918a81095e283a30dc5d51f6219944b095230c3609044f245ff86961bac7d8848b0a36233c3ab91c10baa0f6c50744ab934a1d5c2ff8643134a0d2c25586731692190c4d28c571312323c5778513020e1bc41098602895726942ff864316920d2c2ea89a50bfe190c62b8989191e144c08386f10955180e38f8883103e1f649eb830689571c7c441881f0bf60f2c25545ff934a0d24a3540f381e6230a11bc9a5046e1d5a2c7c5ff0c061b842c749378172029c17647e58c6e370a2efc5df14a91d963f287650c6e26da3f2c6430fc91d9652a836313711d5e38c93470fca2a0a27dcc930c860ff6548894e864f28b432189f8846f0d2c2ea8fb10c9219cc2fb85fb046e548c4f24237846e0d2c2ea86490ce617ec38a89a50dd61c6429183fd07b24fa41db907d26924b0c18983270cee05bc4bf898d12f6260c4c48475207d0ff638c82370a4632541a586490ce61754ae6821d134a51ac2fd85f70e2a1bac7d8803107ca215c19f8aeb0b4223ec39984370cb219dc27d87651bae24dc62d42378c920d2c2ea95cd043a19cc3758fb107fa19241a585d52b9a087433985fb0bee1bac38c8fb1046e0f643ab49658dd63ec42fd873112c929c65388643185927962ea83e113c92a0600c83e115162a0231dc63b18892a2ea9186eb1f6217ec37086db12c9058692b8160950f2ccc1a98b1e94d302a404549a594d21c644d2834a950b504414a4a69847e19224dbca6906b226da540cfb10c0617f41f08a0c94ff1b8c75485fc934b008c4e54863856656ca27dcb7506c6561227ac23f043d0ff6a91848b141d08de38a86eb07ca46742968863046e0ff427d84f4844f1c441c28226933b1454284899c931f2694287898e948b155439948958e5e1b121a5c89506951e6e6538cb28cc3124c3cd434b8696198453f416d891a155c0b680ef0aa128b6522835506c228b252fced7229257ca522ca4106ae28aa4cbc0a7294122564cb889494630d641b28a2c93e71bb424686e693cb1bb42f08a0e932f198c34586be929f2a2c2848a8c8c430edca27461b8e2a51444a7848f076e470230cc6e10c3613fa27dc6210c3213ec09a832722b63fd24b6d3c3097d08269a682090b89259643a84c28f0f1e1c282850d132d23f61aa8c12919749fc23892a4917f15c408548958e322a12438c355183520761aa8f9118211fb62c392808f7b0a8402c433581da0cd23b1c8bf2a151d5e42b8ae88be315c428487648b1f1cc425e4495892a2a0227bc3411dbd05060a0945c890300245e5447f83723e740f541638a362592004c0090b1e0d6423f80098012058c17bc5650ead058e27b94a700124e4c2dc84a502c60dc478f867706ae0d548bc8ab482c700249c984f70b7212947c288811e361bdc00f8be717be2f9417b85f106ce45d461a8ecb0ad62f845f1855b237a058c52f8ff723a619042f78bdd24de120217bcbe517be)) (q (ReplayFast.packedGroup 6 0x1c645ea82db109e196c005867702420e2c58983711651213e2b081e5050206647fb884e944708dc2fa895713b640ec171866f02e2400c4408f1b07261ffc5118b4f16aa22fc5a8866115762d4a511c2370bea255c3ff89db0de225742f78b3c92bb2d7c5f3895c87570d041d549db85c63fec1b394d1260d255e5168957144619a480188890ec2220c40689f9273a11d41308b9928a619dc162829900ee10cc2059155164e27561ac89da92af28d4516832905c619a480188811e364e744ab89d51577505c979495786b22c842b7880b12ad28d65168a3495732e042f78b64946b288c9cc85ef273928b612f8a230de24e64623866c92c72d945f389629447273c1ac8b1a931f45543a2c077081610ca12fc6ed04bd17d69b08b4484bf19a48e1423795e21b1c11b8a2315fa2ad451689bf0aca1bb407e900311062144378821526e23c9c2e791b701fa2d1c5a48715059e4e847ff825e846f288c07e900311062bf49b0823706c228d407e83612006220c4288355042e17d456983cd15a108de07e9003110621443788ab9046e263c52387451491263e07e900311060d5c4288e0d163a0f3455d4237957203f48018883131e08da55cc0fd0de22adc55c866d0a26253257ed3611a3928eea6d8a3b0c862bf2511d3610011263e10a8c5c9053041c12c474590520f3451185f4846f400c441898f046e28d41b08a49148e1d14a184a3590a228cc5158a35060b0f341824a81879a2a0262ec85106c20fc42fa475b85461d6a62dc34107490afe12482bf0749093e681824f1a0d283eaf7929a8d3b01c403a854e87b71bac2ea93b107b6283c34e861a98b30d5428648938dd622b424691b91126186a507c8ad091a283a257c89f095d315e0648cf8976b19dc7f849938dc2264c6cb432f836e0cba39ec73d1fde0cba3d3c59524fd11061be92a51196089c2208984889f0df4388844e8cc31984713855b176a1e9c4cd82690525314e33294f095772adc1ab8b1a812f025c55d4c5186aa2fc2623c5131243255c1ac8920935f0d544d749d18d1a55324e4c9c913a1247e623836306c2247a623c94d06ca2482621c385232d1a761358cdf21d21a742124c3f881619dc8cb4c3598b6144c4c64be78a2619b25c9d54d232e09b405e92a882631c440984a89859e39921c2d5e9130904c61c28131067129ae053946094cf46d4959865c94cb26143a74a3d93762a2403c8a3c84fb0b3c13e432b865651e24c2c6a30d4202fa437ca6b14c6299c5328be714c1211e423886f1aa90bce02382f28e5f19bc39746a786fe1a9a496c92d0a2a261254fc70d0cd21a6c54f8b92980b1c34334869b172636dc3a584690702168a54fcc050e652a6eab7813d036e45ea547c66515350ff61fe8a9f152a140c54741678702059a617cae1075130b611981251a8d228e45192248927124c9fe4c2b88d61d22614c65f0cb21a8c91243338e220ccc7f7874c984b05941dc90e88ea309b47b480b9017a1a8c67587509837547c79081c10e9d06fe0b581bf2045166e2cd8c3095172a2c5fa4c139b1236740a18de0945f149c5174c0f847a196a602c53f0e912ff63338f2495f3140427e877e854b0a9405f441795f2050c20b4bf7a36a430432c424b817a092a34fc5dd0d3e489432f4bef9ab612642a64beb817a4fca5f4c0a901561aa235ec5850d792f9e31e85ee83e7199c0f94bd9a02a32da5e8c1b11c512f068eb8ae88837106c8854bbda66a15325dac4212295107e330841f11712eae2348748974b52fc6284495a1ee125250bca171bb117662ec92b296574b4c1278e3c8c572cac0a681471b1d12562ee849489c313843154931846624c224ad287092a00c25ced1b52566465a57ccaf9174a372a5cbc2bf2b652e5664b83a8971338540a18dd696f33234624847518f526262b2856707c504b63458919025a4e0a4bdc98912f611d44c1441f883e02fa5b0c04f07cd1d563aa8d610bc12d76748814b1be12cde8349057018635ea599cb330c12182c7684b339d16181c74b400b8016196a58bd00723f20ea2579caf3049e09447324af39d06095c72b43e9809a0fa2577ce7704ae3ae2575caeb04a2350a575cdbb028637e213ace511ae209d473d430b9d82381c1858e9295c302a405c81ea912307ac05c82ec87830f044488c6718f92b7601b803500092b6e06581d8959f19c489846af8d5e3c4c75d86b11e152b26ab795910e992b0e05e8fea8df315c437c4aad8c6217446214a91a84e1c72545cbf30ada2fda542c71118712a0e00f8b4c8f5b148c74846cd8d9a12a2182c7ad06091aee23a82610b764df435d957b0546069c7dd48dda62e0f74a7a821d11b914ee7bc9013020214ea14bc07300de0a5a4dbc6732a011cbe87d872f2bc202fa495c9b716ba14245af49299252141449549938222043c506493386c626d22cfd43709aa085455941f7926607dc4c942d78b3e0b5a509c40d14262732540c01f18b50506069814094ab04f48f195732b01065609e91e32ae6029c0db8194878729541e146198db618622f7c50f0bdd29c606a8ce48fa32e74a6b46f98df21f42432c0c310c908a622b822883af034c0eb4823864e208a079c4b301e50bbe15a82ee94ab1c3c5794a51803e3212193c5d9064d290e1928ac88963063c25b8116879312c41e44623877e188a04ac18f0129) (q (ReplayFast.packedGroup 6 0x175c7d3866b0dd61804b0291b692cb25945a349db81ae50424ecc06d08b61ff22cfc29f049a4c3a26ac59f09aa2cd41098ade9377138c09d496799722f241198a988f37259c3cd8cae8d7f4acc35f49af96e210024c7cb9f06aa2c524b9cacd06c22c524b8c969299e398a4b7c42f1e6e0da22d8c883110220dc78d85b0818f031c626496988a610a47ee44618f261fe4268846112d24c8a4b5c03b00be277c0658e3a878f0f1c7a5432b851e0caa4b3c79b17b1258e75c8b8d1c0613246ff49319262276412b82511bcd25760dc81bb2745255e0a892d10296361a4a7ccbb1b1924c64ec84cd1a8237aa1f3c13b2936006401683e6924724c4491448f803e29442478c4a92731a4405c8938929b169c0a88aea8523560c9b7829092774a6c212493981b60bc2493d373098120ae41595711eed2496609825d0c55248620b8ba114f2280c61d8c45185a30f247ec233024a361a0e6ca0b039e073461347298e161ca219ac2050226215c19a473d8e220df439e927e91cb0f746d248b18ab62ef23b1c6dd0ec51e162388784912b3a2c2308e92871703f41c548238bee00c410e88228bc31b849d885e0911b249c4a748858ab2134a40ed1af1efa3de217fc717103903fe17f80fe90e31c54a40486fa44a303a246c48d0dda50eca2641fd8ade16dc8e393ca82c307f40b0445f8bf617f40278ae8865f0cbc1d34245848a0f1c22f43d987b20f7c42b47558e2a1d5242dc9bb06b229b2429c663047a1afa427d2ef00b60f2c20594929053085c10a8ab48fff1a6c380432f865e1ffa10cc2191272085c4a6433380560bf4199481d85fe54a2400c8cb0b4649fa3ffc88d28e11fc68158bbc8ec71b843728762826704cc57243e7a1be0f9c26047ed988a0f3462a47bf841e12f210cc219127514564ac851516851d56a1180ed2a15167e2f3859e8e8b1fc46af40ff892e03fa14ac07300de0a52397c675149e24fc44a450590b62264282412d8bba04b2365cb8706c228ea18bc55b24060c5a34ec5992a6119be0f78c2a8cc311b4237874e8c8319045e88dda8c8306a40d68e068c6717bc43a45f5867e52aa2f7c02f277d178e445884b11121d84441880d22ee1aea0b6c41d02d916c69798bb524e10a1e14391930cee2212004c5e7001112a61e684a88b4b04844e54123824624822a3ca2706c62df2282d3cb0992184a250c4bf12da1efc25e448f8bce2a0204bcad9012d107e014841e88cb156c5f7443587ba1d52098c2ff0261106e2f1841a8847123c6c943c98aae2c8a087c10f07910dee0228d98869b0abc232434981a6338a1a3c2b51b150c5e34e8422806725ac01942f78aae151c8d642a58a4e3432090c12104c34d8400f42598a1e355211bc363135d048611b8259024218f4320823f0bbd04869b0823704b2048411f85b10c86306212cc25904c2048417b8237054a02d4a098355182a17bc60342f784c2096409082370e32097c15294e705ee16941aa8bfb14de301c10b834d0a0a128436542f7a9ce1b5c0f282e3137a45ec5ea8a7704d20dec39742a584b204841b1835513f9098612c812126c221c212cc237068e02d411b825905ee04849b082a504c231441aa831710dd09869b08669200622243b08883101a1bc4182843506aa27b443782611732421c33b82c50b9e0a643a28658854b08dc12c82f702424d8447e82a506aa2fe2152c669200622243b08883101a30641308b990cee19e41628355182e263c14c4259846e097c09082a5068e08dc12c8c51062e0d545304317a006220c1aa8217105225ba12cd4e703ca400c441830506aa298c4b8821704b2053467942a5868e048411b93610cd2539c71386d9062e0b6c15283550de2300c40e8972854b22c43f682a4862f539c38c8bd5062e16c217bc347046e1ffc11b8121068e276c33782f705c6400c4408f1b0e3217d41a4863315760d545fa4633a006220478d8883060a0d5455d8bfe869326f4134866f1c4e40ec17192c90cc21b5c64a852714ee345405f834106f60d222fac23702420d1c4ed82f729e610d68018883060a300217bc34705ee08dc1a3866f0242276c81d82e32006220478d93610e32214c47e8abb0b6210d41aa8c10886b198496485271a16095c6804347a0520482182c8510609048e1b189248243048c090936117162d6c52c8641046e19a48958b69079a259c2898800824704844f08359165904862fa823726c21c6409086330c822e1c8bc868b14a5048609082370bea255c09180b516aa239433481712006220c41b8393169e2c6c45f8b510cc22d4c931856f068e4c1a091c2370cd2048451185f512ae44ac0914239a4ae14f2091d00311121d843788ab902460b145cc895c8247400c441885111121d8455c82390cd2207c40686f105260a6403b84350816048c33b826112b9048e091915524ad10d62198435079a2d7a11cc5d128a608e423a8b5e82472ae409185ef0866577c5b1412396be2dfc09185dd29ba2db2090ca23046e17d44ab812104be258a090c2370bea255c458856103ca288c3788a4716b219a4a7381210dae0c5c16287cf0cee19e432d884f16ad258e458856103ca1bc433494e70dae04844b187cd0a0219b45248317058a1f3c33b86790cb62d8c427d2810502570c0cc81c113350c5e7e88ffb062e093a090d4e70dae19a480188890ec2) (ReplayFast.packedGroup 6 0x36c73e80131d1e115c06080c708ee204c3ba8a6d10d1031e06d8e7d00ce3a3c22b80c10156029c0518d05084e10bc32a86511d1239ec1dc92a9053a031c3e38fe30f921dac3c0929d15a606b46f8804f1c4a03d442c40c784e60a7413291e903ea394450c8653018e06b40d88e2501ea37c2329c76b0cad09de0098e8f08ae030401a82290eee205423b842b1d1a195473d8277030201ea114c03503963a3c0538fe10ed627041388685029a3a446dc80ed1ae6131c4e182239a623a22009ce8f08ae03040098e8d076610ac666847680273a5c1118e7d01b638e474780a7002619f47ab881510221dac329883b138219fc1148685029a131c4e2467d844639f406d8e39034e3a3c22b80c1015619ec33e896f1d12194c40a883f08ee15fc213852f2551194e0538fe10ed6118c49e89c1098e37c40a689c4802700d471c81a700ce3a3c22b80c1014e004c3fe876710223f844e0827108ee053474884271b72284c02684b92365088e0338e8f08ae030405580a71a0a0b141518a71102a204c408876b0eea213402c8cd715a606c47438e25155237c401a8e8d01ea27c4213842f026e40ac744832d1d0a3d2c50c400d84b63a2c7498e8f01b2035c73e8e39001a3a3403682231d2e0a8c358834884473a347478e930ca6088c744465392d2204c40389d684473a3403680d71c72069c06c8e7d1d1e088c73d829d203e0d2430286ab17d243a400f422380923a3406b8e3901b239f4747865315a60a14518822295a729747b68e508ca70ecc0368e8f08ae03040538d050ece1dc43fc80d1103641741f98e8708fa181426384d10d562fa46f887430ca635a2528c6551d2d003606c8e7d1d1e115c55f80d71c723a3c22b80c1102a20447f08a5100262b4466b800d0d0a38941f98abb898e40aa12dce9315a6096c7468abb1ae2294606c8a511cf92aee7498ad304b63a3404d80c114a239f406d8e39157636e40a6817d21ce2702528c2a3053a294474b4abb84b63a3404d8e8f08ae03040558ad90ece1dc441d881b08ee109c2178f3115763a2256cce39006a029c56e89c084b73a3c22b80a715b22054409876b0eea096c73e80d901b635c471c842b263a00d44e08db915bb09c43428e9109c635ca12dc2a1053a3a1c12d8d710caf28744d4425b9cf63a3c74a825b1ca20a1432b4ad99d1e030423b842b1ae2036455f8e7c95a73a3c7498457150235c406c80d71cfa2afc71c8e8f08ae03044088ad119ae054c3428e25257e3a42568c81510221dac009800100bd2a067478e9308ae03040558067150237c40d8884d0f1220444228477084e10bc2158e891d1a3cc455dc52f0afa131c8b54a819d1e3a4c22b80c1015602a40518a811c724d4c73e8035157601843b88acd90362afe6e88e949577287473e4ab982a236e2554c0351cfa3a3c22b80a90856315c95a826f04e629e452e4a8180ce3a3c74984571502131c0098e8f0182204423b842b154b3d247464a819d26069c0338e8f08ae030442694bd102214bc23b842708562a02551cdb9153329dc7464a819e623a3253cd2251cf529de0b881751c4a03bc9954a6f99ba29b61398a518caa39ea524c685029a137c27d8db8942738e44e08685029a36e46b984c709c629447454a058a9205624f8c07d02e248ca4e2cd731b71185e71286171be126ce26f8df092874c746dc48259c721a140a68fb71b71033640887ab019a16d40ec82d126351b3667487328933107402d43df89323724018405d9ece175c02e826b233e0f7c24c468f8e16508231dc9b31492040c4a1433790ae0cda2ecc567234d10362068c1e8a23073c28845c58be6209436644f9a38a3b2a206c355171d04ce245813309f108260658fbc805300a420685cb285617142b089c50b4a276c39885551a5a16b481282090bb21a3c4f88fb1017e11bc08b863a93e31c642e285611a5a172c0ef8117068a371a347c46b0ca2109497285ee8bb31a3c2e287310052271423789f1262617642fd49f18b8a1cc410490250ac250ac2d285cb1b4202fc0ef89ca8d1f17143988209204a00a42b0942b138a169438c8d2d0b9625846d0868e805310342e5942b0b8a15844e285a513b61cc438c85551a5a16b4a9c804f18420f9401483b7204a082431d868f8d1e413457c463b800a375c6ea8dd91ba63bec56e842b256a1a2c31d440d9a5a17142b0840d0ac227c42b08a1294032804206c9cd081a2cf2500ca13140a040c4be49c594da2712084c9eb02122eea4e2c5c50ac2280411f89c494db171439885cb0d8a1c94395870b192124c64988af2885b1524936436b876210b41b594c500f9298e3798d2f2819298600d95b094b301ac8804a538d5a11e2528d0f507ee3b243088e888d732aa435c8aa328862afa35ccaa515462bfa097c475025e1ae251dc6eb28951446288881c85831754383945126ea02f416084012799113e19d844e8bff1c542ea83270bfe57b41ef94512ad23422501cb3f06aa2f82437c425017a02ac05d886e90a701d433593e11406109405580bb10a528d6a908b2e945b087410d8030944f03849904a2395ba017a501ca030cd61bac9648a0b847e26fa501c66b0dd64b244e548598272216409b478d84021e324fec6e71e9603ec50c49ed98962e841b88bdc93c3032c03142559d32097412a8e7e93a32744346866b29d6)))) (q (q (ReplayFast.packedGroup 6 0x46b84177898e027c7448e8f019a3a2c4e187fb0eea00ec1d783430156029c05480a30d0a1cb43e08d7114ba10bc26e40cd89b613bc5ae409f898e3a3c066809f013a11542298e8b1d1a4dfc2778e911be22d7474a800d0dbe1b9474780ab014e02a40518d0502ee38e439687c11ae239f439d80350d664b540bdc26f04e6569c73d41779d1e16d409587670eda1e4c3d8887710d6429c06f8cf51c4904ae4e089e11ae2036439d40cd898e003474780a7019a04ac74884db09be3a2c6f8817702f64b0471c8f4d0b8221ac7128cbd23e607842ca8ea682ef00340a18db901e234c2095c0cd001a1404095815316ba054471c8325214a36e2095c0cd001a04ac0bb8df082573a3c1148e390b6a03040d1835f000708a471c81a3098e003474780c10b9221dc4358309000638948fb8393025508a6263800d0156029c054872d1ae227043b38793045237c44358e25197a47cc0f0859527dd08a60068177864a03dc88640cd898e003437186df0dca3a3c05580a90146341474380011ae2033471c87c11cfa0a840bb8e9104f606ac0d78e251be213bc745831f13821d9c3fc8d3d2aaa0eb4746842d13fa109c114431f82a244ec6dc427b806a39f403380c1143a415a0bbce87014602ac05480cd1c721f0473e82a1000235c401a8067098e003406084db09be3a2c6f881af02ee1e2482b8143100629746dc9555040203c450c8e8c819b3a1c0d280011ae2019c2638e8f018200d40bd8e910b6a054c09582710ece1db43c9884d0f620db406290a7246e38940b891491be1000674780c101b2035c73e8e39072e06940bd8e91113a04ac00080cc82f7136c3228e8a825716d40a9906b04e103360a981a501a20332006c00d010704ac6b8400d81063a440068e8f014e09ec744817b16ba05448c48db91d1613bc6b9417b84f63a240bd80a301560034054831f1c721f0473e8e8f138233743b3877104e61fbc40d8e7b209e3a5c32a89d71d1909ee0bd80a301560034054831f1c721f0473e8e8f04f6270466e877104e6206c73d904f1d2e195433e84e988a63a3213dc17b014602ac00680a9063e38e43e080831d223a3c0538d0516ba05446dc8d7301da13c4274907d10ea08a20bdc0a301560034054831f1c721f0473e8e8f084e10ac2178e8d1d120ee4ad1842d1c4a19fc13d817b10f919fe0418e91014634145ae81511b72013433f80ed1c0119fe05380a3009a03b442c45459a0a1cca18fc03501063a440068e8f0b6a09c40a987690eda1dc43ba87b110360314712831f1d1219fc213842b0a8919fe74780c1014e4c7403e84771b72114c54c431f81063a4401a82710ee2206c3b487751d1e16d400680a7085e0c444b4931d154507ce53b8db883a70c7c7124083810635c474781f31d16115400680ab0152028c0c08e390f8239f40e9867c89bb028c05580a90f8239f4434826f04e629e2114ce7d1ca22b4c80e803e83a7028c055800d015207cc7458083030238e43e08e7d1ae2194c213800d010635c4747842b1d1a10bc74483b9085a389467f80a3015602a40f98e8b030238e43e08e7d08aa20540e984750452491c6f2858a8453341426e84df0dce37c432881a925463a5a0e9ce8f03e63a2c22a8abe830335c401a8e8f08aa03040e582290c8a08ec3bb87a30f5e202440a81811d12074c23b80c5084e10ac323ce250a8b569474641d39d1e03042d68a6b0a5e15142158e8d0a9238940ba81a103a60d4c0af45458182029c98e807d13ba2a8a0c0c1812221020e00680d901ae39f411d808314f63a52041ce8f001a07cc74580d71c72191406c8e7d08aa030405587670ede1dc440287d51036151423e85ad1d2a1cec44b8e8701061cd43a38e9716661a1a322c4c709be343c6f8461d898e55522a2c0d91cfa0fee747825b8d663a5211dca491c7104ae06b8e3901b239f474780ab014e028c74a873b0d66162c41a812a83e70034747937f09b63a2474a81f31ae2036439d8e7d22ae1acc3b7823b10c23a34abf86050c8a191c07e800883e73414055800d1d2a4dfc74484db1d1e0304217825b1cfa036c1fd85451d2e07ccabf94ad1d1a1d0487c86ab1e65151622c8a5283e73a24747842f00ee00340608d05226a07cc746845308ee16b434d899687f738e440a88130ed61dd456c894283e7151467f81f314d5096e0068e8f1a0a02ac74a84db058a1acc8ef83fb0b161874361400d9d1e02ac05380a91d26115c00685b31c721cb406d8d711cfa096c33ece8f01823a5432b86b32401096e00680c71d16029c05480ab1d1e3a4c2d98e390e5a35c42d78e911a0a10ac2178e8d1d1245ac65191b4818f029c05480ab1d1e3a4c2d98e390e5a35c401a80db1cfa096c746867d084e11d421780c71d123a5c95482a30cfe287496a467f9d1e10bc7448e7d04f209cc03c8e511cf6013c0ff83170e761b0c4dc467d84b63a3405380a901563a3c2d98e390e5a35c403380db1cfa115c33e82731cf6195474b82a30d621fac82785732192206233ec0a7015202ac74785b31c721cb46b880db1cfa104643486530eed096e74785b31c72036c73e80a7015202ac3968d7108ae0ecc215825b14521ddc3b98fe10fde55542b6841084b73a3c21580c1082620243f7876b102226a41678478801b3a4c12d8e8b001a35c413b8e3901b6004c5548e8c8027) (ReplayFast.packedGroup 6 0x15e2007ce87039609b41378281050a39f41d18a5d072e1f4c53a856d14e50036022806f0dc61b7c11d868501da34144128d69064a0bf419b84c709c63a1c70f811302320eb474588951c4a043c03483f300073f8485d87fd1cf60abc52840018146029c00686df002638e403f8d71001e05c4000814d104a36e40228334800301fc6b880d91cfa000474980131c72069c74785b30006115c00680c1014e020c73d803f050a29744f087670eda1dc43d8881b23e607647ab8e250596335a041c1a70b66115c035829d14fa31341a487b10ed6076416889e0807f0034054803e801f01fc6b880d91cfa000474980131c723a3c2d98457001e2b343d9400f80fe35c400780d91cfa000474980131c72069c74785b3001a030405381d703aa0e5c7438325104901fe0008e93002638e474785b308ae030403f847710261dd4041803500f9020e0418db9002638e400180a702e205d40e9407f9d1e10bc03f8e8881073a3c0008e93002638e42d98457018200f40be80cd1d1201fca63807c80ff000c74780ab084e10ac9548e8c8027003405580a701521cb406d8d711cfa05ec009403f841609b2009c0130eee029c05480ab0e5a35c401a80031d1e030489c8a2900fe3a2474684272551004e01f8db9014e02a4055872d1ae20004749800d1fc21dac4e0814302a237c474880f7270e04ac2638e8b018e5554009403f81b6000c0008e9305aa38940d6873b001a00fc10080a7015202ac3968d7100ce00d406d8e7d1d1e0004749845713522cdc3b482a3053a1dd474b8e7b04da19541378a291d1900fe05380a901561cb46b88067006a036c73e8e8f00023a4c22b8a5d1ca226a459b82790ed20a8c14e87751d2e39ec51486551d19000e000800d0dca3a3c2978003007e38942a687310ab2020c6b8817502f238e46dc80db1cfa027c025804d14ba394414c8e8904f210bc519409f801a14bc001803f1c4a020c6b881791b7203c4000933d2195020e000800d0a5e00fc99e8e25000605c406b8e3902e636e40788cd2807f000c0b8800d014e1502001ce8f00023a4c22b800d0182020c6b88067007e38e406d8e7d006a027c2d780c71d223a2c07d812b1be20284ad48e25000605dc03d8e870f7a1dca050c03500ce1e8c3d2876b0ef202844d482c700f505de06d8e7d001a32f4001818510fa050c6dc412b81ee138c9c340fb8002031c7458e931d1e16bc748800d035a06c40d98e251be23a1c19291e4813f00fc71c80db010635c40008e93013e026c5408aa91d16004e0098e8c813f030474780011d26115c0418d71007e38e406d8e7d013e0334744800d0afa131c07d8df114863a1c150827a813f00d441f883d10821dac3ba8817135201ec167847c807f020c6b88e8f00023a4c22b800d0182029c0e585b3034e027c743803f1be2033474480fb0afa21143d9868503a903ee0008e930156131c26881f2819b10bca638310813f000474981a71d1e16cc0e580831ae2003406080a7013e0754342955101ee04e474884e304ee3a2a04fc0011d26069c74785b300ce115c06087ab0f6620ec40d857f08ee1ce42158e971d1a1954153884c81073a3c0008e9308ae003406080a701b2035c73e8e390b66069c007803f1d0e0e5c15081d70f5620ec66b857d1576389201fc0f72bad003e74780011d26035c71c85b3018237c434285810f5e1dac0954001801a3a3c0608001007e38e4114800f1d1203344b5803b0ece1da43b6879f0eea1ec404f8e2501060c4448081d51ae216b406c8a6b1cfa14bc1cb815d1d0e03a40bb4083830235c401f8e39013e38940b98db9008a003407880830225027e0078e89007e03344b587670fde020c0068e8f014e03ec0b49389013d06060078e89007e03344b587670fde020c71c800d1d1e029c0ba81811c4a3a3407d81690a5e398a041c171001e3a2474780cd2222020a114c1a503463a1c0bbca431be1003e01f8e3900023a3c05581771be2003c74880d103e745ac745418182fa07ca068c4cd1a1d01562798e24801f00fc71c81771be2068c066800d1d1e03049bf8e8b08aa060406c8e7d02561dac6268e7b0416015403680691d1a389407d800e80ab003401f8e3926fe3a2c0c080d91cfa05dc6f881a31d1e115406080cd02561dac6268e7b0416000437280a701a23a1c0108e97148203ec70f805481a300fc71c937f1d16060406c8e7d1d1e115406680d10ece04aa0bbc001001a03dc7f740cd807e000400686e30dbe029c6828d690d0900fe000800d0dc61b7c0538d05019a3a2401f8d691be22d740a185c120a236e201fc0cd1d12028c05580a90f8239f4053872d1ae2003436f86e51d1e34144e087670f8600fc213842b1d1a0ee42168e25000621f40bc8db901e201340188875041639448f48e7a807f27043b48775001a02a466e803f04de05da066c0a7015202ac3968d7101461f0473e800d019a05ee137827902ef09cc7288e7b040209b2066ce8f085e104204fc52f02ed000e00686df0dca02a4682817a8003003474784c7013e3a2400089df0ece1db43b887f90f261fbc3d8881b13863a2c26d84ef1d2237c4001886b1d0e389450f81af01f636e40668e3905aa14bc2a481779cc63a32066c5b5214e25a40b893891d19000604f8e89001a3a3c0668e8b08aa05dc07b84df221a3a4419291891d0e)) (q (ReplayFast.packedGroup 6 0xabc3da920e804b01e403f809f1d16000c71c92b91b7235c48158e2502f206dc09c8025001e00f409e80011d2a03f40148e8d01422ccc31491bf191100a621583ff005218e401f409f800638e403f92b91b7235c48158e2502f206dc09c80df002a3a248728f491d26001c746407f800638e40db807f1f6e36e404f84e302a23a4204fcd71000638e40db807f1f6e36e401e91411c4a05e403c8137004a003c26380c91d16027c52b8e8c813f000c71c81b71f6e36e401e91411c4a05e409b80df005600040518e8703563f0c73d82b1013d028e0db8137004a0ad41cf87b717d61c3c33740a1856e11ac826407f9ae20054744807900fe02840b88db9007a131c0648067000638e468281511d22138c26c84df1d163a4c44a8a571d1a01d41dc80a3068e3a1c19b81b3054e013c42682752021028e0b88d711b7200f438b80031c7206dc0008d0505621fdc106846b01460e7c78290490775028e74381b3013d02866dc80031c7206dc83a92671cb624d407e8e94810700d402684c707720edc7468e8b28b63d6203fc0151d120bfc03c8d71000638e46828e951f6203f404183b91d1a01fc461842b24ba0f5c6244083809a0d1c19b4081898e0f141db8e8d14ae3a2a03dc075009a3414702407980f205c46b880351cfa01ec7288a5d2116407470e407b80f205c46b880151d1200d473e80c9009e195c3b4877510ca01ec73d826f204d01e673e825b00f101fe0768d3080f33a540008e7d1ae203240018e390e6e195c4d8858b0ede1dc436187d5103601fc84a8e9308ae374423c85ad00f207b41c982d880ff3ec45ae81b7047900fe0648bad00f900a601a8e1d0ed21dd4064807d256a05c42d681ea802b35c421783cb000638e4682801500520d1c01f4029800638e4007842f0192019c68283471d0e00a413791390efa1dd440d8fdd08f216b4355893900fe41d40cf81b70f0237c45ae82a702860a0c6dc84b10e6501fe16d80031c7209bc89c87731d0e003c68281db133601fc15382af05063a5c39991d9118a11ac0c48db91d263a348468e2480ff3a1c0648067000638e4000884d00b206bc0d58e931be2389423480f5205622e40404029800638e468283471d0e003c21780c900ce0004014817106221dcc3be87ef103611e435582ed126e0a6c4268059035e06ac74989d71be2389474680f525f100a60018e391a0a0d1c743800f085e03240338001283e01fc40988111036201c3ba8311010600a4176829b109a01640d781ab1d26275c6f88e252a9e3a32014c1df001e03240338d050d1200a474b82af109a01640d781ab1d2637c4712858727b100a646285430b8600a2041c0031c7234141a38e8700ce41d4af1819f036e24dc712878916ba05e41578db91d2e12c42a1407f9fba11e42d686ab112100fe743807100e601d47128e7b088e0d3c48340159cfa35c400a842f0eee202440a8869209e09cc74b8e7b0caa4d0474640158ca639f2009d3871be1003e22c84571d2e2314749400d885e1892001c1cb029a054c3428db91d2203b4006800309c626ec09c87550176101a001c00d0396054c748823b029a36e434280ed01963a2c03f8e25007e000c08b849f09723a241d78113008a35c40ba8625085e3a3a001c1c302e202b474981a701da032c6988e89000604ec3cb830913420cc461886ef0e1614a471288951d26072c25b8199093e05c40e18e8701723a2c0d380cb1406133c009800f075e00ec0e18e87017601a40d380cb03fe020c1fa80150ed2018452e8281199100560ff8e5103ea00bc1d78e8700d2072c3f980151abe0f4c07584270bd617b4212923910f23a3473e83a3186d020e3fd8fe10fe61ff46af82a1084e48e473e40039d12225474580ed1a0a131c26c84e5000635c40228e04807f01fc0e581531d2208ec44a8e8b001a05346dc868501da032c682882502721c5c26384d9202e00fc6b8806f008a28346988e89007643d4401877100c218cc46a403f9c4a2254745817501da04e4263803e80ff072c0a98e91047622540a68db90d0a03b40de8e1f1ae24484745902b098e03b401fcd311d1243d43fd877506223a3a006c1cb02a63a4411d8e93034e05346dc868501da032c0008d050dca1b7c371800d1ae2019c01a807f06120c9417e8e871a623a240418e8b112a028401f8e2500e205648a4902b1dae05c420f84c7013e21d4747827519b500fe01a8e93034e032c0ba836b007e3a32050c0b9053635a43fe84c71fc243d201fc1551d0e00d4749803f013e004e73d82a70025027e033826d0caa09bc74b807b055e1ed2041c4e3205638940ba836b154901fe0068d710396054c748823b1d26069c0a68db90d0a03b40659021228255cc4dd8e25098e3a2c44a8175007f088c001ce251d0e00d40338e9306d643d40018e8c801b1b8c36f81cb02a63a4411d8e93034e05346dc868501da032c0008d05008a00340e181bd1c4a00fcab989bb00fe022c7ad811523324f9c240407f912a3a2c26380691d0e02e4022806f02e201fc1058031075a0fcc7f087fd054239f4140826c80ff3a2c73d8fc3217600447f083f2807f06f4712806903863a1c05c804500de3a4c0d380ed06120bf442b813502260eb40b88465001e39ec153834f002630242988e8d077e3a2c44a875c80270d3c0348575069e01a40af83770f4a) (q (ReplayFast.packedGroup 6 0x35c2019c9c100c635c439d88d520e600ca003c007000600040208e89008a01ec71c8525098e3a3c4ef87670ff21e4c4e18e8b09c637c44358e25030a4e3203dc07b000e045a03dc07b00823a2400181711d1e02048888d70810305c40e580010316064c712808100d206842c580d30006000401d89df12021d9c3b683930f620754239884d05360b2c1788e7c8103099c869407b808a001c29640459d22001c64c925d1d22001c3ac40418082001c461404180823a2c00180ed01de37c47128045098e21ac7a6800325823a3a022c00701da37c40208e8b008a14947484045899a280a020c04d000e341483f804119ce03c402285d5250e0cfc3838c950f5901161db8b9c8083001c026907f076e0f943388d051e55001e00180071305009626384cb080211b47494007800e3a2c02283b71d1e009474880411be2000c00085b50b5e38e4749846d0376100426380a71c4a21ac7a6876d138235c40c681ea808b3a3c0128e91000e3a2c0208df1093e000c74491b913be1d9c3c980790b6a011471c84c7015101e600189df0ee2206c3b688310a2e25a42638aa4808300947488e8f000e3a2c0208e930b5e027a020d0e523723d52003c0251d223a3c24f80030002026c263848b014603b404f85b50b5e38e474981bb00f242942788d71114e07ac0208035000e05c40888e8901023a3442b807a8147028c04d84c7004a3a447478df100064b040688f4d1c7202a643582d51c49028e04d84c7004a3a44747845507de000c00088ad014637c427e85970b2602fc14d81491c72033c9208e25014f06148dd40a3804a46e402688ad01363a447478001013e16d42d78e391d2606ec03c90a50b2635c40f88083017e0de419b409f8006260a04dc02500ff3a440148a02808b16d42d78e391d2611b47a14041938601042178744805313242668e9309f637c2012ce8f000600a4213802512f500a674784b91d12127c00189830076277c3b387690f261fcc6af83cf07aa3a2c00883b10bce3a3400f8f492bba263426384e31d2615cc0948df0804b12e47448003000210bc6b882d3008a023496f8976802b000c2d089991d25001e84089c080073a3c00a8025000e000c71c8001005207ac2e1855f1d220b3455c4029804a001c0018e39037206dc0518df103da050c1d291331b71005601280151d16115400380031c72000403f85ad014607a40148093013e000401280031c7201fc05181e90052024c04d83931a0a001c1378733051e0a3473e8a5d20822b4a051c0151d16000c71c81b71be206ec74984d1004a2d740a18db9022e146c501402980fe16b401280151d16115400380031c72077c0678029013f3e2c1c8942d1b72109c00c8049028611dc7448df1102a0ebc09c8fe1098e0fca014cd05000e033c1c980151d16115414787331ca20a24146802880ff000c71c8001004a07ac0db8df1000e34140a18db905a63cf47c54025802a3a2c22a8007000638e40008d0502e206340c381911b72389407180cf028605446f88e91036e00940f8809f00c23a241d7807f1d26028c74380a707e6131c09e8763065e130c29340a780d21fec7f087a10ffa25140ae829b1d2e14c4396846b1d19028e0c8807f036e00dc78280a3098e1cec1a140a3827a04e439e9203078101fe0db903109be13b407c873d00fd027e0018e39000206dc0f881ad03563a4c743903109be13b41be80f900ff1fc42d040618726033c68287330092000483984431ca249348ed8289005339f452e958b1cf5009600380031c7206346dc81511d22033c0c38e25032200547458455000234142e08e930e6606b40128e89009241cc22191db011a2b4c73e82890ed6313473d4025800e000c71c81871c4a06346dc81511d22170474981ad0b5a050c6f881b7006e005407180691d1600940148e8d0a6225c2014c0031c72001c0c88d050e66033c0c68db9030e38940718171002a3a2c22a843f0c9e0cac73d8a5d1f860d1c7434025875e033c22a806120ae4ad48f88771053610a48b0881b0e5a3a3423e846b0cf63a5a00ac007000638e46828015004a36e41698f8b0cea00a403cc045205900a65ae94011f1601140c682d321221112012c0151d12000c71c814302a237c474881b709c604ac9c3802d20563894682813d0ec63d24877840514063a3423691eb1d26154c00f853118e615c44b84015800e000c71c8d05076e00546dc814302a237c474881b709c64dfc09e902b0ec63d249a58e931c4a154c74685311d2a03f43938c70802b4bdc16940079a0a005474480251be2001c05d8b5d028636e425c8029076e0fa47a884030baa0cfc69840299ae2000c71c8007036a38940dd8e93004a37c400a8e8916ba050c6dc84b901d206e47438079015a003c06480671a0a3a54014811702e2063c0ed8fc30a86360c73d4007804a001c5ae40299d2e2ccc356834c800f01e40128df11ae203240018e39000234140a18db9068e3a1c01481e90d22369c0b8818f0b8238943998e9301d2001a014cd05000638e400a8e8900f200946f881431b720d1c25c804d0052465408e402980f2000c71c80251be2341400080151d12050c6dc83471d0e06bc6b880c903d605c40c291d91c4a03a40148e93000f115c0038fc31d1a193c73d40298192019c000937f1d1611547e18e7b05622d9c0f78e971d1a) (ReplayFast.packedGroup 6 0x10ac74680750772020471c8083085a568c712852f00c6288a041ce8f1d16115474886ab00063a4c2d78bda810311540038db9007a00fc2158e8d084e032400185b505ca205c3d881d5018a069c712842d1d25014e3558e8f0192001c6dc803d0006444474489c1013e1d9c3b8842708561e7c40d8e8d00ea015c7a48e8b08aa11f42d680531d260724ad18e250a5e268c0318e3880a7000c7ab84611c7237c49c380f500a501fe0038db90006131c271947b1be101f672880031cfa2974a6c4057898e001c6dc800300ae57742718e931be206c4063951680af3a3c0648e8b08aa001c6dc803d0772131c00192c100be1e443d287670ed21dc43fc877510360fcc008807f1be2137c74980591c72015c71281ad02f24c54953807d10fa127c297842704de51dc1f18c21172501660038db902fa16cc03d4057898e0ee474580c90006001c6dc803d00be1dc440d84550ece1fe41f9801100fe37c40de84df1d26019c03a8001010211ac05f80570536016474340819d1611542638003000e36e401e80c900be1d9c3fc83f716663a5203fc00325823d3422a8075000e36e40008d0f10d6287c9918e391c4a3a1c74981ef085a1a4c15a84271d2e421473e4063800e36e40bc80e30ece1da43cf877502ba001c6dc8179000206b40d58e931d0e11a440787b70105014e06480071b7238940bc80e3007a000c43e805f00831da47d79118805300a41db85ad1d1e001c6dc8003006e033c20080bb08a23a545c180359f62000423e8dd10d5a39f40298e968067001c6dc8003038a06ec0e08df11c7238940b9858080533a242d68e8f00062a94012c9df209625a2003c007006a00cc0128e89005237c40768e8f0082018c066808080c715740b192b90b9900a6747806301de38940148e8b004a3a240018d050152277c22c87671d2e1e4c89b84c710d5018e03f8e25013638e40128e8900663a4401a80070b5a000c031876d0f62031484b8d70813700947448033006a001c0008d0501363a4c0dd85bf1d1e010406680a91ae21164a2482cd1d2e0a3c5b3892f0f7e0dea04dc07f1c4a00cc74880070b5a000c2658cd10f3a3d34419876d0a2e127c01a8003138202066698d7080ff0094019803500fe0b548dc811680ff01fc74980331d22132c0128e89006a001c2d680031c72018c3b688310a2e127c08b407f804a00cc01a80071956470408b4063807609c2014ce8f004a3a2422a80a8804b00cc7488035000e16b40018001009a00a467084bb0abe15546b880251d16018c746960518423a3c74985cb112a3a5c06484c905aa3cfc71286411be2231c074808119fa204433d847c804b00a425d8035004a339a031c45b006a00040148ce11ae2000c4e087711036026c74740299d1e018c74580350006000403f88150ed600a474680d1138235c2068c43b059901fe0318e8b00fe034422a80070b5a033c23b84272a69034601a811a8137001c2d680cf01a2026c23b402980663a447f080292aa901fe745803308aa00d400385ad000203641dc84231d1a45a46b880c9085611dc40a807f1fc2187206cc0d900ff3a2c019807e81b312cc24f8e8b00663a4422a80070b5a000c2638517105a20bc3fc88152aaa3a34075858501b103ae93985ca81b311a493692ab084e35c4064847680c73a3c0318d71004a0edc0198035000e0334213842b1d1a119c79886bd0801033600189c10ee2206c3b687b1018600d400385ad08ee115c22c84531d263a5c746938900ea29bc7128e7d018a003c71c4063806a000c74780cf01a220543b595b700c639447f2873a804b0edc0198e910006037c07680ef1be238940d480cd1ae20094094879d1036034601a8e8f00020b3400385ad019e028a066c3b701da37c40778e250352037c0198e910006009409480c79e9a1db44e04033806a001c6828033018e0334744804d09720edc673907f2a6a03c42af8671089657c42ea9286819b3a3c01980a908ae114c74995dd1d19031e0038001006a0b342af94490066031c28d84b90f89031e01a81168067001c2d68e8b1d1e115406780a91d1212e4063842708ee00cc40a40c781523a240678035000e16b4001800122d254d46b883b913823a343b8842b046902a601a80070b5a000c02089df20963f7201ac0070b5a000c0b880351ae206340c58e391c4a06840548e891d1e034c0ea80c18f5e1dac4ef40a9806a35c40c68e39031638940d080070b5a000c0b88e8f01a607543d7876b00023414adb8e5120e65392051c427087613a423b4035800e05c42d680a31d1200d471c8e8f00f7030c00189c100f61db474987b11a65020e73d88651cf900d601a80a31d1201340b88007000606140ee81e51c4a02a46f880ed214a4ae49bb8e8f0106027c213842b20e23a3403a95a302660462054c0e90352030c03380031d1e02a43c980a70252115422984c7154a3a2a054c0030ece2702053c1a900061e4c3cf884d1f92481414d836f06120e1c74340a382e2000c8888e8e813f2704061910e8053131c014409b885635c2040c7f90f260fcc008812880f7034c001803513821da43b687750f6201f490780c5084e191a022c1a701a6000c40a881715a21dac3d889c100c656dc56d8d71059239447f28e7c8043000401082a11d2e1a4c7434033800600043b5803280830004213842f059a))))) (q (q (q (ReplayFast.packedGroup 6 0x8c2010c003000e36e474980370196017c3b8881b0ece1e7c3c9876b0086003474680291d16116c0368e8f007e35c402480311be203840d18127109a00840e081c71c4a3a1c1b790a280633a4c021803f1ae201240378e8f007a280c0148e8b001a3a3422d83b30006001c6dc80370196017c3b387f907ea1bfc3b8881b0ed6140403680011a0a071401081a1045206947128e8701ea478c349832d1d2e41f4306803103ea1d4c07280e70da61222010c06f001a3a3422d83b30ff20fd40368001109a0a6c01080bf1cfa11c474b8a590cf639ec03b84788087003474680291d16116c1d9803d1d12015c022881300aa0fd40368e8f01a610a487c80430f0206840d1861680871aac30280071b72010c0068e8d053619ec74b84710d52007c2f387f480af3a240068e8d000616b40128e8e80ab00f40068e8d00523a2c1d9845b0ff63f8440a80450b5a3a3c069842908ed01160038db9008600347468e8f00831fcc40384291cc60f4429785e7003e168201ec0291d16003474680071b72131c26f955500f237c2014c4db0052478493484db0a5500360208e39001a00fc6b8400d80b2010471c800d1d12001c6dc800300023a3c069803d01761144233846908d63a2c74980551d2e069c2d981d502e205cc0458e250032277c740804502d21d9c7ab852f107619e42bf403d9d1e010471c800d1d1200f40038db900c6015c26384db09be3a2c6f8845521ea01e67a7953680af015c7478455001a3a241d780630ad6010471c80d3000e36e4021840b0006277c74087670ff21e7c4e186ff00f216b40e48e2500d2038c0d0817310fe057485187531e2a121c17c85d31edd01e60018e8f001a3a244ef876d0f62115403180411c72034c03a80071b72000401980bf053601e47128549085a16ac0168985183501e603481a102e60822031c0411c723a3c06980071b72000c74981a70b66422402ac003001a030474440419d1e01540208056801f02e474780cf0002018c74381af00f2003c3fb90bb1cf501e674a8e8f000639f439d86b30d2a2522031ce951d1e000c16187b71d2e1b0c39d86ad12910106001800d1d12277c3b8881b0ece1fe43b580cf00aa01046b8803d00020da40318df1270e014c0db813d003238940348079035a06ac7498e8708d207bc1c1924680f3115403a80010ffa0a6c05f846b1d2e296433d82a31cf618b473e8077884e48d2031c455007a01540098003001a3a244ef87670f261dac067800126463a4c2e081c903de389414d806903521ff2009c0071b72037c070801280ab0034744800300aa1d9c4ef4055898e0034744803d0ff21e4c4e18e8b09b601fc7494041808201dc0068e89007a000c061805509b63a4c03f8f4d0eda40f202ac4c7001a3a2401e80071b72000c7458a230ece1fe43c990f5013a2254a8b89b28083001c6dc8055007a014c6f8822f1d26001c6dc80e1001a3a240018e8f0082015e7a48e8a8083115499184d10f3a200c87a400d807a001c6dc8003008235c402b8f491d163a3c00680c902fa05e471c8e2514461d9c0298df108c208bc749405381ea4e1a020c049000210ec045924d07720f9469d885c807b010401e8e928083014c0208d7100b310fc21e854480a711a40038db900a6389407180411ae23a44001800100b23a24031808f011a05c400e90cd06e610943c580930a5e438a031c0071b720164744846900a638940208d71000600041378063003a011c2128e510a5e13cc71c81ef053609a473d81f904ca1f1c3b5807193be3a3a031c0591d1201046b88001011605c40388e390322018a038c0071b723a440298e2501c606840a78e8e80c73414a744059808235c40008d05249a5814a744053807a3a4c2a481c100a63a3c74880411ae200f474984690a924aac74480071b72128c02180591be22ea40c38e390b6a050202cc03d140a3a4a01ece8f0816033c01e40559c4a05e4006405382e205aa020c0071b72060c006403f800e36e40be800c807b3a4474680071b7200dc0018e8f0b5e115c02f8bdb0ece1db43fc8831007e00f474484a3134e01e4745403f90761fe422b85af1d1a000c233846b1d163a5c26486ad08c6183c33c8d3d0a3219ec38e857b076a335c7b9403d9d223a3c2d784570006001c6dc803700be1dc440d8477084e1d9c3c981451be201d400092a90a5e46b401e80bf0536335c71280f507c651dc50c9360807b001c6dc81b7037a015471c4011a102017a006c00300220104027800d1cfa1cec72a826f00a50036031826f0022010402780071b7200fc0718e2500e203846f880df001a3a3c064803d0006000404f89c1084e10ac3b58e8d0772227c21681ff1d2639ec22b80591c7202841778e971d0e06cc52c4041801a0104031c00310f9014e13990271cf501061378077000201f4a718274807f3a3c06480071b7200f403b80031446010443e40119d1e000c8888e88801b3a3c06480071b7200f400180531d2200fc74484a3062200343bb8011021900fe3558e8f000e36e401e80631d1a10ac229803e80c7014c74886ab1d1e001c6dc803d0006018c74985af08ae2f6a031c0531d223a3c0318e390b6a01ea031c081076e01d40038db9007a000c4e0809f084e3cc4216852f00c63892040c0531d221aac74780c9000e36e401e807700063a2c22a803f084e) (ReplayFast.packedGroup 6 0x1954325908f0e661bac0104093811a1c445428589044e23b42aa86a1002a16f43d4408d803e02242c48555011a153c2a581b50dba0e32046c589011a1d3c0448c390dba55d48ee954c811b1bac2aa917c8113022476e81e5137d02262c4855501121064046854b084215542c488ed29d21b543a689871db9023636e849b02ce1d32044c5552aea1b64a7440858b3211ac4ba40839e760e749d14081879a17443188d290f722144282407f8e7a0ccc7bd407d8abe473a03dd5831f360a4a03cd27f139501de02595b480e33ee42fe406f82122c5202fc6eb17fa017a031cf97204e4d9202fc3ed00be175c33580618bf644bcb04405fa6c219ac2eb865f04fe28c202ccb3313f5015e37586a480ab28fc5538b0104262e2a014c2190051014e0f381df0d4e13ac05f404989560f746b08992808b04140818b08808715ac18b4041890a16c201fc577090e515c61f8534807b08cc0004037890a14ea01ac6f315221852019d31125f61e3c02790da80630e4c64d8ca1123a327433c8631006600c464f80091f3e0e2c9ef938528aa298c0d98889053e09346ae403384c62a32018ca8d1282326c6b191cb0676546c5db40218062008411083451cd100c655e84d500620b444f4403180420bac1a28eb08053254c4af8213128d00962af85610b4900863658ae2802b078c2c48c3905861d32009c5671476199c869912b25923cb4052844d0d3a166c00a801303c2079405f89ff0d4e165455082a4802b3cb42cd85670d3a113434480851421004e333856725de3cb434e90d317da159c22680a5010a0bb44c8911e80230924386877a801f52a4af794ac801b167485a40079d3e3c3c3088efe80073a843058f008003004c749800d00023a240088003000e01fc7a6876d00e1001e00680011d12001c6dc80031d2246840074013801a00047448011000e36e400184db09ce3a44260800f894625f2006ce8f001a3a340008e890762001c6dc80370006033c4ef802508524b8c3b387690b5a179c3f78041003e398c6338e92800300441db8001098e10042368e93289e535c0108e39001a3a340018d050026003c81583bd0ec600c4712400f802211b47498e8f019e3a5c2288605001a3a3403680031be206c40078e7d0d620a8c1a68e531fa63a1c39a83091585003e008846d1d2637c40d880cf1d2e02ec05e80211c720034746806d000e36e4001800f0ece1dac3c98945144e3a1c1849222801f033c01e40019d1e3a540038db9006e00440108e39001a3a340018453019e017c5018771103600046f881b721ca138c01a8e930b5e3a42000c003000e36e401b80cf00be1d9c3c9876b1f6200441db80211c720004a8b886b03623894749846d2a12003c5a54011802a3a2c0068e8d000e36e40018e8f006e033c0084015804238e401481b7000200540f58033002a131c0108e39005206dc682813d0ec6001c9a78e91004238e40db800d1b72000c00081e9027a40ac7c38e252bea24d449494df02ae1432019c015098e008471c8029001a3a340018001270e014c07c90951c4a3a4c018c5530a62260200ac4c7004238e401481b7001a3a340038db9000605c401b8031270e004c02980f9027a389400a85c11d263a3c0d68531019e547200ac0211c72000400a81f080633a4426380211c7200a40db80071a0a04f43b1872929921dfa00ac73d11620052014c029000e36e401b800d1d1a3a2c1d9845b00063a3c067805f0ece1fbc20940299be23a3c213800d1d1a008471c8001085610a46b88e890092223c926888702e2064471280cf0352001c6dc80e11d16008471c800d1d1a00a43ca8fd90f4227640ae829b0a623a4c0dd872d08e23a5c15182a91cfa0a0473d40298352001c6dc80e1001a3a34745845b004238e4036800326463a4c0dd803700be018405387668043000c0008021034e3a3c01f80d30b6635c40148e890062109c8b4817103aa010c3d7403180423a3c2d980d3001a3a3422e81a700da001c6dc8003006205fc7de4031806237c401980438ed63a3c069803d800e36e40019466806700fc6b880291d12012403780211d1e16cc06981a70ad6003474680071b72000c00087af102a07540ec8f4102e205cc165808919c2389473e8281051603d49ec84af041e152a018c29b00423a3c2d980d3034e000c00080331cfa00f435580431d2e00c47ec87af1f6a0762018c0071b7203840148e890042000c0184043807e35c40148e89009234141548e7b25ee48d201ec0071b7203840148e8900423a3c2d980d3001a3a3422e81a7000611ec40a8819102e3f6442187b12a6e049c99181d9098e0c24745839306da45aca6b8e8708de2fac3028e970e6a1a02019c0071b7203840148e8900423a3c2d980d3001a3a3422e81a700da000c3ad8e9707f611ec40a8fd9006354dc99184c70c423a2a014c0211d1e16cc0068e8d00060092010c00d1d1a00842298e8e804300f474b80291d0e06940108e911d260034746806d000e36e40008037019609c4018876d054e1ec45b380330b6a3a3a01ec0291d0e0abc0d280211d220034746806d000e36e401b80cb00633e84138402980423a44749800d1d1a001c6dc800300023a3c01f80d30b6a35c403786931d2e00dc012827117b63a243b387710d6201243e1881b1cfa028c046923505e609bc73d8e5103f2)) (q (ReplayFast.packedGroup 6 0x1f5c234916d008a12848b5893121562a3a022c7d70aa21ba41cd8733236e192c49b8f77177900be00d804c805332ac4b693f5097d006e00d855d21a6199400d855d00161f349b984a080371f3407a84c71f0e006c1de95910b95006e855800b01ea131c7c3801b1e92101c01794d7080a02ac00e808b033a045c263892080370b743958117001618bc7c38029033a28044a783a113b6006c1c84029822e002c7c3802928ee091c01dc19d00731cac317894f07422532014c72b022e18bc7c3819d00721cac08b862f01ea3e1c9b4894f005223f41d08ba30a0e046201cc0fb01c900a60228399046604946fc8df51be635448c48df68027092405e82068017004c99880b90e56002c4ac8f8701ea131c009855f0072253c1d0862f007600a4374805501a502e601d801300521cac2af80b9022e30347c380f5098e00e400589590c5e1ba402a819b0742034e87f8b05024a04246f540b99f0e03d426380130abe00e401d80290016256431781e503364cc402ac0dd1569004e07a84c71f0e02e4ac8800b12b21ba4009894f21621cc42b3855914d63cba009c0130ace158c08b40138172004c026cf470e49004e0098a3b02da045a009c0130076088407a84c71f0e02e4ac8800b16862564317820514c20454069401380161cac5a180f5098e3e1c05c959100aa1c14381803b04422564285862f0dd24b2400988f5009a03cc21c855107be44ec7c98b2a80ab00ec005895901ea3e1c02a8ab1155e1f9c56040558076088407a800b12b2142c3178f87021e066c5658055042a049437d8b24821f00ec395800b12b218bc7c383a11f162bccac18408817302e42ac91ce817300ec07a800b12b22d0c28580b9147608842b38f87098e2954317808303362b2c0928e15003e2dd2041c0f50e5625645a1850b0c5e131c1d0808316ea2bba05cc0f50e56002c4ac8b430a1600ec31784c71f0e02e4ab9811714c2219c60680d307422b841218af281a7142c0cd89b51596073c69c40b981ea1cac00589591686142c01d862f098e3e1c05c810f129e108c66183a11ea6020c20083dd16ea258c11082571ced02e618c813b027a4e8c015916d01722dd41218d4c80771cac005895901ea131c7c3888501a62d0c28584d30ace158c08b803b021e0c648f183bd27464e5c5ba8e4910fe38ba087c11701ea25645a1850b098e253c0418b75171100ee26985670ac6045c06988850cea002c4ac80f5098e3e1c374959114d63cbc4a7400b8016157c26989bf0f9a002a01cc3bd2b22171a014d3310441002e00580290076044431780f5098e1d6401c810f023628046d9411b8426254412b8dc0821f00ec00580f5098e04443ac802900721cac1d080f5098e3e1c39292cd0e0e4dbc0ce894f027a564449b87e3021d00e607a84c70e563e1c8b6813b00720e844a7819c807342ac7c39369023618ba005c029007604443178f8700721c9438393690016046e50085a680171c9438386db259a19d416d82e304fe002a08ccaeb033900e633a8885005200ec08880f5098e00e496685a0807346c401c410f8c5e03d426383c11a9900e631780f5098e1cac7c386e900721c1456493a3180a50641cd882b0d42003c49840398c5e03d42638a010072085c3cd87591bad00e607a84c71b6a36cc4cc85070a1653e2014c03b0e56159c51d80291722221404383a100724db41164029833a1cac317811114763e1c07a803b0ace131c52a810f0052088408394f90a1637b4a8894b9024a0e845628a89177100a610982170c3e00a2087c221098e043c3ac8db28077044408b8a3b0dd204642b380f5098e18bc3ac841509a6043c01d4119822e482c47d916c822b18bc07a84c70e563e1c1d08ae11ea6090c20089308223158c26986c6821f085c68e403b9cda1cac07a84c71f0e55cc6f681710c5e0e4c01d95a11c6a0e741d0818d030a39ac5798e651ada388cac1815b1cb9043609d8a9b00320652084c58b059e2ad2066c9cd15062cf40668b4081ef551c12b80f715e60e8459540f78296054c6ef83a11bdd03964a783a101ed032ea768b268037039478b82470492032c84d801b14d100160028221021236a46d98db111f236b46d79189124504264da8acb04662aaa022c955008a279c08389c681f7032c4df40f9842e0f3418387db0fba21542e240f792ae2bca07ad2cf140503c61aa8c0a81df211c083894a81d70dc458c402f880a101c017824a81d318c42c540e78ada2892072cd4904ae09446d440e39bf6051c71f40e1815602c4350800c81bf158489440d981fa1c7206bc2d11731034e2af84d281a318ec08281071359033e243857710da4f2c44c8851106e354c694407791ca345c11f8076818f031c93340cd820a1442065d369052102766b0809c81930f741ed40c78a3e2792019c2c1064e3e5c33995230065031607e9002818303045a140c399822f3a060c35517c902fe18986228153175c3329507265221ba053c5d70cca00741f093b102ca1a0c9128c29017a1092051d5ef07f102860f787990f09027e1938822813b158c46e409bab92008a049c107104e4b5a046c563234d022672c8e692ae2218c3614085a6de0afa010c6790c6e515200acedd01260234542871111da008400a846b010a1eec89e85288043024c0468a850b12089c044855503d21ea406d80d70d1a) (q (ReplayFast.packedGroup 6 0x1145498ca91962190c4ce884880ab1c4402681cb0e1a015469b8bc5152e00f465a40558396013418780c0809b04fc382870d081a00ec022c67300021c3436d85fb009a198402c8741008901367a190c7008b3b843058ecc80771c143868aa100763b843308f4280771c143868aa11dc21d0402c403992c2045c25d86ed0bf21cca016c03900aa00b201cc35b005b00e4032803b005a013400480c5071e0112026c04d00ca00ec016871900ce23bcae480230a66246c01680c500b9019e581862e80cb021c016803b00ca00b401c86f70de21bcc477806711a6573c4794067805a1bdc1aa88f706aa00e401686f311de1bc4ae7891680cb22f4317405d805a2c0c09688ee807700e4441803b00ea021c032806706520172033c04d280a00b4004838f0cc603f4406940325921b6436b806700d20d5448b8287120901a601688f3050e238a033c06d00ce46a2032c88300ca220c41b806900da198c895806b071e44bc041890d122e463c5f2406b805a00240354065906e01a4036806501120d540394089906e24241aa8064810f160c489407580ea220a041c35511bd01d603a805d81060d5402e4083919a0d8446b4075a80619cc41b806900da44ac4db806506aa2424039d17312190196034806d00e900ee4418837101a00b4034806d00760024032826f11a20134a018073225626dc1aa807480d722dc1b188ea80cb01941b0802d0012220c47588bb0f9601ac108936080eb239c8b988e8807700ec1b0835711ad00ee01c80652806220c01d802d01fa020c05a8355005a20dc406806900da019c4849173121a156c0438be50866143c03a8904810f0d540368069106e45cc486802d29ce005436c86d7122e0a1c18289048107220c01d802d01fa20dc034806d016a239c8b988e90106539c00a86d90dae23cc14388e306a20672041c06d00d220dc473917311d2156c406802d00ce2d0c219850f11c601d68d58087083a0f2c8a34065919a0d54464403b809a01d446b803b00bb0d5c464403b910600b407e883700ca01a4036803b11e649fc220856b1686256429c880b11d226dc455403b9106220478d8837101a00b4032806900da019c01d8b430866463c471805d11d100ee46b86eb29ce00ea03ac883009a0d543e588c100ea2334109806a80eb19941aa880d00e60d8c45740738dd61764a72890522ee2f92035c06700d609f2016c02d26f6236c02ac35311ad0136487835511d501160228916807323fc1aa88da805b00b401c804d005a00e402a88df000a14043749379148a01cc45093ff115101ce083918d06c622d202ac02d0072001429088b311cd01369bc87de805b03040168039009a015446f937906c60d540028073121614744844073800a131c292912b115d015646f806d00d245cc41c8821290a0d54452404d91d20d54486402d807200b4a01404586aa23ca01dc359115500e64788355122900b637493792591009e81d807300ea02bc0588d90802f005c01395e9005900be3348225040609ac00d402d8e62089414b4029816a4e2a00dc65b13c6197a009c0130052006a015c59514be550a014c93f161e4aa444d401b80263ec4a3f8b0f0bae267c6f2827f0151004e7d88a4f127e1cbc1f686892835003651d89ca8017038438789ff001a1a8c16b4005a1560014009801b001618bc07a8029098e1d641f185e50b1618fc77a8ba5091e1be43f640298e4a1b6c009800b01ea131c7c3819d00564da401486730bf63d7c461813b007100ae39580f5098e002c0ce80130c5e3e1c5c28f5f28ee230c09d824701c900a600980f5098e3e1c9b4916d0276482c01c40058026002c002866b0e4a46c436d807125ca51dc27a401982762a6c8b640058026002c1f18013001618bc07a84c71f0e00a48f1957302760ef40868a9b0056006401682dd012228041238405000900a6014862f1f0e1ba4392823f0dba17945828b470442015431a8233011100a6009801b0c5e03d47c3823f0442131c3ac819d0bca20a46f681250555004e009802f1f0e1cac07a84c70c5e002c00980290e4a1c1c9b0856514aa43640ce85e5048e14f41d0819b1a7e085c07b8b4704662c12014c0130aca00a49b98045097900a60148013005f4dcc95b40298bde002c5b04013805e51640098725009a12fc3988f870e0e4da401482f701ea131c041916d027600ea041c7250e0e03d426386db259a002c7c3823f033a00e409e80bb25521e0a026c87b097601162fc90d2805f004c39289270dba1b6c7b1887a8027067401792cd0e5600a417b801b001618bc07a84c71f0e020c26284c10e621b84a4d8601009a03944a7958300260e8444689330722361408180451ce639c473b8d6f231239ba041c02f0b1e020c07a84c71f0e55cc317802905ee4b34026819b0116085c00d879b1a9a142c2a3408b94c23e1c58b408394c2081407a84c71f0e55cc00d8114809b006c07a84c71f0e2d0c5ba850b1c2a04944e381cf01063922022c4c7144215c4073402f9f0e00bc02280f5098e022c026949b07ce12fc39891b08117002c3748205097645fc94a404d8c5e1cac072819c808b42ac9b7402f8922006c3958f870dd21c94a2c8707172e30bc12440138dd242ac0094029803600a42ab804c80534dcc395802901ea131c7c395910036002c31784bd12da12fc089802f0aa2) (ReplayFast.packedGroup 6 0x1e4441881f06aa00b45f8802317e500b6006807911061f649b082110072006c38c806f060e0d6c016809b0b1500b603c83551116212c444876101fa2f7c0b886eb020e1924339802d29ca2f92037c00d00f2220c1aa801b103e1b4418184a717bd00e600d800d00f2220c40f83550a1a4e6c4e98023890650cc0ce401b803626fc006936106aa006caf480fd0436008c2b1855d0aae186c5f293131a360d8c4e98d4f13e9008e9b0821b0422003403c88830fb2008a00dc56500364d8410d800d00f2220c3ec821106aa240c011c5e10baa1bac38a861b00461b9a00dc565001a01e444187d90baa4d84108871501fa199434f8f490ffe1c0433b8655007204049f8848d0956006a01cc355060e0bd41b08af113e62b549ca8ad680471b9417a88d909850036006835d156a57a433280230baa03242fd400d801a2d2411f8870801b008c006825f0baa4d847cb800d0e2a51441208fc1043e011c76d89be801b003401193610e2a01e4445884b1686256c01c8b7b00de12345b585b680df2d0c01c8b7b12b601e4445884b0b6e008c5a1800d0e322dac03788928073175401193610dd61c5432485d9013a0cfc822400d804601e4444876101fa003495287e90cee2d2435a803916862b3c5bd403f947626fa01cc7e900f222243b092a50cee2d2407e86b7058a0df4011855d234e3fec4df400d801a57245a4400d801a008c9b0807911121d8407e871906ba023c5a1803f0072272a01fcab71566035c51540398436519430d85e10165008e011803f11c21c642918c950baa1bac07e93610bfe3b7c2ec809f00720c8450b89588047008cae48b49007e2d0c011871501222d445a78b1b06b20d4c08592b1166102465a1892b00f2222c42588890ec203f46aa40238cca01e401f892b16862d340488b492626175403880230be219dc86d934880471c6401189d28123222c42588811e36220c40f8a031ff24ed42b8937d072a2d3c45f817f239900fe01f8c53137d00fe03c8883011e02445a688811e3620dc501803f168102462aa91a6811f13ac00a86eb0e2a103c5fe869b0dd6465c3138323127501e604780d90dea01e404486f316de573c543408f811201e406c86f5011e573c1ad8bd6811f01e406c86f30dea03c2044c0fd0e42400c03c8787005203f48018af080f301e4043c0290c9101e607e8721010e0d2c044858d01fa1c8428080df00f1022e10e9360811303f480180870e4202242898978811303f48018b6901fa400c6198087810e03f459c8720810f03f4801822b186a1c82042cf5f28ee0c02041c0eb169900b601686ba80ff00b491d40759a362f92039cbdd060a2f7a037c0290a5901b65bd8b4880d70f3410b80f90d9e1b442f993e5095101a65868b77149a0c3459040678d1a50e2032c88b109622243b0825880bb0df4952833b00fd01661aa8be280ab283c212404d8e264b0a00bc38129d219a41708017132226146a5865d0db62eaa022c665232e14fc399403b8ab2427a000c3411f621b741d383a501b600ec022800105be274402a874f0aa61a5c5a54001808a00ec3868711010a00041d383a50daa45fc00a80db058a072c38287110e1a1bbc2ac85570ab6013402c8121134a02dc38f88831112207c3b089f900ba26541aa8b43025e2c1a02ec0c1025e2ec48e68bae80b3030c5e18bb317a601bc5dd8475239a140c997404d858a156c382870d009a01642ef87e50a6d01661198765081901362ad870d009a08cc156870d0ab61c444ea80ca809b156c2ab8559002a1c142ef83fd0a6e1c844448761046e2d0c5cc8a46808b00ec00a870d0e22021400083a7074a036c38286d5008a013402c873325d21564032813f15420172032c08f0442048420686b9046628f46b5405d8e0a28ba02cc04500761c343888085074a0e9c7d887050daa1cc402c8aa1077a382202cc2df0a861d3c02ac5990f81013606d870d0e223ec438286dd0b360ef47048aa10d32282434440458e221c144c7800916220d545cd403b8e1a1c4404283a5074e3ec4382803b03ca077c1de82e7008a2a847048055001226aa022c03b0e1a1c441d381e5010a1c14022840d009a01564f58359173d013601e885a808b00ec99883a51f620e9c0ef82e701b6048402291a70b7e2992022c0db0db60bb47cb82b880771c34388808500020e9416287050dde00ec2b5874f0cee0114026813f00aa016452d87cf1799016602c8a9d197e190c3e74059807a177c31b87ce80ab0134388870d010a00ec1d3813f0e221c343828001008a00240e583bd00aa1d5c8d38711077a1c1436d86730bf628bc25d84b502de067202acaa11c122f1c1878bbe809b00ec1d2856b0e9e0adc1d380db0d1a0bb2022c40d12ce030c2b6804480771c343888085074e1c1401d80590b521c343888705010a000402c83a7039600ec0268055046625ca02cc3a703961c3438880850076013469b83a703961c3438880850076013402a8059000208cc04c40598e221c341d381cb010a00ec0268d3716860e9c3868711010a00ec0e5804d1a6e28e202ac7050e1a103402a8097061e2dda02ac70d0e0a103457d830f15ed0136042804d15ea0d845b7404d8002013451b8361149501361198ac706c22c2a022cbc3007a2a5201dc7110e1a04fc026800900aa011401d8cac808b04fc0e5870d0dde)))) (q (q (ReplayFast.packedGroup 6 0x2f7430181070bc500363248087000208fc2c58bcb0012008403c8b39110620dc40f8bcb0c7a021c324938b001a0d540398bdf006e12645f1400d979618f4043864900021bc49c58b43167a2d1c33685dd1676010424c8b4080034e4c5e580012031002e0368b42800f539c4e5400380061c3435385dd1b6e573c34d800b0156001c3748005001a4fec26d89ae801b1e6467f801080171c3434d874b073a38646db85dd0d4e0284576400780061c3434d874b073a38640cb8de500a6000400381e10a6d001e34d8e190002002c2958b7913163b62001c01f0dd6000c3828007254a465ca0c8b73008a0152003c00d00062574af48705032e1a8c350872d070a078400386650dd61ccc35080050bae199437580150a3a15a400787a7092600740428600802b1c14002852500ba155c25680550579001e3328705000a57a437591a70532113c10e800712c1003e2b480230a49001e25a83888007003403385d70cca00042068b7926c217ec0b087d10006001c0ed81e10709001e00085368007000c003400d83be079c1c291970bae19940304001803e00ac33991a700024cc42ae800d03be079c1c285d724ea465a006c02b003e469c000855d266219cc00a800d06fa467437585d712c249d461280850035003600f802b0002469c0129331047e00541d482e1016e30944b04001803e00ac11f86eb003200041708261016e005a000c01f26c21c6400683ab003e00ac339829500320e041bf8001073a003c0f082bb0cde310a007c01f00560064339800d00f608fc00786270ead003e01f8001002a00641ce81cb0056007c10e8673052a0e041bf800d234e1bac2eb8f532b5600ec3968e61001e15ac01480a31b6e1d242b48a2d0caa111c24b802d17ee13fa007c01f0056000400a81bf00320e041b3800d047e1bac38c8c0512fe2b2438d85a31112220444587490ec21f84425800f13f24e7401c8d5506aa35f4545808d0a4d00fe01587190052544c1ac892c8033003438c801918b500ee976939c8033006401582e105b600043a68fb105ad0066000800d002a1c6460e93a68003007c01586db2b0e007c015823f0db61c34ae6800105c202dc10d808b0e1e00348d380150e321d5c01d80190e3201a4612403b896a148a000c01f005619cc11f86db2b9a0054000865904361c3c00691a72b0e286421b803b0ad212d42c58a0301821424357403b8e1e007c01591a70e3202545f6400d801a4a941be88cb003e00ac8d380152bd21a8c01d80292b8a233a01dc02b003e175c006936106fa1c4400a8c1d075209fc6129586801b49fc1be8711003e00ac3758015011a00ec0068801183a127405683a9048a4d8413f8131083628b201dc711002a007c51d81bf0056023408b80ff2bd2027a015c01f007e00aa016c78d294900ae016801f0dd600549b0802b0cca175c61483eb141e3cc47a586e702ca49b43c6930d0ea100d62ea804d21b617ea015c03504560054016801f0dd64d8401d83c70ea200aa01dc01f11964d8400a80a700c500d600a801f26c2228c015402d937e007c629801f002a4d84451954d00031d0c388870f0e320002015cf9702c9005600a801e80471c3c9ad8d65005615041e18492803b1c3c3758a0f0ca21954332869b0926299c3c695428037410c8cb40158dd6005433292c880331c6427b40158032005438c852d0032045c38c801b003a371c1a080fd1bb1007600c801d141607da00ec0190036461c00a801d12a2247c4e4836506c207ec4e7921d01a1007600c801b230e1bac00a8719153e0e64091939b273a18dc94581071112222c00e8761109601945cc85bb0e220b140e583aa803b25644e78105169d006e00a8b3880334d84a1d8557234e00648d691b90bf244acada40198e32006c6a285f92256006200dc4b912c1006600a83c90a55004e0288023000a004c335801b14fe0064391801d0a3a012401a802d09fd00d6011866b000a004c53f801d0dd6175c80b401d8046017c00980050a4a007401d40198cd6017c1f6802300ae4b6403385b90c5e0b7c39392690492235401e8709003200d46458c770ae20c2a02bc00507361c9ca4a86db014a12d42fd402d8dc200b42fd40498cd61afc26b80568077214c518402d802619ac53f86eb04a628c48db84372249008e2eb83ed002619ac011870b0e4a00ec17491bf14fe012403386eb202e00b2037c6eb0baa1382024c6eb063a0acc2ed861908bd00ee01183ed002619ac01d8871056500ee011870b002619ac53f83ed1d7e019c488916d027200b618d8338804719ac01680131462017c42983dd004500760248076803700747cb9523064e3b52009c5d700261bac01d801b0ce617f493a807e8027006c00986730bfa561c02f806f0ad210dc03fd60707d901be33990d2803719cc8699587096a1c9411f8d7e802734ec02f823f00461764009805f0d1d004e3399587047e01c42fb805f0dd6436ca4a833d0026006c5e08051062a4c32001c0030c12181c74e40698a0210d464a4039807215b40344039806a2c7c525830d161500d60788b6e805b17ec36d94d280470cf4a4a40218cf21cd431885d10612022401a93df00423e7c1c588890b3e217c3b08ff30c26514c22a80d500fd006e2ee891927061a2c37490ab24d2286c9e380bf2b050036006801b18b200e451d801b001a) (ReplayFast.packedGroup 5 0x2496490d30ace00442f380070e0e17bc00786c9084900460009269000d003e0009393000a003c28e85e704424db4905800921a626240ce862f002200541cd8fa9124900568bd83a90b160a2c31f8c650c55004600093930012434c2b3862f00161ba41d0839d23aa42747309583082e27b412a400f80024e4c006819d000a002450185252256002c9ce859106c6049450a86fb13dd00360ce9393000200140058b4d16862c14006851d14061f9c58c400d800e0004005939316862c140068b3d169a001428080090dd2020c00792c9168213e41f8884f0c91003e582800b01062d0c0ce89cd1402045c0e78d9f08fe3712006cb4d000218bc383800901062c6417d800d001e434a006cb3d0dfa067400080050a02002437492c9168215bc27c9001001a47243af83f10bd205542e781cb023e159c2fa862a801f179c0ce89cd1402045c06681cf0ab20f8c1f88da31b9e09741d08dbe801b15bc007400b800e0004224801e800f2594001c00700064062003c0110b16002400086e9000e4e4c002850100164e2c964864d168201b40fe400ba71600049c980050a02001c00880090dd24b2432683550b162f8c68d81fc800f00442c5800b000e003431740078016192400086e906b6001c613400b8016030400086490bca34d49c5400b80020014324800921a600442c586e90ba203a400a912f29ce01f428f85550016280c50380cf0102313a00ac6490002000c00486e91686005c620801518d24b244fb40179686000437488fb13ed00562c58b43000200142808605019e280c28e819d0062041c55640118c92000c00480010dd2004c0089393004e0b8c9b685ef27164b2447d802f008e012c5ca81db03c208f436040118c5e1924302939305c608e44de400f890a1cfa001d3930002007c009858b0c0a002437480050c5e18e400180c70a42539402e8a01022e20ac00884308007021c000801f2716003c00480010dd24b24a8a801f14761814000801f1056000c009858b0c5e18e40ce8017046600540a68e3e802f00040028501003e004c2c58705160a2e9c5d180ef17410056302882b046600f4008837501c500461198dbc801f57a4227400d965e28d4439400b8002001428f852114060004002850116761ee459e400180020026334864880034e4c9c580010ac219245e581e529ca44bc8d385e5001203f43178d1919f606740a3814d19da1b3418e80ed2416093a000d3930c92021c5e580010de24e2c1c9823f0b1600342f285d70bb2022c31781210c8622f4108821b1116212c0078b430a2a2cf400580410b6e010c5a0400f97960004378938b02e20d545f2951317be)) (q (ReplayFast.packedGroup 3 0x1400092d9165d000e0018965000249a400090ab0012000497d80052622013c96c80130e161ba4292800d14fe0c4c01a95ff07b10036027806f04821252005c00900021ba4964938a800b00049c980050a02001c383800b00121ba400685e50b724c4497d85d500e21e3c1e580332ad6135c86d800f169a2d0c59e808309f22d04442944c801f00049c98007001a179400492fb262208441e585b9033a001428080930002001c00685e500124bec019956b06c2175403893110f1e436c57385d9273500369c580012726003400490d3001e159c00886c505c61b1a008c62f042e162c31f835500ea39d2007c0010dd2) (q (ReplayFast.packedGroup 1 0x1400184a4800b33c4005800d00b20034324800700061794002800124d242ac317833b033a14040838f81103a01ac20581d1039a016c611400da722) (ReplayFast.packedGroup 0 0x4e2c001800100121f7a001c0870182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34066 : (runProg 6 (evenMask 217) (s34066,get4 s34066 0) p34066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h64 h68 h76 h84 h90 h93 h100 h104 h116 h117 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34066 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4989,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u100 100),(R Z5544 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2611,Z7244,Z2611,Z2611⟩⟩,⟨⟨Z271,Z3858,Z271,Z271⟩,⟨Z1105,(R (R (R Z5133 u36 36) u84 84) u100 100),Z1105,Z1105⟩,⟨Z2083,(R (R Z5695 u36 36) u100 100),Z2083,Z2083⟩,⟨(R Z2846 u53 53),Z7581,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z440,(R (R (R Z4374 u36 36) u93 93) u100 100),Z440,Z440⟩,⟨(R (R Z1282 u90 90) u93 93),Z5302,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨(R u57 Z3033 57),(R Z7826 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4841 u36 36) u76 76) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1589,(R Z5400 u90 90),Z1589,Z1589⟩,⟨Z2426,(R Z7032 u116 116),Z2426,Z2426⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5022,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),(R Z5585 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z7309,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z3975 u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1137 7),(R Z5178 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,Z5773,Z2140,Z2140⟩,⟨(R u117 Z2865 117),(R Z7626 u104 104),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z499,(R (R Z4735 u76 76) u90 90),Z499,Z499⟩,⟨Z1377,(R (R Z5332 u90 90) u93 93),Z1377,Z1377⟩,⟨Z2280,Z6614,Z2280,Z2280⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),(R Z4876 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R (R Z5443 u36 36) u100 100),Z1649,Z1649⟩,⟨Z2448,Z7073,Z2448,Z2448⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R (R (R Z5074 u84 84) u90 90) u93 93),Z958,Z958⟩,⟨Z1968,(R (R Z5656 u36 36) u100 100),Z1968,Z1968⟩,⟨Z2681,Z7464,Z2681,Z2681⟩⟩,⟨⟨Z334,(R (R Z4135 u84 84) u93 93),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5207 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z5845,Z2186,Z2186⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7738 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z547,(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),Z547,Z547⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5355 u36 36) u90 90) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2325,Z6894,Z2325,Z2325⟩,Z3254⟩,⟨⟨(R u71 Z746 71),Z4927,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5476,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,Z7124,Z2487,Z2487⟩,Z3512⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),Z3799,(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨Z1023,(R (R Z5104 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R Z5674 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7513,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4268 u36 36) u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5244,Z1222,Z1222⟩,⟨Z2223,(R Z6094 u116 116),Z2223,Z2223⟩,⟨(R u121 Z2961 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z625,(R (R Z4794 u76 76) u90 90),Z625,Z625⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2390 126),Z6928,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3335⟩,⟨⟨Z798,(R Z4951 u90 90),Z798,Z798⟩,⟨Z1758,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z7191,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4994 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R Z5551 u93 93),Z1817,Z1817⟩,⟨Z2620,(R (R Z7255 u28 28) u116 116),Z2620,Z2620⟩⟩,⟨⟨Z294,Z3862,Z294,Z294⟩,⟨Z1112,(R Z5146 u84 84),Z1112,Z1112⟩,⟨(R u57 Z2099 57),(R (R Z5700 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2851 u53 53),(R Z7589 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z459,(R Z4383 u93 93),Z459,Z459⟩,⟨Z1341,(R Z5317 u90 90),Z1341,Z1341⟩,⟨Z2248,(R Z6454 u28 28),Z2248,Z2248⟩,⟨(R u121 Z3047 121),(R Z7838 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z682,(R (R (R Z4846 u36 36) u76 76) u100 100),Z682,Z682⟩,⟨(R Z1601 u93 93),(R Z5406 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2430,Z7042,Z2430,Z2430⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5041,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,(R (R Z5592 u36 36) u100 100),Z1925,Z1925⟩,⟨(R Z2662 u116 116),(R Z7359 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4019 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5184 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5797,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2876,(R Z7648 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R Z515 u3 3),(R Z4741 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1384,(R (R Z5337 u90 90) u93 93),Z1384,Z1384⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6694 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z4892 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5449 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2452,Z7082,Z2452,Z2452⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R Z5078 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1973 u104 104),(R (R Z5661 u36 36) u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2746 117),Z7483,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4191 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨(R u57 Z2940 57),(R Z7747 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z553,(R (R Z4765 u76 76) u84 84),Z553,Z553⟩,⟨(R u30 Z1453 30),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z754,(R (R Z4938 u90 90) u93 93),Z754,Z754⟩,⟨Z1706,Z5486,Z1706,Z1706⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7135 u28 28) u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3824,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5110 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2018 71),(R (R Z5680 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7529 u28 28) u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R (R Z5250 u36 36) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2228,(R Z6162 u116 116),Z2228,Z2228⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7799,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z647,(R (R (R Z4801 u36 36) u76 76) u100 100),Z647,Z647⟩,⟨Z1554,(R Z5381 u90 90),Z1554,Z1554⟩,⟨Z2396,(R Z6944 u116 116),Z2396,Z2396⟩,Z3352⟩,⟨⟨(R Z805 u76 76),Z4960,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1762 u100 100),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2563,Z7203,Z2563,Z2563⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R Z4999 u36 36) u100 100),Z864,Z864⟩,⟨Z1893,(R Z5560 u93 93),Z1893,Z1893⟩,⟨Z2632,(R Z7270 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R Z1123 u94 94),(R Z5158 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z5717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2855 117),(R Z7593 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z484,(R Z4403 u93 93),Z484,Z484⟩,⟨Z1368,(R Z5321 u90 90),Z1368,Z1368⟩,⟨Z2255,(R Z6542 u28 28),Z2255,Z2255⟩,⟨(R u121 Z3057 121),(R Z7849 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z693,(R Z4863 u76 76),Z693,Z693⟩,⟨(R Z1605 u93 93),(R Z5415 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2437,Z7054,Z2437,Z2437⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R (R (R Z5061 u36 36) u84 84) u100 100),Z924,Z924⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5597 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2667,(R Z7393 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z326 71),(R Z4068 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z5194 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,Z5808,Z2166,Z2166⟩,⟨Z2888,(R (R Z7695 u28 28) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z531,(R Z4746 u76 76),Z531,Z531⟩,⟨Z1389,(R Z5341 u90 90),Z1389,Z1389⟩,⟨Z2310,Z6886,Z2310,Z2310⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5455,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z7090 u104 104),Z2461,Z2461⟩,Z3472⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3776,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u4 Z976 4),(R (R Z5082 u84 84) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,(R (R Z5665 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u117 Z2757 117),(R Z7491 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4231,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1200,(R Z5224 u93 93),Z1200,Z1200⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7753 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4774 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,(R Z5364 u90 90),Z1464,Z1464⟩,⟨(R Z2346 u125 125),Z6904,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨Z777,(R Z4942 u90 90),Z777,Z777⟩,⟨(R Z1735 u36 36),Z5500,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),(R Z7158 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3828,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R (R Z5115 u36 36) u84 84) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5685 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2815 126),Z7549,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4307 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1233 u84 84),(R (R Z5257 u36 36) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2234,(R Z6286 u116 116),Z2234,Z2234⟩,⟨(R u57 Z3019 57),(R (R Z7810 u104 104) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z652,(R (R Z4816 u76 76) u93 93),Z652,Z652⟩,⟨Z1566,(R Z5387 u90 90),Z1566,Z1566⟩,⟨Z2407,(R Z6961 u28 28),Z2407,Z2407⟩,Z3359⟩,⟨⟨(R Z809 u76 76),(R Z4969 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1779,(R Z5532 u93 93),Z1779,Z1779⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7217 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z5015,Z882,Z882⟩,⟨Z1899,(R Z5574 u93 93),Z1899,Z1899⟩,⟨Z2652,Z7293,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),Z3882,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u94 94),(R Z5170 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z5768,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2860,(R Z7603 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4487 u36 36) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1373,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),Z1373,Z1373⟩,⟨(R Z2267 u36 36),(R (R Z6562 u28 28) u116 116),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3071⟩,⟨⟨(R Z702 u94 94),(R Z4868 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u30 Z1620 30),(R Z5421 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2441,Z7068,Z2441,Z2441⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z940 u3 3),(R Z5066 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1956,Z5644,Z1956,Z1956⟩,⟨Z2673,(R Z7413 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4126 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5198 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z5830,Z2177,Z2177⟩,⟨(R (R Z2902 u54 54) u64 64),Z7727,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4751 u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1393,(R Z5350 u90 90),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),Z6890,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3231⟩,⟨⟨(R u71 Z739 71),(R Z4918 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5470,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7097 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z983,(R (R Z5087 u84 84) u90 90),Z983,Z983⟩,⟨(R u7 Z1987 7),(R (R Z5670 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7499 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4260 u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1208,(R Z5228 u93 93),Z1208,Z1208⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨(R u121 Z2952 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z615,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),Z615,Z615⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5370 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2382 126),Z6911,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3322⟩,⟨⟨Z783,(R Z4946 u90 90),Z783,Z783⟩,⟨Z1744,(R Z5518 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2541 121),(R Z7168 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩⟩,⟨⟨⟨Z267,Z3835,Z267,Z267⟩,⟨Z1088,(R (R (R Z5127 u36 36) u84 84) u100 100),Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R (R Z5690 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2830,(R Z7562 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z428 65),(R Z4316 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,(R Z6330 u104 104),Z2238,Z2238⟩,⟨(R u57 Z3029 57),(R Z7817 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z657,(R Z4837 u76 76),Z657,Z657⟩,⟨Z1584,(R Z5395 u90 90),Z1584,Z1584⟩,⟨Z2418,(R Z6995 u28 28),Z2418,Z2418⟩,Z3376⟩,⟨⟨(R u1 Z817 1),(R Z4976 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u3 3),(R Z5536 u93 93),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2605,Z7223,Z2605,Z2605⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z4991 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),(R Z5545 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2612 u116 116),Z7245,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z287,Z3859,Z287,Z287⟩,⟨Z1106,(R (R (R Z5135 u36 36) u84 84) u100 100),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R (R Z5696 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2848 u53 53),Z7584,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z452,(R (R (R Z4376 u36 36) u93 93) u100 100),Z452,Z452⟩,⟨(R u30 Z1294 30),(R (R Z5313 u90 90) u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2243,(R Z6394 u116 116),Z2243,Z2243⟩,⟨(R u57 Z3034 57),(R Z7828 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1597,(R Z5401 u90 90),Z1597,Z1597⟩,⟨Z2427,Z7038,Z2427,Z2427⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z5029,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1914 117),(R (R Z5587 u36 36) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z7316,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3978 u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5180 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨(R u117 Z2866 117),Z7627,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z500,(R Z4736 u76 76),Z500,Z500⟩,⟨Z1378,(R (R Z5333 u90 90) u93 93),Z1378,Z1378⟩,⟨(R Z2289 u100 100),(R Z6622 u116 116),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3107⟩,⟨⟨(R u7 Z710 7),(R Z4882 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u94 94),(R (R Z5444 u36 36) u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2449,Z7074,Z2449,Z2449⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z5075 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1969,(R (R Z5657 u36 36) u100 100),Z1969,Z1969⟩,⟨Z2684,Z7465,Z2684,Z2684⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4138 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5210 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z5854,Z2187,Z2187⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7739 u28 28) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4758 u76 76) u84 84),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5356 u36 36) u90 90) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2330,Z6895,Z2330,Z2330⟩,Z3255⟩,⟨⟨(R u71 Z748 71),Z4931,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5479,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2493,(R Z7126 u116 116),Z2493,Z2493⟩,Z3517⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u36 36),Z3818,(R (R u4 (R Z166 u3 3) 4) u36 36),(R (R u4 (R Z166 u3 3) 4) u36 36)⟩,⟨Z1044,(R (R Z5105 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R (R Z5677 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7515,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4271 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,Z5245,Z1223,Z1223⟩,⟨Z2224,(R Z6130 u28 28),Z2224,Z2224⟩,⟨(R u121 Z2962 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,(R (R Z4796 u76 76) u90 90),Z629,Z629⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5377 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2391 126),Z6932,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3337⟩,⟨⟨Z799,(R Z4952 u93 93),Z799,Z799⟩,⟨(R Z1759 u100 100),(R (R (R Z5524 u36 36) u93 93) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7198,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4995 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5554 u93 93),Z1871,Z1871⟩,⟨Z2623,Z7266,Z2623,Z2623⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨Z1114,(R Z5148 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R (R Z5701 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2852 117),(R Z7590 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z461,(R Z4387 u93 93),Z461,Z461⟩,⟨Z1358,(R Z5318 u90 90),Z1358,Z1358⟩,⟨Z2249,Z6518,Z2249,Z2249⟩,⟨(R u121 Z3048 121),(R (R Z7844 u104 104) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z683,(R (R (R Z4847 u36 36) u76 76) u100 100),Z683,Z683⟩,⟨(R Z1602 u93 93),(R Z5407 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2431,(R Z7043 u28 28),Z2431,Z2431⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5057 u84 84) u90 90),Z917,Z917⟩,⟨Z1928,(R (R Z5593 u36 36) u100 100),Z1928,Z1928⟩,⟨(R Z2663 u116 116),(R Z7375 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4059 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5185 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5799,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2878,(R Z7665 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z517 u3 3),(R Z4742 u76 76),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1385,(R (R Z5338 u90 90) u93 93),Z1385,Z1385⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6702 u116 116),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u7 Z719 7),(R Z4904 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5452 u36 36) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2453,Z7084,Z2453,Z2453⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z5079 u84 84) u90 90),Z969,Z969⟩,⟨(R Z1974 u104 104),(R (R Z5662 u36 36) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2748 117),(R Z7484 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4192 u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1191,Z5216,Z1191,Z1191⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨(R u57 Z2941 57),(R Z7750 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4766 u76 76) u84 84),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1455 30),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2342 u125 125),(R Z6899 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z758,(R Z4939 u90 90),Z758,Z758⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R (R Z2505 u104 104) u128 128),Z7146,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3825,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5112 u84 84) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),(R (R Z5681 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2809 126),Z7535,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4291 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1230 u84 84),(R (R Z5252 u36 36) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2230,(R Z6194 u28 28),Z2230,Z2230⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7801 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4803 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1557,(R Z5382 u90 90),Z1557,Z1557⟩,⟨Z2401,(R Z6949 u28 28),Z2401,Z2401⟩,Z3353⟩,⟨⟨(R Z806 u76 76),Z4964,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1763,Z1763⟩,⟨Z2570,Z7204,Z2570,Z2570⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R (R Z5000 u36 36) u100 100),Z875,Z875⟩,⟨(R Z1894 u53 53),(R Z5566 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2634,(R Z7278 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R Z5160 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),Z5758,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2856,(R Z7594 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4411 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1369,(R Z5324 u90 90),Z1369,Z1369⟩,⟨Z2258,(R (R Z6550 u28 28) u104 104),Z2258,Z2258⟩,⟨(R u121 Z3058 121),(R Z7851 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z696,(R Z4865 u76 76),Z696,Z696⟩,⟨Z1606,(R Z5416 u90 90),Z1606,Z1606⟩,⟨Z2438,Z7055,Z2438,Z2438⟩,Z3422⟩⟩,⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨Z926,(R Z5062 u84 84),Z926,Z926⟩,⟨(R (R Z1948 u46 46) u54 54),Z5616,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2668,Z7398,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z4083,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5195 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z5817,Z2171,Z2171⟩,⟨Z2897,(R Z7703 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z535,(R Z4748 u76 76),Z535,Z535⟩,⟨Z1390,(R Z5343 u90 90),Z1390,Z1390⟩,⟨Z2313,Z6887,Z2313,Z2313⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z725 7),(R Z4911 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5462,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z7091,Z2463,Z2463⟩,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,(R (R Z5083 u84 84) u90 90),Z977,Z977⟩,⟨(R u7 Z1981 7),(R (R Z5666 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2758 117),Z7492,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4255 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R Z5225 u93 93),Z1203,Z1203⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7754 u28 28) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4778 u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5365 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2347 u125 125),Z6905,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3317⟩,⟨⟨Z779,(R Z4943 u90 90),Z779,Z779⟩,⟨(R Z1736 u36 36),Z5506,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2522 57),Z7159,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3829,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5118 u84 84),Z1079,Z1079⟩,⟨Z2038,(R (R Z5686 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u126 Z2816 126),(R Z7558 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4311 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u84 84),Z5271,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2235,Z6294,Z2235,Z2235⟩,⟨(R u57 Z3020 57),Z7812,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R (R Z4820 u76 76) u93 93),Z653,Z653⟩,⟨Z1574,(R Z5389 u90 90),Z1574,Z1574⟩,⟨Z2411,Z6978,Z2411,Z2411⟩,Z3372⟩,⟨⟨(R Z810 u76 76),(R Z4970 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5533 u93 93),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7219,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5016,Z897,Z897⟩,⟨(R u117 Z1903 117),(R Z5576 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2655,Z7298,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5172 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z5769,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2862 117),(R Z7610 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4511 u36 36) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1374,(R (R Z5329 u90 90) u93 93),Z1374,Z1374⟩,⟨Z2269,(R Z6566 u28 28),Z2269,Z2269⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z703 u94 94),(R Z4869 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1637,(R Z5425 u93 93),Z1637,Z1637⟩,⟨Z2443,Z7069,Z2443,Z2443⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3750,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z941 u3 3),(R Z5067 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1957,(R (R Z5653 u36 36) u100 100),Z1957,Z1957⟩,⟨Z2675,(R Z7418 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4127 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5201 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z5841,Z2180,Z2180⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7728 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1427,(R (R (R Z5352 u36 36) u90 90) u100 100),Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6891 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z740 71),(R Z4919 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5471,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7103,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z986 4),(R Z5095 u84 84),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u7 Z1990 7),(R (R Z5671 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7503,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4263 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z5232 u93 93),Z1210,Z1210⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨(R u121 Z2955 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,(R (R Z4790 u76 76) u90 90),Z620,Z620⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5372 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2384 126),(R Z6912 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3326⟩,⟨⟨Z787,(R Z4947 u90 90),Z787,Z787⟩,⟨Z1746,(R Z5519 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2542 121),(R Z7178 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩,⟨⟨⟨Z268,Z3837,Z268,Z268⟩,⟨(R u30 Z1090 30),(R (R (R Z5128 u36 36) u84 84) u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2054,(R (R Z5691 u36 36) u100 100),Z2054,Z2054⟩,⟨Z2832,(R Z7568 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z430 65),Z4318,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z6342 u116 116),Z2239,Z2239⟩,⟨(R u57 Z3030 57),(R Z7818 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u30 Z660 30),(R (R (R Z4838 u36 36) u76 76) u100 100),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1585,(R Z5396 u90 90),Z1585,Z1585⟩,⟨Z2422,(R (R Z6996 u28 28) u104 104),Z2422,Z2422⟩,Z3378⟩,⟨⟨(R u1 Z823 1),(R Z4977 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R Z5541 u93 93),Z1803,Z1803⟩,⟨(R Z2607 u116 116),(R Z7225 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z4992 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u100 100),(R Z5548 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2613,(R Z7253 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z288,Z3860,Z288,Z288⟩,⟨Z1108,(R (R (R Z5136 u36 36) u84 84) u100 100),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R (R Z5697 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2849 u53 53),(R Z7586 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z453,(R Z4379 u93 93),Z453,Z453⟩,⟨(R u30 Z1305 30),(R (R (R Z5315 u36 36) u90 90) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2245,(R Z6410 u28 28),Z2245,Z2245⟩,⟨(R u121 Z3045 121),(R Z7834 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z679,(R (R (R Z4843 u36 36) u76 76) u100 100),Z679,Z679⟩,⟨Z1598,(R Z5402 u90 90),Z1598,Z1598⟩,⟨Z2428,Z7039,Z2428,Z2428⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5035,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,(R (R Z5588 u36 36) u100 100),Z1919,Z1919⟩,⟨(R Z2660 u116 116),(R Z7322 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3995 u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5181 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5790,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2868,(R Z7628 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z503,(R (R Z4737 u76 76) u93 93),Z503,Z503⟩,⟨Z1379,(R (R Z5334 u90 90) u93 93),Z1379,Z1379⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6666 u116 116),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u7 Z713 7),(R Z4883 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5445 u36 36) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2450,Z7078,Z2450,Z2450⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1971 u104 104),(R (R Z5658 u36 36) u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2689 u36 36),(R Z7466 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4170 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5212,Z1182,Z1182⟩,⟨Z2188,Z5855,Z2188,Z2188⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7742 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z550,(R (R Z4761 u76 76) u84 84),Z550,Z550⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5357 u36 36) u90 90) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R Z6896 u104 104),Z2332,Z2332⟩,Z3256⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7128 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3519⟩⟩,⟨⟨⟨Z194,Z3822,Z194,Z194⟩,⟨(R Z1046 u53 53),(R (R Z5108 u84 84) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),(R (R Z5678 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7518,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4272 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1224,(R (R Z5247 u36 36) u100 100),Z1224,Z1224⟩,⟨Z2225,Z6138,Z2225,Z2225⟩,⟨(R u121 Z2963 121),(R Z7774 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,(R (R Z4797 u76 76) u90 90),Z632,Z632⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2393 126),Z6937,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3341⟩,⟨⟨Z800,(R (R Z4954 u36 36) u100 100),Z800,Z800⟩,⟨(R Z1760 u100 100),(R (R (R Z5525 u36 36) u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7200 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z4996 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R Z5556 u93 93),Z1873,Z1873⟩,⟨Z2625,(R Z7267 u104 104),Z2625,Z2625⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨Z1118,(R Z5150 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2115 121),(R (R Z5705 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2853 117),(R Z7591 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z462,(R Z4391 u93 93),Z462,Z462⟩,⟨(R Z1363 u28 28),(R Z5319 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2252,(R Z6534 u28 28),Z2252,Z2252⟩,⟨(R u121 Z3055 121),(R Z7845 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z689,(R (R (R Z4848 u36 36) u76 76) u100 100),Z689,Z689⟩,⟨(R Z1603 u93 93),(R Z5409 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2433,Z7049,Z2433,Z2433⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R (R Z5059 u84 84) u93 93),Z921,Z921⟩,⟨Z1931,(R (R Z5595 u36 36) u100 100),Z1931,Z1931⟩,⟨(R Z2664 u116 116),(R (R Z7390 u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4060 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5190 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2163,Z5802,Z2163,Z2163⟩,⟨Z2884,(R (R Z7680 u104 104) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R Z518 u3 3),(R Z4744 u76 76),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1386,(R (R Z5339 u90 90) u93 93),Z1386,Z1386⟩,⟨(R (R Z2294 u76 76) u100 100),Z6884,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z4905 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R Z5453 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2454,Z7087,Z2454,Z2454⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R (R Z5080 u84 84) u90 90),Z971,Z971⟩,⟨Z1975,(R (R Z5663 u36 36) u100 100),Z1975,Z1975⟩,⟨(R u117 Z2749 117),Z7489,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4199 u93 93),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1193,Z5220,Z1193,Z1193⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨(R u57 Z2945 57),(R Z7751 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4768 u76 76) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1459,(R (R (R Z5362 u36 36) u90 90) u100 100),Z1459,Z1459⟩,⟨(R Z2344 u125 125),Z6900,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z770,(R (R (R Z4940 u36 36) u90 90) u100 100),Z770,Z770⟩,⟨Z1729,Z5491,Z1729,Z1729⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7147 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3826,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z5113 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2021 71),(R (R Z5682 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2812 126),Z7542,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4292 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),(R (R Z5253 u36 36) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2232,(R Z6226 u116 116),Z2232,Z2232⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7806 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1558,(R Z5383 u90 90),Z1558,Z1558⟩,⟨Z2402,Z6955,Z2402,Z2402⟩,Z3355⟩,⟨⟨(R Z807 u76 76),(R Z4966 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1764 u100 100),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2576,Z7211,Z2576,Z2576⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3691,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z877,(R (R Z5001 u36 36) u100 100),Z877,Z877⟩,⟨(R Z1895 u53 53),(R Z5571 u93 93),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2635,Z7287,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R Z5163 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z5759,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2858,(R (R Z7595 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R Z488 u76 76),(R Z4415 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1370,(R Z5325 u90 90),Z1370,Z1370⟩,⟨Z2261,(R Z6554 u28 28),Z2261,Z2261⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z699 u94 94),(R Z4866 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u30 Z1609 30),(R Z5418 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2439,Z7059,Z2439,Z2439⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R Z5063 u84 84),Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),Z5630,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2670,Z7407,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z328 71),Z4091,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5196 u36 36) u90 90) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z5818,Z2173,Z2173⟩,⟨(R (R Z2899 u54 54) u64 64),Z7715,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z538,(R Z4749 u76 76),Z538,Z538⟩,⟨Z1391,(R Z5346 u90 90),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6888,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3211⟩,⟨⟨(R u71 Z733 71),(R Z4915 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),Z5464,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2472,Z7092,Z2472,Z2472⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z980 4),(R (R Z5085 u84 84) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u7 Z1984 7),(R (R Z5667 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2761 117),Z7494,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4256 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1205,(R Z5226 u93 93),Z1205,Z1205⟩,⟨Z2216,Z6054,Z2216,Z2216⟩,⟨(R u121 Z2949 121),(R Z7755 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z599,(R (R Z4784 u76 76) u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5366 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2377 126),Z6906,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3318⟩,⟨⟨Z780,(R Z4944 u90 90),Z780,Z780⟩,⟨(R Z1738 u36 36),(R (R (R Z5509 u36 36) u93 93) u100 100),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2535 121),(R Z7163 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5119 u84 84),Z1082,Z1082⟩,⟨Z2044,(R (R Z5687 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u126 Z2818 126),(R (R Z7559 u104 104) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4314 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5280,Z1235,Z1235⟩,⟨Z2236,(R Z6310 u28 28),Z2236,Z2236⟩,⟨(R u57 Z3021 57),(R Z7813 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,(R (R Z4821 u76 76) u93 93),Z654,Z654⟩,⟨Z1578,(R Z5390 u90 90),Z1578,Z1578⟩,⟨Z2412,Z6988,Z2412,Z2412⟩,Z3373⟩,⟨⟨Z811,(R Z4971 u93 93),Z811,Z811⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5534 u93 93),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7220,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5018,Z909,Z909⟩,⟨(R u117 Z1905 117),(R Z5578 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2656,Z7303,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5173 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z5771,Z2131,Z2131⟩,⟨(R u117 Z2863 117),(R Z7613 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4563,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5330 u90 90) u93 93),Z1375,Z1375⟩,⟨Z2271,(R Z6594 u116 116),Z2271,Z2271⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z704 u94 94),(R Z4871 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1638,(R Z5428 u93 93),Z1638,Z1638⟩,⟨Z2444,Z7071,Z2444,Z2444⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3752,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u3 3),(R Z5071 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1959,(R (R Z5654 u36 36) u100 100),Z1959,Z1959⟩,⟨Z2677,Z7419,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4128 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5205 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,Z5842,Z2183,Z2183⟩,⟨Z2908,Z7729,Z2908,Z2908⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5353 u36 36) u90 90) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2322,Z6892,Z2322,Z2322⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z742 71),(R Z4921 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5474,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2481,(R Z7105 u116 116),Z2481,Z2481⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3787,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u4 Z989 4),(R (R Z5102 u84 84) u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u7 Z1992 7),(R (R Z5672 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7508,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4266 u36 36) u90 90) u100 100),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1212,(R (R Z5235 u36 36) u100 100),Z1212,Z1212⟩,⟨Z2221,(R Z6082 u104 104),Z2221,Z2221⟩,⟨(R u121 Z2956 121),(R Z7763 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,(R (R Z4792 u76 76) u90 90),Z621,Z621⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5373 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2386 126),Z6918,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3328⟩,⟨⟨Z788,(R Z4949 u90 90),Z788,Z788⟩,⟨Z1755,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7188,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3569⟩⟩,⟨⟨⟨Z269,Z3840,Z269,Z269⟩,⟨(R Z1099 u54 54),(R (R (R Z5131 u36 36) u84 84) u100 100),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2055 u36 36),(R (R Z5692 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2834,(R Z7578 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z431 65),Z4366,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5300,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,(R Z6362 u28 28),Z2240,Z2240⟩,⟨(R u57 Z3031 57),Z7820,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z663,(R (R (R Z4839 u36 36) u76 76) u100 100),Z663,Z663⟩,⟨Z1586,(R Z5397 u90 90),Z1586,Z1586⟩,⟨Z2423,(R Z6997 u28 28),Z2423,Z2423⟩,Z3380⟩,⟨⟨(R u65 Z840 65),(R Z4978 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5542 u93 93),Z1805,Z1805⟩,⟨(R Z2608 u116 116),Z7227,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z4993 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u100 100),(R Z5550 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2619,(R Z7254 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨Z1109,(R (R (R Z5137 u36 36) u84 84) u100 100),Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R (R Z5699 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2850,(R Z7588 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z456,(R Z4380 u93 93),Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5316 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2246,(R Z6442 u116 116),Z2246,Z2246⟩,⟨(R u121 Z3046 121),(R (R Z7835 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,(R (R (R Z4844 u36 36) u76 76) u100 100),Z680,Z680⟩,⟨(R Z1600 u93 93),(R Z5405 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2429,Z7040,Z2429,Z2429⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z5036,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R (R Z5591 u36 36) u100 100),Z1924,Z1924⟩,⟨(R Z2661 u116 116),(R Z7358 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4004 u36 36) u76 76) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5182 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5796,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2869,Z7639,Z2869,Z2869⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R Z4739 u36 36) u76 76) u100 100),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1381,(R (R Z5335 u90 90) u93 93),Z1381,Z1381⟩,⟨(R Z2291 u76 76),(R (R Z6682 u104 104) u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u7 Z714 7),(R Z4888 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5447 u36 36) u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2451,(R Z7080 u116 116),Z2451,Z2451⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z5077 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1972 u104 104),(R (R Z5660 u36 36) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2691 u36 36),(R Z7477 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4187 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1183,Z5213,Z1183,Z1183⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R u57 Z2939 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4762 u76 76) u84 84),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u30 Z1450 30),(R (R (R Z5358 u36 36) u90 90) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2334,Z6897,Z2334,Z2334⟩,Z3257⟩,⟨⟨(R u71 Z751 71),(R Z4937 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u128 128),(R Z7133 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5109 u84 84) u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2016 71),(R (R Z5679 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7520 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4275 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1228,(R (R Z5248 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2226,(R Z6150 u104 104),Z2226,Z2226⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7789 u104 104) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4798 u76 76) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1553,(R Z5380 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6942,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3351⟩,⟨⟨Z804,Z4956,Z804,Z804⟩,⟨(R Z1761 u100 100),(R (R (R Z5526 u36 36) u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2560,Z7202,Z2560,Z2560⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R Z4997 u36 36) u100 100),Z859,Z859⟩,⟨Z1876,(R Z5557 u93 93),Z1876,Z1876⟩,⟨Z2630,Z7268,Z2630,Z2630⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨Z1121,(R Z5155 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R (R Z5706 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2854 117),(R (R Z7592 u28 28) u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z473,(R Z4399 u93 93),Z473,Z473⟩,⟨(R Z1364 u28 28),(R Z5320 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z6538 u28 28),Z2254,Z2254⟩,⟨(R u121 Z3056 121),(R (R Z7848 u104 104) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z691,(R Z4862 u76 76),Z691,Z691⟩,⟨Z1604,(R Z5410 u90 90),Z1604,Z1604⟩,⟨Z2435,(R Z7051 u116 116),Z2435,Z2435⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R Z5060 u84 84),Z922,Z922⟩,⟨Z1937,(R (R Z5596 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2665,Z7392,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),(R Z4067 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5193 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z5806,Z2164,Z2164⟩,⟨Z2885,(R Z7693 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z519 u3 3),(R Z4745 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1388,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1388,Z1388⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4907 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5454,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z7088,Z2459,Z2459⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u4 Z973 4),(R (R Z5081 u84 84) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1976 u104 104),(R (R Z5664 u36 36) u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2755 117),Z7490,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4200 u93 93),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1195,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1195,Z1195⟩,⟨Z2200,Z6042,Z2200,Z2200⟩,⟨(R u57 Z2946 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z559,(R (R (R Z4772 u36 36) u76 76) u100 100),Z559,Z559⟩,⟨Z1461,(R Z5363 u90 90),Z1461,Z1461⟩,⟨(R Z2345 u125 125),Z6903,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z771,(R Z4941 u90 90),Z771,Z771⟩,⟨(R Z1734 u36 36),Z5492,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,(R Z7150 u116 116),Z2507,Z2507⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3827,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5114 u84 84) u93 93),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R (R Z5684 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2813 126),Z7543,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4295 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,(R (R Z5255 u36 36) u100 100),Z1232,Z1232⟩,⟨Z2233,(R Z6254 u28 28),Z2233,Z2233⟩,⟨Z3018,(R Z7808 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4815 u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1564,(R Z5385 u90 90),Z1564,Z1564⟩,⟨Z2404,Z6956,Z2404,Z2404⟩,Z3357⟩,⟨⟨Z808,(R (R (R Z4967 u36 36) u93 93) u100 100),Z808,Z808⟩,⟨Z1765,(R (R (R Z5531 u36 36) u93 93) u100 100),Z1765,Z1765⟩,⟨(R (R Z2581 u54 54) u58 58),Z7216,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,Z5014,Z879,Z879⟩,⟨(R Z1897 u53 53),(R Z5572 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2651,(R Z7288 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z5165 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z5760,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,(R Z7596 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4419 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1372,(R (R Z5327 u90 90) u93 93),Z1372,Z1372⟩,⟨(R Z2264 u36 36),(R Z6558 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z701 u94 94),(R Z4867 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1614,(R (R (R Z5419 u36 36) u93 93) u100 100),Z1614,Z1614⟩,⟨Z2440,Z7064,Z2440,Z2440⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z938 u3 3),(R Z5064 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1955,Z5631,Z1955,Z1955⟩,⟨Z2671,(R Z7409 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z329 71),Z4099,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5197 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,Z5827,Z2175,Z2175⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7723 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4750 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,(R Z5349 u90 90),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),Z6889,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3230⟩,⟨⟨(R u71 Z736 71),(R Z4916 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7096,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z982 4),(R (R Z5086 u84 84) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u7 Z1986 7),(R (R Z5669 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2764 117),Z7497,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4259 u90 90) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1207,(R Z5227 u93 93),Z1207,Z1207⟩,⟨Z2217,(R Z6062 u28 28),Z2217,Z2217⟩,⟨(R u121 Z2951 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z609,(R (R (R Z4785 u76 76) u90 90) u93 93),Z609,Z609⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5368 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2380 126),Z6909,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3319⟩,⟨⟨Z782,(R Z4945 u90 90),Z782,Z782⟩,⟨Z1743,(R Z5512 u93 93),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7167,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R u30 Z1084 30),(R Z5121 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2052 u36 36),(R (R Z5688 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2825,Z7561,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R Z4315 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5287,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z6318,Z2237,Z2237⟩,⟨(R u57 Z3022 57),(R Z7815 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z4826 u36 36) u76 76) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1579,(R Z5392 u90 90),Z1579,Z1579⟩,⟨Z2413,(R Z6993 u28 28),Z2413,Z2413⟩,Z3375⟩,⟨⟨(R u1 Z814 1),(R Z4972 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5535 u93 93),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2596,(R Z7222 u104 104),Z2596,Z2596⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5019,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1908,(R Z5579 u93 93),Z1908,Z1908⟩,⟨Z2657,Z7308,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5176 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5772,Z2136,Z2136⟩,⟨(R u117 Z2864 117),(R (R Z7625 u104 104) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z493,(R Z4734 u76 76),Z493,Z493⟩,⟨Z1376,(R (R Z5331 u90 90) u93 93),Z1376,Z1376⟩,⟨Z2274,(R Z6610 u104 104),Z2274,Z2274⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z705,(R Z4875 u76 76),Z705,Z705⟩,⟨Z1640,(R Z5429 u93 93),Z1640,Z1640⟩,⟨Z2446,(R Z7072 u28 28),Z2446,Z2446⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3753,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z943 u3 3),(R Z5072 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1960,(R (R Z5655 u36 36) u100 100),Z1960,Z1960⟩,⟨Z2679,(R Z7421 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z333 71),(R Z4131 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R Z5206 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z5844,Z2185,Z2185⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7737 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z545,(R (R Z4755 u76 76) u84 84),Z545,Z545⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5354 u36 36) u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2323,Z6893,Z2323,Z2323⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z745 71),(R Z4923 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5475,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,Z7120,Z2484,Z2484⟩,Z3506⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u36 36),Z3789,(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R u4 (R Z163 u3 3) 4) u36 36)⟩,⟨(R Z992 u28 28),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1993 7),(R (R Z5673 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7512 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z387,(R (R (R Z4267 u36 36) u90 90) u100 100),Z387,Z387⟩,⟨Z1217,Z5241,Z1217,Z1217⟩,⟨Z2222,Z6090,Z2222,Z2222⟩,⟨(R u121 Z2957 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z623,(R (R Z4793 u76 76) u90 90),Z623,Z623⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5375 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2388 126),Z6923,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3333⟩,⟨⟨Z794,(R Z4950 u90 90),Z794,Z794⟩,⟨Z1757,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z7189,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩⟩,⟨⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1103,(R (R (R Z5132 u36 36) u84 84) u100 100),Z1103,Z1103⟩,⟨(R Z2056 u36 36),(R (R Z5693 u36 36) u100 100),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2843,Z7579,Z2843,Z2843⟩⟩,⟨⟨Z436,(R Z4371 u93 93),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R Z6382 u104 104),Z2241,Z2241⟩,⟨(R u57 Z3032 57),(R (R Z7825 u104 104) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4840 u36 36) u76 76) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1588,(R Z5398 u90 90),Z1588,Z1588⟩,⟨Z2425,(R (R Z6999 u28 28) u116 116),Z2425,Z2425⟩,Z3382⟩,⟨⟨(R u65 Z843 65),(R (R Z4979 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5543 u93 93),Z1808,Z1808⟩,⟨(R Z2610 u116 116),Z7241,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34066 ok34066)
