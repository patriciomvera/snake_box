import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24350 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8265096218100487585864) (lf 286725) (lf 286725)) (lf 15503646887) (lf 990904631520952460) (lf 3326235)) (node (node (lf 10805715085) (lf 128658163056740) (lf 10805715085) (lf 10805715085)) (lf 12953460911) (lf 16577716423) (lf 1080973870792310856)) (node (node (lf 2214797321) (lf 81373255860236) (lf 2214797321) (lf 2214797321)) (lf 7084410014100092207262) (lf 1153045214564843680) (lf 126454038577176)) (node (node (lf 12819095703) (lf 122058944790596) (lf 12819095703) (lf 12819095703)) (lf 15503843527) (lf 131407411994799) (lf 109963242962996))) (node (node (node (lf 188423) (lf 1117021363871088712) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 16040714439) (lf 3359031)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 12148170915) (lf 8120967241) (lf 8264843990133075312664)) (node (node (lf 102814874558611) (lf 91269397528596) (lf 102814874558611) (lf 102814874558611)) (lf 140750441922720) (lf 15369781412) (lf 109961632350236)) (node (lf 88521223381137) (lf 663625) (lf 140753663541424) (lf 9150666023434607001652))) (node (node (node (lf 614411) (lf 125358016593996) (lf 614411) (lf 614411)) (lf 97318390292645) (lf 132506252353741) (lf 3490145)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 99517749035156) (lf 15101305051) (lf 12483493912)) (node (node (lf 18143888187405) (lf 90170691190816) (lf 18143888187405) (lf 18143888187405)) (lf 55530505183301) (lf 1071983720075411622) (lf 1053968767111708700)) (node (lf 1335331) (lf 120410416455883) (lf 2023607) (lf 14228602964))) (node (node (node (lf 1695889) (lf 123159530176596) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 14295916691) (lf 3219847)) (node (node (lf 10671562903) (lf 1212436) (lf 10671562903) (lf 10671562903)) (lf 105015911276715) (lf 15101321375) (lf 1053958871238475800)) (node (node (lf 990879889489084556) (lf 122056931524646) (lf 990879889489084556) (lf 990879889489084556)) (lf 1026937276964839618) (lf 131407411962027) (lf 116559775957036)) (node (lf 12148056227) (lf 42336231399437) (lf 3318163) (lf 1117024661466447984)))) (node (node (node (node (lf 548899) (lf 1117012567778066504) (lf 548899) (lf 548899)) (lf 11879637157) (lf 5302214727) (lf 3227943)) (node (node (lf 11879456905) (lf 15436824678) (lf 11879456905) (lf 11879456905)) (lf 11879686289) (lf 135254830104774) (lf 14228185172)) (node (node (lf 88520954912905) (lf 84671790792716) (lf 88520954912905) (lf 88520954912905)) (lf 864796144030826654) (lf 15369789635) (lf 136349643374616)) (node (node (lf 1318945) (lf 114362765934666) (lf 1318945) (lf 1318945)) (lf 40136939708425) (lf 1080995317913600174) (lf 116560312827956))) (node (node (node (lf 1237127) (lf 136352864600136) (lf 1237127) (lf 1237127)) (lf 102816082649251) (lf 62127843418185) (lf 3547567)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 122610379350219) (lf 85772107743256)) (node (node (lf 120407194820755) (lf 114359142055956) (lf 120407194820755) (lf 120407194820755)) (lf 13356277955) (lf 7449927751) (lf 9150539909450900865052)) (node (lf 123705863938193) (lf 110514274869385) (lf 2023651) (lf 8412634131997808754742))) (node (node (node (lf 112710479126669) (lf 1117021364139524172) (lf 112710479126669) (lf 112710479126669)) (lf 96768634470564) (lf 123709085524113) (lf 3506533)) (node (node (lf 117110136316053) (lf 16644915320) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 15101305045) (lf 7822320290746845429784)) (node (node (lf 88521223397525) (lf 104464342564896) (lf 88521223397525) (lf 88521223397525)) (lf 117111478853827) (lf 7584145509) (lf 1117021360918298652)) (node (lf 11476967587) (lf 129207314784459) (lf 2040054) (lf 15033909344))) (node (node (node (lf 1433759) (lf 125358553464916) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 14698569923) (lf 954846692946640920)) (node (node (lf 12282159251) (lf 1654858) (lf 12282159251) (lf 12282159251)) (lf 104466155454634) (lf 6510338081) (lf 14630977560)) (node (node (lf 2214846487) (lf 107763951239216) (lf 2214846487) (lf 2214846487)) (lf 98531217785703672605851654) (lf 130857656139946) (lf 9150593961442522431532)) (node (lf 125906229436579) (lf 114912724082885) (lf 3227913) (lf 116561118134336)))) (node (node (node (node (lf 1335443) (lf 123158724870216) (lf 1335443) (lf 1335443)) (lf 96768164659336) (lf 14027448523) (lf 3244337)) (node (node (lf 14027202705) (lf 16644784248) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 135254830006422) (lf 15301927012)) (node (node (lf 84122707067016) (lf 104463000387596) (lf 84122707067016) (lf 84122707067016)) (lf 175926223028256) (lf 15504007331) (lf 98966515908636)) (node (node (lf 35736342700049) (lf 7674737355146901635140) (lf 35736342700049) (lf 35736342700049)) (lf 598087) (lf 7584211025) (lf 8486529193584326639668))) (node (node (node (lf 9740205138888510980100) (lf 1117012568046501964) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 837765199746654370) (lf 123709085573325) (lf 3342663)) (node (node (lf 29139004497941) (lf 9150621013826612281444) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 122610245066907) (lf 981883685014241304)) (node (node (lf 981871590655615122) (lf 7674755343157132083220) (lf 981871590655615122) (lf 981871590655615122)) (lf 13624729795) (lf 131407143526567) (lf 8412724189696705167388)) (node (lf 123708011454617) (lf 936859236700815496) (lf 1859763) (lf 125356540198966))) (node (node (node (lf 112160656195725) (lf 136353133035596) (lf 112160656195725) (lf 112160656195725)) (lf 96768634421388) (lf 8265082710607389065360) (lf 3342697)) (node (node (lf 954862087250813074) (lf 84671790792716) (lf 954862087250813074) (lf 954862087250813074)) (lf 105015642742935) (lf 14832803997) (lf 9150485864056349065240)) (node (node (lf 121506572230805) (lf 114359947362336) (lf 121506572230805) (lf 121506572230805)) (lf 125908377182403) (lf 7584145481) (lf 136349911810076)) (node (lf 12013854883) (lf 129207314768067) (lf 17249018097) (lf 1117018064396681316))) (node (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 117112149942421) (lf 1080947482513244184)) (node (node (lf 18143619768341) (lf 82472499068936) (lf 18143619768341) (lf 18143619768341)) (lf 1564735) (lf 123710025113761) (lf 9150593950447406153752)) (node (node (lf 4228112407) (lf 130853695766576) (lf 4228112407) (lf 4228112407)) (lf 113812943986883) (lf 13503521126143398363182) (lf 9150620983040286703660)) (node (lf 1026919682631049378) (lf 112713566560397) (lf 3244303) (lf 9150611986836148224064)))) (node (node (node (node (lf 872488965) (lf 125357748158536) (lf 872488965) (lf 872488965)) (lf 11812520072) (lf 13893198023) (lf 3424565)) (node (node (lf 1812111379) (lf 9150612004428334268512) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 6510256153) (lf 1917063)) (node (node (lf 10404098780955983101962) (lf 82473304375316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 141300197744801) (lf 1876069) (lf 8412580074508629049372)) (node (lf 123705863954589) (lf 44535120437257) (lf 141303419363505) (lf 8855473082258443518004))) (node (node (node (lf 13490135177) (lf 123158993305676) (lf 13490135177) (lf 13490135177)) (lf 1053944579064422562) (lf 132506252353743) (lf 3424597)) (node (node (lf 86321931657363) (lf 131956697071716) (lf 86321931657363) (lf 86321931657363)) (lf 169328347742228) (lf 999920078253867162) (lf 98966247473176)) (node (node (lf 1286173) (lf 130851950936086) (lf 1286173) (lf 1286173)) (lf 15235375299) (lf 131407143297191) (lf 1053967667600064540)) (node (lf 8265006124671624773784) (lf 114362699776136) (lf 2040055) (lf 119860190724168))) (node (node (node (lf 81605370723245044590002182) (lf 8486511196778003169364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 4228243495) (lf 8855446076609772716176) (lf 3482023)) (node (node (lf 87421443301523) (lf 104463000387596) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220161174) (lf 15101321435) (lf 9150503878454858579992)) (node (node (lf 121506840682637) (lf 96768163708966) (lf 121506840682637) (lf 121506840682637)) (lf 125908377247941) (lf 8121000009) (lf 9150485875051465343020)) (node (lf 8338730055520019054755) (lf 1053962173263995074) (lf 17248952513) (lf 1117019163908309094))) (node (node (node (lf 2214731785) (lf 131955623329876) (lf 2214731785) (lf 2214731785)) (lf 11216124826914795126800) (lf 117112082825364) (lf 136351925198968)) (node (node (lf 2214797335) (lf 114358336749576) (lf 2214797335) (lf 2214797335)) (lf 106115691372719) (lf 1153045214564942032) (lf 9150611964845915668504)) (node (node (lf 14966595743) (lf 130854635290686) (lf 14966595743) (lf 14966595743)) (lf 127007486189767) (lf 132507192090799) (lf 131952938975276)) (node (lf 12282290339) (lf 121509793800333) (lf 3227927) (lf 9150666030031676768320))))) (node (node (node (node (node (lf 548869) (lf 1053958874459701320) (lf 548869) (lf 548869)) (lf 127005875298467) (lf 990906280989720716) (lf 3440925)) (node (node (lf 11879456909) (lf 1117018066544164964) (lf 11879456909) (lf 11879456909)) (lf 16174686383) (lf 14966907031) (lf 1117002667811340360)) (node (node (lf 88520954929301) (lf 7231790286609372577804) (lf 88520954929301) (lf 88520954929301)) (lf 864796144299327662) (lf 1153045214430625952) (lf 1117021360649863192)) (node (node (lf 14966579351) (lf 114362497499206) (lf 14966579351) (lf 14966579351)) (lf 8486430125394151096454) (lf 1080995317913796814) (lf 8412670159695316156468))) (node (node (node (lf 319495) (lf 15705112648) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 16040845519) (lf 3350935)) (node (node (lf 10403111059) (lf 1117021365481701472) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 6510157849) (lf 8412417942723020161048)) (node (node (lf 120407060603027) (lf 96766955749396) (lf 120407060603027) (lf 120407060603027)) (lf 1153027620231053472) (lf 125909249589412) (lf 8486421093999130017820)) (node (lf 106113677893785) (lf 5436416009) (lf 132507124760752) (lf 131953475846196))) (node (node (node (lf 42334217805837) (lf 8855473095452583051340) (lf 42334217805837) (lf 42334217805837)) (lf 97318390292621) (lf 123709085556881) (lf 3514795)) (node (node (lf 117110136283283) (lf 136354877866086) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 14832853205) (lf 8412580072309605793816)) (node (node (lf 1279039888305635348) (lf 91270202834976) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 55531042054213) (lf 1108012517094375590) (lf 8855473069064303984668)) (node (lf 2617548835) (lf 129206509478091) (lf 2039929) (lf 123159933567072))) (node (node (node (lf 1302663) (lf 8486529211176512684116) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 1794259) (lf 3416479)) (node (node (lf 12282175639) (lf 1310752) (lf 12282175639) (lf 12282175639)) (lf 105015911276699) (lf 14967070927) (lf 8855392002071987912728)) (node (node (lf 990878240020267148) (lf 130853024677926) (lf 990878240020267148) (lf 990878240020267148)) (lf 1026937276964864197) (lf 131407411765419) (lf 128657491591212)) (node (lf 15369281699) (lf 44535388872717) (lf 3350935) (lf 16107651184)))) (node (node (node (node (lf 1204359) (lf 14631370824) (lf 1204359) (lf 1204359)) (lf 11208532105) (lf 7449731147) (lf 3309863)) (node (node (lf 14026940553) (lf 136355147104376) (lf 14026940553) (lf 14026940553)) (lf 16174686381) (lf 122059885166742) (lf 15033491552)) (node (node (lf 720660063086346376) (lf 87970325725196) (lf 720660063086346376) (lf 720660063086346376)) (lf 860289795624386718) (lf 15369789603) (lf 8412526031313100505116)) (node (node (lf 35736342732825) (lf 122059347443786) (lf 35736342732825) (lf 35736342732825)) (lf 5436416071) (lf 1080995317645164718) (lf 1117012566435889204))) (node (node (node (lf 1368199) (lf 9150539935839179931724) (lf 1368199) (lf 1368199)) (lf 129204361715875) (lf 62128917192781) (lf 3162439)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 12550824099) (lf 122610379350171) (lf 7822194189957278826520)) (node (node (lf 120409073901723) (lf 122055723565076) (lf 120409073901723) (lf 120409073901723)) (lf 13624713411) (lf 7449927719) (lf 116558702215196)) (node (lf 123708011454621) (lf 114912455614601) (lf 2023635) (lf 116560447045686))) (node (node (node (lf 112711552868493) (lf 15705145420) (lf 112711552868493) (lf 112711552868493)) (lf 792728653582860428) (lf 132505178546321) (lf 3539301)) (node (node (lf 117110136348821) (lf 136355548954736) (lf 117110136348821) (lf 117110136348821)) (lf 170428463505446) (lf 15101305037) (lf 981894680130682904)) (node (node (lf 88521223397517) (lf 107762877497376) (lf 88521223397517) (lf 88521223397517)) (lf 125907571876035) (lf 8121016421) (lf 15704752156)) (node (lf 12013838499) (lf 120410416439491) (lf 2097401) (lf 1035953271103864932))) (node (node (node (lf 1695903) (lf 1053968770869805140) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 14698569875) (lf 1008889888475185176)) (node (node (lf 12282224791) (lf 1704016) (lf 12282224791) (lf 12282224791)) (lf 104466155454618) (lf 1585320401457250336) (lf 8412724187497681911832)) (node (node (lf 2080595991) (lf 108863462883376) (lf 2080595991) (lf 2080595991)) (lf 12027736542807803314182) (lf 130857655943338) (lf 123156845821996)) (node (lf 12148121765) (lf 121510062301387) (lf 3326217) (lf 8412724209487914467392)))) (node (node (node (node (lf 1597587) (lf 8486529204579442917448) (lf 1597587) (lf 1597587)) (lf 11812520100) (lf 14027448519) (lf 3309873)) (node (node (lf 7674638256168252833928) (lf 8486529217773582450784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 1108007568218308758) (lf 1080990363466727526)) (node (node (lf 87971199107208) (lf 107761535320076) (lf 87971199107208) (lf 87971199107208)) (lf 175926222913568) (lf 15772442819) (lf 8412535038512355262492)) (node (lf 53330676293657) (lf 4899528713) (lf 7584210993) (lf 8855464075059188760628))) (node (node (node (lf 9740205143287027277830) (lf 8412724216084984234060) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1053937981860438178) (lf 132505178595533) (lf 3342667)) (node (node (lf 46731190542357) (lf 126459138850916) (lf 46731190542357) (lf 46731190542357)) (lf 20669964324) (lf 122610245001371) (lf 8412526029114077249560)) (node (node (lf 981886983952629915) (lf 87970996813846) (lf 981886983952629915) (lf 981886983952629915)) (lf 14161600707) (lf 127008828350631) (lf 9150593952646429409308)) (node (lf 123708011454609) (lf 936859236700815496) (lf 1728691) (lf 1008911882130292800))) (node (node (node (lf 112161729937549) (lf 1117012568583372884) (lf 112161729937549) (lf 112161729937549)) (lf 3288719399) (lf 8855378520966094717072) (lf 3211631)) (node (node (lf 954862087519248530) (lf 87970325725196) (lf 954862087519248530) (lf 954862087519248530)) (lf 135802505322663) (lf 14832738461) (lf 109961363914776)) (node (node (lf 121506572230797) (lf 122056528871456) (lf 121506572230797) (lf 121506572230797)) (lf 117111747322053) (lf 8121016393) (lf 8412535047308448284716)) (node (lf 15235080355) (lf 981897982156300482) (lf 17249018081) (lf 15302344804))) (node (node (node (lf 1140957193) (lf 1080992567657365588) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 121510330671253) (lf 1116976279532273688)) (node (node (lf 13745439023113) (lf 87970057289736) (lf 13745439023113) (lf 13745439023113)) (lf 106115691405495) (lf 141302345490593) (lf 123155503644696)) (node (node (lf 10805829787) (lf 108864402407486) (lf 10805829787) (lf 10805829787)) (lf 13490512067) (lf 1648379043718479918) (lf 126455380754476)) (node (lf 1368103) (lf 121510062301381) (lf 3293455) (lf 125357211287616)))) (node (node (node (node (lf 4630585349) (lf 8855473093253559795784) (lf 4630585349) (lf 4630585349)) (lf 11812503688) (lf 14966972619) (lf 3473717)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320592) (lf 8120868937) (lf 1117024658043895920)) (node (node (lf 1270031589404983306) (lf 84672327663636) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 141300197630113) (lf 195719848296484) (lf 9150449837458353291292)) (node (lf 106113677910169) (lf 598085) (lf 132507191877809) (lf 9150620987438333214772))) (node (node (node (lf 900803498022609030) (lf 8486529206778466173004) (lf 900803498022609030) (lf 900803498022609030)) (lf 1417261) (lf 123709085556937) (lf 3490133)) (node (node (lf 99516071190675) (lf 136354743648356) (lf 99516071190675) (lf 99516071190675)) (lf 99517816152213) (lf 999920078253801626) (lf 9150404799263056248856)) (node (node (lf 18143888236565) (lf 87971265249306) (lf 18143888236565) (lf 18143888236565)) (lf 8338874188302428700867) (lf 135805189808295) (lf 8855464061865049227292)) (node (lf 8265006124671624773776) (lf 1663051) (lf 16712130743) (lf 1026930678686318664))) (node (node (node (lf 1187975) (lf 1053965472334872660) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 1745107) (lf 3252619)) (node (node (lf 100615582834835) (lf 108861046964236) (lf 100615582834835) (lf 100615582834835)) (lf 1107986125593821334) (lf 123710025195727) (lf 8265096191712208519192)) (node (node (lf 121506572181645) (lf 104464745218086) (lf 121506572181645) (lf 121506572181645)) (lf 954875284611965122) (lf 8121098313) (lf 109962706092076)) (node (lf 1351717) (lf 1053962173398212802) (lf 17248821441) (lf 15436562534))) (node (node (node (lf 3288473609) (lf 136353669906516) (lf 3288473609) (lf 3288473609)) (lf 11879702701) (lf 990909030104334484) (lf 954873081225707592)) (node (node (lf 1677910025) (lf 7674728314962298044424) (lf 1677910025) (lf 1677910025)) (lf 106115691372703) (lf 1013431976714698912) (lf 125354526933016)) (node (node (lf 10671579287) (lf 108864805060676) (lf 10671579287) (lf 10671579287)) (lf 15503794375) (lf 132507192058063) (lf 136350985551916)) (node (lf 15503515811) (lf 990906280989769924) (lf 3195163) (lf 136352327729216))))) (node (node (node (node (node (lf 286731) (lf 9150539933640156676168) (lf 286731) (lf 286731)) (lf 127005875364007) (lf 6376005711) (lf 3490077)) (node (node (lf 14026940557) (lf 15302606948) (lf 14026940557) (lf 14026940557)) (lf 132504104607919) (lf 16577716375) (lf 13422878792)) (node (node (lf 84122774184073) (lf 7453151215494289850380) (lf 84122774184073) (lf 84122774184073)) (lf 864796144299327646) (lf 15504023779) (lf 9150666008041444212760)) (node (node (lf 14966841503) (lf 122059079008326) (lf 14966841503) (lf 14966841503)) (lf 1646665) (lf 1080995317913796782) (lf 8855392017465150701620))) (node (node (node (lf 581639) (lf 9150666034429723279432) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 1712209) (lf 3408193)) (node (node (lf 12013723795) (lf 15705309280) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 8120967193) (lf 8855139800492854706200)) (node (node (lf 120409073885339) (lf 104463537258516) (lf 120409073885339) (lf 120409073885339)) (lf 140750441808032) (lf 15369535652) (lf 8412670146501176623132)) (node (lf 123705863938201) (lf 598025) (lf 1153054011731607728) (lf 136351522422836))) (node (node (node (lf 81000833945388945089052676) (lf 9150621000632472748108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 95119232770189) (lf 132505178579089) (lf 3424613)) (node (node (lf 99516339658901) (lf 1117024664687673456) (lf 99516339658901) (lf 99516339658901)) (lf 12148048020) (lf 14832853197) (lf 9150449835259330035736)) (node (node (lf 1279038238836817932) (lf 93469226123296) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 55531042086981) (lf 1108016365720617126) (lf 9150620974244193681436)) (node (lf 2886000675) (lf 120410282221763) (lf 17181909238) (lf 15705260218))) (node (node (node (lf 1433735) (lf 8855464092651374805076) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 1728707) (lf 3383707)) (node (node (lf 100615985488019) (lf 1359910) (lf 100615985488019) (lf 100615985488019)) (lf 105015911211163) (lf 14967070879) (lf 9150539907251877609496)) (node (node (lf 990879889489035404) (lf 122057199960106) (lf 990879889489035404) (lf 990879889489035404)) (lf 1630279) (lf 129207851638955) (lf 14631141420)) (node (lf 99517413499043) (lf 1495237412451287052) (lf 3449251) (lf 16644522104)))) (node (node (node (node (lf 1335431) (lf 1053965471529566280) (lf 1335431) (lf 1335431)) (lf 11879637129) (lf 6375989319) (lf 3440941)) (node (node (lf 11879587985) (lf 1917146) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 135254830104726) (lf 1035953267681312868)) (node (node (lf 720660063086346376) (lf 7231862344203410636812) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356162593) (lf 15772475619) (lf 8855247889082935050268)) (node (node (lf 53328528777241) (lf 130855843250256) (lf 53328528777241) (lf 53328528777241)) (lf 5436416071) (lf 1076488969238724782) (lf 14631206964))) (node (node (node (lf 1630343) (lf 116561923440716) (lf 1630343) (lf 1630343)) (lf 129205167055019) (lf 62128917192777) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 1053968771943546980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 121510733439179) (lf 8264916047727113371672)) (node (node (lf 120409073868947) (lf 7453367392674450538516) (lf 120409073868947) (lf 120409073868947)) (lf 14161584323) (lf 6912794663) (lf 1117012564825276444)) (node (lf 106113677861009) (lf 114912455598217) (lf 2023603) (lf 9150593966940080570422))) (node (node (node (lf 112711552966797) (lf 9150666036628746534988) (lf 112711552966797) (lf 112711552966797)) (lf 96768634470540) (lf 132506252353681) (lf 3178857)) (node (node (lf 810733705035423890) (lf 108860778528776) (lf 810733705035423890) (lf 810733705035423890)) (lf 170427993604118) (lf 15101304989) (lf 8265042148516679974936)) (node (node (lf 121506840682651) (lf 108862389141536) (lf 121506840682651) (lf 121506840682651)) (lf 117111747289283) (lf 6913040457) (lf 9150666010240467468316)) (node (lf 15235063971) (lf 129206509461699) (lf 2105565) (lf 128658162794596))) (node (node (node (lf 1695919) (lf 8855473099850629562452) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 1744981) (lf 1026904286984699928)) (node (node (lf 6715326495144419672198) (lf 1818718) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466155389082) (lf 123710025212113) (lf 8486511163792654336024)) (node (node (lf 4228112411) (lf 114361021104176) (lf 4228112411) (lf 4228112411)) (lf 12027736546106405347334) (lf 129207784521898) (lf 9150611975841031946284)) (node (lf 15369347237) (lf 114912724082829) (lf 3260685) (lf 9150593972437638709312)))) (node (node (node (node (lf 1597603) (lf 8855464086054305038408) (lf 1597603) (lf 1597603)) (lf 96768164659336) (lf 14966989007) (lf 3375413)) (node (node (lf 1204243) (lf 1053967672163467360) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 6510256201) (lf 15436144742)) (node (node (lf 87971199090824) (lf 111060070252556) (lf 87971199090824) (lf 87971199090824)) (lf 106115691323553) (lf 15772442787) (lf 1053942378832248860)) (node (lf 88521357631641) (lf 4899528713) (lf 7583965233) (lf 9150611980239078457396))) (node (node (node (lf 10268844169) (lf 1053965471798001740) (lf 10268844169) (lf 10268844169)) (lf 1053944579064430763) (lf 123709085573321) (lf 3440973)) (node (node (lf 46732801155093) (lf 15705342052) (lf 46732801155093) (lf 46732801155093)) (lf 20669964308) (lf 120410684874907) (lf 8855247886883911794712)) (node (node (lf 981886983818403986) (lf 104463671476246) (lf 981886983818403986) (lf 981886983818403986)) (lf 15235342531) (lf 135805726941383) (lf 123155772080156)) (node (lf 7084274890716363292816) (lf 110514207752328) (lf 135255098540210) (lf 1080969476168351808))) (node (node (node (lf 918828892453732493) (lf 14631469140) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228259887) (lf 8855446076609906966672) (lf 3244399)) (node (node (lf 954862087519273109) (lf 90169349013516) (lf 954862087519273109) (lf 954862087519273109)) (lf 855784546461073558) (lf 8265136760400524181660) (lf 7822338305145354944536)) (node (node (lf 88521223348365) (lf 130852622024736) (lf 88521223348365) (lf 88521223348365)) (lf 125907840344261) (lf 8121098341) (lf 12483657772)) (node (lf 12013887651) (lf 1053955576194228418) (lf 17249018049) (lf 128658297012326))) (node (node (node (lf 2214731789) (lf 15705210964) (lf 2214731789) (lf 2214731789)) (lf 62126769446957) (lf 120960574963908) (lf 10201653272)) (node (node (lf 1677910037) (lf 107761266884616) (lf 1677910037) (lf 1677910037)) (lf 106115691405487) (lf 123709890896033) (lf 8486529178191163850776)) (node (node (lf 10805829783) (lf 111063425695806) (lf 10805829783) (lf 10805829783)) (lf 127007083520195) (lf 132507192090855) (lf 15704883244)) (node (lf 10847144907794593103878) (lf 114912724033677) (lf 3326223) (lf 126456722931776)))) (node (node (node (node (lf 2483134469) (lf 9150620998433449492552) (lf 2483134469) (lf 2483134469)) (lf 1400875) (lf 16040714443) (lf 3506485)) (node (node (lf 10403094675) (lf 1053968771675111520) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 5704851481) (lf 16644104312)) (node (node (lf 102815008792731) (lf 87970862596116) (lf 102815008792731) (lf 102815008792731)) (lf 106115624206496) (lf 125909316706469) (lf 105563585773596)) (node (lf 123705863954585) (lf 4899512329) (lf 141303419117745) (lf 126455917625396))) (node (node (node (lf 106507) (lf 8855464088253328293964) (lf 106507) (lf 106507)) (lf 1351104630041640972) (lf 132505178579145) (lf 3539285)) (node (node (lf 117108257235091) (lf 15705358438) (lf 117108257235091) (lf 117108257235091)) (lf 12148162724) (lf 990912328639266970) (lf 119859250921496)) (node (node (lf 18143888236557) (lf 91269800181786) (lf 18143888236557) (lf 18143888236557)) (lf 1613893) (lf 1108016365720846534) (lf 9150611967044938924060)) (node (lf 8265006124671624741008) (lf 12175202411205714526218) (lf 2023655) (lf 1117002671233892424))) (node (node (node (lf 1302673) (lf 8855446078252865290324) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 14698586323) (lf 3449251)) (node (node (lf 10268893331) (lf 114358605185036) (lf 10268893331) (lf 10268893331)) (lf 1107989974220062870) (lf 123710025195679) (lf 8412670144302153367576)) (node (node (lf 720662262378037388) (lf 107763280150566) (lf 720662262378037388) (lf 720662262378037388)) (lf 1026932878649893058) (lf 1621357445350457416) (lf 8265096202707324796972)) (node (lf 55528894341157) (lf 44535388921925) (lf 1157561459784024256) (lf 136355146842232))) (node (node (node (lf 3288604689) (lf 15034171488) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 120960574849172) (lf 1035937874518523976)) (node (node (lf 18143619751945) (lf 7674737322161552801800) (lf 18143619751945) (lf 18143619751945)) (lf 105015911309487) (lf 1153045214564941984) (lf 1053968766843273240)) (node (node (lf 12819095707) (lf 111063828348996) (lf 12819095707) (lf 12819095707)) (lf 13893165251) (lf 132507192058031) (lf 8412535051706494795828)) (node (lf 12282355879) (lf 936861435992506508) (lf 3244315) (lf 9150503904843137646664))))) (node (node (node (node (node (lf 548875) (lf 116561655005256) (lf 548875) (lf 548875)) (lf 8486322024707295297670) (lf 7449747535) (lf 3162407)) (node (node (lf 10805715081) (lf 128658297274470) (lf 10805715081) (lf 10805715081)) (lf 12953460909) (lf 16577519767) (lf 1117004866834595916)) (node (node (lf 88520954929289) (lf 7674512144379207122956) (lf 88520954929289) (lf 88520954929289)) (lf 864796144299262110) (lf 15772459235) (lf 131951596797976)) (node (node (lf 8191210140627843104918) (lf 130855172161606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4899528773) (lf 8855513644349823500462) (lf 9150539922645040398388))) (node (node (node (lf 1122439) (lf 131954818023496) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 53331750395977) (lf 3440961)) (node (node (lf 14161207443) (lf 9150666047623862812768) (lf 14161207443) (lf 14161207443)) (lf 12282388643) (lf 8120770585) (lf 9150287705672744402968)) (node (node (lf 102815008776339) (lf 108861583835156) (lf 102815008776339) (lf 102815008776339)) (lf 4765294659) (lf 1892455) (lf 8855392004271011168284)) (node (lf 106113677893777) (lf 114912455614661) (lf 140753663295664) (lf 9150449851752004452406))) (node (node (node (lf 95118293082253) (lf 126457528238156) (lf 95118293082253) (lf 95118293082253)) (lf 97318390243469) (lf 132506252353737) (lf 3457381)) (node (node (lf 117108525703317) (lf 16108044400) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 14832853149) (lf 105563317338136)) (node (node (lf 1279039888305586188) (lf 96767761055776) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 112713432342723) (lf 9076870067985174806694) (lf 126454307012636)) (node (lf 11208532131) (lf 129206375243971) (lf 17181909238) (lf 1786042))) (node (node (node (lf 1695879) (lf 9150611997831264501844) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 1728659) (lf 900803497418096664)) (node (node (lf 10671546515) (lf 1605700) (lf 10671546515) (lf 10671546515)) (lf 102816351084699) (lf 1008928926708908190) (lf 116558433779736)) (node (node (lf 1302559) (lf 104465416306736) (lf 1302559) (lf 1302559)) (lf 12027628456416746422278) (lf 130857656139978) (lf 1053965469650518060)) (node (lf 125905692565667) (lf 1495239061920055308) (lf 3178761) (lf 1053954475876253760)))) (node (node (node (node (lf 1597575) (lf 9150593976835685220424) (lf 1597575) (lf 1597575)) (lf 11879620745) (lf 7449731143) (lf 3178801)) (node (node (lf 14027071633) (lf 16107913328) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 135254024700054) (lf 1080989263955099748)) (node (node (lf 87971199107220) (lf 7674584201973245181964) (lf 87971199107220) (lf 87971199107220)) (lf 175926223028272) (lf 15504007363) (lf 9150395794262824747036)) (node (node (lf 53330676293661) (lf 130856782774366) (lf 53330676293661) (lf 53330676293661)) (lf 44535120453641) (lf 1974385) (lf 123157382692916))) (node (node (node (lf 1122313) (lf 1026940575498928204) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 114912858317001) (lf 3293511)) (node (node (lf 1220629) (lf 8855473108646722584676) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 121510733373595) (lf 9150359763266782461976)) (node (node (lf 837756402579759250) (lf 7674728321559367811092) (lf 837756402579759250) (lf 837756402579759250)) (lf 15235326147) (lf 61029808136231) (lf 14631010332)) (node (lf 123705863905425) (lf 114362699792580) (lf 1859795) (lf 123157516910646))) (node (node (node (lf 94568470151309) (lf 131955086458956) (lf 94568470151309) (lf 94568470151309)) (lf 95119165653132) (lf 8855446076609906966728) (lf 3228009)) (node (node (lf 954848893111279762) (lf 81373255860236) (lf 954848893111279762) (lf 954848893111279762)) (lf 100617327796375) (lf 14832804045) (lf 1053952274168610840)) (node (node (lf 86322065875085) (lf 111061412429856) (lf 86322065875085) (lf 86322065875085)) (lf 125907840311491) (lf 8121098343) (lf 131951865233436)) (node (lf 11476983971) (lf 129207314800843) (lf 2097372) (lf 1080989267377651812))) (node (node (node (lf 927837191354318982) (lf 9150621005030519259220) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 186922681532436) (lf 128653062103064)) (node (node (lf 1253401) (lf 81372987424776) (lf 1253401) (lf 1253401)) (lf 102816283967642) (lf 141302345490641) (lf 8855446045267516456984)) (node (node (lf 6375596059) (lf 122057602613296) (lf 6375596059) (lf 6375596059)) (lf 12027736546106338197510) (lf 1071985919098699946) (lf 125355869110316)) (node (lf 15369412773) (lf 121509793849541) (lf 3162383) (lf 123158187999296)))) (node (node (node (node (lf 106663500726406) (lf 9150611991234194735176) (lf 106663500726406) (lf 106663500726406)) (lf 11141415048) (lf 16040730831) (lf 3391797)) (node (node (lf 1543675923) (lf 8855464099248444571744) (lf 1543675923) (lf 1543675923)) (lf 16174686353) (lf 8120967253) (lf 136355146424440)) (node (node (lf 1269787) (lf 114358605185036) (lf 1269787) (lf 1269787)) (lf 141300197744817) (lf 8634112179769926238370) (lf 12483526684)) (node (lf 106113677910173) (lf 5436416069) (lf 141303419363537) (lf 125356405981236))) (node (node (node (lf 13490069641) (lf 9150593979034708475980) (lf 13490069641) (lf 13490069641)) (lf 1053944578930204834) (lf 132505178595529) (lf 3490125)) (node (node (lf 46732801187861) (lf 9150666049822886068324) (lf 46732801187861) (lf 46732801187861)) (lf 169328347742228) (lf 999920078253867210) (lf 9150395792063801491480)) (node (node (lf 981886983952621714) (lf 114359276273686) (lf 981886983952621714) (lf 981886983952621714)) (lf 14161633475) (lf 135805726941351) (lf 8486529180390187106332)) (node (lf 8264866511433774596240) (lf 114362699792520) (lf 16712130791) (lf 1116998273187381312))) (node (node (node (lf 112161730035853) (lf 8412724220483030745172) (lf 112161730035853) (lf 112161730035853)) (lf 3154468903) (lf 8855446076609906933904) (lf 3285391)) (node (node (lf 10256524826167014998022) (lf 1146892) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1107989974220161190) (lf 1826911) (lf 8265060162915189489688)) (node (node (lf 121506840682645) (lf 7674737335355692335136) (lf 121506840682645) (lf 121506840682645)) (lf 125908377215173) (lf 7584129097) (lf 1053947877464211500)) (node (lf 15235113123) (lf 1053962173398221003) (lf 17248952545) (lf 1080990366889279590))) (node (node (node (lf 5435957261) (lf 9150666041026793046100) (lf 5435957261) (lf 5435957261)) (lf 11215908654132681342992) (lf 120960574963860) (lf 954862086109429812)) (node (node (lf 18143619768329) (lf 108860778528776) (lf 18143619768329) (lf 18143619768329)) (lf 106115691405471) (lf 141302345375905) (lf 8855464059666025971736)) (node (node (lf 12819112095) (lf 122058542137406) (lf 12819112095) (lf 12819112095)) (lf 13893181639) (lf 132507192090831) (lf 9150666019036560490540)) (node (lf 10847144912192639614982) (lf 121510062301325) (lf 3162391) (lf 1117021363334217792)))) (node (node (node (node (lf 73735) (lf 126457259802696) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 14966972615) (lf 3522869)) (node (node (lf 12013707411) (lf 8855473106447699329120) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 8120868889) (lf 7822122132363240767512)) (node (node (lf 120407194837147) (lf 90169885884436) (lf 120407194837147) (lf 120407194837147)) (lf 140750441922736) (lf 15369781444) (lf 9150485866255372320796)) (node (lf 123708011454623) (lf 4899512329) (lf 140753663541456) (lf 15704948788))) (node (node (node (lf 221195) (lf 9150611993433217990732) (lf 221195) (lf 221195)) (lf 1351106279510409228) (lf 114912724066449) (lf 3318163)) (node (node (lf 99516339626131) (lf 9150666050922397696102) (lf 99516339626131) (lf 99516339626131)) (lf 12148162708) (lf 999919527894007962) (lf 1035930179077980184)) (node (node (lf 15944730714125) (lf 96767358402586) (lf 15944730714125) (lf 15944730714125)) (lf 46734412161093) (lf 1108016365720846502) (lf 125354795368476)) (node (lf 8265006124671490523280) (lf 113813212455107) (lf 16577781943) (lf 13423296584))) (node (node (node (lf 1433745) (lf 9150593983432754987092) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 14295916739) (lf 3187075)) (node (node (lf 100615985504407) (lf 130851279847436) (lf 100615985504407) (lf 100615985504407)) (lf 9076653868811560468630) (lf 15101321423) (lf 8486457120597125791768)) (node (node (lf 990879889489084564) (lf 108862791794726) (lf 990879889489084564) (lf 990879889489084564)) (lf 1026937276696404162) (lf 131407411962059) (lf 9150539918246993887276)) (node (lf 11611185315) (lf 44535388921869) (lf 3187075) (lf 1917114))) (node (node (node (lf 9731940489) (lf 1035953273251348580) (lf 9731940489) (lf 9731940489)) (lf 132503030849709) (lf 14967005383) (lf 128656283328584)) (node (node (lf 1677893641) (lf 6051198665889813790732) (lf 1677893641) (lf 1677893641)) (lf 105015911309471) (lf 9445746397716005126304) (lf 8855473066865280729112)) (node (node (lf 14966579355) (lf 114362363281476) (lf 14966579355) (lf 14966579355)) (lf 15503777987) (lf 131407411994831) (lf 9150485879449511854132)) (node (lf 15503581351) (lf 990906280989769868) (lf 3277083) (lf 112163608428616))))))
set_option maxRecDepth 524288 in
private def p24350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x291200dc01b00f60e7c00f4ad98a1a159a56bc4cd02c92b56265805095a7138c23184b695a305ec051812e8a0312c44c944fb8a02173427d4acf81520a7c0974acd8b6a273c00b850903e12b2e23184c109b212da564c11501d92b1e04e8173029204ba534c51514d12b1628b85b4958713442e74ac1866a0ccc2da4abf8c9e0d6a55ec31b0b9d2aee2098382955b116c23a41f782aa2ab206bc1f701ad2ae614e82bc956f00a40c0806e956b13c40de4ab3830603b2558c5990b9d2abe283851e955b040c0da4a55805229522cec59d0b9d2aae03684509553023427a8450954f13c40dd4aa5899e173a551c30715430c2415282ee953f0bdc0374a9d84c6061452349c9830a272254dc0cf01aa027c15e4a998b161624286856c952f116c5094a958aee01ba549c64f06bd2a462118a7c951f094c29585930ae1272613889c8951b141c2b641f78c7e07da545c4cf08ed0fde209845082b702140ad83f700a12a26194835a950f00541ae4a8587561242541c01103e12a0605f8a7f83c2005a53ec2710b1517e601085f90231179e2b685070a2a07c2019c5e7006529ee4e781f094f3108453bc329070529d60c08a73813603b2538c4470b4d29be21e85a694db09c41834a498022029415f81f08cbb0ca41ae465b810a0fd4029465986520d7a328c08f036d193e197832d0b69191613883088bcf179c2fb80208b9717442e545f3811e11422efc5c105bd0b762e082d685ab0b542d682dc8917008c2f943bd804a177a1b7c48b091900c60168a48803f007c0184119807e046208dc03f02350dae012836a86d300941b44367804a0d9a1b6c02506dd07de012836c81af008c0fb40218042035a020c0410779011601e80448c87197432246298cb6193a30fc6290c3d190632186408c77190c31d46378c8618da302c6430c09191e32c86468c47188c3284a6b89a219924cac02b1329081e0158206870700b41c140ed805203b201dc027007510b6015842c943705d40148103143529a6289801694cf175c2d34107805205d408380ec84ef095403e830d04ed299623184be94c7139c530c4630979297e2e6831e8c67188c3194a5d868e296e21e83fa94b3004c1b04a57813a005a52ac17500dd294e00a836094a3036c0564a4f81c2123a526c37b091d292e135858c83eb008c0fa4a498122104c0374a478122291620a806e94870a040374a41850601ba51fc62b0bcd28f6148806e947702340db42d185a20c2a51cc02b04c201ba51bc2d104311846222806e8be717cc0fa45e98bd218422fec3f500a100ce00f80328bf317e42fe4a3584ca1632519c1c9049928c6132859e945f098c1834a2d8106091c02747cd8a961f32515c20905ad28a60be830a8caf020432b4a27882e01ba32fc42309cd18c603f804e8c17017402746098cb618222f4c65b0bd1181e035830a8beb061424945ef8bde09e22f1c085009d17860d58324838b008c0e240598c6201642f185f48bbf181c30585df0bc2179c317865e8be317c402c465f8cbe00c2316c65b0c59289627384888c7f182c31f862e838b07140fa4a23882201ba2fcc65b0bf1184e2f086128cbf000c1b4465782aa013a2fbc65f0bed17fe32b85fe94430e9c1ae4a1f84da0b6a330c65f0c0d17ee33085fa8c57197c3154a1d862a0c1a50dc09b01d928662f0860a8be7182c02c85e10be5183e05181368bdf0164307865f0bdd285e02e8a1580be0c2a182c1ef05790c0e18280690605284e1a98a11899e11d2507c1d103a616d24f7c4d313dd283601a81128cc7038c16d46178cc6185a187c273061d282e04781ba94130a7415f4a07939e005a332c45b0cc90c460c983108ccb032c23b46218cca188230cc45b09a2031c23b45e58c320c442f28626940b00e41db4a03853e280606482be93ff13142e746398c06197431c49fd8356140a4fdc2eb05da0aac11949f993ea16d24fbc6030533197430c428585320a1403749f58022004c28b49f389a601240d4816093e3075c135823293df069c024816093db09a411849eb84ce08ca22cc4c507920fea227c44f00c211624f4c01306b5279e0e581c905dd279617582ef0392278e134823293c30aec04f80cc93670cc44d9484588320cc41ed4843820620f604d80cc907720ec41e85490aaa211241ec84d0a96210a41dc83f107a153c41d495787420e444ab49df8ba6172a47ec3a1072223f24eec05d00c2139a4edc06100d606da4ecc02d0b7a0e0a4ebc027010e042401d49d5853e0af24e9c17909cd27460338016939f072c0e685b4891716f4245802d08320e0a4e6c41b07b5272e2dc85c49393108c03749c789960ffa4e2c5a90b5e12324e1c5d50b9527062db85c8937f021c0ba8107036d26f608189bb8136033a4dcc4cb080506fe02d8063037506e60df805d037126de03481ba936b09942c549b388320f4a248c4910b56122a27ac4f709ea173a277c4ef09da173a4d8c41508ae017427349af891a122c2de89ac934b0cac4d249ad882600b41d38329070526ae20a84e69353009c20983ab0705269e013808b075a00ea4d2c3e9134710441e949a188ca119c2d982bd133f07a400b499d89a6173a4cdc26b046926660e78230932f132c2e749958a7210b221ac435089201ba4c9c0ab026120de22f8461002d10b60e78267040d10a6214842d106d) (q (ReplayFast.packedGroup 6 0x125c4104c2b83da1482614c28706391b0e0c686c2984f0dec2a0467f800e19fa612c0070cf5050e0c78142984709ac2d04c21807204320e7c1cf04ce08e260fc28904a1307613585888e1713343854ac983062b22524c09b1491009620680249037152c40d4b7184c62dc256ac4cd15a929c62eb8a709823131c6084c05898630125f2c17f17c923360bf88cc807f020c01f448b9706122a5e9c4d317a50b460c082d08bf709bc2fd4c1b830a1912578c4c715e12a9e0bc8aa698330a7c17444b182fe12c260bc0c5141114060bf850093e315844f8499984ce2662605cc0b00a530561ae8474982708cc03683d4800314bc0004c11824a12ea607c125181b12e42d982ee9817017c0308233002a0f52604c42304d601ba4fbc9f70569301e2d682e8973f06ac5cf4c05824a2fc2601c2a505ad300626c84f897ff2e6c50d4bfd8136004c1af8bfb97ae0d721dec5b10a850dae14f82ea864f0c9c1b5400180020ef25fcc42317ef061427347cb8aaa153c3e548fd899211da458c091011a13ea2a8c5570aa2156c458481d874a23f240ac5490aae155440e4813902e205440944b1815612c25fac07f00a12fce04d8105019d2fc622e84b897df05fc59f4bed8b6a193c5f5c511002d2fa62ec85a497cf0bbc18549eb839e27aa0fbc175010207da5f2c41b0966139a5f1c513078e159a5f0c4cd1631248e19c8016923f16f429e4585838e081a2c1c58300da1612335c2270491016649188ef041e247a01fc243009d009601f802502de01641b345e98cd600b401484970bd219ca5dfc52f177d2f7e0a5805092f715d42a048cd896604c2245c029005a124403380631656139a003c391074a001a1b6c4c507fd001e01688cc800b14b4129807d000a0db4003800909150e762d6849284af095c47b839d12f5095e1c9838711e9071612b81c4978304945e0438f92a20e3c4a64bdd899e2ab25edc4cf08f92f6628285208a8b16bc2d4848e8a8315142d4854097af133c5884bd58792159a466c02711992f4e0268402947f2f4c47b40018012000451f40fd8052009c07e4bd3871e0e644bd4bd18b762de25e6c02d005217a65e6849084f317a413c4bcf88b6123a5e6c06700c600b401484e70b72118c2474bcb81f223c207ec0f701fa23bc014802701e303c447840fd805203dc01388f281ef2f2c07b80fd12312f2e48e80f312652f2626385ce978f00b40158bc58a0a150a5e1c5630aca14f2245c25309150ef61de81f497830a941754367864e0e1c1b34bbf84b607d25dec0d1019a2eee2688474977301fc01d4bb793a20e0a5dac42107052ece2bf850d0a790b4613682d097630fc45d7c32b07a512c62588136975b119419c85b48f070cac00b4725898a0f04569470b82c22b5c04e81368abf10742af833907a91ace359870b0d4602d4392470b816202dc36e46b38d661c2c0598782975700a401381b1021918e602186389753116c5d3c5c10b692e962ed85ce974716ec2e3461f8c3e0ada5d0c5c109192e7e26684fe973b05dc2fc46498a0a147a31bc6370c912cbe597851e973717042444b998546030c1614b97809a09325cac34b002d18e60a3863908dd2cb6596864a972707ac1624b9186f6150a5c7c35707692e3601c821a9717077415b4b8983620c925c3c4d307fd2e1614a85a6923700e41bd83b4920315d42d0413d923a246c09e8900949b16f45264b8389922c425c0c45d09792dfe28285b496fb173450d832096f7083c1924b798baa171a0eac1d503ae16d25bbc5b503ae0bba5bac09108a92dce0be82e5025d2dc60468b6f82ee01ba5b6c08d16d705e40374b6984be09045b3c1c90461206e2ac8555103520562a785530a962052370c4a70dc12d962328481066a16d25b1c373002d2d7e0148b5e96c310b410a490387be0f744814b5f805a12422fdc539040d046e2fd811a8bf309a40374097812e04fc0b585f896bb174c2e24b5b8a1e16fc2da4b59881e14a41b44b3588322cd2180c17d05ca09a41804b5785ca27b25aac30705c62a8a5a9c08300a5189e14c862682af055c2e74b5185e60a941744b4f89a601340b24b4d84c60c2a5a5c42313692a760d884c915392d261438324968f031415f4b4583d60af25a1c4c90b9d2d062648474967f02740974b3d88ea16bc28f4b3b88ba284a59cc26906112cde22e8474966b0cc41c14a9d8a0613f41928a9d06412cce2e885ce966302140294b2f86560d6a596c61f05652cae261845d08ed2ca61e48aca964f117423d4b258b82124a591c5c105b12c862ec82950b412c7e22d8478963b07bc1624b1b8bb613e258cc5d70b9d2c5e01c8114962b175c2238502962716bc28f832d06b52c4622d8476961f170407182d8961b089c1774b0b8a0e159a584c1ab06412c1e26283c9096d2c0e2638b02960b1704071848c9607049425c4b0186ae147a57fc50b002d2bf601c83b895f7176414a832495f309a41834af78bb2173a57ac50b0a12005a579c45d096d2bc60928aef88c612e251ec27f14792bb60d4819900dd2bae06582c295d3089c2b44ae78a0e1482572c22705d12b8e0e4823295c30a1c18f4adf882a28a6226806e8be309a41728a28800b008c317862d143217c400281f495bb02040374adb898a12f24dcc3d707b60cac4dc4aa7811e2a9a51fc369147e007a522c179011e) (ReplayFast.packedGroup 6 0x212e1a2884a8fcf02dc15a414793ee051a3abc0b7031e09d418947398086235234cc4c3166d0e7607684928273223409c84c3073a175c22e84b91962324a1cec39d0272130c599439d8272130c57b879f02721a6439c8c8f0986117464e847506560f5403689d104460e7239cc8c9027211742618c050972045c34c8c9d190222946478b2b015e1d5c63087388eaf27dc0a181450fce010c3ab4c8199020d5c46488a50942208a640cc5f07aa019c66647418822329239cc7410a961ce234ccc81027211742618c050972284c1e083c5193a1a644648cd1916a1564411469988ba130c509867f06b21a643248403009e017c0418ccf8b1a168a640cc810271333600b8ccb8a16147a664c5bf0a2216d2663c083009d2a864f582e893c70a94550809d05dd264617789e305d50e6e1d0839b0722264265ec5b105d1190e14c8643056e32f428d4cc58986117423a8cc386560d7261ac50b03c6148234cc12b186a1a62660c5bd0b6932fe0fd851103b1324e64983d5002a003c52b4c938bae324a65ec33d015e11ea65dc2a505fa0ba265cc41d0b452fb62df8bec996f0c241744cb58b46150410683b698df31bc24448958402225209cc13911192bfe040804e95430a941778c8902611ae605986b8946b132c6584a3182622a8417647f795fe1482187c2f1061d04e609c8874895b0a5418f43ed9462169a15cca350b4d04e61f684ad05721fdc09c874a8fef131464e83c1024a2e2c25c85af0b662794175852304d20fc411981610fee00345ce4c6b8b62279209cc4ad098a31ac09c4c398b7e0b6a09cc139186f172c464413987da12b42628c9d057204e44068355087a100c28f86310b6230dc0168c38980f14142df8c0698c712d42da4c3986aa147c29285af0b522b32616c06903690ae615c8af10e951fde024816118c6058a15cc4ad07da1e7c2628c3905721fdc2e742b9898a22d43ba81dd196a32c405b8cb5057202dc424834310462294537818f185932d62e888c88fef17642e887f6987313146358c38996727ac6014cb1888213e2520c29714812cb62de837b091120d621e859e8c6f0774596851a87cb0f9431b851a895b21d42568b8b106a1d2a657c1b109f9303e0ee82b29717131c60748359716317c1ea8411083a32544648835092e175c4524b8b87da2e2a656c3451937212415c4c958ba2167a646cbd90a8208242d14c23892e226a5bfc5bd16fd304e223859e895b12b443a4b8b8f3e02dc45a884b068a21245c5877491ff0a9417982ea912b16fc60144ad87da225446484ad07da304c6468c8f15e21ce42a58c950e8112b61f684ad119222562e8889507aa0054119825f184522562e8883588221d9e20e859e895b0fb46478c13191a125c2e1813901a6302c3cf80b71936130425684af0ece20d4244889503ba010c2d689e511fd326e6478aef096a12242de85cf0bae22542a5889c982700440098c12991b317c1ea8c5d13a1192e30f864a91470a2c12443ed91460fb46464c93882213e2646cc8d192632b464d8c8f0739301e1008542873b2e6c1ce84890612301a656c05f04fe32ae028824c992717641478c92993716cc25a82ee990f0a2c6434c93849a169c645c08500a1248e19c85169147326c11183ed1246228c43a49238ba232ba451cc9b1946088c1f68c8d0f3e32b44918c8b114632ac3fb48a399161d2405b88a3031e324c616c2730625248e65188a30d2e173464e8923185932be645828b1925248e5ca89230a3d32b66518c3899570a3c6494ca98436329e5fa82509917322c5ec80130482327c1ea4ca598be0f52645c5050a3e0cac6454ca38bae328626085ce993f104420e85a4993b11ac09684b8993721d41f68c8d0e9622d41f6879f109632661a28c90992f10441ea4c9588c63182649c5a70b4210445254c91816e313e15a8849989e187241ac849092e20d2647c33108320f52646c4c7024a12e4606846b066e088c645c9d107a9321e0f6824898630cac6184aa182622a821cec39d190d322615282ff05d10e760be8181073a0bba643c2e905da16b40bd8492990b0ba40be81308d3328f400b81e704910fb634c84c5181a04ac1f684b5190a00a40168065190e0ba45928308990f1314606802d005212d41ce4c858d320f042628c0d025604b41e28a3d0492320e0ef801687db1764147824d07da169a640c4cf07d2104423a845f08ba0f6a5ffcbff092131fe0c7818b0dd531f641b847508ee0cac06080168d871b0c38c4c7b80d60c2252bc47508ee0cac52b4c79813a033263bcac709f931d600386848d07001c3414c7382fa0c1a638c011026d10fe21f806e8ba7174c2e74c6f8b5e14f2636c465002d31ae22085d709f131a6071849098cf06540374c6584021502631c1a101a131862de848898bf0ce4195851e98bb075c0e4852098b7119c00b480d892e126c4064c598b5e16a42444c5785b231560bd80a30261314e05b8c51831e051a627c63b08dd313617f82d8989702dc05a86a88d331a644464c49802e0ab4623c4670b69311623380e916490c4e15a86270625310e2e685a69883175c27f4c3f832a034261ec28d04a11a66262869915dd30ee14382509873125c4524c37887a0d541d946998fbe0f1434c8c35844604b400b4c3382e601ba5f4c28f17d130c60f68522985f07b42924c2d892a))) (q (ReplayFast.packedGroup 6 0x36ce1ac84029b630d4422f847a9b5f15d42b44c478b7a311a6d6c9991a7136ae6c18ae698e331c41184da999da168a6d3c4e717ca36960c282ea997310cc65c4da390022e9a6a1c1231a852e9e2318ba684bf097c13285689b43141c5ec857516d215a26cacd9515cd367e12f82309a2301746884d9d839208da6cdc29f057d36662738b9a9b2f05ec05180ec9b2b141c5978d829b2705f409b4d918a421494284835a9b1f317c1e94d8d886616926c5c26904710cde19b83d29b1316c42d48545168e0afc2448183017e03b26c3c2710b19361620f83829b07141c585856d039235a26c0c29d05b935fe14e8ba6999f0f141fd438f871e23ca032c9d1002e11440328cce9afb2aec5da85a29af7131c23581231aee35e668984bc9aef131c6a584b907aa048c4e8411f823e12e26bac5ad178e337242fc5a710be16826b9c5bf100216d26b8c3291ac535be11b8d691615029e16d80a70b6935b62e08c469ad714842d882bc9ad315b42bc82309acf14842d885090a160b0c6b2c0bf002d358e15082a3002d200615388009a2b01ac1c14ced80be01842c6485f882e1142400c2a9002d1b3620a84508d931b3436484a510011b3624f84970d99127624e8ced1a2a217a6b0c1230979357e5cc82c30542005a344c6890d3a125c3454d558b82119c15485b499f7134441b8017018211da67ccd5519f633e22efcbf909ce060c2ef4b87809a2e1a6aec0e305a9356e06282c49ab32e6c6abc5c10b660b5a6aac82910f612544554d53834a13ea6a8c09f014216d2633c1a118cd353e0bb83069a9b134c2004d4b898e12da6a4c5071855351e052848e9a8b011c0b0470b95da01bc023870a9a8711ac25c4d1b89361e22618c4e101d6124a606c507044e15a468d8c31024a131c60682ed04e206145514c319862089c02681ed049d3506023824c9a37141c11385690ada107469f8d410b5a350c61882270a0e15b42b4841d1a7e35042d68b97078e346c66e8bc71369350e69f8125098e30341768af713922f1c5484c31844e141c2b68569083a30c41e94a9f85ea2a7a6a0c2ef05d2047409282f500de003c1e9899d062e2e5a69fc047051a093269ec00f004e00b41b083b49a77271c4dc83bf13991b8669d81028d9f1b8424d849f0d9d1b8637088029a7720844464d398b7a14fa69bc373076d34d61948d33891e2acc24447998a9615543cc4d31824a12f2697ca1b091d34b602f805d061128a621c8a289a5700ec10c48bf8a9a22fa649c5db192534362ed81ab199b0bcc1904c93899a173a4f3c2630611229653f82bc88870d14221482189b22bc234bc77703ba1e82337c11d1925110e1a187fc8863110c218806e8453134423b410393ce22d44528229055a0aac2d981031a1a134423b8475018e1a5c66684a5069219bc66e46978d2e1c0c00b84a306922082694c5d9050a0c92683c05302c133d62de85b517d7143c5f54a5b86a6296a114c229114927be2888d068d630d3423d42298d6208a444644ad8bb212b2358c6b10b82343422d8cf508f91d8e0928d2b15e11ac668686b11a5a116c2688475067a1d8a358cd0d13de34a430c86b11a5b30140928d2a8d6312943584d2b89ca2ce2694cd0d01960b0c67a89e49a4f16fc100850f06ea150a692c30904e209b42a04d0d9a1a27be08188c88453049417789e5132227ac09282ef03ae005417582f7098e2bc423184e3097a08a44f783d49a470dec1d74d218702151a331c5c10cc5347e232850f198134762328b5a9a3717644ce4d178b62247a601c03907692f3614b844b0b452a861528aa118052dde0de8d168207270c08149fb89a62cca081c1031119189e19e851a8207049426386270b722bc423184e509c612f423e8c8f07aa0a7c15282ad065627ec6808aad00be034402981610206123a313c1250b72118c56d8bcd078a337423ecb7713210c46188862705690dc61b8833a887f0d4c23e442f885e10fa3b1c6370ec52e06268812517013466246848f083e139a68bc0d102bd345625188049a2301ac2284681800e1a02685c46506e60cea66bc29f060931ae23285b487af10441eb49e79a22335c44684c7024a2f344f38c6a99e32e5428f4b3985de2ce41754c6b99e231ac6854d119a2223224fdc30913f5344e20d83d49a23335c687c8a51a1b125c43a4d0b965e2c4c25e4cdf8a0a3412635ccdf18d60aac1568b94972316f45c84d0986f60eda683c1fb0a8534161bd891e9a0716fc5c84d0182be058c040805299670bcc6594cdf99e2279429049e799e2147c290834f13ce337a24ec49d19d933fe24b849b093e1b3267ec3550a3d33ee24b849b1021127624c849d101d33e643084a1100d33de43084a50dcd33d6092888c99e7286c4d74cf18b62142c4c84cef804e00ac10c4ced8de21b4424a86e499d7001c3334ce999ba0ba2114c00d03b208a40374ce78a8614f40ff858899cb0dd42a04cdb99b60bac671c17702bd338666e82ea99bf337400b81211321337615582ad002d336e0af8163010206f266cc2e913e216d266bc4d1111a11746028125097a106c23a835919ab0cac1ea4cd38556142c2da4ccd894a128430c86ce88fb1344063847c996717046014cb18a1614145db4c6b8a3e31ac2924ca589a22ab2649c069030a27ea640c20b0a8117962f282b2966f0bcc5a885c11965) (q (ReplayFast.packedGroup 6 0xf0426d84b69823141c0098227055a2ba454682ef083a04b41e94ab3844e19ac51dc24f0106014250cc1eb0491263e13885689317107453e4985810e00ea3ccc54b0dfd1e4e18a82d68f231e643c8854f0f2526061bb848e92ef106c211856692e70ca41b0496f824a23fa4b5c1ab09f925a61138b5092cb081c108496183622bea42cc54f0ded1b7e42c84a50dbd1ca635b81dd0df11bb624b849f0dd91c3e39480b50e1d1bbe24b849f0ddd21be43388770a9221ba4afc1a3022921b62b487de90c7153c2aa886290cb21942a5886c8e8b1d142a4874c92bb0a0c0fe821892b718fc2cf49598896169a4a2c57d1bdd24fe0b98a3a927b0b9c2808cd88feb011c12847b79aa2005a3dacbef096d1ece11182ee8e6f133c1ac84748d7f35b400b463f884637b2317c3c91821184e0bf8da489d3118c19b4409898a12da193c015001a33a2186c5550e6d09de22d8dd484b3130c2e742358982133409841c589a238520e0c45b1609064663182ee82cf089c17682e90b6202a4466856c827f2784066812d05d504ee2868dae804b009409f813a8283027405084b8820f134423d407d8aea2b62012c14102750016082809b134e082c0028ab305ba355c15d8bbc800b022c082803b0756082c10789a7020e0e1404d80291ab2365c076806902ce070412c8005128a250c4a5894d0a5a08d431f81c4800b07d470f8259000a24f44ad895f12b2257403e8255004900160c88973000a259a12cc1c9002e11945de81eb06d608c20c8c2ed032107d62de89ef0672005a0c8c31d03221fd427487b70f66153c22387b483230964186893f12d225ac296802503221afa002c40d0009070604d80ed02ce01a44a98961130a25dc4c0852d064e18bc3098a1912de14b40e2896504a600142078409131e262c13b81f5047607042b18232820f026c6ac81068003103c0004bcb84d608e2484c4f9011e13f209dc90b0276242209fc13f127504060808bca9c7307541184e37883612cc5d74e3588362eba719c05d00d6114a66ac41119a938c626485029c5f05fc09749ab802e0d440f847ef80260d7238ec01500260abc32745bb8b761722363c18313551aa635487ef0d8e063438e46a98d521cd40c586f28d53064c0c786a89c5b0cac6894e2b87922b6a714c0e30225389e06482c4803f01ec13c801e9c4b09bc2c24a5394a607c2711c1a315f5388619c88010cc5387e2dc85c89c3b358c00b80bb057d386e2a083ab0431386601c8d088ed307bc5ec43398a1e0dfc2a142cd819211e2165c0cb141105c62d784b9097a0ce4689402185960b340b880208ebb16cc356c5ad09191aae3ae86ad092e1aaa3afc75f0ed21264357475d894a127c3ae4e178a1a14fa70ac83708e9327e64f85770acd384e0cd8e1185f60c72707c2870cd538360f78ab89c170f4425b4e0988ce123a703c1a30639381614785d90645380e0148ce10146005a60ec22d043e040a0acc1590b9d28760bb8a1c86cf053c0984235881a0d9a0ebc2350462075c2b34bf18ac6307234ac5070ad11a462618bf08d1301ec00f46858a1a2ba2245c5b305d506fe2dc8e030d1206fc345869d094a128424b806700c6002c2de8b5f09ce1a14066848b0cd11a1601480270016043406986990d2a1a4434246898d161a7425286890c3219d234dc56307a91a1e34d842b0d0d380e70185bd0d2a381463a806700c62d7c27386990d230d5c2a586909c0b1a2c7018e050052009c70481131c0d382601480270016381c0d180d30221381e24b86689c0b1a2c2528e038b721a72700c5b10b520b6a6ffc4c3096d37f62ec828f0b4137ee02882509bf30d5c3244d4d809a3532698c4c71a61296e2678a5a973f176c5cf40f7898203da6a1c4c71a852a762ed8a9c9bef2f840814df5851607ac10d428d851a09f40374df38a3e30d45ca4df185460afa6f7c08f144d37b61328b6c85730ae42cf485b8072038c088480d901a200c250885a987b011c61e4deb80be01842c44d6b80d201ac2c4406580ca07bc6b5406597c201942698c3519f20d64665851f0b5e11ec0608c75002d30966128cff0d0537a607485449bcf03a42478d850919379607482da9bc7036c16d4de18b662c8a6efc3810af6247a6eec2830afa168a6edc5ab0b5a02b26b6c8011ad937461ac851e9b570a0c2bc85a2957f01241ff467f99ba005c05c812108ce36e2032cc350cfe07b41458bd90a4a148412885b10b521424283804717c22afc032800b19f5352e03f8052999714241a8851e959b131c6a5467f986a332c2688dab0cfe20dc6e885250a3e11ec2d885a901822b326e8cdd11995373e16a82090a42372e2d885a905b136ae283851f0a420d440f18dce999736ac28f85091b9636546658c751af622326ecc5370b692b5e0d58ad69baf03c43604dd58b82038c2474dd38a0a08045448dd2860f06141834dab9b96375428e8b2f1b561f7a6a5cd4b097a2b4c0bf806e9bab14842d885a9157d374e2df85429b972f8408185070a3e14840f18dcb1ba30d446e7cc7519f5373607081129b972f8467c4dc98a16079c2904dc7839e14fc6e2c5750afa08e26e1c173026d37060b28dbf82c202740684d7b9af6005a6dec017024233826ddc465067536e606e80ac9b6f0a943314c6b8b8231aa6dac177167103de26c8aee81e303dc47980f111dd) (ReplayFast.packedGroup 6 0x2c4413b8eb9065211d276ac41708ad02a6054813302fa2c3a769c9a50acd3b4620e83d29c9b07b414585250b4e17f412846b989c224c235bc6b91c9a1adc3954ecf844215aa766c01301a53b2e07480ac9c9736142a24ad98b022b6250fc9b3066e123a3c3c8010b82287c725470f88b62d02372c45b135e2d0235bc0b10f1102ce35b870f016602c43c346b78dca1a9c05b86b698ef31dc5c14ec98b6234e26ebc1b91bad3b0e2318ec2907320e424b882c9d8f11042d34ec39d8612da762c27b051201ba761c46315de2b441b74ec1885a081c13786949d7f26b42a24ebd984621a263bc0f709b231da75dc5ad0b661b6a09ac5b10b5a16cc0ea81cf179614fa097c12f097902a605481349d7302f400b4ea7811e3a9a632c2a918c935661e28d58956b05e455a4cd581223352657c5db195d25ae2ed896a9d6f132c5d24a2b8b7a28aa40ac09110291ac626786b0878313041e04e63820a20f250ec26314390ce62de833897e310745f84af389862bca6ffc1551c41183e0a48e6282f705ec30745fd810a17f26d3c027140d364e20d8da6959b118c56640a78552029a2efc4230bbd31f62688c7c999f13146674c318b8230c2658c509196133261538cc88ebf1d7c10c4c8d88b618646ff813097bf02045ef4c7183360c725acc32b07e20d72330c4110cc1011e172805d00be364c638809d008d28fe0bf809d02a22d6218bc3170b9d273625989cc930709ac2b18ae291f710dc2bd837919190e1e4c1839307160e1c47d4983947e260a75ac0c117d528d62eb8a3494430ca45104eb381922c4274ac293034e0c926fecdfd1d2a0a3a758c5d904b13abe1a4847493fb13344fe4ead88461622637c37b18dd3aae1aa8c2e9d530dec2de845b091125ae266896a9d4f105c08c4cf399e62d026e9cdd30c913a961378218923f105c48f4caf899232ba484c90908a613e2751ce8b085a0ba266ac41719a93a862de848e9d3f2b341e7806f023f139408f4e9d898e04946804e9b814a0aba74cc1ed17b22b9c5258c869d2f056c2e74e95882e12b457d808f02313a4e2b6856704d6162a4adc95b0b4d3a4622e8b8309b203dc565809d16be0cac350836f09f6286c5688bff054a2fb459a4cf389f233cc27e41bd811a06f26d7cdaf15813a3e247809b1a653a361088e8b84da081a744c17d06113a1e1798e85854a2c3a741c1ad1cf13a0620285af1c5539fe534856c9cfb080429b8cff141e0aba73dc5570aaa20a273cc293064933c62d882a9054e33c273bc9f501992d8e5d08b9b01d22d8a6b8c02d1ae104be097813502fe12da73ac011019d30b602f8c2c8fef004400a87f706bd39ce05f8bea9ce3020402a4e6f880613141ed83fc9cdb07e43314c6d814231b2364c6c905a928360d68a0c9abb07f417c8d5c9cd7137c27d8413092139a65258d8705d1399e50780168f6b1ed45304e65813a04c2731c09d02e604c2710c08100a12e162e68b849763130c44648bf88d611a44cf48b79ac616d2457c5bd04023882409c56d049e10745d845519026154445b85590aa622ba45bc551117e22da730c4dd023d22fe28c8551117d397e00a8231046e09ac5f14e5d8a2a101272dc227049d393e2eb89969be7175c5a14c6585e623fc05182d8978701f409d89b31785313657a8df281bf037c1528c4c851f176414785a6952b15e454a4b6f853a2c3a5b5c37b18c928ae287837f0a7924a614e866291e30dec5e2478583d62ae2393c29d157228ac18f470d80260332376c6ed016602d438646ed8e4e02c43c246df8dda1b7a477c41b16d503ce49b892901e623e236bc17f026d03fe36b891901fe23c236bc0fb01ea23ba36ac6d50dae125c36c4b098bb62c2240dcc5516451cde0808e4e8c67116c39b46018b522c022ffc0bf1a0117b6113856c8bc7005c28a822f080b0f242b644018b9a0fec2f1840086cf07b45ec411984e22dba03bc02719f5011604e83668083101403b83df023218042ff86330bda01040018044902b09942cd829a9027204c40d8815104939662c1858b083a15b25dfc29f05852d6625581308cc30fa422940098cc218ac5df800916b1395e2838522944f02445134e5587b60f5426284b89bb314cc29d85b499ff14c46ec4a2784ca289a66ac59b08ad1b6e0ea82388d93083418e462d804e022403746098c9e005a297c52f081e18b4304836900122efa350c3e919a9196e123865a808f011c0b2449d893a1b2467f84a709421b6a34fc69f0d42125c3534e53819e2822728c45b0919215e24f84a510ad04f61458a18804b009409e447f88fe12045074e4f91e603ec499475f8b0a086a355c6ab0ebd393635c86e69c9720045914e4981c20442498c0eb1741047e263811e920f134c1fd4903920624ba482c90512620f84483490587c60f7448240d981b202b2723c6130271385e2ba8e169c8b0bbc0be82e89897067427d471182fe12ac09946b998961ae43884e438b6a0b842b64e41815204ba71fc08b007538f627287c69c77097c717c5790b410c4e058831289532cbc1b143ef87de12a471a4e1588b633026f7c043119d301e1bd8c069bdb0d5c55643e780860f9a1dec5ad077936be00a8013055d36960f58d5a9adb02f406e81109ab3004c2348adb1c5e12da121c24304c60bbc0be806e9aaf318c1118ce898c7005c0968ce08783)))) (q (q (ReplayFast.packedGroup 6 0x1b4c77c8e7b0a9e206440f83510b7a334a221c44309b2202a221c0071046202c3df844319f211742618c050d222bcc5838c9d00f60b941e78cc519ea29f434a4443800e110c411880b0f7e13042368c9d100e1174602869115e62cac23a8b07025601ec17283cf198a033434a8caf14fa2fb432244439052202c275881119f21294261844289d7001c411880b0f7e130464e846d100e11745798b0707a233144cf89d488db202c260882910461efc236849f0da6118c59480f715962c143ff812b05ca0f3c48485db0c8a1a5440c8363068a239a221ceb30da50c6e05b8848837f2014221881682cb001c7858e0b002d03f6003835d1c5604b42f140f381a216d2077c4c302e203460038a6880cf11a425b40638176016e00388a4805b001c0f08a7f0a263c32015c00717162c0c1118f0a8053370c0b24027869a2842007c0071ac900362eb8c128017024451c40079c3e001c006800b004e034401486751a8a33bc006802b005a003c1b080ef00c6134c55e402b800e0034005802709d60342013c02701de33bc14a800701fa19cc338802b0aaa19b2015c00d000e009c07e8669005a199c0318cef01de0a1c02d835500a62b5c2f44027805a0034077806319de003c18d8027163a26741b0402781de018c0d58cef00560c6c0168667052a019c013800f037e19f41aa8bc7042e14742e784c707a63a4c446402d96be199a006c06309a22ab4333835306ae33bc07782870056009c006867919de03bc143805b00a6018c14a8067005a00ac014802701960b1415f8ad7077a1a2c5ba867501e61a1c33b8cee8ceb001c33d86728ccf03bc33a806309a22e943418cef01de0a5400386810ce2156c33346818d1612943414675800e30940038ceb00c603bc0d58da680c7001c33a8029004e1cdc003800b01de1a04067806300b63c5c0db46818052009c07f467b800e33bc07782950ce200ac0138555042e07bc33640078d3a33bc0778029004e001c34082cd1c72044c345867b01de00b401383b7076a34f41f98abc8d03001c33eccef01de00ac013800d050e19e60f88216800f33bc27580ef005a00ac014802700160a5408986791c72068c06981bf0d1a2f1400386810a9e19f2275c02b004e13aa33bc1ef01de0a54349868f0cee1a4e2a585550d253c662ed81b106411a3e077829503de1a3a78bc4c9174919ee25084970cf53c562ec85a68bc3176c2f04c7598ea0b0a11fc043047d3aee2d988fc964f130c5934c758b6611ea575c1eb15d52e3e03280cc96bf00b401383b48d1b00b40138b8e8cef153c3464641809a0942275c1ef042d03be07786751e2a3c5c3458ebb18ea018c02d802d0052009c2488b5f0cf2135c0c481bb015e031433b82b50c3a19041db842509d53c5e031805b0052009c33c8113018e06ea78ac027005231d408981a5005a00a40138491154e0eda75dce1f0d3a03bc33a84970d1638e60138029022631d4016802709ea0eda5afc029004e044a077cda700b603bc63a802d004e2d7c55a83b69b4f00a46a2c0270e6d2eae0658107167b16cc15f4a9d899213e2500c357155d1f762648b148fb3069c6a247c38b663c2c3dec22f05dd1eee1138b0d05da16c415281850c8a2ba23dcc5b505ce38e233cc027167918462b3856d04d638e229dc2691d750b3606482cd17562a72166ca010b66032423c80c9058a1f0c50085ad054616cc30882cd1b4e28042d68b7914060d241a887bb09421f42166c7c3140628042d68b79054618443dc8679059a1e0c3de854d0a761f6403e87dc8f7303241628a0314020a8c2d685b30c2212846d3834916561ee26d3c0171b4e2cf601481108f87280c0648b2b0f850b3670e8349059918461508a00886710cc30845c586ae17142e68b3c99a7334c62444719aa211c45034e6785522c3a5f3c013001628245408ab88fef073c124453b8fc2155c3de42038bb216820e8c3a90652082c01382031e2a14ec2168d8507062cd453c806d00d6081c00881d103a61fdc646856f17ce0bac3ef453b9e2a0ea4105802706523c5c29d845b17ae02f47334f1587520ca4105803b00c227641c1853303f61edc5ebcf1717ae3c5278bcbd906bd3c565ec835c84070ea4101803b075207e41948201176e119c6c28b0484070ca41d4802700c220041c182030a661afa789c5c1091e15142d986be9e2320dc23d46bf98d61afa787ceb908f10b3641b82cc9e1b16d4785c46b1e15316e526846518b53c2e23480169e1305dc0dd4f078a0605e427c4f058a0e3c0e56c8e9287f30fe40284f018bda10745744093835e024a77fc24504253bf628a82250ad100ce07d80328d37089c12642e3883a1a6a13cc12d08d602b203dc17d05c6390200dc07b04f2006a77dc05d00d6115a77cc5130a2a3ae2725ce4b13891ede01387b69def04a42728aee82bb02e40ae4ef588c61232779c5a90ad11ad628983d10add1a9637686a5016e1ad2778c8c31196152445d449990f612644554eef8606337459c476d8ee21ddc2a4876c9ddb0f3c25d84bd139216bc2b74eeb830203b2667c347199d3ba6048845697df175c26584410b4e0ffc0418ee6896312c45f7871108ed3b9e02783fe9dcb10745d74ee38706124a770c17f02653b7e0578b109db3116c23a82771db2070276ec0391c513b6e1aa8aae9db30ca46c24ed788b6) (q (ReplayFast.packedGroup 6 0x33bc6b3c55901f9304e12e8c1300dd315e15282f318ae23fa0cec0e3007238a40d881af033a359c0fe82d51b6e28bc10c4d6784ba01bc1bb8a049a4f0dec2e08d2719e227bc6f480169acb030c00b4d638b5e14fa6afc34915e9355e1548de29a8b136c25b83c1173e0f2c1e78c969a7b1344588489585e62252694c1b911c533be45c854f1166156c07e8cef1169340e074872099f7156c07e4cf590021afa679c721157133c61008d0299df08042868d0299d7366c14f82bd03c2059c5348cc1148e291428680c301763382660ca69198133a62328a4699c706cc73c4ce1853e0af44f28d9b19bb02740674cd3878e100265ec3d10bd9320e452893c98fb143470a4c758aea2c82636c177142b28540db4c678992116c6798b82978716f45e14c638bae1104265850297130f442b3436f89220dbc1bf8b34936f07fc185498996523a42191c5db03560c8a4bec5db1711245e26681a502be05ec08749158afe160403748d38086234a489c45b148d05060a080cc83cb11ec63a846108be079400b4289851201ba1f1c05f136d0f86030806b03690f761f083e307be0f7448943e392fa0f8c48a43e1922e26241f0897e805300a40b14c5b826e0582626c0cb1b351c7638e835c9893085c1098089007530ce1328ea48c5b084c3168216984b05f467149a185262682609c1b30a051f0e0418054800f001c3e14471800e11c2604c0071e2130160038c0897db001c6194beb800e3c4a219c00708652f1e0038f0c978b001c78546bf800e1afa5cec0071e1d2e560038c5a96e3001c77c4b6d800e334a5b1c0071dad281e0038a0696bf001c6414b03800e3b1257ac0071d712bb60038eec8f0f001c3c34adf800e3bba56ec0071d692b360038e9e953f001c753495b800e256a54ac0071bf929060038a409503001c73f4a7f800e33c245fc007117d23be00388ee94d3001c6364a57800e2faa523c00719e929160038e729487001c5b148af800e22ba45bc007116d28f60038a949447001c5114609800e1822513c007144d046600381188487001c1214a39800e35ca514c00718c527260038af49357001c62449a1800e290a4cfc0071355071600381c483eb001c0fa4945800e251249ec00719d10a36003828c9213001c70e463f800e18fa473c0071899237e0038d7a91bb001c6de467f800e19fa46dc00718cd23660038acc91a3001c6b34783800e1e0a467c0071b4522960038a9e906f001c67d4827800e358a218c0070861208e0038a28900b001c6af4801800e2002385c0070e1510be003842e8eb7001c6944721800e29fa34ec00719b91a4e0038ce08d1f001c52b468d800e31f2345c00717291a1e0038b9c8d07001c5b645f9800e17e2340c00716e119f60038a3c8cf7001c56e4679800e2bb233bc00715bd194e0038a448ae7001c540446d800e272222cc007148d0a1600382848887001c4cf4435800e2682037c00700dd09760038434802f001c00b416d800e20da0b3c29f1689046e026824e81fb001c3df880b1046059c07e846d0886046c096816d07a2337400b822f05d2001c411816701fa1efc405811b025a11b422184c30a0e05b41e88017045e1a542bc8cdd02562bdc22c416d800e04b4546822f1996005a08dc0070f7e059c07e8823101611b422184c308ba12f41e88cdd05de001c40588230f7e059c07e846d0886130c22e84bd079e0f442838cdd0b6a276457b86910f761d6c3ff858f045e158c33a8dbd002e1c8402b80950086234446f88d911b6103c12e857302da046c329446d800e141c1e4856d045e3c2c00383c90a0e15b41178673088a0d3c63144439016118c4058443104603f428387bf08da12bc54685ed045a1ee42dc880b098233e2236c82301fa141c597880b0886131c39084c10ffe201c41180fd0a0e1efc2f6875b0086015c236836b05d61e0415680b701a6233a236ce430b7233e207ec1671046202c3df846d08ba19dc222834d01f919de405846d198a202c411846d02ce01f440f84c310322ccc2a588288ceb1a440c284c308ba12f457b822d05c2159422ccba7061111160038e2b02560f2422c844508662a54116856a8ce7001c715812d07920b9473f466d844e32f42f644eb808607741f2446d82ce202c22184c10b9633e2221c16716322ccc67c4167800e1efc4058823088611b4275866d02ce0f442598ce082cf001c22e84c30a0e19c40b38a8d161612f4117822d127a108c09680170b1614d41a8833a8ce3001c0928b8107a23382336c46d1016130c41184430f7e32740b282ab0cd308bc1744667800e355a275c80b08da117422188230f7e206433383c9160e38ac5c0812d02ce19b406884ea8ccf209c3ff86711022113c21586690ce61ffc22188230cce1efa339c80b08da1efc6628b808ce3202c26c86688cdb39ec4134669901611b4261845d198a12da333c1670e421d6c021805711b911b62368e1f19f113ae71583c90ada2f5411687b9084616dc2c5446d9016136400388271046202c3df846d0a0e13ac1e48b070ada16ac2d9822f1e1913ae413846d1016130427545e984be020c14d446d903211b473d45e38846298a221ce1f0885174e1e484050ad6143454844eb9046141c4058b2f162612da236c80b0982174a221c007104e208c40587bf1052110c4088cf9094a11742618b2b08ea) (ReplayFast.packedGroup 6 0xa7c4ea8d9b03c202ec52b8cc08eb70bdc45281ad0eb5364610582da99df0d4441b4cdb80c20a6a653cca7042931166a880ce9863012c1ff4bef8dbe153c3774a7f8a3a35524dcc467146d03961ab80e4865b05b423a40e59682117c230895c81bf037c19689b901ca21762a788bc81cb039406f832d118d1bbe377885d094a1b8a196c5c10a0e2abc77c8c2b186a25743c18609065a0a9430849b98a0a080419c8d5512bb30d400b48fb82da1ae2167c05f00da1152102cdeb1da9039606f82cf040a29c422388e714fe175c1f680e5088e175c2338ef901d22e8426f82b881cb0a5c47385bf11f60804072806e8d732bd447e420581be081466582cf0b86019461a816d0d72141451c46b99996132422d8b831db228dc76b80cc85af116c35c42058b86037c03282cf0bae39345f780df059e175c4ae85a704120a5c2cf8e4f0b8208142bb82d71b29081606f82cf0bae25741f6859f0b8601941028e4f162616342108423173525762e180df00ca0b3c1028439089a26e40718c310076257403740e581ca0b6a618c0eb13712fbe06f82cf1c9e3642102c6491ba60d3c10249b98b821104677420597b2175c10285a7145a39cc2e085051cf23bbc46789b917dd081628282050b8239e4220844d16263bbc037837f1861177e0608106859f0b3c06f88e701d20b3c06f85df160216a41ab8c3502da29fc16c8c07955a130c6d4848c8bbf0b3c06f88e7186a29fc6038e430bbe373c617828b1a9207b41248b8d04360eb42d385a30b9a2f2c0908cdb01360a2c6178c2b1d7e168c74c8421084631126e7c0df059e239c00985df1df230d42e08dcf0fbd3be62838d549b9f040c28389aa94ab07b412885fd14a9177e06f8e0d059e037c47380e90bbe004c61a8a7f01aa33d428387df04f222322efc2cf01be30d453f85df0a0e1afa2efcdcf059e037c4738e43180e29fc06d85c10cc63b74233848d0412177c55385a29b9f037c1678e430072239c06d821b1b9e3b72721c2951e2a390c2564c07859e301c06f4de78aee2eba285c3570a1536a60c28d1894ab01440418da88a7f112c1d6811502220f8c52a42058b7e15f4102853e8d07354408842cf859e1a0c06f8c350b861274665816d146e005a677cb1319de123c28f83291ddd28de2e08de693eb176414a8b210b4e344420b85f30eb51a0e06f82cf146e27d466588010d0527d606f82cf13ea2c4c0718b051baa33bc6c283290a3d3bbe1ad851e9daf110c76b45df87c633b42ef858c941734445054eed8bfa168a285cccb0a3e16bc2858b9c9daf272429049f5859e170c06f8065186a27d4074801713923ad61a7851e93eb30d46778beb0a3e0ca44fa4dcf9d6a373a51bc5d9052a2c842d38a3709593ad614b8f0899df142472549f5966a26b46be8bb50b3e0a5c14585cd1dcd206603085df80d606ea167c0df0c921414167864917b20d3c400850503c61afa167c2cf1996116c51c42cf8b7e0d6c589833914560dfc1678488833b27d46a840df833a037c5f08cee833b067406f881919de384c2ef845b17061c3c72787ef06ba03341978d7e8bbf13242eb84470fba3c1c1f08a4114e106762ef80df103213240ce8ed890333ad440c849f10d1206606f88191d6a067437d4eb58a9620642ef88710bbe152c06f819d093e1c0240cceb51dae154c40c4ed78bbe3ad44594d4f93ea355206fcd4f01be226a6afcb2b1abe1a6206fcd4f01be129437d4ec7851619aa75cc1030dd7144c35f40df9d8e3ae42a98d4f1c26177c67780df10311b7637584970db93b1e6a787d28d071a0c0e0c1c104ee3b165b28d849d73353c2ef88b29a9f177c2a58d4f0e0212944504db7869220da6a7ceb51c26177c6778d4f01bf0a9401c895d0b82038c341885b1b6e2c3c06f81f91c16281457e837706e6378c1b08a69179a33b43398d189a9f33bc75a803912ba384c01c85c101c61a0c42d8e291a9e2dbc7338de1091e0ddc46d80d29d6b177c40fc54b0ab2207a759c67d0b4d3a7e17984ac9c2733bc2ec8e9f1c260a54753cafb153e169a709c4ad19dd28de17c8e13082e01bc506808b146d3a9622d84929d3f2c846774e918d22106c73d411f88c6047a73fc1970641075e0eb856a9c6306c47184e7b88ba130c3da4e798af60e0429e4e738aea167a721c2fb05f2382a71cc45d0b6938761a4833a9c1710dc225806e99ff33fc2d14dfd844609226f1c2fd05fe01ba16bc2a505ae0b6c17e8ab69b87133c0b6847708ea0d3457a4bfb8a222fea6dec4d10b5e2b7423b4bfb8b5e143c57a8476915f2f1425b481195260fea403cbfb08f10b3e29c85311d4203ac1678ba70cbd1b4e22685a68bbf33bc45785df04021b4c4038d390a8216bc1c086b91482168c2268d2a900f33bc40386d38bbe22bc40884a50da5349e2e685a0900f22bc2ef8201067215ec2eb86d31a4e13845208ec716d6201a693c807146a2dae1ae870e900f127c40345df99de08041bd8b6b1a4e0ef42be8dbd0bbe01bc01b8cef08960eda2efc4e109ca177a6dec20106f631140fa4da78afa01ba6d1c28b14e12c5626686791629349e2bd83790a81204644d85591021201e403855910d11b4e37d85590da533be6938d7b19dd1a0e01c82770c3207046b68e2906ee0dcc00b83e30d0607e410c4d7b8aaa23062a588c09ae70d2400b4d279a4e))) (q (q (ReplayFast.packedGroup 6 0xf6c03786fd01be058c0ef8e190b7a0dec2858181030a309453484928a17049c29f41638dfa084c29b85390a62037c10981fb1c3223c44d5415380422a540a983790042037c37e83db0516054c0f981df086e368c0b1806f043e22045c584c70ec6237c0928a63055a0dcc3508c0316ed058e01080df07b60a2c0f981df00d204742c68d2702c6142c0c08177184a05845348cb50d5a3912285c18502c7047406f812705da32d40b18c3f02c107ce109842d0491054e37e843700420f6c6d1828b01be16f41bd853d109627bc32485970c4e07cc63781530d8e2e520a9c37b0c4e054a0f9c37b0b7a04740f9850a8c9301bc2be864882a7173c0ac8153030e039c00b82af19d131861d58c808a170bac09385b31a65100e145806f0afa07fc10f86491d92084c1ba82ef02422d7a1edc0210dfa037c285805f00ba018422582911d660a3c2d185cd061231840258251049a100c1ff81c917960d1c33383da98c3142c030805f00421bf422582910b461634630803719cb0edc1dc837506c1142e28580210dfa10dc1458da318c2168c2bd8421140a215a65ac42d1dfd142e01086fd18c2142a653c28b194e04f2630c3671d56200a285c6fd0042368c2858c61087a215c6918ddd0b7a0dec1a3806f13de005c0738e088fef1fdc1094c618dfa00846d18c6110ad329e21681eb194d318637e8021051616f46078cab18c216bc23289ab1b8d31861bd85bd18c2123c0c18c050c9114fe43a8b5e8a171bf4010828b00721f7c65a8cab043e01bc29f858d0b46349c2858ccf111914fe01086fd152a14fa667c12b199e12ec2d98612999f04ac25e4cb580421f7c14586fd087a168c65a8d870b1a292c093806905da0ba40988ccf0d3932d637e843d1c31320e3fb821498df0a2c128824d03be371229fc0391bea368c70c837b087a300c52c80d30a7d303e0ef8dfa824f004c49e8693043e049c0374b15855a119c0738127015907ce1bd81f30b66221e070861309212206440854b110d1f5673289e48f9b0a5453843798f9a1f52010c3790041177e58083570b5e177c4e448578dbe152c36e450b991e1a841da40218dfa008428585d7088e169c00682b90842215c676842300d60a54571c1b509f5215e2238a04906b21a424f86fa8a171bf468788570a1620d4537c1b90d52238a41ac83510af008442b48358dfa343c6658b01004229bc590829513e23c5421b883494df33b45e648bd90e2125c4504857917a152c45a4279855a09e236ec8570db9161601c8203852a086c10c858504de080a03dc07b02fa295659f82be949f134450ac61912c126de1a4882692c316f41bd845b1d1e2c42425c4370896047c6d3853c8e9713745204615909607843a545f78a82323c30a43799bee1f7a010c0210bee1bf42238ddd162a15ec1bc8cb491e3004c43ac4651a651ebe2d982a31a651eae3d784970f5514f61bd85bd145631bc29e854107aa15140ff88d90d8d212e41382bc8e97003c38ac827057d19262a085a303fe382a313c18503021242310c2950bb212b41928177061615f40ff8e1b1bb9185625b85ab1ac517de01081030fbd07ce2de837b149d00860f980210dfa037c3ef829f13aa366c18d89e5013a15f40ff8ce50e410c6e14f89d506363a244f2431b853e275457182e883e7008437e80df15f612b414a817703e6078430a831b0e9605b40db805f089600dc2fb431b895a2bec0bb831b19c2285230ac2950bb200e4741821903fe382c74c806e8bef0c2c10c829f19fd0c6e57d84ad02ee111c4b08ddd19c20c2a0f9c21313aa26da010c79f0dfa0e14293858f0c4e14642ae864d0bee239c04a8bd903b637e406f831b0e2a0acc30a862110ea127c01081f311a10c6e37e862717b2076c324833d1bf20acc18d8874906b320c3ef46278c4e1e7a3bac0390b7a0dec6b68c0313de35ca31dcd271d4e297a313c63b116a1dd40ee8c0f111a186c32386270d311d2e14a85d9088e1f742648f071bba168c0d98ecc8c7721d43cf874b0fce02dc31d8849109622d231dc6fd152e21d437e85c30c7610f424f8e4f1c321a7a31dc79f0fce02dc30e863b106a0cf423748358dfa10f441a8631077120d621e83fd080617342628a6f106a21142bd83b31cde083400981f491a316f447848ad83de234244ecd6517051bf637e80fc90d7136463348038516295461746fd90d6200c456889d1996154c2538c3502da1ae437e489d8aa6200c250889c90d703f44018553093621aa456c5530ab2200c4564ed581020932766c57b00dd051608b81449d7f39ec5954e998af6168a401c80301f939f628285bd08b61c3c1a88b6c9cf307bc6ad4e41860a0d441508d649c7313846334dd3848e3bb26bacbb904292ec657a8b1090e72ec42e740d9824e0362401cdd31006332c28288730fbd334622d84c3096e12f471c84e51c8121ce6ba8e14901b2e0c5b5837f1d1d200e668880319a220342ad88729a4b35ac1854cd1893603f24a2cd4312b920366688bd903de334432485c300ca037c4068e4f06b627a45898a2b0672251473e4ac9983227940be8d24928b175c61a8bd90c9214142de89ab00261194766832914560ce4244848f0412082c2708ac9128a169a739c4c1025d39365e2812915b5390e185805f03fe34aa6e9c5591169373e1818afb03360c2c2be8b209b53) (ReplayFast.packedGroup 6 0x366a65bc7830ad932d672c8568994f09ac1184c97903a03f2641c0d10ad12a7e1c380fc91eb1754192465189ea1942084c5d9041e0424192831f1412366c0cd88f50b4609c418548f5953e2c8203cc2bd054223d2039c07300f2242a1ccc39912a10fae1f58c969903282466e88fe98ff004c0674c7780be01a40db4c6f88263ba20f4c783065607a41af4c3f84e23492616c2191d160c7a47ace8d063d0e8e1928c6d063d0e7e1cf83a3072e23d2613c5db19c530962678461142211dc1a680c3183f209c02d4c1986b2113a607c5b10a1e1444601cd65057d2dee38488ab031a1d42213c4271099181e036860687330e644a549bb811e11524c3c9bb057d25fe1bd85bd0f5e123c15f8467019d258e4c3852d12c504260848b7a873f23e41cf897e977f2a6c16249c9939220045d44ad788ba2b5c19584bc96ef2d6c52b8a3896c30a2c1008d7504a12b3e20a849094ab2b3c52a4989952e26243874b539c4204523fac67d0fea01ba063c0c715ea0aac1118b4185de39147324aeb802a0a2c5af8dfc95af11746bc8690959b088c49e4ab786fe34ca376cbd30f062e1a371c5dd133906760ce80ce8d4b1a9437686e2956b16b43d7480d8b5a1ebc1b988268fd716f422d880c8d8730b433d426184c2081a351c6a318fe1b0c3f54063853e018a06cc2ad01b1296e2608c7685af0b5c71c49fd8bb627f2525c5db1c6129162628d589027023c55a453b8a123ad2170c2e10a751ac622f86b08f6b204c2b447318b5e362238cc463159905be23187b4808305bc020400184b60002351c7190d46064c398427b83fe09ec10849738096307a478ce45196d151e2de85b10a8e209a468c251049e09ec11c48c79cf60f540358b3f1d2123062de837b08b634ca456c5051c2922766e784ac91031bf45a04875836e021c0478cff0431188625682950c42390a439c29f1b36217606189128a8f0dfc2a3484b88c6291a402c29d0b7e080416d80e91a3a1c82401c4a1094e1bca3fbcd650e420b123ebc01306fe21d23e7c37f0f5d1bde41386f6877f0efc67344618b6611843ccc45f00b51bf61a4889c873b0dec2de845b1d1e2c7a191c1ab099a2b5c04e8160851f176c4b589fd09c2137c224825d114a0a0419142458fae152c3e741d983f60762015c1ff1ad63ab41ce40218056008437e828f10ba091239dc03915fa281469b8d710def2424008805a8a7f230445c428f91a2337c147853e848f091c5a946ad89922582343c45b0b7a0dec3d78e8f057d19263cc86f680c7018c6cd458d850e07ac5c6457b867a2bf229fc5050b7a0dec69189ef0d16100e2338d470b690c36201854f0619076611181d88a7b118c26c8b2c8a172fd45b044038e86152c39d43db898637b2147c26f0089091601088c683e706c408a41e5850e25f20e7c5bd06f6300c4f78347002e03745ca413d86ae30ba09ac1150136044a03bc5ab13de05b2022c4170b1100ae01088c70aaa22d2010c6fd004200ac03b804509a2032c0f2834903d62012022c0df0dfa0084015804500ee0a2c09e8ca7087a04d452d4077808a00ac01086fd01be0a2c0e7828f0b4e168c0f981df048a0f6c00980771c4a08621edc6fd0042073c14580df008a07cc01585a70b9a2d7c1bcc3491559091667685cd02a62a5c6558a4b179601ac32280130d26027458841cf80420a2c022802b0dfa037c0e781f303be05b411480c116be0d240e241cf8dfa10f40e7859700560084022880304b222020e7c0210dfa10f4022844b051600ac06f8d27195610b410c83ad155905f60be8644808b00ac37e8a9701be1bf40158a4f00420a2c02285a70b9a1bf401580df1952077c0b6813f12c1054e0b6813f019a005c1a48c08827f054c23b40458dfa00ac06f8a4f008a008437e844b00a204fa0a9ceaf15e904fe225828b18de32ac0e78c26808b008437e844b051600ac02281eb053e09445758050808b008437e8437089600ac0228dbd1586100c2cb813f0446077c0fd82ab03b104fe41b816d06ea0d2419d8d171c8d011606f86fd00560084225828b181e011421b8cab027e1a1c10f8ab71c16061409c8153051609142cb8872848b349c4b0415382da308405e8af514ae0dd470e413f82da049c5af8a5706ea0d2419d83d71abe04fc5934045851637ea015c0210dfa0f6c0158045087a2e1c1458b97026b168c65c8a4a808b00ac37e83db004210f45e9834701be2e1c147804d09a60a2c32085a31972077c5af824518dd00ae010850b051e04d40a983db01be0a2c0f5813d0b4609444568a4b00d619141bc802b06d601145df450b8dfa10dc2258447026a054c01083db01be0a2c0f5813d115a10b410a850b0fa614e62a587da8a171bf41d582c30c4e17e209ac021026a142c0a986fd027a37740e78239002214de1bd81f485870dac60c811d183a01ba09ac15300421bf4285828b03d6094409e8c83039e04d41d585410586165c74b450b80420f6c0a981eb027a0a7c5df8223148a3302122c01311ba34b4009812702420ab456f82ef02ee09140b0415380421bf406f816302a6112c01b8bcd19ca33b20b1c28b06ce07b40f9415380421bf46d1815302c6215c502897315f900ae01581250846306c52582ec82c7008414581530dfa058c3fb8ce504160ce41b08d2282c7008414581530b4615ec6ee85a70b9a)) (q (ReplayFast.packedGroup 6 0x31c44df848f1a322cd409742118062083c4c2803b142e0c720d9c9c3036616f42a841b3806201ec0f08a69057606cc484810503d32b0424741b3806201ec10789d7063a270c01d805f00ba1c54185407b93860af401882c5104e0a842d685b313ae275403d8213063a3a2c13682d106160dfc2fa407b857a00c4413820d06721542018c031192600c4407807b14d600c2077c99919ce09bc2b7407b9386127203cca79103900c601880ef00f2176c18f82f300f6067e07b87c680f300c42e080ef0bb601e418a872680f300c407785db168638a42e0829d1572261c10482da806303bc0cf897d0bb60c940d9803100f2078410882bf14d207a2108c0ef033e01e42ed8325036600c44be85b303d31884695419f852a00c60f480ef0bb600c44be8325033e35cc10882bf0b6616b415182a1091e176c390837f18590846077803103d225f42ed8325033e35cc0f08a69185a16f41c04031806203bc15f8c27050207a4151872104220c540f78d9b0bb6196475b863a8cb303f45c1839f06c6132c27f84e1169908462d685b30bb63c64190819f00de35cc1be848e806307a407781ef00620c5410886591d6e0d8a32cc0ef03d207bc4ef86590e2b33ac2a8465981de07a40188eb701fa0e7c31dce33169900c614080ef184e07bc2ed8f190642286c0cf806f09be319c067801306be03f42488031073d14ce387832916d507a607781e900f30af42d685b3058a176c192807914360e0622b848e83d30a040f483150702044c070895e870303bc1c081e88423176c612821087030c5415e85b10b5a0b142ed8eb7188a0846264809883d30a0416282bd01de309c2d685b30bb60c8450d819f091e01bc1c08a9881df270c0f48785042207a414e8a09157203bc70681e10a6618ec6a78e5316de038c17982fb00f6170435f8a6912462b6c68c463b853a2ae40f086bf0b4b144c2d78a3701a114ce10881e91c1a2ae40f085c1053a28240778ba9018603444918517069a100439382f30fbd08462a381e8840b176431d41e983d2080c10881e983d21f5407782050a662cd410d81ef03d6078432c8401185914ce0f4837f0e2a07a4102845784360aec0f0892d0a660862102c0ef0faa07a41028b3505020a1c66389b103de19641fe8efb006108160f483811dd216f43ea876901fa0814549839e840b03f40f48d71073d07a607781e90bb227fc57d8295095a05dc22b8d9b040a1d6a22bc5a517f236344e942058c0e139a0f4c1e901de08141828550840b16cc2d682a3053e0a8469986f7148a115c10c875f1d1601a4036820488af0a7c15185ad0b6634cc37b8a450526325c22b87c493632b1c10d41e983d2084657d8295095a33ac0bb821904da0c2a102c31d09ce1d6a0f4c5bd0faa03bc67580fd042207ac0f089b1057e16cc2d882a3104e34cc72f83bd1a2e08240ff81e9040a330467341e9870e07a465b8c3f14be37ac77349b18b7a0aec5348a4701763a3a108cceb0b7a0b1415e85b30b620a8c1508d2f1a661bdc2448a451362084414082871b3e2a7c68b8cb71d590846108831d03fe061418547d5984a03be0778ab7053a17045608ab91c1a1e140f08547176e36142338a491741151e4028ab881df03bc2278547050226f45f487d51531338e6c28383181f35642464be9956e2fa40f08c03065203bc2278cde97d326f42a38ac785022a6255bc0ef089e325a54cc2bd042e0a8410349bd81de113c4de837f15320d6c66f4a99981e385415182a10fed26f6077844f137a1da41b18a9e937b303c70a85bd059a1eba2a3c0ef0a8e113c10d87d583de0d8c66f454781de113c16687d5058a366c0f080fd137a151c41149bd93b6181c18e4547858a0afc413837f054607845c98d9b0a8e26640ff8a2b070e1e0c54c4547857e0a8c2d885ad1b36116c1668547137a1e0c6688ab7063a184463b8588956f209c1518eeb1a1d26f622d847b0b9a297c63683248fab0b343ea82a1057608444de8e8b19c6081a4dec7d5104e16b4061845b059a2ada3eac0c3059a0af448981e1104503be14a80ee8eb7169415f85b30b5a12222d2ca1b0921071e647813b166903be07785a51572282414e80e3038d16962ec832501de0c7c0bb875b0616181c13885f30b491d6e2ec8325035a0c7c0bb829f0eb6366c4ea8a1b137a1f541be86f68fab176424885450846138c64f8be90fa926f61fb84fd8d9a1242077c5d9063e0c940bb89db09fa2ae4504829d0b820bcc56381c7137a03a422d8ba9140e0cd40778d98838f170416d81c717d629a45608dd91af913f62ec831f064a05dc63b84fd061535ce50d8df101d913f667582028133140c27e80910b3a10542294041813201026b5c32913b12a2640e8a89073d358e286892d988e33a400b4905975e3a4a481c905120624b26acc06b14e5351e009835e9a4b05e432f4d0f8b5a151c1bf8bf91d4933fe2de833914ae22da4afcab913aa0c2a332ccff0cca0d8a407c0c512bd10ae41287fd0856203a67fc4d109a60d8a307c60f06d5339e5b3856c99cb0cac6014823843230b43af8e8b0bb6338a1e5c3cb00dd188657d819f052a12b40f08e8b04da188414f882319fe3a2a671cc770639300e4138c0299bf0e7c07e4b3d967a11e2660c3c70ded115e22b841717c61bda65cc36306be0cac5f180130a2615b41358231019e) (ReplayFast.packedGroup 6 0x11c4e1821180422322023c00f008e0a7c03180150a26055c35f8047001e018c28980151b3600c401c8ceb14d20b441e8821100f60b9425f8a910acd0b4600782cd1386224443e849710a909b643c84971151084614f803100c60dcc443801519d63a8c6cd803106e6144c1e88dbb002a29a40098039043234dc10889af16fa0592102c26d0a7d080e48a8540808f011c0abc5d9052a08142e7407b8a2605bc2b68cb506620cac16783b0808f003c0238a0901762ae40f0829d0f0a00c45b78d5d13da0d1416886be808f003c0238031007222741014047808e0afc2d685b3058a2e4c00786f7002a00c458b83730912066c0d6821100f60c7c4f6860708da1ad45fb407b801e1bdc2898031063201ec0ab421180620a0422c873a808f011c15d800f0dee004c0188ce906e6055e0f5800f0dee144c00a803100720844660832b02ae0ec2023c031001e163415e85ad0b66003c37b8513006200e43088cc106620cac1e883cd008d055e16780ee808f16b42d98a1f09121b1c1d8400f8062003c3e68031008e282440682be82330f447394047801e324c0188119008e0aec0078c270bb6055c4c382d505f60be4037825d05ea132c26f8b1a85eb04640ab8e530062003c2ed80470576261c16a82f905f60974613806f03de0daa0abc00f008e07840ab42d5863e082416a4119801e324c007804703c2055c0f78c270bb600c406782f7041e0c7c192817702320bd44528eb704ba0dae52c83a28233003c02381e102ae07bc067801302323adc1b04119801e011c0f0815713be033c04e811901ee224208cc119008e07bc00781e102ae033c04e80f707021f8a08cc00f0bb6011c17b820f063e0c946138607023200c46308d2285ef011c0f7800f03c2055c15d81eb06d6338475b8031019e0274177822d05ee097452c83b887470ddc1d7436b808e003c0f08157019e02740cf41578062042626486fd08c211d2023c00f00620af42d985ad0b620a844408c931889003e00782bf1412011a077c231196901ee2a18bb30412082c4cc80ef063a05bc19589bb0765003e007807b095a0bec57d80310bb20a544ac8157036d01ee007807b02120e8c1798bc106d608246c043cb81a21afa1d1c07b001e042405f82bb074603443ef43a3974e1f1a1a2c37b19e208042a0850f0a1a27442c442d18a26320c4e8858a8213003c1688c8102110b46007807b03c200c4061810911fe33cc230834908ea28fc521416f878e15b2084c00f00f60aec0f781eb03c2076c01885c116f2042472989870026119c3c382db05b208c4104820b04020bec0b781b7011e353c5d08d190772174c1b0416f85f6394c00987870462119c2e083250b9a353c5d087371a32174c0b783bb06890426007807b03c200c422d810913b60e8c17d82d11486130c27343a380f60aec2e083a303c2297c16843a384121e4a084c0c30576078408483250b9a0b42182c45b01a235fa084c20f0b8207840188cf30c120422007c00f095a2bec0bb82950bb200c403d82bb03c229a40ab830486eb127c3794305836e31dc43a80370ebd084628983a2801f01ec0f581e10422003c534837502060c141e88d30860b08441ba807b03d60aec0f0800f0206144c05f830501da00c41b984910cbe364c2b3437580f60784108800f00620dcc05f83750f8e047c076849913861cc424884e30796232224cc21100f6032c1ba81ef10ad0f2e1e88e928747159c2b6826b19cd0dd603d82110ae602fc01882bb03c20dd401541f5806e0862015ca6903ea16f46b1802b14550dae307831c8423084403d82bb03c207ac01883a319d60f2c067898719c20274177836b05ee09a4411803700de0ddc2a28977092110d624c8708885f38ac44843f3879e2b4a1f2c77b0ea22dec4698850879701ec0f08a690062030c3fb834905a20dcc34c85cd064a276c4e98bfe874701ec0f08211057600c41d185cd05a2261c4bf807b074617540f7837990ae1f921a2c6ab0daa1a7c02187e50dba0f941a286e685a300c406183790fed084603d820f050208442b982d1060a02fc076803106e60edc22c8490870315542a7887e860b047417b42d180f608442b9829305021f1c08f83cb11b10846168807b04221c8404e8293050200c41bb806f05ee38f403d82110e420274140829305a200c41bb806f05ee2da41bd89b5014207ac0f78a49091a1f1c5328ef31ca90bde17b836a85a301ec1088721013a07bc0f08c030502083c01883b5076e0d841f483f3085e393418b836b0f8d09b62a785551165084603d820f0062004c06781b3869204261b983b480f70af455c8047901a00c60238031184e00ec166897d0362083c106828119260b1415e8bf30eba39ac270862c808f00c408480471572282410789d711ea38344028550808f042403d8047059a270c67c40478c2a004c08480311772261401d805f00ba0a4c192831d0b9a257c185816103d6040c6758125008e034465a410995f600c44eb898502120b1203dc07b00620c140f78b1d086a16b42d882a10f6e06cc082848f1ae2148a0d9cc4506a2148a03dc07b006207ac5a2828702ce2e4c2d685b10542275c3db831d042632a450c86071d1625cc2fc837f0c4d01ee018807b0416083c0f081b31b360afc2d985ad0b620a8c4138339042209b44f6860714fa21b2136c31d14be))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4215c5590fa510a619f8343107d0f5e1a0834310550e2615e85b10b5a16cc03d87e500421f1c13dc61107a21bda0cfc4290855033e72b87830c21026601a885e80f7003c04c807b0712067c14f89d51b362d140678c7f19ba09ec4f282eb0c2605dc236845713aa366c0f0829f070213ec21d89a31ac60f5a22bc29f168a27546cd8cdd13ca07bc22b446d898232720cfc38913be067a22bcbbf03c2111c2eb84ad0b4e393c1b083eb841e0ee20cfc19f03c20e2410887c701ee130426c8a551dee05921ebc491138a0ddc74943b3897212fc1f587671ca90e260078a6e86bf08147784289831a062c3f641b38a921c12084c5550c9101ee04c819f03c204240cf81e10132003c03d81b3041e0a2415f80c306be0e046b2816d069211d434c85cd0746169c3098a8486bf067c04c807b03c206cc1078289057e030c3fb83490d321f1a18cc7d30a721f92144c5b305762cf423b83ad188506ce14482bf0366359203dc00f033e078404c807b006e0d7c15f80c3071235940b6802706921a6418c83a28713116c04c8a13001e0c0c04c819f00f60d7c15f80c303c21fdc01b834906e60ebc0028acf08a90d7e14f82bb16561f1a03dc19f03d6078404c800f05120afc061807b1aca05b401383490d320e8c02e831980d611541b983ae80f735940b683490d32009c343837307623a3c16785a904620cec03d83d685130aec4db8b3c838f1bc40c786c4833f026440682bc81db28f46414099801e071c04c803b00ba067c0e380990076003c02e805f09920a240f081ef180605b4009802711fa11d415d8ce5065e07ac0768b67099615b43e24289857a2e642d985ad08da11d20cfc19f04f70a7c6cd8cdd1671067e52a819e8133026414f8d9b0702071c007827b019e31fc04e8b3905d6184c0bb845709f509ee0e384c9163202646cd80c313aa078414f81c7099205b423a8d6506523394013800f192e38cc076cacb074502660e3838901322d140f58b930b6616b41518c7f01da1d742708d33083e361413d8289043503b66cb819e8133071c04c82bf0b5a2d7404c82c5057e209c0f0838901da12b429f40ed81da03fc36040ed8546003c07680690766081c3af4099871202640f78bbe81330e2463f81c706be277c007838918fe337c04c8543154e115a04cccdf01fa0e2463f81c708f20c6404c84ed08af1d744e2849100b6311c55d409998c6175c04c825708ae35f218cc3891cea261c53982bb063214fa23cccdf071211e40e380cf09de028463f8e6b09222764246454382ea35ca1c4c1c707123aec15f453f80421f921c4c1c70992030c29f84751c820e2229fc5b30f310e2606181c70e1e0e2426587c687130d3460f42f7871225320e3c1c7168a0a7c17b44cb998a39ea103c5ad0f9d071e0e3820719c20bda23cc00f130e29cc15d83b30435081e0e38021186e081a236cd35104d0bde0e387de840f071c10381e103de300c00982f70076082c6f5846d1d92244a236ce1f0aa10bde10381e11806004c0b681c705ee0afc23c85ad1a690bde00981e102da003c0dc82bb05ee1cdc23685b906f90bde009800f01da01a41d98ce90ebd081e00781c703720b1415e8b990b6616b415087f708da0bdc01d805f1bd628ac10342f785ee1cda236c37d0b8e173469a847486fb008438142f794e63a3c034805d06fe0bda103c20718910d1602f8206838f071c0f58b93011237d454d81c7168a16cc1508b93180616b42d88344811300ec5dc808904a10d16747833106fa0b461bf8e92838f0b4402382bf038e033c04e8013001e0d144e0846d09960baa236c9c1019e028400985430b723a3a023c29f104e397c02342d1868a172c16881c7068a11b44e081e1001e16e429f8827002e0afc233809d0ade150c747456f967201ac3098ee28a870e0c5da8b3500da075a29fc0fd001e004c0678d9b0a26113c0f781e1197214fc6eb803b00be03ba29fc37f0672082c1c34523827614342ba8dac89972b7c68a8626895b004c28980cf057e366c2d6836b06621eba236c9870b6616b42d8829f104e1ebc1988610868b12740e3c2d103de0784007816d1806004c2898345038e00ec107808b00ba169c2e6846d053e0e8c2da8165090203f40dc86a912ad11b62d1857501fa1f6c2a687d2838f0d1416881e11806071c14f84990a260784439846d1d460f4412c85670b32086224cc34d19a62a92236cd9b001e004c14f83a3070206e4688846d06521cdc36581b90d520e661cc88f288db004c1d18613070212420e3c34505a20784601800f037203f40e3845888c30a5c3af44598e6e1b021b5cd690acd071e289801301da01a402e806b046205bc2b681c708a233941c3434585a20784601851302da07bc1b5829f10e60d121d9c06900ba0a6a1d1c13116710e066cb8a7505d50dae601836b057e16b43e3851307a233421b5cc030a2605b415d8d63068b16d42dc8550863301a4118813b040e085a168c2d1177d0bde14d896485a30af416289d50542359416885b10b5a16cc30883cd078e0af42d985b10b5a275430889b3058a027c07e831900ba0bda18cc0ed09ce3a9217bc2bd054216cc2d885ad13aa1844672803b08a20e1a17ac5dd0b9d0b562a4877085a30f4473d40478b6205bc413400f801e011c4be8f19050200c401c81b10226060412e873a808f) (q (ReplayFast.packedGroup 6 0xa415e81ef00560c62023c4d902c900a603385ad0b66011426680c50052356c01582a1101a08da014c2bb03d60a8c01480471a02014c02e8136846f098462483450075081e01b891480f70d1c1e3843b120d00ae033802b053e366c30a80bf19d100ae033807b057a2d1c15f81e1017e18541bf802a80f716f402280670b66031403d8067040e1852062cacb09b21854198848880f7031448b4045808a0a7c0338615168e366c1c08b450206144c03d85670426364c198849084270494263846907a212f20b3c06d18f501ee70f807b008a019c14f8b45020618544ea800f02ce0a6c2bc8213147a04741778983046e134c52e4237808a0a7c5a289d500ce040c0b3807b001e0a6c2bc8213147a047417789830aee0b0c0bb861500a605842e682370652189a11bc5790a2608dc2cd875f075636ea11bc3eb0b4d084e01b846082cf019c0228d9b053e003c2ee821302ce0a7c5a286150206144c4ea81e11259084e17581510b9d01ee03380450c2a0a7c5a281030a2627540f08b47001e01ec2e5892d023200ec18d416794fa09c463d407b808a0a7c0338b47189a1272022c0670c2a1f7c022851300f6159a022c0670c2a019c0228167002a0cd42fd82370426172c29f421386d607ac1458212846f0114033823706760cd40b3842105a108de022823706fe160a11bc067046e36940228167066a0ccc5a385ad0c2108de022837300ce01141948bab0939059e1988614808b019c0228167046e26742cb89070c2a0b3c3ef423780ce01140b38237058a0cee4e08582858b0b1430a82cf802a004c197834708da07ac3768cd50c810b166a686150a26397c0b74237801e019c371804482cf0114033816713f6019c0228615078e00841e2888a82cf019c30a83c7078a160c0b385b7077d059e00786e2808b387c022411980be01842c5404580ce04645a385b11b4a059c150804506d614fa022c0670232369473c82370072011211bc44f0cca08da08cc119156a2d1208cc06714d6059c08c833b058a07840f78361059e1f7a19dc06702ce1cc46dd8614859f144c1b5411980ce29ac19d804502320b140f7820b06c20ce41bc42c580ce0b1415e80bf0b6616b4699411982320eba022c00f02ce0edc18d8815059e12fc022821b16ce14c42b6433b80ce29ac22787bf073620741b1803b03de2b9c6f54119882e046218dcc330b16336c3af416780ce059c30a4237875e0e6c07e416780f61f7a08cc455006e0ed2067c563046d01ee1e887c680cf01ec067816700c6019c19d8119065210044cb80cf053e01ec031811915820ccc19d80670026059c00783fd17c60c6c03483a3098a120425b43fd8232033c03d8063053e2d94067807b00c60464199833b00ce1024007807b019e059c19d806700c60464194829f00261004560853509960ff42108a03074601a42c585cb087a33e2265c60b13fe0e8a08cc0cf00f6018c009829f00ce059c00781190b5216e42658035110e0e8c392806f042208b40b744cb801e01ec067816700c6019c08c8d9b002a29a419d8013053e221c1d184c5096e12140898aff154e0db219dc067019e01ec031801302ce0a7c0078cc1078a0c6c03483a28233366c00a8a69053e2eb432784890802184c59c8a3f0b9d019e03d811900ce277c19d80ce897f150423cc81504310cee0318013053e003c19d83a315960f441084067823201ec067806300ce0cc45018acb01fa277c448849b10a908d62a985591165019e03d80cf19ae280c1b180631b360a7c0078067020a004c2a284911b76184c4668b3880cf033c03d8063002a0a7c0b380670232175c23c8ea3046a10e410c8aa91b9a290223cc9d5001e0a6c2a082090b4108d6067807b00c6004c14f800f08f22ce411a8b1888f3184c625406780f6033c66b8a0306c6046407e806300260a7c0078257006a0e6c719845316720e8c2088415046a019a08cc1190b9601ec067806308f20dcc08c847900f600e40678063002a059c14f800f076e0ed421b832b097e3a8c10c833b148112fe4ea829f053601f42a089eb159111e6067807b140633e214dc5750afa0c6a08cce1f019e01ec0318015053e04647518167001e11e4167844f00720864048829a88f3033c03d8063140633e401c8d3686770dcc443411980f636a4067c0cf168a16c461580cf168a16b42e4821100f6033c5a2833b054204643e344299476092219dc07b019e0cec5a282a108f21f1a19dc33b0a7d0f5e1eb842910cd0cee06781eb06760a2c654433b80f6033c37b81eb1c4e2d142d885b3001e17742e784d507a2159c19d84cb1d2601ac2118a55097d132e01c85670afe2e345ba8d3686772d142d8800f0bba173c26a83d10ada159c15185b306c60cec210899519fe3a4a1c4c4c10f8d09ee26c8ec2819f01ec13d81ef058a0af405d85b30b5a16c415080cf0fbd09ee13d838913be0c6208cc6f7178a004c08c445790ca21da13dc27b1382084213dc07b0a1a1f1c13d82bf0176212a13dc5b30b5a09ea1dfc50f108a0efa1c4c3890fbd098610d8261042d0e261c4807b1382172c2dc86f7002a144c23280ef04f61844034806d066228921c4c2110fca01ec22b8039071207bc0f089090026144c265836b0f060cc41da44cb8fa612b62aa87e288f32914484445788ae1f92236c56d194e159a22bc38903de) (ReplayFast.packedGroup 6 0x15ce00585730b1b1554136457f8aaa1e8a2b9c00b0ae615f614a8b8d0bb215fc42f4573801605442b986ef0aaa1b722b9c00b02a20084590857510ad0dae0ee80431219085e26485db0b821c3c16b8b1106920334008809b033a1e1c26f8c1283e7035435b88e08017037c007857303e60dac2ed8a4b195e10542be821704360b5c005436b8ae605440f985c3060e0d7a0f9c57302a207cc2c681b11172156c1b580fc8b1b07cc2c4c15101aa1acc47041f38ab203f40f9858886d700e41b58b168b1315cc2aa80d50d4a2382084c109093e115a2c1c00f0f1915f601c857c860f132418341f3801e06c401c81f28aff00d4149821a8afb022c22941f386d607ca2b9c151052a00845388b210aea08d22b7c4c315ad076628881d88a8f004c4dc44998bae12620b7c51302dd009e22f80268a8b18042e2454388b6301a29ac2e50ce9076615581d88a6301b4782424380c22bb2041c0830485050626181411655143e2f68f0107a513b61138ae91c8a245465a4409853616044b584e10811132e2ec8ac286830d0407e44bf8116217a24cc44709823002249c783115d12062e080e908ce3462230c45b17391156283856d1bce1a52217c3e109be13ec20b8ed2881309744fe43fd83463b721f2c45b06a228dc1ebc35113910f2e75f8b2b0d320cac463432380a60c8a1bfc92d002e16cc1bf8492877f116c2e080e31a310eae22d83ab16210ed65c1845b07571c3451b80cc87470bcc6c54323835613341918c5a86f30d2c46e4375845e20da003cc93024a084c34980071cc22b7a146c11f187a131c1f98719051a0884124436b826a034a1a3c2270f690d160bf806e867716f44d54333892e0dd2196ce690cfa168a18cc5db19410c1e4b087ea860b130425c42fd8aea0032168c695161608c40368bae859708943da429f8c9e09ea0b8c5cd02e10a765fa8bdf021909ee4e78ac483df131c09185fe83c316bc2b34063899236c202dcaa712b500a65578020801f00a42a38e1f00b60b2c14f80291572078435f800f17ce0344464400f80b623240148ab903c228245348785001e016c168806319ba10ba016c2271681003e007802d053e275430a8b4503c207bc01489df1d7107be007802d13aa078414f861500b600a435f8513119100b601687de817f09c4054402d801e00a414e8a09157202fc0f083ca801f0bf414f89d51b362d140f081ef060a2f1401485c10d7e003c4f28517158209ec17e80290b820a7c4ea81e103de003c6a786090d320c12007c2fd053e00a44ea81e10d7e17041828b4500ae016c0078063005a04b407b82ef0372159453085cd17460f92182c0290b76016c44842fd80b61f942dd80288597016c3f241bf87ae06fa160c22508510916543864f0a2d08ce2b4856b0a260f4a02dc05b0f0a00a20cec01714d2026c246405b80b607bc0a8cae70041016e02d8151004200a42df82011c2d054601485c1048a366c4ea829d033a279404e81e100b6054411986090d320b020a8c29d13aa366c4f2810302a22c62160c19d005209142e08d9b13aa0a744f2809d03c2005c5608a6904f7375466e42458fbe067618c8029033a078414e85c10d7e0b6c2898d02833b0c64104802903fa078402d829d033a366c35f80d1013a0bac17782ff13e2168c70585a4833b0c64014829d03c21afc0688a09053a1afc289800f068d030e51e856880c70a740078b6f1252038c06181fd002602ec23380ad00c631ca061c29d125207e41e540a998e60c1c25c40a7802e0f4454040a181a22e2400b405b80520a7402d833b0052016c165829d0b82282455c81e1014e091411984c30141029e014805b1412030c18240a18186005c327832c80b700a414e80a10b7e0804010850d014e347402d40a180520a7405080a90b820b044ea8d9b13ca2a846a7805b033a047417e864f1582040c13d86ce858302843ef40a980520a742e0892901c602a40fc8beb1582005a13dc25d075d02a614e80bb068a0b02050c029053a02a44ea8d9b03c209ec19985c10d7e29a428980d10c2a03a46f48a3713c602845d08b2305b60ddc2b28bf7041613bc4e386570e6e1ba2050c029053a02a44ea8d9b04f6215c1998c7f130e394c66e89e306c20284175822d05fe170451b82db04ba082c1dc433384f602a46cd836b0666215a1b5c2130c290cce66e80f684f700a414e80a913aa0784375806281531f1c18c80290b8202a450480bf066502a601480a9053a0c640f086bf0a2616bc42b84c109b2290c13d4347814203a451b8a4316461e1c1834319957200a2054c3190052305c0544319863200a21a2c0db1aae082c088433b804214345d44333853a00b218dc4231d2502a614e8929015207e435f80d10b5e02ec5284319801e2dbc494846303fa0c1c58242458f96091217bc4a5113d0b4624c8d64859f1a8c69442c589a60f2455f8718854715d414d428985120a8c0c987328587200c07e4235846a03f215fcb390c4e0baa15ecb351d8a2bca119c99104663992151c6c505121c6a119c06904663912150c613147e2ce214dc50d1a09098659a8a790acd08de581821483d707ec10a41c7898209ea04cc1c70d4d019e1078098808b143456c8ce680572f1425c4029808a019c2668b19005227540f780450056277c1af40c591e60bdc4a54029808a277c108804513be))) (q (q (ReplayFast.packedGroup 6 0x1934311862b0bd60da400180091286082c10488f30d12251a32bc39901f919266da82ea8c83017c555463b882e162a317c2a913f118b639486ae864b1734192462195f228bc126460f862a179e76a8caa89a72cec6af845d087b273c2be443184ee0dcc57a43fd8b82179a1dac4c911f605b41a88474840f0aa4103432393be183a0d5c5db0356178474a83b5199a0a044d084d309be0c8c2188b9e80ab1abc36c80d5016601546f786a6877f3b741fe819b087a0efa300cc350a0e180461a8ae71df2360c3c18aae8c2b141c65a40cf933615840678d6e8c1f1f9444888c9054a141c5d3460b8a0e2f52300c2a50d7d0d3e1a788008bff144c65e802c8bf728f42cf45e98fca25bc44842d585aa1dda2f3c2a91bc9178e38686b08747093412881c9074501a617d806b00d2003c2c585e3050e297c70881751bc2372c2b3890507a61c3423d45e380d601a42c581d707a6005428980ee86e30f341a483708bab245469044d38bb6134a10bc00f042e2e0c21f80cc89a717841da84d313410ed617d8e7e842f324c10b83b4887f0aa404d843e8ba71e842a4879a87fb003c1fe885b1dba066c21e848101a517161528ae4892b144c7254427892a03f20cfc19f114e109c412457d83aa10a227acaeb002d134e26684631a8910fe1008c38887b17040718d5d1dea283427184e500dd0a9e1538e6c858b108c2d1420788ce3b2a0d4c465002d0666264813e82f736dc0e2413f82da04fa091c1230172340203dc5630b450126024807b087a359a084c08d17d901ee0248e4f0b1209b4010807b02f601246d58109058a1f1a0bdc34d078e241a084c69d06ea23c203dc55901fa0084024804d8a960a8c45e4049887e00842c4804909ea1624024843f0042042403d800f170e0f0c02681990ba9042621f80210b1201240d28b4f0172034403d85c48093359c54b843f1ace10ec6b3843f004201242c4817b033206a414d810882f710fc010804909f613840bd81098aaa170c28c810882f7143468282071a11012621f804900f710ec6b340499ace16241368021087e06946a98049001e134c28c807b007205ec06880170afa07242e9856915fa0fc460d8161127a1b5a2bec43f04da00842c481a500f6134c6a98049007205ec00b80d115fa281420f85e302c205fc09b8e190af9178e2f483f1042a07ec18d417b817217d4086817b02bd13d601385e309ea2f4c5c383c9106e077c165c5150595178e0138b4f018220dc5af82250235013602684d31b7e2d3a2e2cbd3170e1bb41e485c48bab19e45818221172d174e0f881c90bcd0a6e48a829a80930f2426d84dd138e01240378f030b5e03440918e2a8afb03442f18a7d0af90c6e18d8566887f156407e8555087e17ea2b9c3c7002d10262ea85af0ba50cce2638d4302c90bde1998cf684db16241368be10b1209b42ac80fd004210246bd426d8042152c2c4826d0bb2388c63a8ac30dbd09b6010854b0ab2155428c80fd04da15cc17b864884db15542c4861904d917ee54b86ee887f16242ac855501fa10fc13645f5824202e40af45e397c615a411780168bab0f2469845d389a60f245ea862f024a333c2f145c79a7e22922bec57d11b917160ef82ca8b1316242e28555111d17162ac858901fa1554010800d152e2ca41364167844e020c0b383068b1300842c482a31acd16262a5800d103e393c4508497152e21c20b3c16f055a2d7a041c2270cd6396c0b7869d127a059c041430f8d3a0c3a2c0c3c9098a118c3928a61160e05fc2c083ff009601bc51e8ece8b03165c76784328aff089c478457d845e24f229cc43318610ee61e485ed0cda16bc339400d8a320032183c2270d0a1604478400d801e00342aa884f0b8e0036183800d0772016c0ed85590aaa008429c80fd0ae60acc30d86470bea146a29cc021054601f42e18cf9198a2f0a1dcc05b03b6152c159861b0c8e146c19e88bd0d322222006c05b060e156400681db0aaa15f4159861b0c8e146c19e8699111d0036010805b01fa29c40068577088e175c6d1820f14820ee416b8a52860f17142bf41479506033202dc05b02a214e4420405b801e00842c4805b0baa051c559853902a21f4a0a3c5d30a72054439f876f0086226c0c78147015e2cac442405b8b12037c29c81510b86016c3e9835f110a31f41838acb198a0aac6af405b8e1e002c0a885d710d6319c71a805b00fa1f7411a45d582a214e43cb45898b12054429c8ebc8b13054429c85890e7e1e5c2ea8869016e1f9c24d884901fa17d619e85c312360d7a2eac869093603f424c88848b1314e42c445d38016054429c87f28b6f080428b430f95ca0c3c33545a58a1a28e229cc5390b6e14e400780210aaa169229cc5390b8f00842a58559108e0a8c3ff45398ab200842e280fd0546152c29c80208b8b156401080fd0a96003c151879c8b6f155442745a58afe171455987e28afb15543d1887919321d3a29cc5391d8e015c2e345738ba61bba005c00b02a2170c2b985a51136129437d857d06be22e42ad877501f9169601085550a9616944278c75108d1696010854b0aaa16dc2d280570baa31d42e245d58a96171e3a385c70ee5174e22d8a4d1182029463e45c783ba1ce22e2c74f0ef20774021805711a916de00787a318ea1e722b9c00b02a215cc75e45a5850e32a22d0c00f0f2d) (ReplayFast.packedGroup 6 0x75c02d83a9139603fc02a41d78bae13e42668a9d09f629c413288b103ae085c06a820f076e10841948bed0f9a06d40ba817701fe1a4c3604217989629c4458826503e72814210806e83af0fac53841ab8b5e16c4056414d8ba61e52090c11d020501a62838c2b0a0e04742e08ef912ba11943088c5f12b9002e005811d05261c643e3400b80160efc1438295023a048422d8a9700d226841bb8b9b1696106c0eb406988b6047403484e51261048600583bf0299002e08e812105f20bec4ef81f3052a0a4c50e89a109be085c005855104ba13ea005c12105f607cc14989a1042e0a1c0d5829505f2176c08e8323132e18545b4800a842f170428682010ba907ce148800f0bc2085c0f942918362079409082fb05f2176c08e82d305220c9428181d7082e01bc01a844d0232011410d429182420bec4d082d30362079417c85db023a075c1c4829085a7038c09082fb05a606c419285db05f2140c5068a2285a7048417d89a10832106c6344291944e108c27f412182422c2410b814d801e07ca090c0e303621b24089411d85e604740908b090b822b2c62b412182422f4406f85e882430a9474f811d112a003c5a8822f12d223fc179814d063a297c090829100160b4c58581f085a70c740b98119161e06da148cbd112d20bcc0a6831d14be048473882d28243047444a8e9f16a208b44b482910ace16a40908c570ca60db40408ee6852318ec08c8ee6829b053447682a511fe0bcc309881b134212ac1f9414d85220a9447f82f3029a2c3c49f42d391ae1d443bd804310a1053626b8293023a225474f8b51045a25a41798bd10642173409085670c763b9c3e1800b11d223ac46b83df10a104862d785a9096e315a08ec2d3054a05342ed8b510aca0bcc5e8811d1c0e2ea412c411d91fe04845a8822f023a26841e6801685a70a941798b2316a2159415288ff174e3152148c2091965053614882f3064223fc0a685ce85230bcc19088ff063e05cc4d083cf08322d44116829311de264c62a8b24834f069c03741ef863612da0dec1850bf1062e2838c0d044e395c1a38405156505c622d85b9194a08a41a88ce31d1d05760c583128213089c51840b982ba042462f817107b20f4c5578ae700c201ac20e84550bf6168c62e8b690482083c05c85d90d26380c40c8e6502161aa40004187890a376a0b8c15d02e2169c2e885a30abe147c0c38c5f05c610741ea8575127a0d5c3df87db0aa61f920c3cc5f02ba05c42d182e3127a169c2e88109037905c662f810902e22f94257818703de141410482910aea34e2148c3d5083a17da0f7c29502e204245f28c5f128a07ba0f3c1e7002d07be14582d3030e05c42578c5f05ee07bc148830516690a4659f8ad118be04240ae8305165e36542af83d50042325440c8290860b2b4459f8b690212003c5998ab1179a083c34a81bb021e03c4010805485ef05c4257810917ca317c64e895c85a7061c0f18171095e12d43474291841e042c078881d0da1061e0ae852102a22b9c2af8c95119105c60b88521030e05c662f85af0a0e344c0b883b2830f05741698ab1170a061a12cc2f7086906263958761008620b20c3c2d30b32317c20e825917920424148851f0d260cf4615895d041e29040738187031206e43aa87c10e2e172c72480af0c7220e442842d398be05742cf82d30b9a106c25c846b12b90b4e1ea85070ad21a4c5b4429189ca106c520410982ba175c2d3859f07da10742af851f0a422ebc14884c10966042462042918e960c140f18bc483df04a44ae415d8e822abc1958411175e141c46784110e82141c5738aaf175e0cac0f782d302ba2b9c283829085a722fc45b429185221a740e5429183c62f1a0e5c1cb1d3505763a08aaf03de05742088ef5175d07be0f787410a0e2abc573815d03c60e9c2d58411175e1e0c12384b90b9a38ec70580e70921091e051849083df1d0457381e30e82141c5578411175e12a422e815d0d22130c347415d8a0e05740f785d71c7619da0f7c411155e2ebc0f7832b09660fbc3208ae70a0e30ac2e786930b2e2d9c2b441ef82ba141c58084470896382c061822d0b9606f63e087c9092e1f920aec411155e13945d7412385222fb205cc0b906d1033e2bb859e81732f8420781c9080e2abc05c83a7019e30741bc86271c15033e05c8b31081e07242038aaf0d16177c1c68d830b9a17644d2833303de048c4098dc08173103c2038aaf039202e41bc8b69019e168a05cc407081e0724557868b0bbe2d5c05c8577037a173426385a7048e1a040ae89cb05ee22420decaaf0d16141c57b8d01156235440de805d02ee341a0dec645147a0b4c0fa40b98b3e168c2e685d9048e34040b080b902ee06f2207c5cb00ca0da2203c1031b390e360e4823116d238bc6ce43698392003c0f8425b961a16c42f64073951a14c45b3400983ba146a001c37b0b7a3a3a000cae7155e14644aa8b0b000600044a64003955e2c2c57386950392141c0018b0b155e0cac5738695039225542838519001234e419d8c2b133100262168261135a250c1c2895104b614ac2c884070ae21574314865480070cac67a4001881e0004479820b1286083c4a38a8f0caa14bc1c2838d12a2022c20889a507d219846518450800314a41ca80030aba164c2c8894712a2082432d894300e60002001c529081e)) (q (ReplayFast.packedGroup 6 0x12340bf803301d2002c04985c1012a01c452c80e908ce29346a7885b0b7602ec07481b901e2037c38440bb8b76037c5948890812b0ea4704409394fe0d5402d8ef90b762322038c0710016282410385c108ce03a4246817f002238240d483a70752319477084b303a20be4037809314fe004452c81f100960db2049c9a1043501c600582070b82119c074848d02fe00ce5c18b2b0901002e05d80e90b82002c4ef809d01ee119c0088a4d01260aa400780d506a603943178033005a1f1a019c1f100b62242005c0bb01d2170470483a9002206a42338a4d091a0e14049809d0552004c005800f01aa0d4c239835703e20b640c281010b7600cc13d85cf161a17745368dd30c4100ce2e080e905520b640c28467012a004c17c8d5504f6298c037856500e2183c479893b006624ca080c0bb012617040748e09075207f463281010d8107f604986a88017003c00580bb01d2170470483a9002206a42338a4d091a024c06a835306ae016c0fe85bb013107f64e180e905522c8c080818504360a140d9400b817603a42e08e090752119c526848d0126004c00780d506a60d5c0fe862f0f0e002c10d41fd81d2170400881a9037207440c2805b0b76086c58189410e6e18b204cc2890131074607482a9164502ee049800f01aa11cc21f83aa812700440098af5012627a46a380bb17b2151a05dc011069d024e154866303a229fc0748011172a074410485c11c1216ec1d483a708ce260424683a300262bd405d80af067a07c41b08e671dba07f40c2867b00de024c06f83b312b618bc2c0833e8767053464d886e8747076c0e8c2a901d22c8c1fe80130f0e00442e08e09033a107c0e88185026a01bc046821a869f0d3c28e86be874301fc1d841a986ee38240d4848e873f16f43eb438d8a0231e423b4389914a0baa1a3c3470e1a03541c18d8508b6303a1a3c34701a90dfe0528c4686f316243e943718a9a03f2186cb2b0e5902d60d9800f029a02d41b880b1015e0de469e830c86f334f43a2873c86e3115c431886e836706cc37f86f506d3155446143638ac2161a1a3c45b1d1d0cfe0888a691a310ae60cd8dcc82970ae40a583e0866701cc0a841f3853207cc15942d788ba284c1e541718a8a329416b81708013192c00440478982011a15cc17305710c8e22f8370823b047459b431f8a1a12520fbc09f03ed07660ef81d8863b0044726431b8b7a0dfa16bc35707c9019e01c806683d311940f442d18e1e150a13fc3331aed06de61a81ed185e321c14588d117963bb207fc27f01fd020614388ff05e60c7c18e8c3b0bb6052c04081731d0e06da15cc14b0d8509962ad85530dfd08b61ab802882572ee44eb8160819f329c168402f994600ba053c45d162500be4468e4f001e08b40538b0b0aee166c52084e1005d029e11680a7019e130407b812b07e62902067c5d71b1e10e4067422d8a0e175c64f822d1946363a116c5d7120229c413280a70a0e15b4585822d057228f416b8a670a3e2c4c3af84e1134e03844d742b98bae1b4a132c0a70a0e0a946358ba70a1e1802053c5070a3e141c29082650bae029c283831b09b2296c23182b88637175c283845518560e32132c50715ce29c428f849916d21152053cda1120100fe053803f08c61112053c00f007e0c6c4ff85d704ca0c8c200403f863627fc2eb8265067e0f2403e80a7045e0d1c1168631007e2f143398e2b14520b9c1978ba70ebd0d1e26283c9014e333c1ff822d08650cfe4ff85d104210c8e4ff85d9063604e423184e507920f144e6869d08fa170459c40a79d0239740534321804e005a18dc4c507722ccc108418f8ff622ac0c7875086270dec2de8e0911810c162718af08573130425b851f165e0fa41e08b0705710bee25a8992831707b40c5400d81be003217bc35112b90b9604e814f01990a4e2748292829b1e440a6416b91ca14ac4b1403382d600ca171c2e51b15013e1568b0d009d0b761d080fc85a73b9416842bb8b4e083c2904297801e033214acbff09f50a4e4d9848883ef0aec06941b38366216437c41b38a9606ca0aac15503ee00c4421429187460c7a0dfc125044e06fa141cbc51ac2005a139c1ed02a109962048102842f077c65f41f383b605420ebc9bf0159070e40082dc837f1eec5c541b5815e313a0d7c223045e1b8207fc21f0499035e08c89b51955029e09680a68167177c03240798fca01243e9405580f20e7a017c055005e03f202ac5d709f200bc2668a3500aa016c0598a9d151101564ef80548167083c2d340558bae13e4260878b0bae2a7401784f9098228d402a885310620cfc404405580aa175c27c84c1099a2a74429872d016e016602c863d08dd01660ed861e80ab00bc02a85250a422f6453c8c5880ab277c2eb84f9099a28d427d8a67051639c40178a9d06c613040df8055084226cc5208c4b01aa02cc497890307421ff202ac39b0a4a1dfc40b87fd0e3e1d640df836a805f13ec01781af189629c414181f2805f175c27c84cd146a075c02d84c1153a13ec06a802f1b460ebc73889b313be02cc4818830805f175c27c84cd153a035451a81d700b60e1427d8a71052e0a5413981b502ea05dc02a83b7005e08344ef80b3124e0164490892b124a246420681c30a5a0b2406b405589f6175c27c84cd14e20a5c14a81b502ea368c51a8a9d01aa) (ReplayFast.packedGroup 6 0xa2c0188b1f152e1a6400a8b7108c2342c1b98aad0c3202242b1824d1956056c1d04089806201c46938aac802b005401b407180621a6454b845b00e200dc5ce4071807200c43878a9706e62c7c5b88323155a1a641d8815b16ea1a6c3e340318c322a5c1a480310112024c26484c308e600dc0388095184220644e9409588b62cb404a8093098600c41a48a97138a124406a89b306ee08842c58566812b2a5c1a480310126130c01b8473002e0374610834908b62a5c0188093098600dc00b80dd08e613242e680890c3220641f18baf012a089c05685671a4a26bc72885a70246376a056c9c50e2206aa04ac56d0466179c31f89c4806f145401b409380620d2430c8a97176208940ef84288113022457b8094811302240188619152e00b42e68b491c4205dc18a860f0d360884185408981263814044809580620d2458880bd01a2005c01883490c322a5c1128efd0ada03541e784d30b7a035a049c3490c322a5c710808916222af405e824d04a2072400b40898b9a2b8201bc22501a900c630c80930112186454b803700620d24349866718aa031c14e8c3a811300c41a48089159a1864049c2d70f8902261a4845b0d720d245d8803700620d2430c8a9708e610a400b80dd0126022440c8c208127234411c805f07f1022606e8619152e1a4c58a829d1606094201bc031069200dc333888c806f0d2422d861905ae00dc4e788fb002e2bd406e8095091a04340bc8d18806f186416b803701ba02f46ed84b1026612440b983a9021900de1a48b5e8067005c34e87b28063186454b802d0062189c01b80890c0e00ca044c3490062189c01b80890692186454b8af5044610a2044c45b0c322a5c01684290be20b84134830b044636e400b407181ba005a01bc031069200dc038849101ba2d7a038cb2b1706189c2738415140900de1a480bd16bd00c601883a90692077c6b68016806300b454b861906ee00c4019834908b61a7401b8af5002e037405682e3085100de1bb8a9706921a741d48c8f0022088c1778c8d08fe08da019ca17169a01442fc824a80632a5c1d48c8f069200b40bb818503022bcc08680c705720c0a016c031005a04040498089006600dc2e0845b139e0a7c52680e90c1100de58f8ca5175203ac22d813d149900c601880890126116c2e08101139e00b4071829f038900c607180330112024c0388101005a170422d80311752273c13d829f12460cd438781b9001e39dc2f1847b164e173401b820f00762ee46c8820b00be0184045824d18aa169c1ee8363004a05ac3914037837200da018c0e3006200cc0448093020200b42e0845b17520a7c73b802d08b611ec5ed85cd0175038e071820107f9038e080891281772d241438e21052100ce0808033038209dc22d8dd90cc5022604480bb020e00ce01982a7086102ee05d80890c32038c08085c108b62c7c21481e903aa2bd2083c0bb011209dc049865c81770224071845b152e2f741038a8a8113022405d8ca5069200cc060801703f2116c04480bb194a041c5cd893106ee0ea411b4107811202ec01687df005a2a5c6528e2d042902ee044803308b602ec0e98474817702240198093020200b426484c308e62ea405d80eb801e39da05dc45b149a0dec754885d0d8e398c1d84033952e024c080802d0b82116c05d8b1f175208a4019891303a1022622d81cd011201c40838bdb00b603aa044c0890202073422d8b5b17ad08565c0888c811303f410a845b0b820734358802d012604045d4851703aa046c6a78089057a0e0c035813105de1f12044c215039a2f6c358845b01120404049802d0b822ea428b81d5049e0fd440e4215820207345c1809300e200b42e0845b0436041c593805b01fa2ea46a781d1042a0cd43208d110ca2022421481310db623fc04c80c48437024c080802d0b8209145d44215839a024c080802d0b82116c5d48245020e085456081d0842b02241c341cd8126040401685c108b62ea410d81cd141e16da0e6c21b02022ea40e68089040e024c0168263050a145c5b0870f19be31bc10a4285839a04045d4821b0a22392a131c1cd0b822f3a10dc101039a17040f442078202170422d848f17420ca46c2845b17522ddc56e800a839b024c08085c108b603a40e6864f06ba005c0ea811b03a7003c0fe41cd994a03a455c80cc83870754127413d81d20a5a075c02d164e222a049c13d0202116c5bf8ba90a12151c4e440718202170422d80710126038c16d8a0f16c5024e03881010b82024c3278ba91622116c00781fd0182270c00b81cd03aa074c0e18249049e380413182e501d62a8a0fec00b0199074628b827b0af9040601682a50fbd00b601685c1020106a626c870a8203172415280df0fc903ce2cb844e81cb15cc00b8dc30e1a0d346a640d58ad23b442b640bb86922c7a016cba90a26145401680e9002d00b6016845b04522c7c5d485c1063e00cc079402d97521454289801708b603a4060800b08ea17340168ae10b820b42016cba90182002c283802c806f037c04c80c5105100b638780e90552116c2e08e0917421a6420f802d0a8e37645fb82de805b0aa422d8a110d3203a42e08e0913662e8420f870f163e00440098461037229346a7802d017615ac0e881850bf200dc22c40bb97f20b62049caad00e317345d1403381d2119c00582070b82)))) (q (q (ReplayFast.packedGroup 6 0x641c5894c8033254432e839712950016001802d047600144a6853307ee113c0488d2d0116163c4a3894911e60954510801b12950016019890b004a000c016823b06ca01046888641003e0c2400e8019128223cc002803c808300940018df3008223cc1c980fc808338fc082808b1cd6114a00fc365089e344432083091292007c71f8105007b022c27e401f86ca23cc00f8473018a03f200fc58f0b3a251c12a8395003d00960018b1f0fde116c016802300662e0c595803d004a04c432e84890b5a2ce405d402580d634445d7804701c2365c01b8175004a24744a88953121624ec020894e808f12446b5848c807b2e0c0198023005a00f40c1817902fe043c01b891d121624ec49980f5012d00f65958b830cbe277401181bb00062c7c3f7813108b611dc1f7803306ba0cbc2b38021004a1d22019c02317ea000c01680331bfe322c01e80470e1e00dc32b403d8046322c5fa8003007a011e1ae8329192d00f60168023006603246ff8bf5022602f402880611916000c22d870f0d32277401e8489087a0a4c00b8daf066a22442f68020807b121c54f40339706008c5fa8003005a2d4c5fa81b9006600dc07e8399018a02141fb403383722fd43f78a870bfa005c19480fd0d520e3a011cd3d0006186401e80230fca1efc25386c08047116c5dd80c1004618642688003005a011c3ec803308b62eec2688619025603041948d330b5a0e041c48491082a325a023c033065234cc2d682be807b329430c84d1162200b422d85b91d1e0ca40608a6b0046000c00b8033140e075408d871d17b205c2011c619005a116c6cb8d3d0182053c01185b9194a123c1948017140e070a011c211007a34f406080d10046032c0a48619005a365c3878e6b00ea089c11282af002e03940238d1f120901d630c802d1b2e34f40a48e6b1e2e0304068814f0006116c126856d1906097c346836f02fa0c9c27081a8807b34f406080d109a2173c011814f0c3200b46cb845b0bba00f4126856d049e320c13e8be51cb216f44e7831a807b13442e780230bba34f40a4802d0be230a2011c28b1a7a0304065814f0c32000c04a824d1586175c2e880230f062f9401e81390a7d00f600b8331044e15cc1e880fd026e0174688803b070d008e69e80cb029e030404a824d099600b456185d1000618645c7823b0046089c07e842b0fc9008e30c85d10bae0c0406080170292053c6cb853f05ce347c75188e5004633b469540238042163c011807512722554164803c80eb008429588c2807b1e9c35d81930f59008e0118935122225d44b3894912f205a401e807504a6102c2f74071939e0b2a01bc0990b121a8a001c037006200b44b085cd139623040088313014a358c0738d97000600840634003805a00dc5278ea900621ab422d80031656230418980e709ce276c4b085cd169100de0078031005a387c044803704da01c40498b11019a027c04e80ad161a1f92056c02d1c3e022401b826d1191024e70f802d011200dc13684c3112101c670f802d011200dc136889108b608a4044817b01ae0a1c0564037811201c41a48a970162024c0bd803701af077c1464093816201c41ab800f0062024c2618b2b028203341c6809f161a1f4a049c09300e102c60388357116902b60078071069200c454b856f11be0b9404aca3304a1022670f807106ae2a5c22d8089170602b404a80d7004202c444140ad8112387c10880ad01af37cc5c1800f00e20d240188a97018203440bd82251dfa00dc2b6841d136a03dc172824c81632b2c26c86a1191e0a52056cb83001e00c4066809d01ee00b42c48890812b02245c1800f006201c4066809d01ee024e1ab88848113387c018807106ae024c04482cf00e20d5c1a48a9708b61344114817b018222ec01080ad023e00da044c071001e024c70f8031005a0d2454b845b01620224114817b018200543ef869d044600cc47882e501fd022670f8093012a00c404440b1812a003c018802d09862cac0588141019a0e34272809f018f2ce43f240b19656130c04a8071152e05ec060811f015a15bc09287e4815b089477e80ed1562350204aca97005a162401084d102f6089477e8579002a2ac46a087188127387c0168093012a162426882f4812b024c70f803111861c2400787a500e20d2419e845b012a02bc05882290619025615a861b0c2e191c312851b0a92076c3fc87e1061e2312049ce1f006201c41ab800f0692116c04987950fe21be444c87d1012a0c4417886671105025605780b104521cf2049c093112e153c4494093894a06ca038c00f163e116c0188071177a026c04e8ca50e1a02540168aad0b9a272c38781b913c20e7434c8a97185e024c4d180ad1352124415080bb86f21f92049cc2f006200b455685cd13963294049839d0d322a5c1d789b301762fd42d383dd107502ee54b8699075e26cc58f845b00622ef404d809d012a2ab42e689cb0e1e32940dc80ad8e6e0df412d86bc812b003c3878b1f08b600c40388bbd013a329404989e1155a00b434c832514be31b4586888c81270a1c6528b1f0d3200c403889e104822d04107845b0e1e06e40078bbd01361162038caad0b9a272c0188a97194a1c3c038805b011306e404c88e280e30a1c6528a97005a00c41ce82490a160942018c031155a17344e5869900e20084445407180e2) (q (ReplayFast.packedGroup 6 0x9fc571402b89ba04a401540558a0e00442b48ae7155e00041a581c9002628a45b48e1f0bb6233c7608aaf06ae086401c825880a3141c2b4805115cd004e5738507002215a4134801300a335245b34013955e00041a58ae70a0e00442b481c90ace0f3c34582690026387c2e680a50d3a184c037805105e60c5c76081f480a304b407b85dc80272f142e68aaf0bb202a4052812d0d3a184c77c8b38802300042e68507155e004461a88e7178a004c2ec8051014a02fa009c98b03dd00465578001069603b45738011017215e454681c9145235241184011955e00041a580ed1c3e17342838ae7186a30ac514807301de097c1378219075200e447383570a0e100c00880131c6e091a009c18715dd004604e80f717de1f92000cc3501da029c00080fd1c3e17342838aaf002e1e0c0b280a106a22a3425e81ef0b2e05fc0178065147a04bc5b985ed05ce33642428055010e003c069810f093900062e680ed014e000425c84b7155e004434789e8800300440008ef91d8100060098aaf01da27a400880a70b9a00040788b4b023208645d8803a81e3004c00880ed0bb2014405c8a2901e1014677c8c1a8003352455780ed13d2004428385690ace12cc26c8001017214d44f640018a0e2b9c55789e904c203f42e6844f01ea20740b58bb9130a083c0b0800100a21d0c37f818d113d03d60098011176103c600980110b9a12f414184b081db17342838ae70a760f24305840504d607245e280171c562c1c18e812d0846301423685391d250106038804106ce0116283804501da332c2e6895d0b7a3544588404595ce14ec1e48045186a28a45e2867281db173428380a7165e01f42988a8d097a16f43dc40eb8b6a273c413869d055e072c34140e98cd228a2067c0d5019e08ac5b340e78a0e054467e8333155e078c16940e5868603f201fc2c70b1200fc3f940e18a2a004411782ab018a1014642406b84ea08fa01fc0e1058e162439f803f108201ac3b7805701c7010c46b406b8a4e170c1028235051629c444d8497000a21a201fc06b058e16240708527040a00fc3e940e1858e162401080e10e7e038c072876f01ce22e42ad8275001e03f43cb815d039e1bea073c07d07922212072c0e3058e162401080e102ce1f4a071c2c70b120084070850d01c61f4c2f68307110a0f4434e40e380b6076c16385890e7e210401080e10ede038c306829905661682071c043047e08f413a821d027622e2070c2c70b1222ca06bc00f0ef9032e09384f4819315241b440c78442097c12640c585561ef2049c49b012502ee4ae8039026902c60bb89e6815b06dc05880ad0c260d9c6178c87051607b410f825101760b1419640bb882a1fd42fe40b18b6230aa056c1631b920a9435f85090b5e13d40748ba0814b3274249409787c620645f681bb0c920bfc17540958a4200bc10784bf0575024e2508860801b226c006876a811316f41bd89ef03e10216078810b0e1102060dc873680f3118c1bb84e3091101d60218c5280e301e4035c58300ea01ac00c888480d701d4035880b005208b419e807110a901d6035880b00ea22140108151005208b428383550696215424f80d50dd2072433f87c680eb01d43b2800d00d6202c01085550a96223c17e888880eb01ac40580df04e622142aa801d1b46223a035c06b00ea01e670f889080eb01d4442849b0942215443e815103c60ed2035c6e9094e128c035889080eb01d44e085cb1112152444740758ab22242038cc910e5d01ae4ef887c80cf0cc41d383e90d42019c32e8cb108e22b9a033c3e906b5014602889710b2a2632028c5910b2625b2026c4150689012668d8780808f1a743de80168083143447385bd06f6100a01ec1ed010100de09282130ce2047c56f403381a217b2012c2270b8d00762ac80fd0037008400d854b003a0a8c2c6401d917a006e2c4800d0046293c2a58772801b003406f8048801b003400d823b0a9600743ed81031112007e109812506ea1a74177401d8036134406f8559142a03f200dc58d1ace0134010401981be162200ac00300461c3c5c180150c660d4401782110a0e0064608809f017a311c0e3842f120900660f382c1002d00566f98023000a26245c1870f0006116c00a8b5907d2006469d8845052900660028027004626245c1870f005a116c00c85bd0a1a31f40388d511356209c15740198e1e001400a83e90006008c4c48b83005a116c59a829509c239943dd8078802b00145c18023000600b400a804b0032137c270806f04223c0c56c85a916e2003c1a34019800a1c3c1fa8b830006116c27d829502aa12344e285bd04c2084200ac0050e1e000c26483ff09de1b9400c8bfd002a008200cc4c9000a0ffc38780030dca2ff4464801581a215b41128320800b00940118003005a00144eb8a1b002a19742488aa7192d00560018025000a00cc011802d0e1e282c0dc86991122162407e801907ba128441940058046000c0168005002a0d74661832f003a006c5658890803b000c1ae832f1986008c016818f003700842c485ed0fa5005600280250066008c001802d0e1e00dc34c80fd0032224422d84750b9a1a6406480bd0e1e008c001802d0042162402d8015105e0f742278d110c82019c0848af50226095c2438dae803326cc12b810509222774366839a800b000c002895101fa) (ReplayFast.packedGroup 6 0x24001806a81b3277c06b8067186a0ed206bc06d06e20002033c9a713be021c26480d701b223dc209832914ee27645c1845b01ba1cdc241806681bb116c5c184f109ee319c664819c80cf026c033804481b7027c03840d9872203f206bc3a501f903562ab80fc80e312e403840d3897601c2067c4bd00e1031e1e4807081870f3c03840bf878a01c205dc4db00e102e626e80708167136403840b1825a01c2056c12500e102a62348070814f11ac03840a5898601c2050c4c100e1027e231807081330c5405840518b9602ca027c0e107e2005c028809d009d016e04f88a3001e02641788211152a076c02d8007007217940df8072813f089c1084099994601c204aceb100e1024e05980ac8003000445d408980021db2042c0010109021e000870880f3000404c40738002063a036c001118501ae00082d480d300042e9406380021a5a030c001033d016e000889080930004426403f80021d3201ec0010eed00ee000877a807300043fd40358002232a018c00110a1006e00087e4803300044554011800221ea006c0010ea1001e3d28001801a037c003822d00010036003800d01be018a006c0df0036003402b8011003200fc389875301c61ea2016cd4300e100a622e807080430f44038401f87ae2aba00dc0070036037c000401b8052008400f80068023004401680070036000401e811c803700441168006802300440038e130035004606f801900622214003806300b6003c5958011028d00c60168007006200041478007005a040c00fc01f00e100c66868120805b00b400c87df00d21f4a016c007000200a6039800714020f6c3e2400d800e003400dc003000100360168007800e09cc030800704e600340108007003200ec3e9400d800e006400681e51d790036006803f00321ec424d801b01f900360038273003221a2003c5c3000e09640038031009200340a881e3012603f4014868b0696008476d81f30c06218401a87e901ba21543e082790cfe02bc0c48c510e5500d60038035001a0b1c0a8809301fa00e40f180290d160d2c0108edb0a0e02ec0d181ad03360a6c2338ec10b0a03ac10c85ad05022af418a80ef01d21352018c0210062126c07e800d155e0cf476d8049036a001c24b80711d3a1f22018c00d155e0cf424b80070062012201ac00701be1eaa003c021001a001c24d80fd155e0cf40178c350696127c283803500920cec035854f0e0e19fc648874e80d71c0433f8c910e8d00d6003800d005e00d424d80210a9e03f43ed853d01cd00d6006802f0fc5001e3e0800d005e21e400380211db633ea003c0df001a05440ed882d00921d84017887903e6183401080710982001c5d2872b00d61fa2006c01910d201b40068073099a00640108035106901ce00c87d280db0064611400d80c2126c07e806d015e0032036c061093603f4007806d00b62a0c069800c80db00640368ebc801b00e4006811480db126c07e8061009210ec2bd8c4e80c3006441a4049801e1e7c00c85a10a0e003c3c48049092e239c3c7846700c200bc3ce854f0f4501962da8f010bda0cdc2f682270321018e54b800080c30dfc526405596b6169201dc03b00e101462678c08808f00e406d8110808b12dc038401980320114256401d8d2201c200cc01901be2f8400e4045808a037c00e4045808a0062020c4c700e100d60d285f500e2049410980468063324439a401b9dba003606f801b036200342c480408037003400d8011802200c454b805b0b12170c01a82b101121ec401f858506bd00d62c480d70b1200fc1668796803700342c48ebc801b00d400881a5003600342d887d3034600d43b18070801b00d400881a500361f4c02881a30b8600d400881a50036008430c81a1032a236c60e80c30bba0154006849710d101560ac80c680a300840d0806d0e3201c201ac1a50c32068402884970f82186404980fd006a170403c807080a3014402a830500e101560d0803500a306943e44045904201c201dc125098e089c0df82ed1a7e090c452400983ba002201acde31d09000601a8001058500d6000805100ca083c02a800f002200ec010816d03da18cc5578ccb133e2bd401a8507165611dc03980d514be0c9434e85f103ad00d601d8011004201940288ccb15ea07b40078aaf133e015401a863302da0004595807301b206ec06e810e807701440f180108003014400881e300220ed4008805100ca132401d8ba50042141c0f1808b1772003c02a8063000207b402f8db3155e01146968061145239f448240458a0e03bc03980450b9d01ce28380ce80c71c34031406581fa129c039801100ca00041328ccb12ba22b404f8b8280e70b0c032c01100ca0d446b6895c80cb1a640384055802200845578c3519dd01460a880108057131403840018022000407e802f012500060088157004201445738aaf0056141c1308dd101fa2074000809480a32b9c01585071ba200bc6888641061202e458580f319aa02543af4037805e27d2015c1e303da141c03e852318be0cea008cd67005600443d8803f00421f4c01b8070808300fc3d84011802203f2015c0fd002609b4250889a80270c640384011893621a2000c07100822abc000834b01da387c2e6850715ce00442b4856703922f143458013017228a45b480550bba00ac028805f04ce08641d6803909b2))) (q (q (ReplayFast.packedGroup 6 0x5c0588b0c800f0084012800b04220054000800f145a001c041800d002232640184021803e00941088015044e396c34d809913ce39140c0820f03ee021200fc211003b089c174801d0cd9005611380150b6215b400ec0210d390056113857f15ca391402f89e704e232ac34d856b078e013a005c18b04210026016800300a6002400a801d08820ac40088005189e0cf40058210803b002400a802f0002014c001801c802b00240ab8014803b00c4008806705620014656401580a60ac4001800500a6000c15a861d0c0a00ec0088015001a00e400c80750286027c1088031022e031c0674015801a00e415a861d0c0a00ac0188075003100260048034801700ac06383fa801300ec02982b10012000c006800b003200144fb8211013e02840598045018e01c402681448017003401c8757002100260048053001601b4108858f0006004401b8001155e2b9c19e805880170844009809f0012014c00185bd0a1a16d401d8011055a002c00081dd056e212419e80e512360962005c8e719f1002602980030562001601480108007387c00480010006116c03480050012000c70f80d7000203541088c7d0016009c34e85230069002e007845b001200140018e1f01ae16f453d800101aa002c02b80150f460124031803d007e0dac021801d05ba243a00ac0090006387c06b8575145601aa005c0090006387c06b800b09a218641cf8040800b387c0048003002a0014028801300c1005670f80230012000c06b845b142201bc00a801f1b86076400d406f9c3e0024001800101aa2a5401a406b814a0102034c33d06822844018406783ba00ea020c00900060102004c00900d5007e00e82dd00cd002670f806f0012007c3878aaf00e5007e00480c105ed002670f8069010e0024001807706a2007403c82dd003d01e604d8443107901de70f8aaf042101be0f6800880d3029405e82f71559019e0dc807912a10186227806111d500265738008803f24dc07d80f911f2275c4a840099c3e0842001ce1f0006280410840039c3e000c007803b000e387c22d8009015e01aa004c00100120cf40528474801716ec00f800b1df2084200fc00b003e0842005c00f014a16ec00d802d1622019c556800b03fa0a9c0a94067854a035c63e821080bb00b400d4053801e001a020c45b182900b605680410b9e00b402980c500ee0174053801680bb010403b80c5004a01c406784f3018e05840af8d4b002e026c2fa8737010d014e01680530166019a029c02d00ba324c02085cf004a01bc038866f09e6058403d82ef00d21a7402f80bf00a501ee60589f3017e17e4349406f804a16cc17781af1321017602080bb01b500b602085cf004a040c02e802d0186019c067842303c1017660e82ef05da16c44c7402d808200940818077018a01740b0815f11ba1a7400b82ef005a026c2fa81bd010e01fc39b405d808201f42ee805d00ce05e4531405d80fa0104037808d011e01740128103010201ec551408180f60bb2037c06f11de05dc245807080fb065c0d34077815200840674025815a009426680db004a324c3dd8210804b084402080ad044e096c2e782ed0186016c01285dc80d30bbc176818516a9019e056804101a501360188043007500de2a480348053001c05b800c803b007401b835100d200a4048808b00ce23ec1ab804c80cf078c0f5404d80ce01a2014c04d003a0d641ab80370a0a114c209891e803b01a4026803700ee0cac1f486a106ba288403e84490052132404083bd0a82080c05c801d0d1e2fc410b4081805213240ff81fb04ba1a3c05c801c80fb01dc1f483bb00020cf403e800f000e00c400684eb007501f603b832b07d202241ae40778102000403e80d5074e00dc03484c9011201dc0cc8bfb03f62e4203bc4c900ee11dc00780cd013a033a044c3a7069201a41d68037106e07ec2a08c9308f10206000807d0006035203ec04d006901a60268069016a000406a803480d300dc1a483a708b616f475080a51622026c52b8017141e2e42028c09500090136028804d001e00dc03485bd00fa0204282871c81030134028806900fa00dc2de800f0e3a00dc6ef804d00d216f4017835117b217cc228895d011611c41bf808480fb00dc2de845b00fa0d442828b6c80fb00dc1ae8a2b0b2e02942e74069806e0fa403e821080a30144026800f006e116c100806906b20d34400866303fa201a034c20106720d745ec8a7f12b9014601b8051009a008c034835d07d2110403e80738206006a034c0691455013601b83a7009a05ec0fd854100d3165c561404d806e0e9c03b844b0692111c1d680a508ee01343508c7512f607ec00b813f01360204043404d819e011404e804d03fe14da01bce1f00d20cf401b80b50002003c0a680730c6e0222039c00301ad00de70f80730126035c1ac80368127003c0038a9500760cf41ab8637000101ce0078e1f000e0cf403984d100a20004011803b1dbe0022039ce1f001e01a4003833d00e6035c0008349086e112c31b803b0036016c0654073801a01cc2fe835706b2024c505803111a600ea049cd49012502d61ab8c1880d700a4052847680d3109419e80d9088e0d5c4ef8001001e01a405a8637002a01aa05ac00f000201a40648a971076132405a8c9303ca116c01f808900c6190c31a83e6816b003c0008069016a) (ReplayFast.packedGroup 3 0x1c54a8008800f001c006c0090035001e003801a8017001c7078210800f0844003805b0039001e0128211000e0a94586800b013a003a005c21100161a6c11380071976396c10782a5001a021404684ed04123802006c211000e0a9458680250146003a005c0250422001c00682a5161a089c65d85c50016003c05580a300aa32d42d48e01002a012c6f183c30ad6105c00b80850296025c47e804715aa204200bc20d041619aa00acbf517be0212007c2a5161a089c65d8c8901a200cc65a82fb00a900361528b0d044e32ec04e85ff002e03440708cb50b7e0192003c01f1a5a00941088227000e32ac070816f0d3a)) (q (ReplayFast.packedGroup 1 0x14c00d800d00760044108800700ba0ac40048019000a002c0ed82b710920cf421382590316246c0648000801b08ec00640078026001a004c01b006a) (ReplayFast.packedGroup 0 0xe1f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24350 : (runProg 6 (evenMask 217) (s24350,get4 s24350 0) p24350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h66 h69 h84 h92 h94 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R (R u61 (R Z5915 u28 28) 61) u92 92)
  have u44 := (R (R (R u61 (R Z6555 u28 28) 61) u92 92) u108 108)
  have u52 := (R (R (R u61 (R Z6563 u28 28) 61) u92 92) u116 116)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s24350 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5665,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z952 84),(R Z1975 u118 118),Z3449⟩,⟨⟨(R u71 Z362 71),(R (R Z5824 u45 45) u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1213 84),(R u107 Z2232 107),Z4502⟩,⟨⟨(R u44 Z564 44),(R (R Z6891 u28 28) u92 92),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1600,(R Z2505 u108 108),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R Z7745 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u107 Z1808 107),Z2864,(R (R Z5362 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5703 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1053,(R u71 Z2022 71),Z3572⟩,⟨⟨(R u65 Z422 65),(R (R Z5846 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1270 121),(R u44 Z2259 44),Z4744⟩,⟨⟨Z631,(R (R Z7097 u28 28) u92 92),Z631,Z631⟩,(R (R Z1655 u92 92) u94 94),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z5001 u63 63) u127 127)⟩,⟨Z795,(R u52 (R u44 Z1835 44) 52),(R (R Z2926 u116 116) u118 118),Z5415⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5742 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1103,Z2070,Z3762⟩,⟨⟨Z473,(R (R Z5867 u63 63) u127 127),Z473,Z473⟩,(R (R Z1338 u92 92) u122 122),(R u126 Z2377 126),(R (R (R Z4825 u29 29) u63 63) u127 127)⟩,⟨⟨Z663,(R (R Z7401 u28 28) u92 92),Z663,Z663⟩,Z1724,(R Z2662 u116 116),(R Z5047 u53 53)⟩,⟨Z811,Z1899,(R u121 (R u107 Z3060 107) 121),(R (R (R Z5550 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5773 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),(R u121 Z2119 121),Z3868⟩,⟨⟨(R u107 Z526 107),(R (R u61 (R Z6131 u28 28) 61) u92 92),(R u107 Z526 107),(R u107 Z526 107)⟩,Z1484,(R u107 Z2434 107),(R Z4864 u53 53)⟩,⟨⟨(R Z702 u94 94),(R (R Z7594 u28 28) u92 92),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1763 u66 66),Z2758,(R (R Z5276 u63 63) u127 127)⟩,⟨(R u84 Z892 84),Z1931,Z3326,(R Z5584 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5685 u45 45),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z997 84),(R u7 Z1990 7),Z3501⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5831 u45 45) u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1220 84),(R (R u107 Z2236 107) u108 108),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z583,(R (R Z6922 u28 28) u92 92),Z583,Z583⟩,(R Z1604 u127 127),(R u121 Z2541 121),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z758,(R (R Z7754 u28 28) u92 92),Z758,Z758⟩,Z1822,(R Z2875 u127 127),(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5707 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1060,Z2042,Z3620⟩,⟨⟨(R u65 Z430 65),(R (R Z5851 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1277 121),Z2323,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z638,(R (R Z7132 u28 28) u92 92),Z638,Z638⟩,(R u65 Z1689 65),(R u52 Z2619 52),Z5019⟩,⟨Z799,Z1848,(R u121 Z2955 121),Z5458⟩⟩,⟨⟨⟨Z288,(R Z5748 u53 53),Z288,Z288⟩,(R (R Z1124 u94 94) u118 118),Z2074,Z3782⟩,⟨⟨Z482,(R (R (R Z5871 u53 53) u63 63) u127 127),Z482,Z482⟩,Z1358,(R u126 Z2386 126),Z4839⟩,⟨⟨Z679,(R (R Z7444 u28 28) u92 92),Z679,Z679⟩,Z1740,(R u52 Z2667 52),(R Z5052 u53 53)⟩,⟨(R u65 Z843 65),Z1905,(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R Z5571 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5778 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R u121 Z2126 121),Z4010⟩,⟨⟨(R u107 Z535 107),(R (R u61 (R Z6547 u28 28) 61) u92 92),(R u107 Z535 107),(R u107 Z535 107)⟩,(R (R Z1495 u94 94) u125 125),(R u44 Z2461 44),(R (R (R Z4882 u45 45) u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z7689 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1788,(R (R Z2767 u118 118) u125 125),Z5296⟩,⟨Z899,Z1951,Z3353,(R (R Z5616 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5692 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u84 Z1017 84) u92 92),(R u71 Z2007 71),Z3547⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,(R (R u107 Z2240 107) u108 108),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z6992 u28 28) u92 92),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2548 121),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z775,Z7798,Z775,Z775⟩,(R u52 (R u44 Z1826 44) 52),(R u52 Z2884 52),Z5403⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5730 u45 45),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1070 u69 69),Z2058,Z3651⟩,⟨⟨Z452,Z5855,Z452,Z452⟩,Z1288,Z2334,(R Z4791 u45 45)⟩,⟨⟨(R Z647 u69 69),Z7158,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u65 Z1698 65),Z2652,Z5036⟩,⟨Z803,(R Z1866 u108 108),(R u121 Z2962 121),(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5752 u63 63) u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1128 u94 94) u118 118),Z2078,Z3800⟩,⟨⟨(R Z490 u66 66),(R u61 Z6039 61),(R Z490 u66 66),(R Z490 u66 66)⟩,Z1384,(R u126 Z2393 126),Z4847⟩,⟨⟨Z685,(R (R Z7448 u28 28) u92 92),Z685,Z685⟩,Z1746,(R u52 Z2672 52),(R (R Z5056 u63 63) u127 127)⟩,⟨(R u65 Z851 65),Z1914,(R u126 Z3301 126),(R Z5575 u29 29)⟩⟩,⟨⟨⟨Z334,(R (R Z5782 u63 63) u127 127),Z334,Z334⟩,(R u71 Z1175 71),Z2171,Z4038⟩,⟨⟨Z547,(R (R Z6754 u28 28) u92 92),Z547,Z547⟩,Z1553,Z2489,Z4887⟩,⟨⟨(R u7 Z722 7),(R (R Z7696 u28 28) u92 92),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1792,(R Z2848 u53 53),Z5305⟩,⟨(R Z915 u66 66),Z1957,Z3385,Z5641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5697 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),(R u71 Z2016 71),Z3566⟩,⟨⟨(R u1 Z392 1),Z5841,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1228,(R u44 Z2255 44),(R (R (R Z4718 u53 53) u63 63) u127 127)⟩,⟨⟨(R Z621 u45 45),(R (R Z7043 u28 28) u92 92),(R Z621 u45 45),(R Z621 u45 45)⟩,Z1642,Z2560,Z4985⟩,⟨Z788,Z1831,Z2913,Z5409⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5737 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1075 u69 69),Z2064,Z3710⟩,⟨⟨Z467,(R (R Z5861 u63 63) u127 127),Z467,Z467⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2344 u125 125),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z652,(R (R Z7256 u28 28) u92 92),Z652,Z652⟩,(R u65 Z1704 65),Z2658,(R Z5043 u53 53)⟩,⟨Z807,(R (R Z1870 u108 108) u116 116),(R u121 (R u107 Z3047 107) 121),(R (R Z5524 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5769,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u7 Z1146 7),Z2082,Z3830⟩,⟨⟨Z520,(R u61 Z6067 61),Z520,Z520⟩,(R Z1390 u92 92),(R u107 Z2428 107),Z4857⟩,⟨⟨Z693,(R (R Z7578 u28 28) u92 92),Z693,Z693⟩,Z1755,(R u52 Z2680 52),Z5256⟩,⟨Z859,(R Z1922 u69 69),(R u126 Z3305 126),(R Z5579 u29 29)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5787 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1205 u20 20),(R (R Z2186 u108 108) u122 122),(R Z4414 u29 29)⟩,⟨⟨(R u44 Z553 44),(R (R Z6843 u28 28) u92 92),(R u44 Z553 44),(R u44 Z553 44)⟩,Z1584,(R Z2501 u108 108),Z4892⟩,⟨⟨(R u71 Z740 71),(R (R Z7740 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1797,Z2855,(R (R Z5311 u63 63) u127 127)⟩,⟨(R u84 Z945 84),Z1968,Z3425,Z5650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5668 u53 53),(R u1 Z7 1),(R u1 Z7 1)⟩,Z958,(R Z1976 u118 118),Z3454⟩,⟨⟨(R u71 Z363 71),(R Z5826 u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1215 84),(R u107 Z2233 107),Z4506⟩,⟨⟨Z573,Z6893,Z573,Z573⟩,(R Z1601 u127 127),(R Z2506 u108 108),(R Z4899 u53 53)⟩,⟨⟨(R u71 Z749 71),(R (R Z7749 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1814,(R Z2872 u127 127),Z5376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5704 u53 53) u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R u71 Z2023 71),Z3613⟩,⟨⟨(R u65 Z424 65),(R Z5848 u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1271 121),(R u44 Z2260 44),Z4745⟩,⟨⟨Z632,(R (R Z7118 u28 28) u92 92),Z632,Z632⟩,(R Z1656 u94 94),(R (R Z2611 u118 118) u122 122),Z5007⟩,⟨Z796,(R u52 Z1837 52),(R (R Z2927 u116 116) u118 118),(R (R Z5416 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z5744,Z267,Z267⟩,Z1105,Z2071,Z3763⟩,⟨⟨Z476,(R (R Z5868 u63 63) u127 127),Z476,Z476⟩,(R (R Z1339 u94 94) u122 122),(R u126 Z2380 126),Z4832⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z7413 u28 28) u92 92),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1726,(R Z2663 u116 116),Z5048⟩,⟨(R u1 Z814 1),Z1900,Z3071,(R (R Z5559 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5774,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R u121 (R u107 Z2121 107) 121),Z3875⟩,⟨⟨(R u107 Z529 107),(R (R u61 (R Z6311 u28 28) 61) u92 92),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1485,(R u107 Z2438 107),Z4865⟩,⟨⟨(R Z703 u94 94),(R (R Z7596 u28 28) u92 92),(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1764 u66 66),Z2761,(R (R Z5288 u45 45) u53 53)⟩,⟨(R u84 Z894 84),Z1937,Z3328,(R (R (R Z5585 u29 29) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5686 u45 45) u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z999 84),(R u7 Z1993 7),Z3505⟩,⟨⟨(R u71 Z367 71),(R (R Z5833 u45 45) u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1221 84),(R (R u107 Z2237 107) u108 108),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R Z593 u92 92),(R (R Z6936 u28 28) u92 92),(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1605 u127 127),(R u121 Z2542 121),Z4946⟩,⟨⟨Z770,(R (R Z7756 u28 28) u92 92),Z770,Z770⟩,(R u44 Z1823 44),(R Z2876 u127 127),(R Z5395 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5715,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1062,Z2044,Z3642⟩,⟨⟨(R u65 Z431 65),(R (R Z5852 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1279 121),Z2325,Z4774⟩,⟨⟨Z641,(R (R Z7134 u28 28) u92 92),Z641,Z641⟩,(R u65 Z1692 65),(R u52 Z2620 52),(R (R Z5020 u63 63) u127 127)⟩,⟨Z800,Z1851,(R u121 Z2956 121),(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5749 u53 53) u63 63) u127 127),Z289,Z289⟩,(R Z1125 u118 118),Z2075,Z3783⟩,⟨⟨Z485,(R (R Z5872 u63 63) u127 127),Z485,Z485⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u126 Z2388 126),(R Z4841 u45 45)⟩,⟨⟨Z680,(R (R Z7445 u28 28) u92 92),Z680,Z680⟩,Z1741,(R u52 Z2668 52),(R (R (R Z5053 u53 53) u63 63) u127 127)⟩,⟨(R u65 Z845 65),Z1908,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R Z5572 u29 29)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5779 u53 53),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R u121 Z2128 121),Z4022⟩,⟨⟨(R u107 Z538 107),(R (R u61 (R Z6551 u28 28) 61) u92 92),(R u107 Z538 107),(R u107 Z538 107)⟩,(R (R Z1496 u94 94) u125 125),(R (R Z2478 u46 46) u64 64),Z4883⟩,⟨⟨(R u7 Z716 7),(R (R Z7690 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1789 u43 43),(R (R Z2769 u118 118) u125 125),(R (R Z5297 u63 63) u127 127)⟩,⟨(R u84 Z901 84),Z1952,Z3359,Z5632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5693,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),(R u71 Z2010 71),Z3550⟩,⟨⟨Z386,Z5838,Z386,Z386⟩,(R u84 Z1225 84),(R u107 Z2241 107),Z4698⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z6993 u28 28) u92 92),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2550 121),Z4960⟩,⟨Z777,(R u44 Z1827 44),(R u52 Z2885 52),Z5405⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5732,(R Z166 u20 20),(R Z166 u20 20)⟩,(R Z1072 u69 69),Z2059,Z3670⟩,⟨⟨Z453,(R (R Z5856 u63 63) u127 127),Z453,Z453⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2336,Z4793⟩,⟨⟨(R Z649 u69 69),(R (R Z7192 u28 28) u92 92),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u65 Z1700 65),Z2655,Z5040⟩,⟨Z804,(R Z1867 u116 116),(R u121 Z2963 121),(R Z5514 u29 29)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5766 u45 45),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1135 7),Z2079,Z3820⟩,⟨⟨(R Z491 u66 66),(R u61 Z6043 61),(R Z491 u66 66),(R Z491 u66 66)⟩,Z1385,(R u126 Z2394 126),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z687,(R (R Z7450 u28 28) u92 92),Z687,Z687⟩,Z1749,(R u52 Z2674 52),Z5216⟩,⟨(R u65 Z853 65),(R Z1919 u69 69),(R u126 Z3302 126),(R (R (R Z5576 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5783 u53 53),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,Z2180,Z4042⟩,⟨⟨Z548,(R (R Z6783 u28 28) u92 92),Z548,Z548⟩,Z1580,Z2490,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),(R (R Z7734 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u107 Z1793 107),(R (R Z2849 u53 53) u63 63),(R (R Z5306 u63 63) u127 127)⟩,⟨Z917,Z1961,Z3388,(R (R Z5642 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5699,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),(R u71 Z2018 71),Z3568⟩,⟨⟨(R u65 Z415 65),(R (R Z5842 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1232,(R u44 Z2256 44),Z4722⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z7058 u28 28) u92 92),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,Z1652,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4989⟩,⟨Z790,(R u52 (R u44 Z1832 44) 52),Z2914,Z5410⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5738,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1076,Z2067,Z3713⟩,⟨⟨Z469,(R (R Z5862 u63 63) u127 127),Z469,Z469⟩,Z1322,(R Z2345 u125 125),Z4811⟩,⟨⟨Z653,(R (R Z7297 u28 28) u92 92),Z653,Z653⟩,Z1706,Z2659,Z5044⟩,⟨Z808,Z1871,(R u121 Z3048 121),(R Z5526 u29 29)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5770 u53 53),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R u121 (R u107 Z2112 107) 121),Z3854⟩,⟨⟨Z522,(R u61 Z6075 61),Z522,Z522⟩,(R Z1391 u92 92),Z2429,Z4861⟩,⟨⟨Z696,(R (R Z7588 u28 28) u92 92),Z696,Z696⟩,(R Z1760 u66 66),(R u52 Z2683 52),(R (R Z5257 u63 63) u127 127)⟩,⟨Z864,(R Z1923 u69 69),(R u126 Z3306 126),(R (R (R Z5580 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5788 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1209 84),(R Z2187 u122 122),Z4474⟩,⟨⟨(R u44 Z555 44),Z6858,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1585,(R Z2502 u108 108),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z7741 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u107 Z1799 107),Z2857,(R (R Z5312 u63 63) u127 127)⟩,⟨(R u84 Z947 84),(R Z1971 u118 118),Z3443,(R (R Z5652 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5670,(R u1 Z13 1),(R u1 Z13 1)⟩,Z961,(R u7 Z1986 7),Z3456⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1217,(R u107 Z2234 107),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z574,Z6895,Z574,Z574⟩,(R Z1602 u127 127),(R u121 Z2535 121),Z4901⟩,⟨⟨(R u71 Z751 71),(R (R Z7751 u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1818,(R Z2873 u127 127),Z5379⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5705,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1056,Z2030,Z3615⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5849 u53 53) u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1274 121),(R u44 Z2261 44),Z4748⟩,⟨⟨Z635,(R (R Z7128 u28 28) u92 92),Z635,Z635⟩,(R (R Z1658 u92 92) u94 94),(R (R (R Z2612 u116 116) u118 118) u122 122),Z5015⟩,⟨Z797,(R u52 (R u44 Z1838 44) 52),(R Z2928 u118 118),(R (R Z5417 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,Z5745,Z269,Z269⟩,Z1108,Z2072,Z3778⟩,⟨⟨Z478,(R Z5869 u53 53),Z478,Z478⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u126 Z2382 126),Z4836⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z7424 u28 28) u92 92),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1729,(R Z2664 u116 116),Z5049⟩,⟨(R u1 Z823 1),Z1902,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z5562 u29 29) u45 45) u53 53)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5776,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),(R u121 (R u107 Z2123 107) 121),Z3881⟩,⟨⟨Z531,(R (R u61 (R Z6411 u28 28) 61) u92 92),Z531,Z531⟩,Z1487,(R u107 Z2440 107),Z4866⟩,⟨⟨(R Z704 u94 94),(R (R Z7649 u28 28) u92 92),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1765,Z2764,(R (R (R Z5291 u45 45) u63 63) u127 127)⟩,⟨Z895,(R (R Z1949 u46 46) u54 54),Z3333,(R (R (R Z5586 u29 29) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5689 u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1002 84),(R u7 Z1995 7),Z3530⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,(R (R u107 Z2238 107) u108 108),Z4674⟩,⟨⟨(R Z594 u108 108),Z6951,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1614,(R u121 Z2544 121),Z4949⟩,⟨⟨Z771,(R (R Z7762 u28 28) u92 92),Z771,Z771⟩,(R u52 Z1824 52),(R Z2877 u127 127),(R (R (R Z5396 u45 45) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5716 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1064,Z2047,Z3645⟩,⟨⟨Z436,(R Z5853 u53 53),Z436,Z436⟩,(R u121 Z1280 121),Z2326,Z4777⟩,⟨⟨Z644,Z7146,Z644,Z644⟩,(R u65 Z1694 65),(R u52 Z2623 52),(R Z5034 u45 45)⟩,⟨Z801,Z1857,(R u121 Z2957 121),Z5492⟩⟩,⟨⟨⟨Z293,Z5750,Z293,Z293⟩,(R (R Z1126 u94 94) u118 118),Z2076,Z3793⟩,⟨⟨(R Z487 u66 66),(R u61 Z6003 61),(R Z487 u66 66),(R Z487 u66 66)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u126 Z2390 126),Z4842⟩,⟨⟨Z682,(R (R Z7446 u28 28) u92 92),Z682,Z682⟩,Z1743,(R u52 Z2669 52),Z5054⟩,⟨(R u65 Z847 65),Z1909,(R u126 Z3202 126),(R (R Z5573 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5780,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),Z2136,Z4026⟩,⟨⟨Z540,(R (R u61 (R Z6559 u28 28) 61) u92 92),Z540,Z540⟩,(R (R Z1497 u94 94) u125 125),Z2482,Z4884⟩,⟨⟨(R u7 Z719 7),(R (R Z7692 u28 28) u92 92),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1790 u43 43),(R (R Z2770 u118 118) u125 125),Z5301⟩,⟨(R u84 Z903 84),Z1954,Z3376,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5695,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u84 Z1019 84) u116 116),(R u71 Z2012 71),Z3563⟩,⟨⟨Z387,(R Z5839 u53 53),Z387,Z387⟩,(R u84 Z1226 84),(R u44 Z2253 44),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z6995 u28 28) u92 92),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1640,(R u121 Z2551 121),(R Z4962 u53 53)⟩,⟨Z785,(R u52 Z1828 52),(R u52 Z2897 52),Z5406⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5734 u53 53),(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1073 u69 69),Z2061,Z3674⟩,⟨⟨Z456,(R (R (R Z5859 u53 53) u63 63) u127 127),Z456,Z456⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2339,Z4796⟩,⟨⟨(R Z650 u69 69),(R (R Z7248 u28 28) u92 92),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1701 65),Z2656,(R (R Z5041 u63 63) u127 127)⟩,⟨Z805,(R (R Z1868 u108 108) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5518 u29 29)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R Z5767 u45 45) u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u7 Z1137 7),Z2080,Z3821⟩,⟨⟨(R Z492 u66 66),(R u61 Z6047 61),(R Z492 u66 66),(R Z492 u66 66)⟩,(R Z1388 u92 92),Z2396,Z4849⟩,⟨⟨Z689,(R (R Z7452 u28 28) u92 92),Z689,Z689⟩,Z1750,(R u52 Z2677 52),(R (R (R Z5234 u29 29) u63 63) u127 127)⟩,⟨(R u65 Z854 65),(R Z1920 u69 69),(R u126 Z3303 126),(R (R Z5577 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z5785 u53 53) u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1197,(R (R Z2183 u108 108) u122 122),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R u44 Z550 44),(R (R Z6840 u28 28) u92 92),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1581,Z2495,Z4889⟩,⟨⟨(R u71 Z736 71),(R (R Z7735 u28 28) u92 92),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1794,Z2852,(R (R (R Z5309 u53 53) u63 63) u127 127)⟩,⟨(R Z940 u20 20),Z1963,Z3390,(R (R Z5646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5700,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,(R u71 Z2019 71),Z3569⟩,⟨⟨(R u65 Z418 65),(R Z5843 u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1265 121),(R u44 Z2257 44),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z628,(R (R Z7072 u28 28) u92 92),Z628,Z628⟩,(R (R Z1653 u92 92) u94 94),Z2596,(R (R Z4990 u63 63) u127 127)⟩,⟨Z791,(R u44 Z1833 44),Z2924,(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5740,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1101 u30 30) u54 54),Z2068,Z3715⟩,⟨⟨Z470,(R (R (R Z5865 u53 53) u63 63) u127 127),Z470,Z470⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2346 u125 125),(R (R Z4818 u29 29) u45 45)⟩,⟨⟨Z654,(R (R Z7322 u28 28) u92 92),Z654,Z654⟩,Z1712,(R Z2660 u116 116),Z5045⟩,⟨Z809,(R Z1893 u45 45),(R u121 (R u107 Z3058 107) 121),(R Z5530 u29 29)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5771,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R u121 Z2115 121),Z3861⟩,⟨⟨(R u107 Z523 107),(R u61 Z6083 61),(R u107 Z523 107),(R u107 Z523 107)⟩,(R Z1392 u92 92),Z2431,Z4862⟩,⟨⟨(R Z699 u94 94),(R (R Z7589 u28 28) u92 92),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1761 u66 66),(R u52 (R Z2689 u20 20) 52),Z5270⟩,⟨Z882,Z1925,(R Z3315 u127 127),(R (R Z5582 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z5822 u45 45) u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,(R (R Z2188 u108 108) u122 122),Z4494⟩,⟨⟨Z557,Z6864,Z557,Z557⟩,Z1590,(R Z2503 u108 108),(R Z4894 u53 53)⟩,⟨⟨(R u71 Z745 71),(R (R Z7742 u28 28) u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u107 Z1802 107),Z2858,Z5321⟩,⟨(R u84 Z948 84),(R Z1973 u118 118),Z3445,Z5661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5671 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,Z969,(R u7 Z1987 7),Z3498⟩,⟨⟨(R u71 Z365 71),(R (R Z5828 u45 45) u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1219 84),(R u107 Z2235 107),Z4546⟩,⟨⟨Z577,Z6896,Z577,Z577⟩,(R Z1603 u127 127),(R u121 Z2538 121),(R (R Z4902 u63 63) u127 127)⟩,⟨⟨Z754,(R (R Z7753 u28 28) u92 92),Z754,Z754⟩,(R u44 Z1820 44),Z2874,Z5380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5706 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1058,Z2041,Z3616⟩,⟨⟨(R u65 Z428 65),Z5850,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1276 121),(R u44 Z2262 44),Z4749⟩,⟨⟨Z637,(R (R Z7130 u28 28) u92 92),Z637,Z637⟩,(R u1 Z1663 1),Z2613,Z5018⟩,⟨Z798,Z1845,(R (R Z2930 u116 116) u118 118),Z5441⟩⟩,⟨⟨⟨Z287,(R (R Z5746 u63 63) u127 127),Z287,Z287⟩,Z1114,Z2073,Z3780⟩,⟨⟨Z479,(R (R (R Z5870 u53 53) u63 63) u127 127),Z479,Z479⟩,Z1341,(R u126 Z2384 126),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z7434 u28 28) u92 92),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1739,Z2665,(R (R Z5050 u63 63) u127 127)⟩,⟨(R u65 Z840 65),Z1903,(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5777,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u71 Z1167 71),(R u121 (R u107 Z2125 107) 121),Z4002⟩,⟨⟨(R u107 Z532 107),(R (R u61 (R Z6539 u28 28) 61) u92 92),(R u107 Z532 107),(R u107 Z532 107)⟩,Z1490,(R Z2451 u127 127),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z705,(R (R Z7688 u28 28) u92 92),Z705,Z705⟩,(R Z1787 u43 43),(R (R Z2766 u118 118) u125 125),(R Z5294 u53 53)⟩,⟨Z897,(R (R Z1950 u46 46) u54 54),Z3351,(R Z5604 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5691,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1008 84),(R u7 Z1996 7),Z3545⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,(R (R u107 Z2239 107) u108 108),Z4682⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z6954,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2547 121),Z4950⟩,⟨⟨Z774,(R (R Z7767 u28 28) u92 92),Z774,Z774⟩,Z1825,Z2878,(R (R Z5402 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5726 u45 45),Z141,Z141⟩,Z1067,Z2057,Z3649⟩,⟨⟨Z440,Z5854,Z440,Z440⟩,Z1282,Z2330,Z4782⟩,⟨⟨(R Z646 u69 69),Z7147,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1695 65),Z2632,(R (R (R Z5035 u45 45) u63 63) u127 127)⟩,⟨Z802,(R (R Z1865 u108 108) u116 116),(R u121 Z2961 121),(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5751 u63 63) u127 127),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1127 u94 94) u118 118),Z2077,Z3795⟩,⟨⟨(R Z488 u66 66),(R u61 Z6031 61),(R Z488 u66 66),(R Z488 u66 66)⟩,Z1381,(R u126 Z2391 126),(R Z4845 u53 53)⟩,⟨⟨Z683,(R (R Z7447 u28 28) u92 92),Z683,Z683⟩,Z1744,(R u52 Z2671 52),(R (R Z5055 u63 63) u127 127)⟩,⟨(R u65 Z849 65),Z1911,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z5574 u29 29)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z5781,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z4034 u53 53)⟩,⟨⟨Z546,(R (R Z6738 u28 28) u92 92),Z546,Z546⟩,(R (R Z1498 u94 94) u125 125),Z2488,Z4886⟩,⟨⟨(R u7 Z720 7),(R (R Z7694 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1791 u43 43),(R Z2771 u125 125),(R (R Z5302 u63 63) u127 127)⟩,⟨(R u84 Z905 84),Z1955,Z3382,(R (R Z5637 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z5696,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),(R u71 Z2013 71),Z3564⟩,⟨⟨(R u1 Z389 1),Z5840,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1227 84),(R u44 Z2254 44),(R Z4714 u53 53)⟩,⟨⟨Z599,(R (R Z6996 u28 28) u92 92),Z599,Z599⟩,Z1641,Z2556,(R (R (R Z4978 u29 29) u63 63) u127 127)⟩,⟨Z787,(R u52 Z1830 52),Z2912,(R (R Z5407 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5736,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1074 u69 69),Z2062,Z3677⟩,⟨⟨Z459,Z5860,Z459,Z459⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2342 u125 125),Z4797⟩,⟨⟨(R Z651 u69 69),(R (R Z7252 u28 28) u92 92),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u65 Z1703 65),Z2657,Z5042⟩,⟨Z806,(R (R Z1869 u108 108) u116 116),(R u121 Z3046 121),(R Z5519 u29 29)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5768,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1141 7),Z2081,Z3823⟩,⟨⟨(R Z515 u43 43),(R (R u61 (R Z6063 u28 28) 61) u92 92),(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1389 u92 92),Z2401,Z4852⟩,⟨⟨Z691,Z7469,Z691,Z691⟩,Z1752,(R u52 Z2678 52),(R Z5243 u53 53)⟩,⟨(R u65 Z856 65),(R Z1921 u69 69),(R u126 Z3304 126),(R Z5578 u29 29)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5786,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1203 u20 20),(R (R Z2185 u108 108) u122 122),Z4274⟩,⟨⟨Z551,(R (R Z6841 u28 28) u92 92),Z551,Z551⟩,Z1582,Z2500,Z4891⟩,⟨⟨(R u71 Z739 71),(R (R Z7738 u28 28) u92 92),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u107 Z1796 107),Z2854,Z5310⟩,⟨(R Z941 u20 20),Z1965,Z3422,(R Z5648 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5701 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,(R u71 Z2021 71),Z3570⟩,⟨⟨(R u65 Z421 65),Z5844,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1268 121),(R u44 Z2258 44),Z4741⟩,⟨⟨Z629,(R (R Z7085 u28 28) u92 92),Z629,Z629⟩,(R (R Z1654 u92 92) u94 94),(R (R (R Z2607 u116 116) u118 118) u122 122),Z5000⟩,⟨Z794,(R u52 Z1834 52),(R (R Z2925 u116 116) u118 118),(R (R (R Z5414 u53 53) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5741,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1102 u30 30) u54 54),Z2069,Z3756⟩,⟨⟨Z472,Z5866,Z472,Z472⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2347 u125 125),(R Z4821 u29 29)⟩,⟨⟨Z657,(R (R Z7343 u28 28) u92 92),Z657,Z657⟩,Z1723,(R Z2661 u116 116),(R (R Z5046 u63 63) u127 127)⟩,⟨Z810,Z1898,(R u121 Z3059 121),(R (R (R Z5531 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5772,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),(R u121 Z2117 121),Z3866⟩,⟨⟨Z525,(R u61 Z6099 61),Z525,Z525⟩,Z1393,(R u107 Z2432 107),Z4863⟩,⟨⟨(R Z701 u94 94),(R (R Z7590 u28 28) u92 92),(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1762 u66 66),Z2757,Z5275⟩,⟨(R u84 Z891 84),Z1928,Z3318,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5823 u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1212,(R u107 Z2226 107),(R Z4498 u53 53)⟩,⟨⟨(R u44 Z561 44),Z6887,(R u44 Z561 44),(R u44 Z561 44)⟩,Z1591,Z2504,Z4895⟩,⟨⟨(R u71 Z746 71),(R (R Z7743 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u107 Z1805 107),Z2863,Z5361⟩,⟨(R u84 Z950 84),(R Z1974 u118 118),Z3446,(R (R Z5662 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24350 ok24350)
