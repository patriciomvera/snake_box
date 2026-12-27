import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s30235 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386082356) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 8486529200181396406336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 8560081958509419560968) (lf 57730333745161) (lf 57730333745161)) (node (lf 974935) (lf 1044936279357980704) (lf 974935) (lf 974935))) (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 846773498580123812) (lf 1103492968507588616) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232775721031) (lf 6272631652368769122316) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 891813892429758502) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856606773254) (lf 1035922479140732972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 101166210785318) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772475619) (lf 8560027921910960783380) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 909835988728627270) (lf 3211591) (lf 3211591))) (node (node (lf 8117288054694580748428) (lf 1035944469373550644) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171377) (lf 6124994647185017716744) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030211084387) (lf 8781397859094644441110) (lf 61030211084387) (lf 61030211084387)) (lf 3252619))) (node (node (node (lf 1138823) (lf 105562176667712) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 16643981384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1810635) (lf 8781505937789120135176) (lf 1810635) (lf 1810635)) (node (lf 136905775325369) (lf 7969741127546529169444) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11611119757) (lf 819740897712701468) (lf 11611119757) (lf 11611119757)) (node (lf 11879702699) (lf 1103512759985618956) (lf 11879702699) (lf 11879702699)) (node (lf 1549304248486510664) (lf 8781397853597086302220) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3375389) (lf 8191246172719034187814) (lf 3375389) (lf 3375389))) (node (node (lf 14563860617) (lf 954857684640268332) (lf 14563860617) (lf 14563860617)) (node (lf 9076626847213796245654) (lf 1103489673596534846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108474425541) (lf 7231916391796985692180) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424597) (lf 8781541996272953114686) (lf 3424597) (lf 3424597))) (node (node (lf 10805829787) (lf 1053967664244621364) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 828747002958528520) (lf 13356277955) (lf 13356277955)) (node (lf 7315693613) (lf 8560181045397803286550) (lf 7315693613) (lf 7315693613)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 116557292945492) (lf 1409392645) (lf 1409392645)) (node (lf 1333122667527831560) (lf 9150639019429028773972) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5839167571) (lf 8781695088973470040072) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652382) (lf 891813892295540772) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3288473613) (lf 7822284264148849655836) (lf 3288473613) (lf 3288473613)) (node (lf 4362477585) (lf 1103478675795738646) (lf 4362477585) (lf 4362477585)) (node (lf 122610245001371) (lf 1044936278015803404) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 8560172049193664806954) (lf 3260715) (lf 3260715))) (node (node (lf 972878685320429704) (lf 125355869110316) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 104466222497946) (lf 5460866824533992112136) (lf 104466222497946) (lf 104466222497946)) (node (lf 128108608643271) (lf 8560181044298291658772) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211615) (lf 8191327255104513048646) (lf 3211615) (lf 3211615))) (node (node (lf 10805829789) (lf 8634031089679745056822) (lf 10805829789) (lf 10805829789)) (node (lf 97926681115941660810297348) (lf 8560009900915381501960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974947) (lf 7453223280784909303834) (lf 974947) (lf 974947)) (lf 85770967367708))) (node (node (node (lf 7231862348606289805445) (lf 14630469643) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 128658296356966) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 8781316788803793485836) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 8781541981979301953572) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 119857237147676) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 1103472079396962336) (lf 1466515) (lf 1466515)) (node (lf 6376087639) (lf 8191029990041315360788) (lf 6376087639) (lf 6376087639)) (node (lf 3424567) (lf 7969885249331675054128) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236557) (lf 105558888153140) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 5682263782215928414216) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 6125057705276382412822) (lf 66527500755045) (lf 66527500755045)) (lf 3391851)) (node (node (lf 12013887651) (lf 12885491776) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 7305658325498614562824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1728691) (lf 7969732118148251156512) (lf 1728691) (lf 1728691)) (lf 1026915279751708679)))) (node (node (node (node (lf 155655) (lf 136348502523956) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 981901273039798344) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 891813890416492552) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7986667575) (lf 8781541979780278698016) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155211) (lf 1053968765970890854) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 1103509461182251016) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 47834326425623) (lf 7305649320498383061004) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 1044936279760633894) (lf 3162391) (lf 3162391))) (node (node (lf 10671546515) (lf 819749695013699628) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 1103500667102363686) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442787) (lf 7231871355800711905300) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 1071965575314260038) (lf 3342663) (lf 3342663))) (node (node (lf 8117414157133615890572) (lf 125351037157428) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118384) (lf 7010438362724686807048) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13355938164705535475754) (lf 7231916392896497319958) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3449251))) (node (node (node (lf 1204363) (lf 1116998270033264704) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 14227783764) (lf 2617548809) (lf 2617548809)) (node (lf 1810629) (lf 8560172030501967134728) (lf 1810629) (lf 1810629)) (node (lf 1121531563521802424) (lf 828755800930730020) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647185) (lf 10469408796) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 1103473178103300116) (lf 11745452199) (lf 11745452199)) (node (lf 52233044189267) (lf 8191120057635816423436) (lf 52233044189267) (lf 52233044189267)) (node (lf 3178785) (lf 8191264187117543702566) (lf 3178785) (lf 3178785))) (node (node (lf 14563942549) (lf 1053936877918814252) (lf 14563942549) (lf 14563942549)) (node (lf 136902151184567) (lf 1103492972534120516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1099005867797004452) (lf 8781442893991406600212) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359063) (lf 8560289153779092930622) (lf 3359063) (lf 3359063))) (node (node (lf 10671579287) (lf 8412580088802280210486) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8191047997842755108872) (lf 13624729795) (lf 13624729795)) (node (lf 7449927759) (lf 8560289131788860375062) (lf 7449927759) (lf 7449927759)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 14228217940) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 15704342614) (lf 11745468587) (lf 11745468587)) (node (lf 102157552558725185994768402) (lf 6051198665889813790732) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3187075) (lf 1044936279626416164) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 8486367050803601473564) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 1103490770423824406) (lf 12953460911) (lf 12953460911)) (node (lf 990912328639266970) (lf 7969876222341210996748) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391789) (lf 882806693846089776) (lf 3391789) (lf 3391789))) (node (node (lf 85232590831888008332066826) (lf 8486529189186280128556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548461) (lf 6051162634893771505672) (lf 1548461) (lf 1548461)) (node (lf 135805324288199) (lf 8560262109091584475156) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375461) (lf 8781650087062056714310) (lf 3375461) (lf 3375461))) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 828752500516749320) (lf 125908377182403) (lf 125908377182403)) (node (lf 811059) (lf 7231916395095520575514) (lf 811059) (lf 811059)) (lf 10469212171))) (node (node (node (lf 319495) (lf 1053962166686400523) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 9150639028225121796196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726246480931749908) (lf 6272586616372495335436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326217) (lf 8560289139485441769508) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 1103500666699710496) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967062686) (lf 7231817312605183361044) (lf 14967062686) (lf 14967062686)) (node (lf 3350935) (lf 8560262124484747264048) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521677) (lf 116553870278708) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819292319) (lf 6493920521460625080328) (lf 12819292319) (lf 12819292319)) (node (lf 8121032807) (lf 7010501420816051503126) (lf 8121032807) (lf 8121032807)) (lf 3539307)) (node (node (lf 3557072931) (lf 954868679890862144) (lf 3557072931) (lf 3557072931)) (node (lf 126457193447558) (lf 8560036922513145774088) (lf 126457193447558) (lf 126457193447558)) (node (lf 958565) (lf 828753601639006240) (lf 958565) (lf 958565)) (lf 1116987274916986924)))) (node (node (node (node (lf 286739) (lf 954863182198259723) (lf 286739) (lf 286739)) (node (lf 6912663591) (lf 1117009263874179144) (lf 6912663591) (lf 6912663591)) (node (lf 12175328513094792527882) (lf 1044936277747367944) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136356019617974) (lf 8560289137286418513952) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1155085) (lf 774704901304713244) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1103472078054785036) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 8781388846397831544844) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 8560145025396877279270) (lf 3293463) (lf 3293463))) (node (node (lf 10805764245) (lf 100067101294636) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841239) (lf 1103509463463952426) (lf 105015642841239) (lf 105015642841239)) (node (lf 59930430971941) (lf 8560036929110215540756) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162443) (lf 1071975470918910040) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 1026940568519524404) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 7969669054559328321544) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407411962059) (lf 999900282413105174) (lf 131407411962059) (lf 131407411962059)) (lf 3187075))) (node (node (node (lf 1597587) (lf 1105992) (lf 1597587) (lf 1597587)) (node (lf 7046750217) (lf 119860995244116) (lf 7046750217) (lf 7046750217)) (node (lf 120959836651660) (lf 8191246156226359771144) (lf 120959836651660) (lf 120959836651660)) (node (lf 893021) (lf 828759099465662500) (lf 893021) (lf 893021))) (node (node (lf 1302667) (lf 819740898920677404) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1103489670777962516) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287955625001034) (lf 7231916387398939181068) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211559) (lf 8781623047872106397734) (lf 3211559) (lf 3211559))) (node (node (lf 12416458889) (lf 8412670155297269645356) (lf 12416458889) (lf 12416458889)) (node (lf 12819341483) (lf 1103500669249847366) (lf 12819341483) (lf 12819341483)) (node (lf 61029942616135) (lf 1044936278552674324) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277145) (lf 8191246189211708604484) (lf 3277145) (lf 3277145))) (node (node (lf 14966579351) (lf 100061330079798) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 6493974564656153624584) (lf 15235375299) (lf 15235375299)) (node (lf 16040943791) (lf 828750302701420570) (lf 16040943791) (lf 16040943791)) (lf 85770966892555))) (node (node (node (lf 11074084997) (lf 1117009264881107028) (lf 11074084997) (lf 11074084997)) (node (lf 11745452195) (lf 1053968763756265558) (lf 11745452195) (lf 11745452195)) (node (lf 14698569923) (lf 828743704692031500) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7453340379872779288612) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 10469572636) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1103512760656707606) (lf 3691421747) (lf 3691421747)) (node (lf 6241820701) (lf 8560199054298754662412) (lf 6241820701) (lf 6241820701)) (node (lf 3375413) (lf 1044936280431722544) (lf 3375413) (lf 3375413))) (node (node (lf 10537361555) (lf 100060390408244) (lf 10537361555) (lf 10537361555)) (node (lf 12684992669) (lf 828739306377019400) (lf 12684992669) (lf 12684992669)) (node (lf 131407143297191) (lf 6051225692985136201750) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 8560289168072744091736) (lf 3506533) (lf 3506533))) (node (node (lf 3422904355) (lf 136351656640566) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182341) (lf 7969732104954111623176) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007267) (lf 8191210137324945391642) (lf 2007267) (lf 2007267)) (lf 1035913685531148316))) (node (node (node (lf 1368199) (lf 15301927012) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1103469878763061256) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 7969687071156861091852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 828759099599880230) (lf 3260685) (lf 3260685))) (node (node (lf 10537312403) (lf 9150638988642703196188) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 1103478676735262756) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913040483) (lf 6125039689778361270292) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 972881985465417790) (lf 3473729) (lf 3473729))) (node (node (lf 103914654638235) (lf 125351037042740) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028272) (lf 7453151213295266594824) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258185) (lf 6494001593950499291158) (lf 7047258185) (lf 7047258185)) (lf 3342703)) (node (node (lf 6778363941) (lf 1026926274868330560) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 7305676339897124077576) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 7010528447911373914144) (lf 2007269) (lf 2007269)) (lf 4832264203)))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 1117012562409111624) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772377291) (lf 7453340364479616499720) (lf 15772377291) (lf 15772377291)) (node (lf 1693419988264583256) (lf 6494001601647080685604) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9887652990688889487364) (lf 94568469331996) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 1103490769752735756) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 7305658327697637818380) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 7969876236634862157862) (lf 3244315) (lf 3244315))) (node (node (lf 10805764233) (lf 864785691287486508) (lf 10805764233) (lf 10805764233)) (node (lf 135802505322647) (lf 134703731900490) (lf 135802505322647) (lf 135802505322647)) (node (lf 107598678076773038304280612) (lf 7453250299084138692628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293515) (lf 7305793463174249873470) (lf 3293515) (lf 3293515))) (node (node (lf 6375596059) (lf 15435874356) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 5903651732698609958920) (lf 5570601027) (lf 5570601027)) (node (lf 130857655943338) (lf 7305793441184017317910) (lf 130857655943338) (lf 130857655943338)) (lf 3416479))) (node (node (node (lf 872488965) (lf 126452897726536) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 136353669906516) (lf 7046832137) (lf 7046832137)) (node (lf 6375989319) (lf 8191327221019652587528) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 7969786163542802956324) (lf 1810621) (lf 1810621))) (node (node (lf 1433759) (lf 8412535038512355262492) (lf 1433759) (lf 1433759)) (node (lf 4362477615) (lf 1103509461987557396) (lf 4362477615) (lf 4362477615)) (node (lf 12765570287405265141786) (lf 8560081960708442816524) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457321) (lf 1044936280029069354) (lf 3457321) (lf 3457321))) (node (node (lf 828750302433935496) (lf 11543429164) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12684976283) (lf 1103509465611436106) (lf 12684976283) (lf 12684976283)) (node (lf 108203214782563847118798918) (lf 8560172037099036901396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 8191327254005001420868) (lf 3440987) (lf 3440987))) (node (node (lf 35736342749213) (lf 954863182332723254) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530236715075) (lf 7305631303900850290696) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040927409) (lf 6125057707475405668378) (lf 16040927409) (lf 16040927409)) (lf 819740897712504843))) (node (node (node (lf 13221601413) (lf 125351037157387) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 7453151215494289850380) (lf 48933972369429) (lf 48933972369429)) (node (lf 3449251) (lf 7453376408669798318116) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 10469687324) (lf 12013707411) (lf 12013707411)) (node (lf 1499315) (lf 134702523695130) (lf 1499315) (lf 1499315)) (node (lf 1810645) (lf 8781650055176219508748) (lf 1810645) (lf 1810645)) (node (lf 3506485) (lf 7453367408067613327408) (lf 3506485) (lf 3506485))) (node (node (lf 14698111123) (lf 1026920777309929524) (lf 14698111123) (lf 14698111123)) (node (lf 4362592287) (lf 8190984947447971807240) (lf 4362592287) (lf 4362592287)) (node (lf 9076843046387410583718) (lf 8191048005539336503318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615)) (node (node (lf 15235063971) (lf 8634112154473037873206) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 6494001586253917896712) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023635) (lf 6493992592248802672672) (lf 2023635) (lf 2023635)) (lf 954857684640038923))) (node (node (node (lf 4899086345) (lf 15436177510) (lf 4899086345) (lf 4899086345)) (node (lf 103915728511141) (lf 134702523547656) (lf 103915728511141) (lf 103915728511141)) (node (lf 9002984002601856041108) (lf 7305631306099873546252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 8191147093527231856678) (lf 3244303) (lf 3244303))) (node (node (lf 14295474325) (lf 954857684640104492) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578662) (lf 1103492970386636836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504023779) (lf 7969714097152671875092) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 972885284000301124) (lf 3195205) (lf 3195205))) (node (node (lf 103914654638221) (lf 116554004594740) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 8781316786604770230280) (lf 106115691421857) (lf 106115691421857)) (node (lf 16712016103) (lf 7453232285785140805654) (lf 16712016103) (lf 16712016103)) (lf 3424627)) (node (node (lf 125905692565667) (lf 125357211287616) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 7231916385199915925512) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147495) (lf 7305703374689027883040) (lf 8121147495) (lf 8121147495)) (lf 425991))))) (node (node (node (node (node (lf 155653) (lf 125351036878859) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 8634103152771341254720) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098123534404) (lf 8781442887394336833544) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 974903) (lf 8560172043696106668064) (lf 974903) (lf 974903))) (node (node (lf 221195) (lf 16644137080) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 972852294155173896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 6493992581253686394892) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 909828290939273254) (lf 3195157) (lf 3195157))) (node (node (lf 10256777031044682629126) (lf 1053936877918650412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 134702523793446) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007363) (lf 6272640663966070390804) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 972886383511928902) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615939732) (lf 1053958868151468084) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 6272568599774962565128) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030211084363) (lf 7010528442413815775254) (lf 61030211084363) (lf 61030211084363)) (lf 3375481))) (node (node (node (lf 1204359) (lf 12886007872) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 1035953265466703944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663117) (lf 7305793433487435923464) (lf 1663117) (lf 1663117)) (node (lf 136904835801273) (lf 8191102056431446442020) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 774704907278172292) (lf 85766739230748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702695) (lf 1103464382010146836) (lf 11879702695) (lf 11879702695)) (node (lf 16711885013) (lf 828755799320117260) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 8560181054193896308774) (lf 3391773) (lf 3391773))) (node (node (lf 14564139159) (lf 94563771940908) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651826838) (lf 1103500668712976446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 125909316706469) (lf 7305703368091958116372) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473749) (lf 8560199081786545356862) (lf 3473749) (lf 3473749))) (node (node (lf 10805829783) (lf 1117018059967332404) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 7010456377123196321800) (lf 13624713411) (lf 13624713411)) (node (lf 1639370194860933164) (lf 8781541974282720559126) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 981901273039798283) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 14630469718) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 5534689831825006821388) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652350) (lf 909828290805055524) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214731785) (lf 864776896133988380) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 134702523662358) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 999920078253867210) (lf 8560145011103226118156) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309867) (lf 7969885246033140170794) (lf 3309867) (lf 3309867))) (node (node (lf 972878685320413320) (lf 126455380754476) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103366039781530) (lf 5534653800828964536328) (lf 103366039781530) (lf 103366039781530)) (node (lf 128108608643239) (lf 8191264177221939052564) (lf 128108608643239) (lf 128108608643239)) (node (lf 3318163) (lf 8560262136579375169606) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 12214517814) (lf 12953329823) (lf 12953329823)) (node (lf 11953940565910645915652) (lf 8781370829800298774536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 974931) (lf 828753601236353050) (lf 974931) (lf 974931)) (lf 981870486713761803))) (node (node (node (lf 1105927) (lf 1026940570868416602) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 136354877866086) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132995510293) (lf 6051207673089068548108) (lf 51132995510293) (lf 51132995510293)) (node (lf 3211529) (lf 8560199067492894195748) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 125354795368476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 1103473178908606496) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913148743045081579550) (lf 8559964871516177481748) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 8191246178216592326704) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 12885426228) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 5903624711100845686792) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273498697) (lf 6272631657866327261206) (lf 57731273498697) (lf 57731273498697)) (lf 3441003)) (node (node (lf 15235113123) (lf 1026926274868215872) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 7453232278088559411208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108019663920054450) (lf 8560027928508030550048) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026915279751708683)))) (node (node (node (node (lf 548871) (lf 136348770959412) (lf 548871) (lf 548871)) (node (lf 3154436131) (lf 14227767368) (lf 3154436131) (lf 3154436131)) (node (lf 12101532535098123517960) (lf 909828288926007304) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16712130791) (lf 8781559994178788212768) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 1117019160485757030) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 1103512759717183496) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 7453223273088327909388) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543))) (node (node (lf 12282159251) (lf 7822239236948668891180) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 1103509463195516966) (lf 135802102669479) (lf 135802102669479)) (node (lf 8634112179769926238370) (lf 7305658332095684329492) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408201) (lf 1044946176573243466) (lf 3408201) (lf 3408201))) (node (node (lf 1302559) (lf 126450683002932) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 7231799291609604079624) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13355938164705535279146) (lf 7305703369191469744150) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3473785))) (node (node (node (lf 1335435) (lf 116557292929096) (lf 1335435) (lf 1335435)) (node (lf 7046750245) (lf 1026937269984608340) (lf 7046750245) (lf 7046750245)) (node (lf 1613965) (lf 8781532959386884407304) (lf 1613965) (lf 1613965)) (node (lf 9187586568371679461560) (lf 7010528450110397169700) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 647199) (lf 1026906483658752028) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 1103475377126588436) (lf 12819226795) (lf 12819226795)) (node (lf 52232909905995) (lf 8560054939110678544396) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211553) (lf 8781559997477323096102) (lf 3211553) (lf 3211553))) (node (node (lf 12416360585) (lf 954857684774584364) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 1103500669115629636) (lf 16711622839) (lf 16711622839)) (node (lf 1099004218327990436) (lf 882806691967041556) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424599) (lf 8781650082664010203198) (lf 3424599) (lf 3424599))) (node (node (lf 12819095707) (lf 8486367065097252634678) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 6051252706886319079432) (lf 14161600707) (lf 14161600707)) (node (lf 7449927727) (lf 8781650060673777647638) (lf 7449927727) (lf 7449927727)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 1026937269984591883) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 16643981398) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 6124985642184786214924) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 1071957877390688292) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 8633941003393546321948) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 1103500666028621846) (lf 12953460909) (lf 12953460909)) (node (lf 1810525) (lf 8560172032700990390284) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 891813893100847152) (lf 3457325) (lf 3457325))) (node (node (lf 10404368998033204142090) (lf 8634103141776224976940) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548445) (lf 6124949611188743929864) (lf 1548445) (lf 1548445)) (node (lf 135805324288167) (lf 8560289130689348747284) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391845) (lf 8781695123058330501190) (lf 3391845) (lf 3391845))) (node (node (lf 2617548835) (lf 125356540198966) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 7010501413119470108680) (lf 15369674949) (lf 15369674949)) (node (lf 679987) (lf 882806692369694746) (lf 679987) (lf 679987)) (lf 1026906486007955484))) (node (node (node (lf 581639) (lf 1117012563415990362) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 1103458883646619656) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400518164) (lf 828747003226963980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178765) (lf 828755801064947750) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931262867980292) (lf 8486529180390187106332) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461588500) (lf 1103509462792863776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826974) (lf 7305604288900155785236) (lf 1826974) (lf 1826974)) (node (lf 3375425) (lf 8560289146082511536176) (lf 3375425) (lf 3375425))) (node (node (lf 10478164980977407000588) (lf 5771952180) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864796144030826654) (lf 828743704423596040) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274569) (lf 7305649325995941199894) (lf 7047274569) (lf 7047274569)) (lf 3195245)) (node (node (lf 6778298403) (lf 116561118134336) (lf 6778298403) (lf 6778298403)) (node (lf 15436669062) (lf 8781397851398063046664) (lf 15436669062) (lf 15436669062)) (node (lf 958549) (lf 7231871362397781671968) (lf 958549) (lf 958549)) (lf 100064618266676)))) (node (node (node (node (lf 548883) (lf 100064618528822) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 704584) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175328519692063694858) (lf 1071957875511640072) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2039929) (lf 8781650066171335786528) (lf 2039929) (lf 2039929))) (node (node (lf 24740957921293) (lf 6715389547731715719196) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449485359) (lf 134702523580428) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 6494001588452941152268) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 8781505954281794551846) (lf 3326231) (lf 3326231))) (node (node (lf 10134659209) (lf 8412535047308448284716) (lf 10134659209) (lf 10134659209)) (node (lf 100617327796375) (lf 1103489672657010736) (lf 100617327796375) (lf 100617327796375)) (node (lf 57731139018789) (lf 8781397857995132813332) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 1044957171689521246) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 1035947767908483124) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8191029983444245594120) (lf 1597507) (lf 1597507)) (node (lf 131407411765419) (lf 1044936278686892054) (lf 131407411765419) (lf 131407411765419)) (lf 3219847))) (node (node (node (lf 1597603) (lf 589835) (lf 1597603) (lf 1597603)) (node (lf 3288637449) (lf 125358553464916) (lf 3288637449) (lf 3288637449)) (node (lf 5302214727) (lf 8560181037701221892104) (lf 5302214727) (lf 5302214727)) (node (lf 208914994790492) (lf 7010555471708161441828) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1433739) (lf 819740899860201500) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1103490770289606676) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287955625000986) (lf 7305703363693911605260) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3309863) (lf 8560289140584953397286) (lf 3309863) (lf 3309863))) (node (node (lf 14563942537) (lf 8486457131592242069548) (lf 14563942537) (lf 14563942537)) (node (lf 12819341467) (lf 1103509465343000646) (lf 12819341467) (lf 12819341467)) (node (lf 61029942616103) (lf 7453340371076686266388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342681) (lf 8560181070686570725444) (lf 3342681) (lf 3342681))) (node (node (lf 14966841503) (lf 12214403126) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 828750301493461000) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911023) (lf 7231844337501482516506) (lf 16040911023) (lf 16040911023)) (lf 9060401163))) (node (node (node (lf 13221568645) (lf 1106006) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 125358956118106) (lf 15772016811) (lf 15772016811)) (node (lf 14698569875) (lf 7010429357724455305228) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 8191210142822503530532) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 1026906483658915868) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 1103469879971020826) (lf 3557187619) (lf 3557187619)) (node (lf 14832853205) (lf 8191327223218675843084) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 1071957878195994672) (lf 3391797) (lf 3391797))) (node (node (lf 14698127515) (lf 954863182198259764) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 7231754255613330292744) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 7010456384819777716246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539301) (lf 8781695132953935151192) (lf 3539301) (lf 3539301))) (node (node (lf 11208532131) (lf 8486529194683838267446) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 8191093033839028895752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007251) (lf 7305793443383040573466) (lf 2007251) (lf 2007251)) (lf 1116978478823964700))) (node (node (node (lf 1630343) (lf 15301640203) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 1103472077786349576) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 6051252709085342334988) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 7231916401692590342182) (lf 3293453) (lf 3293453))) (node (node (lf 14295408787) (lf 819749693805723692) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 134702523777060) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 828750302298767380) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 1044939579503476798) (lf 3522881) (lf 3522881))) (node (node (lf 86322065875085) (lf 126450682888244) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 7969660047360073564168) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032777) (lf 828753600967917590) (lf 8121032777) (lf 8121032777)) (lf 3482023)) (node (node (lf 6778429477) (lf 1035933474257289280) (lf 6778429477) (lf 6778429477)) (node (lf 40136939708425) (lf 8191120055436793167880) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007253) (lf 8191120068630932701216) (lf 2007253) (lf 2007253)) (lf 116553870114827)))) (node (node (node (node (lf 1204357) (lf 1026920777309929483) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 15301640264) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 7969849198544423469064) (lf 129207314768067) (lf 129207314768067)) (node (lf 1693419988130267224) (lf 828753601907441700) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 95118293049477) (lf 8412490002516081475612) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1103500665357533196) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 7453232280287582666764) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 8560172046994641551398) (lf 3277083) (lf 3277083))) (node (node (lf 12416458903) (lf 105564659515436) (lf 12416458903) (lf 12416458903)) (node (lf 7010591510958326464662) (lf 134704671424600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678058756990325784612) (lf 8191120062033862934548) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342667) (lf 8560172060188781084734) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 15704342580) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 6051225685288554807304) (lf 5033746499) (lf 5033746499)) (node (lf 129207784521898) (lf 7453367393773962166294) (lf 129207784521898) (lf 129207784521898)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 128651921014856) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880531165192) (lf 8486529211176512684116) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 7449731143) (lf 8560262102494514708488) (lf 7449731143) (lf 7449731143)) (node (lf 16376365244) (lf 8560081973902582349860) (lf 16376365244) (lf 16376365244))) (node (node (lf 95668115947654) (lf 8486322014807327686684) (lf 95668115947654) (lf 95668115947654)) (node (lf 4362477613) (lf 1103469879702585366) (lf 4362477613) (lf 4362477613)) (node (lf 121510733373595) (lf 882806691430170636) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522857) (lf 7453340383171314171946) (lf 3522857) (lf 3522857))) (node (node (lf 972865490509791368) (lf 1026915279752052780) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819194011) (lf 1103503968992739416) (lf 12819194011) (lf 12819194011)) (node (lf 108203214782563847118798886) (lf 7453376399873705295892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 8560262135479863541828) (lf 3473755) (lf 3473755))) (node (node (lf 35736342732817) (lf 8043735279319965663286) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042054213) (lf 7453205256490795139080) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958065) (lf 6493992588950267789338) (lf 1958065) (lf 1958065)) (lf 85771235688476))) (node (node (node (lf 11074183301) (lf 126452897726550) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 126459138850916) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 7969660049559096819724) (lf 51132995625029) (lf 51132995625029)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 1026906483659030556) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1103489671180615706) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 8781695091172493295628) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 7969876242132420296752) (lf 3522869) (lf 3522869))) (node (node (lf 8043492070650799079562) (lf 1035927976698888244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 8559919828922833928200) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9076870068535266164902) (lf 6051252714582900473878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383)) (node (node (lf 11476983971) (lf 9150639002936354357302) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 828753600028393480) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023603) (lf 828752502127362080) (lf 2023603) (lf 2023603)) (lf 981879282806915083))) (node (node (node (lf 9740205138888510980100) (lf 15704580202) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 1103489669972656136) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 7453205258689818394636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 8560081975002093977638) (lf 3260687) (lf 3260687))) (node (node (lf 14295408773) (lf 94563771777068) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 1103500666968145956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772459235) (lf 6125057704176870785044) (lf 15772459235) (lf 15772459235)) (node (lf 3260741) (lf 999906881764573252) (lf 3260741) (lf 3260741))) (node (node (lf 103914386137229) (lf 981901273039798324) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 5682272789415183171592) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016101) (lf 7969741119849947774998) (lf 16712016101) (lf 16712016101)) (lf 3473779)) (node (node (lf 125905692565637) (lf 126456722931776) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 7305703361494888349704) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147479) (lf 7969786161343779700768) (lf 8121147479) (lf 8121147479)) (lf 1105972))))) (node (node (node (node (node (lf 286725) (lf 125353654517812) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 8634112159970596012096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532526851584983048) (lf 855785093397463048) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986798679) (lf 8191246169420499304480) (lf 7986798679) (lf 7986798679))) (node (node (lf 352267) (lf 1035953267681312868) (lf 352267) (lf 352267)) (node (lf 846773498580123788) (lf 1103500665089097736) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48934106488855) (lf 828752500785184780) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 972878685722574886) (lf 3227925) (lf 3227925))) (node (node (lf 10256777044239291965446) (lf 1116987273641361452) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091735) (lf 1103489671985922086) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007331) (lf 6494001592850987663380) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 999907981276201030) (lf 3260743) (lf 3260743))) (node (node (lf 8117414157133615939724) (lf 119852807929908) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557105825) (lf 6493929528659879837704) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030076604459) (lf 8191120063133374562326) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 1335431) (lf 12885426187) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1117018059967332424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722117) (lf 7969876220142187741192) (lf 14832722117) (lf 14832722117)) (node (lf 1121531563521933528) (lf 8560036937906308562980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 253969) (lf 954848888547082268) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1103466581033435156) (lf 12819243183) (lf 12819243183)) (node (lf 16644776148) (lf 7010528436916257636364) (lf 16644776148) (lf 16644776148)) (node (lf 3490077) (lf 8781541983078813581350) (lf 3490077) (lf 3490077))) (node (node (lf 10805747849) (lf 981879282807144492) (lf 10805747849) (lf 10805747849)) (node (lf 9076653868811560468630) (lf 1103509464806129726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474179749) (lf 7453277320681902964756) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490133) (lf 8781560010671462629438) (lf 3490133) (lf 3490133))) (node (node (lf 12819112095) (lf 864791188845625398) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 7305604282303086018568) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 8191327228716233981974) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 15301640278) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933395) (lf 5682263784414951669772) (lf 5704933395) (lf 5704933395)) (node (lf 210014640521278) (lf 972878685588357156) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 1103486372377247766) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867162) (lf 8781505939988143390732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326251) (lf 8560262121186212380714) (lf 3326251) (lf 3326251))) (node (node (lf 1269787) (lf 128654404042796) (lf 1269787) (lf 1269787)) (node (lf 104465551409306) (lf 5682227753418909384712) (lf 104465551409306) (lf 104465551409306)) (node (lf 131407277777095) (lf 8560199058696801173524) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342687) (lf 8781623065464292442182) (lf 3342687) (lf 3342687))) (node (node (lf 12953329821) (lf 1026920777310191670) (lf 12953329821) (lf 12953329821)) (node (lf 14295802051) (lf 6125057697579801018376) (lf 14295802051) (lf 14295802051)) (node (lf 974899) (lf 7231871359099246788634) (lf 974899) (lf 974899)) (lf 10469212167))) (node (node (node (lf 73735) (lf 1026940568519524363) (lf 73735) (lf 73735)) (node (lf 11068532859376786292772) (lf 136355146301546) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632900) (lf 7231799293808627335180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227913) (lf 8191327236412815376420) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703204) (lf 134702523744288) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1827034) (lf 6125012668180596998164) (lf 1827034) (lf 1827034)) (node (lf 3277119) (lf 8560181059691454447664) (lf 3277119) (lf 3277119))) (node (node (lf 18143888187405) (lf 1026926274868150324) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 6051198663690790535176) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274597) (lf 6493992586751244533782) (lf 7047274597) (lf 7047274597)) (lf 3457387)) (node (node (lf 8338730055520019054755) (lf 1035933474257174592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 7969741112153366380552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007157) (lf 8781388857392947822624) (lf 2007157) (lf 2007157)) (lf 1026915282369413164)))) (node (node (node (node (lf 155659) (lf 100064618414134) (lf 155659) (lf 155659)) (node (lf 3691307043) (lf 1026937269984591944) (lf 3691307043) (lf 3691307043)) (node (lf 1663051) (lf 972878683709308936) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 8191327234213792120864) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 1117019160754192486) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1103463281961631756) (lf 3288719403) (lf 3288719403)) (node (lf 65426780905495) (lf 7969732107153134878732) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 7305766428382346068006) (lf 3227927) (lf 3227927))) (node (node (lf 12282224791) (lf 819749695953223724) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669463) (lf 1103512761730449446) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876069) (lf 7453232284685629177876) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 999917876880851032) (lf 3457353) (lf 3457353))) (node (node (lf 2214846491) (lf 128649974693940) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 7305586267904576503816) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13355929156955920744490) (lf 7969786155846221561878) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506553))) (node (node (node (lf 1597579) (lf 116553870278667) (lf 1597579) (lf 1597579)) (node (lf 3288653833) (lf 1035944469373567060) (lf 3288653833) (lf 3288653833)) (node (lf 1810573) (lf 7453376393276635529224) (lf 1810573) (lf 1810573)) (node (lf 1121530463204868280) (lf 7305676355290286866468) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 647215) (lf 1035913683047710748) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 134702523645972) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 828759097855049740) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 8191327237512327004198) (lf 3244321) (lf 3244321))) (node (node (lf 14563844233) (lf 8043735273822407524396) (lf 14563844233) (lf 14563844233)) (node (lf 16711688377) (lf 1103509465208782916) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867796758692) (lf 891813891221798932) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490135) (lf 8781695118660283990078) (lf 3490135) (lf 3490135))) (node (node (lf 14966579355) (lf 8633941017687197483062) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 6125039683181291503624) (lf 15235342531) (lf 15235342531)) (node (lf 13503516619794991923246) (lf 8781695096670051434518) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 1035944471588290644) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 1035953265466703958) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 6272559594774731063308) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 7231979450987862016036) (lf 3219847) (lf 3219847))) (node (node (lf 1812111379) (lf 954848888547246108) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 1103503964563554326) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869909) (lf 8191246158425383026700) (lf 6241869909) (lf 6241869909)) (node (lf 3522861) (lf 972878686393663536) (lf 3522861) (lf 3522861))) (node (node (lf 10404368998033136959498) (lf 9150611975841031946284) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559213) (lf 6272523563778688778248) (lf 12953559213) (lf 12953559213)) (node (lf 128108608413863) (lf 8781650059574266019860) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 8191327257303536304202) (lf 3424613) (lf 3424613))) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 7305649318299359805448) (lf 14295801989) (lf 14295801989)) (node (lf 13651122103079349665842) (lf 891813891624452122) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1026906483658555403))) (node (node (node (lf 1122439) (lf 1117012563684425818) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1103463281693196296) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 7231817308207136849932) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 8191120071929467584550) (lf 3195149) (lf 3195149))) (node (node (lf 10182981046450943836164) (lf 8634103132980131954716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 1103473179177041956) (lf 1499191) (lf 1499191)) (node (lf 14967062686) (lf 7453178241490100633620) (lf 14967062686) (lf 14967062686)) (node (lf 3408193) (lf 882809992917844030) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397525) (lf 119852807815220) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 7231790284410349322248) (lf 1581121) (lf 1581121)) (node (lf 66527500738633) (lf 8560027923010472411158) (lf 66527500738633) (lf 66527500738633)) (lf 3285391)) (node (node (lf 55528894275619) (lf 8486457142587358347328) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457193447558) (lf 6494019600652427411464) (lf 126457193447558) (lf 126457193447558)) (node (lf 958517) (lf 7305658338692754096160) (lf 958517) (lf 958517)) (lf 100059182432267)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214919222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 125351037157448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 7231979435594699227144) (lf 14698504387) (lf 14698504387)) (node (lf 13872496543863466164312) (lf 8781695102167609573408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 80999653353768227677749252) (lf 774704902646890524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1103486371706159116) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 828753600296828940) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 7305793449980110340134) (lf 3162395) (lf 3162395))) (node (node (lf 12416376981) (lf 8486322023603420708908) (lf 12416376981) (lf 12416376981)) (node (lf 105015642742935) (lf 134703329247300) (lf 105015642742935) (lf 105015642742935)) (node (lf 59930162274341) (lf 6494019607249497178132) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244363) (lf 1071978769453793374) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 1053962166686400564) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8559964864919107715080) (lf 4765294659) (lf 4765294659)) (node (lf 130857656139978) (lf 7305766419586253045782) (lf 130857656139978) (lf 130857656139978)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 1138760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 126458065109076) (lf 7046832165) (lf 7046832165)) (node (lf 6375989323) (lf 8781541966586139164680) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 7231916400593078714404) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 8043600157037493141532) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 1103500665894404116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765570287955624935450) (lf 7969786150348663422988) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3408169) (lf 8781650069469870669862) (lf 3408169) (lf 3408169))) (node (node (lf 14564139169) (lf 8634031084182186917932) (lf 14564139169) (lf 14564139169)) (node (lf 12685041835) (lf 1103512763877933126) (lf 12685041835) (lf 12685041835)) (node (lf 57731273252903) (lf 7305793440084505690132) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 8781541999571487998020) (lf 3359067) (lf 3359067))) (node (node (lf 8191210140627843104918) (lf 1035927976699035702) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 7010483398720960593928) (lf 1613893) (lf 1613893)) (node (lf 131407344877742) (lf 7305631313796454940698) (lf 131407344877742) (lf 131407344877742)) (lf 774704900767711243))) (node (node (node (lf 10000375941) (lf 704523) (lf 10000375941) (lf 10000375941)) (node (lf 15771984035) (lf 126458467762266) (lf 15771984035) (lf 15771984035)) (node (lf 981901281160872082) (lf 7231790286609372577804) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3318163) (lf 7969876235535350530084) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 1116978477548503068) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 1103472078994309146) (lf 3557187603) (lf 3557187603)) (node (lf 1810651) (lf 8560262104693537964044) (lf 1810651) (lf 1810651)) (node (lf 3424565) (lf 7969849220534656024624) (lf 3424565) (lf 3424565))) (node (node (lf 10671579283) (lf 100061329932340) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211759) (lf 7305541231908302716936) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870068535266394278) (lf 7231817313704694988822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 8781695136252470034526) (lf 3359079) (lf 3359079))) (node (node (lf 11476967587) (lf 8634103147273783115830) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8560027915313891016712) (lf 1630279) (lf 1630279)) (node (lf 2007219) (lf 6125057710773940551712) (lf 2007219) (lf 2007219)) (lf 94561490010123))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 747672312786239496) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 828750301761896460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 7305703377987562766374) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 864785690750517292) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 1103489671851704356) (lf 65424633159703) (lf 65424633159703)) (node (lf 6778806307) (lf 7231844334202947633172) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 128649974579252) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 8191020976244990836744) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638257893) (lf 7231871356900223533078) (lf 15638257893) (lf 15638257893)) (lf 3359091)) (node (node (lf 55528894341157) (lf 119859653066816) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745223) (lf 828759097586614280) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023543) (lf 8560054950105794822176) (lf 2023543) (lf 2023543)) (lf 9060401204)))) (node (node (node (node (lf 1335429) (lf 1035927979182309430) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 15435874376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173196812426) (lf 8191210127429340741640) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905775456473) (lf 7305658340891777351716) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537246853) (lf 8633850931400998748188) (lf 10537246853) (lf 10537246853)) (node (lf 7449468967) (lf 1103503963892465676) (lf 7449468967) (lf 7449468967)) (node (lf 1549287205854937160) (lf 7969741114352389636108) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293467) (lf 8781532975879558823974) (lf 3293467) (lf 3293467))) (node (node (lf 14563942551) (lf 8412580083304722071596) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651925158) (lf 134705074077790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076771388835266596) (lf 8560054943508725055508) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277139) (lf 8191246185913173721150) (lf 3277139) (lf 3277139))) (node (node (lf 6375596055) (lf 16643981364) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 6125012661583527231496) (lf 5570617411) (lf 5570617411)) (node (lf 7315742821) (lf 8560172038198548529174) (lf 7315742821) (lf 7315742821)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 136348502523976) (lf 2483101701) (lf 2483101701)) (node (lf 1333122667527847972) (lf 8634103163766457532500) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7449862223) (lf 8781623031379431981064) (lf 7449862223) (lf 7449862223)) (node (lf 7986864223) (lf 855785095276511268) (lf 7986864223) (lf 7986864223))) (node (node (lf 1140957193) (lf 8633895967397272535068) (lf 1140957193) (lf 1140957193)) (node (lf 3288702993) (lf 1103472078725873686) (lf 3288702993) (lf 3288702993)) (node (lf 122610245066955) (lf 891813890684928012) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 8191210146121038413866) (lf 3195179) (lf 3195179))) (node (node (lf 972878685320429716) (lf 119858310889516) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 104466222563498) (lf 1103509466550960216) (lf 104466222563498) (lf 104466222563498)) (node (lf 108203214755541699262988326) (lf 7969885233938512265236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490139) (lf 8781695121958818873412) (lf 3490139) (lf 3490139))) (node (node (lf 10625612834976808796176) (lf 116560447045686) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953868501719538221060) (lf 7969714090555602108424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908913) (lf 828752501724708890) (lf 1908913) (lf 1908913)) (lf 954848891969896476))) (node (node (node (lf 13221666949) (lf 136348502523990) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 128658162139236) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 8191020978444014092300) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 8191246171619522560036) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 1035913683047989276) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1103500666297057306) (lf 12282388627) (lf 12282388627)) (node (lf 1810589) (lf 6124994653782087483412) (lf 1810589) (lf 1810589)) (node (lf 3359031) (lf 8560172052492199690288) (lf 3359031) (lf 3359031))) (node (node (lf 1286173) (lf 105557948629044) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 8781280757807751200776) (lf 12953575607) (lf 12953575607)) (node (lf 9076870067985174806694) (lf 7231844335302459260950) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539303)) (node (node (lf 12013854883) (lf 954868679756546112) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 7010510420318724866056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 7010501426313609642016) (lf 1859795) (lf 1859795)) (lf 11543085063))) (node (node (node (lf 9195012228) (lf 15704342539) (lf 9195012228) (lf 9195012228)) (node (lf 103915728511117) (lf 891787500862357512) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834291348) (lf 7969714092754625363980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 855785095410728998) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 11543150636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 1103509463061299236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 828752501322055700) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 1044942878038360132) (lf 3342661) (lf 3342661))) (node (node (lf 121506572181645) (lf 14227767348) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 5903633718300100444168) (lf 106115691389089) (lf 106115691389089)) (node (lf 136355080093924) (lf 8191102048734865047574) (lf 136355080093924) (lf 136355080093924)) (lf 3506547)) (node (node (lf 94569074278532) (lf 128655746220096) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 7969786148149640167432) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147447) (lf 8560081971703559094304) (lf 8121147447) (lf 8121147447)) (lf 425995))))) (node (node (node (node (node (lf 548869) (lf 126453166161972) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 9150639008433912496192) (lf 125355869642884) (lf 125355869642884)) (node (lf 99135754527523827993837576) (lf 882806691161735176) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986798647) (lf 8560181050895361425440) (lf 7986798647) (lf 7986798647))) (node (node (lf 614411) (lf 1035953267949748324) (lf 614411) (lf 614411)) (node (lf 846771849111306380) (lf 1103503963624030216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641470487) (lf 7010501415318493364236) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277077) (lf 999900283486847014) (lf 3277077) (lf 3277077))) (node (node (lf 84023517546408279781031942) (lf 7084369473998944649260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 1103490771497566246) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772442819) (lf 828753600833699860) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 1044943977549987910) (lf 3293511) (lf 3293511))) (node (node (lf 8117414155484147122316) (lf 704564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 828744803935240200) (lf 106115288670369) (lf 106115288670369)) (node (lf 13355938164705535475786) (lf 8560054944608236683286) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424633))) (node (node (node (lf 1597575) (lf 1035933476740448320) (lf 1597575) (lf 1597575)) (node (lf 3288653861) (lf 1117019159478976584) (lf 3288653861) (lf 3288653861)) (node (lf 13624713357) (lf 8191237149027105013768) (lf 13624713357) (lf 13624713357)) (node (lf 1121531563521933496) (lf 6494019616045590200356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 385041) (lf 85767678754844) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 1103472078591655956) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 7453250294686092181516) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 7969903258232626429990) (lf 3522845) (lf 3522845))) (node (node (lf 12416458901) (lf 11543314476) (lf 12416458901) (lf 12416458901)) (node (lf 12953526455) (lf 1103490773510832196) (lf 12953526455) (lf 12953526455)) (node (lf 1099005867797004484) (lf 8560081965106489327636) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3539285) (lf 8560262132181328658494) (lf 3539285) (lf 3539285))) (node (node (lf 14966595743) (lf 105565330604086) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 7453178234893030866952) (lf 15235326147) (lf 15235326147)) (node (lf 7449960551) (lf 8560262110191096102934) (lf 7449960551) (lf 7449960551)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 14227767307) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 15435874390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 5903624713299868942348) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 999900283352629284) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 8412580074508629049372) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1103489670912180246) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253801626) (lf 7305793435686459179020) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375405) (lf 855785096081817648) (lf 3375405) (lf 3375405))) (node (node (lf 10404098780955983101962) (lf 136350985551916) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1581245) (lf 5903588682303826657288) (lf 1581245) (lf 1581245)) (node (lf 131407277777063) (lf 8191327227616722354196) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 8560289158177139441734) (lf 3514795) (lf 3514795))) (node (node (lf 105563922088092) (lf 1053942375477067830) (lf 105563922088092) (lf 105563922088092)) (node (lf 15369543875) (lf 6493992579054663139336) (lf 15369543875) (lf 15369543875)) (node (lf 811091) (lf 7453250302382673575962) (lf 811091) (lf 811091)) (lf 10470088732))) (node (node (node (lf 188423) (lf 1035947770391609434) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 9150621013826612281444) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632852) (lf 6051225687487578062860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260681) (lf 8560262117887677497380) (lf 3260681) (lf 3260681))) (node (node (lf 29139004465171) (lf 128653330300956) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703188) (lf 1103486373048336416) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967062686) (lf 828747003763834900) (lf 14967062686) (lf 14967062686)) (node (lf 3309887) (lf 8191327243009885143088) (lf 3309887) (lf 3309887))) (node (node (lf 51129505521685) (lf 1035933474257109044) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819292335) (lf 6124985639985762959368) (lf 12819292335) (lf 12819292335)) (node (lf 66527500755017) (lf 828752501456273430) (lf 66527500755017) (lf 66527500755017)) (lf 3506539)) (node (node (lf 1351717) (lf 1053947873035092032) (lf 1351717) (lf 1351717)) (node (lf 13356253318) (lf 8191102041038283653128) (lf 13356253318) (lf 13356253318)) (node (lf 991349) (lf 6494001599448057430048) (lf 991349) (lf 991349)) (lf 1035922481624170540)))) (node (node (node (node (lf 548875) (lf 954863185621057590) (lf 548875) (lf 548875)) (node (lf 3691372583) (lf 1053958868151468104) (lf 3691372583) (lf 3691372583)) (node (lf 12175256455500754599946) (lf 999900281473581064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781943) (lf 8560262115688654241824) (lf 16577781943) (lf 16577781943))) (node (node (lf 1663115) (lf 1117021359777448042) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1103469879031496716) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 8560027917512914272268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 8191210143922015158310) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 8043600165833586163756) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 1103500667370799146) (lf 105015642841255) (lf 105015642841255)) (node (lf 59930162520101) (lf 7969741118750436147220) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490121) (lf 1044953873154637912) (lf 3490121) (lf 3490121))) (node (node (lf 2214846487) (lf 14630469684) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 7453160220494521352200) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13355938164155175485482) (lf 8560081966206000955414) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539321))) (node (node (node (lf 1335443) (lf 9060401224) (lf 1335443) (lf 1335443)) (node (lf 7046832167) (lf 1053958868151484500) (lf 7046832167) (lf 7046832167)) (node (lf 14832672909) (lf 7969885227341442498568) (lf 14832672909) (lf 14832672909)) (node (lf 958557) (lf 7453250307880231714852) (lf 958557) (lf 958557))) (node (node (lf 81605370723245044590002182) (lf 1053928081825628188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1103486372243030036) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 7010555458514021908492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 8560262118987189125158) (lf 3277089) (lf 3277089))) (node (node (lf 14564139157) (lf 116559775957036) (lf 14564139157) (lf 14564139157)) (node (lf 136352328261814) (lf 1103512763743715396) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892455) (lf 999900282278887444) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 7969885260326791331908) (lf 3178841) (lf 3178841))) (node (node (lf 12819095703) (lf 954863182198407222) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 6272613635771236352008) (lf 14161633475) (lf 14161633475)) (node (lf 16040943847) (lf 6051252716781923729434) (lf 16040943847) (lf 16040943847)) (lf 85771235328007))) (node (node (node (lf 10000343173) (lf 1053958868151468043) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 1053967664244621398) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7305766427282834440228) (lf 3227907) (lf 3227907))) (node (node (lf 5570207763) (lf 981870486714122268) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 1103509462121775126) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 8560181039900245147660) (lf 6241869853) (lf 6241869853)) (node (lf 3309873) (lf 999900284157935664) (lf 3309873) (lf 3309873))) (node (node (lf 10671595675) (lf 9150638997438796218412) (lf 10671595675) (lf 10671595675)) (node (lf 12953559197) (lf 6493884492663606050824) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941383) (lf 8781695095570539806740) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 8560262138778398425162) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 7453223270889304653832) (lf 15369543813) (lf 15369543813)) (node (lf 2023669) (lf 1044936278955327514) (lf 2023669) (lf 2023669)) (lf 1035913685262712860))) (node (node (node (lf 1237127) (lf 15301640199) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 1103464381204840456) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530389) (lf 7305604284502109274124) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 8781415882289246978086) (lf 3244301) (lf 3244301))) (node (node (lf 10182981059645083369476) (lf 9150620974244193681436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307680279) (lf 1103475378200330276) (lf 34638307680279) (lf 34638307680279)) (node (lf 1859683) (lf 7969687075554907602964) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 891817192172601406) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397517) (lf 589876) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 7305577260705321746440) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032805) (lf 6272640665065582018582) (lf 8121032805) (lf 8121032805)) (lf 3309935)) (node (node (lf 3557138469) (lf 12885606464) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 828755799051681800) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040053) (lf 8560036935707285307424) (lf 2040053) (lf 2040053)) (lf 4832264199)))) (node (node (node (node (lf 1106053) (lf 12214255627) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 14630469704) (lf 100617059360931) (lf 100617059360931)) (node (lf 15772246211) (lf 7305766411889671651336) (lf 15772246211) (lf 15772246211)) (node (lf 1693419988264583272) (lf 6272640672762163413028) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9887580933094851559428) (lf 8043555121041219354652) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 1103489670241091596) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 7231871351402665394188) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 7453367402570055188518) (lf 3195163) (lf 3195163))) (node (node (lf 14563860629) (lf 8633895976193365557292) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322663) (lf 134703463465030) (lf 135802505322663) (lf 135802505322663)) (node (lf 107598678076773038304280644) (lf 7010528441314304147476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260747) (lf 1071984267011932264) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 15301640244) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8781325793804024987656) (lf 5033730115) (lf 5033730115)) (node (lf 130857656139946) (lf 8191210135125922136086) (lf 130857656139946) (lf 130857656139946)) (lf 3391869))) (node (node (node (lf 1089541) (lf 125351037042699) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 128657088397396) (lf 7046733833) (lf 7046733833)) (node (lf 7449731147) (lf 8191264170624869285896) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 7305703376888051138596) (lf 2007229) (lf 2007229))) (node (node (lf 1433735) (lf 100066027552796) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1103503964429336596) (lf 1450033) (lf 1450033)) (node (lf 12765561280206010400794) (lf 8191147079233580695564) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3424553) (lf 828759099868315690) (lf 3424553) (lf 3424553))) (node (node (lf 14564139145) (lf 9150539918246993887276) (lf 14564139145) (lf 14564139145)) (node (lf 12685041819) (lf 1103500669518282826) (lf 12685041819) (lf 12685041819)) (node (lf 61029808136231) (lf 7969876226739257507860) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 8560199085085080240196) (lf 3391835) (lf 3391835))) (node (node (lf 1318945) (lf 1053942375476953142) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 7231844327605877866504) (lf 46734143692867) (lf 46734143692867)) (node (lf 1958121) (lf 7969714100451206758426) (lf 1958121) (lf 1958121)) (lf 819740903148535836))) (node (node (node (lf 11074117765) (lf 1138774) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 128657491050586) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 7305577262904345001996) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 8560172045895129923620) (lf 3326211) (lf 3326211))) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 1103473178505953306) (lf 3691405331) (lf 3691405331)) (node (lf 14832853149) (lf 8560289126291302236172) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 7305793455477668479024) (lf 3473717) (lf 3473717))) (node (node (lf 14698143899) (lf 12214255668) (lf 14698143899) (lf 14698143899)) (node (lf 4362592311) (lf 7453115184498247565320) (lf 4362592311) (lf 4362592311)) (node (lf 8781695141208057757862) (lf 7305604289999667413014) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408231)) (node (node (lf 12013838499) (lf 9150611981338590085174) (lf 12013838499) (lf 12013838499)) (node (lf 47833655337027) (lf 6272640657369000624136) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023651) (lf 6272631663363885400096) (lf 2023651) (lf 2023651)) (lf 819749693805658123))) (node (node (node (lf 4899020805) (lf 15435874315) (lf 4899020805) (lf 4899020805)) (node (lf 103915460059277) (lf 1103473177297993736) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834406036) (lf 7231844329804901122060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 7969786164642314584102) (lf 3211535) (lf 3211535))) (node (node (lf 10537312389) (lf 94562832252972) (lf 10537312389) (lf 10537312389)) (node (lf 11437260579116744491030) (lf 1103490771363348516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7181492323) (lf 7305631310497920057364) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 909834889216999492) (lf 3178821) (lf 3178821))) (node (node (lf 103914386186381) (lf 136347495497780) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 8559955857719852957704) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835916005) (lf 7305658333195195957270) (lf 136904835916005) (lf 136904835916005)) (lf 3391859)) (node (node (lf 55528894275589) (lf 8412697187890150195264) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964745) (lf 7010555456314998652936) (lf 48933166964745) (lf 48933166964745)) (node (lf 991351) (lf 7231916398394055458848) (lf 991351) (lf 991351)) (lf 119852807651339)))) (node (node (node (node (lf 1597573) (lf 1116992772475125814) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 15704342600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663173) (lf 8560145008904202862600) (lf 1663173) (lf 1663173)) (node (lf 136905775456441) (lf 7453232293481722200100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11610988677) (lf 9150359765465805717532) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 1103509461450686476) (lf 7449600047) (lf 7449600047)) (node (lf 12691900403601495457864) (lf 8560036924712169029644) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326235) (lf 7969885243834116915238) (lf 3326235) (lf 3326235))) (node (node (lf 12416376969) (lf 8486367059599694495788) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 134705745166440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076773038304034852) (lf 828759098391920660) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391829) (lf 8560181067388035842110) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 1035953265466703924) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 6493947543058389352456) (lf 6644359235) (lf 6644359235)) (node (lf 7315742765) (lf 8191246163922941165590) (lf 7315742765) (lf 7315742765)) (lf 3506557))) (node (node (node (lf 4630585349) (lf 136348770959432) (lf 4630585349) (lf 4630585349)) (node (lf 1333122666856742920) (lf 9150611997831264501844) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1728595) (lf 8560289124092278980616) (lf 1728595) (lf 1728595)) (node (lf 7449862207) (lf 882806693040783396) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731789) (lf 864776895194464284) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 1103473178237517846) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245066907) (lf 909828289194442764) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 8560145027595900534826) (lf 3244331) (lf 3244331))) (node (node (lf 972878684649324680) (lf 9150566939844758159404) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104466222563482) (lf 1103512766159634536) (lf 104466222563482) (lf 104466222563482)) (node (lf 108203214782563847118569510) (lf 8191246162823429537812) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3539291) (lf 7969903275824812474438) (lf 3539291) (lf 3539291))) (node (node (lf 1297054836638056464) (lf 8486457137089800208438) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11953940559313576148996) (lf 8191075019440519381000) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15973810352) (lf 7010501423015074758682) (lf 15973810352) (lf 15973810352)) (lf 954848888546885643))) (node (node (node (lf 13221798021) (lf 14630838362) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 136354743648356) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076869) (lf 8559955859918876213260) (lf 51133264076869) (lf 51133264076869)) (node (lf 3383707) (lf 8560181053094384680996) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 1116978477548617756) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 1103509462390210586) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 7010438369321756573716) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 8781532981377116962864) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236565) (lf 954868679756480564) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 5534689829625983565832) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 8560009908611962896406) (lf 1908841) (lf 1908841)) (lf 3359083)) (node (node (lf 15235080355) (lf 981890277923422272) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 7231871349203642138632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 7305649331493499338784) (lf 1859763) (lf 1859763)) (lf 11543085067))) (node (node (node (lf 1138699) (lf 16644104312) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 1103490769484300296) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106587159) (lf 6125057699778824273932) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326223) (lf 882806693175001126) (lf 3326223) (lf 3326223))) (node (node (lf 47832446984211) (lf 1026915279751774252) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503480342) (lf 1103512761596231716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15369789603) (lf 7231862348601457147924) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 1071964475802632260) (lf 3162439) (lf 3162439))) (node (node (lf 6936696433977169445004) (lf 1026937269984591924) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691323553) (lf 6051207670890045292552) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 8560036930209727168534) (lf 1925227) (lf 1925227)) (lf 3539315)) (node (node (lf 125355869642914) (lf 136352327729216) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259970569) (lf 8191147077034557440008) (lf 57729259970569) (lf 57729259970569)) (node (lf 974951) (lf 972878685319921696) (lf 974951) (lf 974951)) (lf 1138740))))))
set_option maxRecDepth 524288 in
private def p30235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba439946fd8dd21bf23a1c7430edd11263b684488e631db439846af8eda1aba2d1c7930b45192e3c9864a8df31e4c37c46338f4218ca3bfc79f0c651df63cb86328ef71e7431947758f3618ca2e6c77f0b991dae3be85cc8e3b1dec2e646578eea17322d1c76b0b45112638e8448802b195c00a46518ca20052327c64f0029192e32580148c8f191c00a506f832e0a5c1ad4fef81a2019c7f75069831a41a2813c071204d3e9e0468fa69f4302347d0462b8bde18aa294c5f10a510876038821c844b01c4112422180e2088210fc071043d088e038822284af023412b46258bde189223bc5f308ed043e037810e81470224051452d8be214b2295c5f10a5511f62f9847c88f317cc23c44758be611d223dc5f308f5189e2f786268c5317bc3144f6581163d920adc08b02b50fae03983ea9f5f182c7d7506d87523e2a7afc0711ebd41ae12c81fca0d3020c066815f028d419e2838034a06b1b5c365c7730d9506061a6828082ff060431c817e8d1b1afc3c0868d032e01a4179903485870dbc16143ed80e60fb2832c1a709d5418e1a483408dcf1d0c373471b8dd21c6a34ac7910d2941860658100a0bf022c0d680baa09707cc7b7467b855a16d2057c67b015d401605f9004a08701a4821407d804a007403e5003a0060262343c76d0d0d19e603280af00ca19e43c0868d2096040282ec36f0379416e04580baa0b31bfc330505788460a127b5c5e71ed5414e38087138f261c4a381c2a120a51b3e05786cf020519d605786750cf21e443c086610e0601ec00383dca05f01c4817505580720262829c08d0175414615980baa09f023415680ba8cff19fc057504d80ca040a825c2ed0439412633a80ae8eef1e643bb85cca08f0b2c1c6504580ca00fc1ff807a8dcb1db4372504381a2065404282f3028e40d4820cff50d31193600a80af0c9a192a361c7430d8540fe0ff820303aa0a12384c6e90e11400e80180aea07b015c13a903b83aa07f233bc677015d40a68148374a0730b2c1424ff383a63fca809c05b202540de332866ea06b03440804fe380e23f8a819c0a1050d09160428244a0631ae43c5502f854602ea80fc5e7203d1ade15d83748cb3196435b502d80da013c03e43e780e60e841f346738d861d0c339502b84f60b32804c08904f64022814c7870ddd409e151821ca04b185c811c6330f0a1e643cb50218dae1ae63b986b88cb7196c3924fe385463f8a80fc5f70c2d40763d387378f321cda80dc5a50aa94066270898c8f0f1e243c3467d8cfa02ba38fc7990e3d405e2b08f6e8f471e943d18fd08d071a0c3c98662a02b00647c1501383a607f235ec247015e193435e5011839e14dc10a46658f021992807c15f0379041e03380af0d9e041a806c5ed05ca3f3c30b466d8f2619b27b8c5cd0c663dc43ba465f8cbe1912805c5e70cbe3f427f4c5cd1fd21d22804c0570145401e3c986bca00b06340b080af012e400e33a87910cd54006044804d01453ffe33c80ae8e0f1e0438146b38d661d0c3834ffd8736122c1f24ffb80a23e0a7fcc08f01753fde36780ae8ca7194c0574ff58f021a32367c68d0f0219e2329c6530cf5195632a86ce8d131e443444fe7815e3f9c3304ff3855e01c4181821c8d371db434d4ff183e62912347c06d009a01f2329c6530d1e04027f7c19502011a5e3c986968dff1e4437f464d8f2619da005c1490d2e1a6c32686530cee1c5c057800b081d192605786750c921aa40df4fed8d121e443304feb8f261a0a7f4c7a50ee91076047841c8ec3138449c42078f321d820ffc1ff003a081a7f3c7910ce93f962af85be9fc7074c10e4fe180e20abc0e9821e9fbf007c01981fc9fbb014c7c14fdb8c86197e3d1865f0f2b1e5431944ed836613b27b5c5f71ed51b8e15985b48cbb19743714fd983ba077c2f14fd789463f562f7832d0c51196e32d878c9fa717e42b386149fa317dc3224fcf8f0a1b4e3cc86d29f9b0adc1b84fcb8c0a0f6c2474fc98bde0cac3144fc78c1a17bc19486289f5f17bc7d74fc583b200d27e1c1b309d53f0630186449f7f1bac36ec7a50db93dce1a58f729f7b0d2c7ddc5ef1ee53ee626b863a8dab1b541b986598cb21bba7dbc7a30f4a1b427dac2e71f1b18cc7c686d48c33179c30c4fb389ca3ec626a863a8ef31de42e647218f121c8239ac7a50e693ebe2bc86248e531e943944fad867e0d0416f82569f571e2436a4fa9859202ea7d3c1e3055a095a7d2c5d11ee93e8e1a7863a9f430aa412b45278be2149a7cfc60306ae0be27cec5eb092a11042324cc99992098476d4f9b83ae07541a14f99867e0d0c04681d50556095a7cbc08f075210727cac34906853e4e0d884e69f230d3431d45498e0a15063b6868e87d30fa42a085490bc53e3e319874d1f1b1e243cd41d983ae07642f14f8b80e60f9a670cd4719c2121469f462b8c1618aa7c4c0b5038d18b62f7862c9f0f02e40e34f8580e60e841f44f8380da01f27c0c1a709d13dfe31983710f2e1e643764f7d8ba63dee26e8f7986a218ea7bbc5d31eeb0d3c7b9c4dd0c753dc63d287949edf179c30b85191edb1e143a5c7990e953dae30b8f698c861e0c7b3c7a50f453d96070815a9ec7179c2fe86189ec3113422780349ebf076c15482249ebb111c2584f5b93de12644f04f59938612644d94f57842208f230ac5e70c29) (ReplayFast.packedGroup 6 0x1d3c36b5039869a40e28d0c2d105cd467e0728186a33b1d0c33e5127a24e18ca8cdc5f10c7520160f781f11009385e27985189ac738ac6b182f31c2d46662218466a327023c04584d32325465e233919585ce1c9e36d8726a327112c2645191803200ac0fe518f811202341434d519b720bcc6a8518d816200a408750c1a1820a1a8c5c7650b1146261439187803200ac1015185a1be16228c0d1810c2d40e6044808d207145f636d917ca30718648c0c65d0f1d40de01c807b206e1dc28bfc1c5071543c68788774a237446c232517d8f1e185a63ec16318f945ee15481db043d3fb68228fed020145e61519174a2ef07840f185e2a2eb074c10f517380d2072c3235171870e0b328b7c437073614dc1f2516d8a6e0f8a8b5c0d10d9d45a606080c7168d459e2ff86428f471e8c3c151659d5e14dc7a151639eda185a28ec4f30a3945868aa80bb01160d0a85cd0b907b9407680e84b29b471c6c00a42ff9b42368c2998d7685ef0bdc2e282fea2bf0a3c1498d12a2bb12b4207467384ba02543398244a2b716142085159832a03440a35157854a0b3283cc04920f1455604682ab0175454e20f8c58a2a30abc10e468387fa1184341807aa29f032c0688c448d071a0c07646cf80ce1b3a8a6c0cb02c641060ca81472082040a8a5c05f0a4a080a8a4c05f0069140e28191478c1e178a8a2c28d039a096c1235143887614c41ef5141835203740874ff7831e3fdc082513f8b1244f61a98243067944ee7d586eea2730d7416c833ca26f13740508188a26b3d9c320513389e21462898c7550e9144be306857b0c4d44b6155836aa257112c23a512987520fb2893c6a702d544962f78f78a24718942eb8528a24315ec86d511f8e4e447616886db05c9446e392877ea233134c2258476a22f167486a51158bce1d1a889c4e109714446225847aa21f13540508153030d4436225910b879611ea871c5f721c50bee168835705f544263bd87650b191b1e3af86c6a20f1e148775105879614aa881c24f1f29440624b90f508cd43fe27d8594a1fb0d4c19f50fb89aa106426150f989ae054c26250f789fe00d287ac72521e71e3430c50f18e42119a877c5f70c3143b63c28618a1d713fc27e8034a1d3112c26150e7858e02ea872c3490c75433e26690cea1c7124c30c50e181d205aa86fc7650ef543761278596a1b713ec29450d9849e0cf286bc1d504ad4356043808521a1434e3c38762a047408c30c50d189e61632867c443096d433600d81fc9ba31354264471d8a761d6c38e4d5980b6080a6a9cd53032a43326a9cd591aa606746e84d598336065c0cf8d58a19b06640cb8d96a197069c05d50c98082019c05f90c30efa431e344866aa18b363c1fc8d8aa187059404a435b85220dbc1ad50c18be2080a85fc5010b2942f606080450f2142ee01f83f307be42e682c807a9daf3b6c77083fd1dad3b6e1f983f71db531ee85c8bbb017a31ea85cc0c3017e2d5a85bc4bf1ec91b960cd82f302011ac637286b0a16b2a0431d50678a12419a859c4a709cd142e28585e2a1630eb41d585e2870b0e1431d50af854a42b60d280baa1571a6c3388096a1530e0431d50a789f6149a84dc36b0696426a852c2a70599428e3358096a14301bc0d780baa13f065c0a3509d84fa18ea84dc2d9068542661529097836602ea84ac1b320a1424e1ca83dca1230354087508f835e01bc828508d837e025c33686aa86330e9c1e9431186320c442f1508b89f6166a844c6850cdd421e26c8476a10b00cc10140eb8d021aa407581bd21070b9436986ed06e1420608185410ca109fe13f863aa0ff0bb4197507d8bde18ea83dc1030d121a0283cc46101d941de3438650a0eb00940fe507389b218ea838c2b306d5418629283d2a0ab1a04826c0ed2093115c2525011885a18ea801c0d1031a3ff63358695028d1e961d083d28f431abc0df479f8c661bcc1b943a7874e0e942f1479d9fda3fba3cdc1a5038d1e6617282f90f2f1b7436847938cc61b963368096864713740bc863a86370c6c2ed83228d671acc1ef46c18d821b941ad467980e219e2005c08700151e46040900287d301cc1f4478980d640423c0c4351ff91df60c790608ef301cc05d4773831e41323b8c08120a91dbe02d81fc80f7019403d451b8bd2146a28ec5e90a39051e04181468133020404c4247810a091a0a4c08302910536041814c87c301ac1f043df80d60f7a04ac08101291046043841087bb01ac1ee43e580d60f921f1c06b07c5052e041814a842b01a410a410380ce040a082c067020904060338100881f021c2074413810e104a04bc081012d0ba62f682e885cf17b417342eb8bda0baa235c5eb08d511a62f5846888cf17ac23342e58bda0b9230bc5e70c2d186e2f3861a88cb17ac232451f8bd2147a28bc5e90a2d14662f485188edb1e243bc47598f121d62395c7890e551b863c486e08e9b1e243a647478f321df2364c7990d911a8e3cc86a28c9f1e0432746858f021a12388c7912091191e3c886468deb1e4438846f38dea1bca36dc6f50db51b3637a86cc8d771bd435d46a78dea1a9a39ec7470e791cb63a3872c8e4b1d1c392470f8e8e1c3a352c7470d491d963b987648eb71dcc3ad470d8ee61c323a7c7730e9d195e3d286568ebf1e943af47558f4a1d52374c6e90ee11d1637487448e67)) (q (ReplayFast.packedGroup 6 0x30bc74f8f2f07fe3d0c2de822d1dc147c6923855b245234540398071025e48f474085bd23e1491e2ad922900e601b40978c08a453345405a80731a063d0426c922908e934563fa887f248e211424d84a51a29349603880251a43349469052478fea21fc1da83cb10e215b468184030e161c34369878b0c2a1fec922c5c505cd340e3fa8d0310fd3d263c286d32341340e24c88528ab7156c7a483f91a063d241f98ce519b9347e1168d1e873f0d2c31d42f58102021c5a0842716e1041e29b829d1ffe1c1c1f28013073e0e7408382f505e218548afc6570f053d260368f4916e9222e037806d16be063c0388b6700e62dbc03185bd0b6e2da45bc915f018e10ec29b800d07ca003c00986ce801b1c1438385411ffe003408148858a6a221444552438dae1ae411f4c2b98820fc4615524189e6167428c523f89f214a2442c5670ada2212906c023002e136426e80fc9ab348345f4478d80e201b45ed822717e91c3e387878c9a53020c8024d258a4a3562690cd21045208cc2de8e769a43388411685bd1c7134361fb8d0c9a2b02d403984eb1e8134367a48f509a073d246a54cf18da60baa2adc0b500e613ac69f45578ab6175c2ab4ce5804e005c2f985f107a62ac266ec5bd0b6e01c466e8d09045a348266ec5bd083e10ac214863b016a01c4037806306960d241a381c71a2a33c46828cdd1a1a312c061818f22be021c21980390f22401412e8ce50672340a68acd15045a34a268acd15045a349268ac537053a10ec05b8025073600142bf858504ae08b468a523da47a0ffc1f98f06a47b3bd41fc8efca47708b47645061804e005c83051ffa3fa47fa91cc17b014547ce03980711d0208c48f985bd1e0d48de011801702ea03f291ac471094948ce29291eea113020401c80970cde19ac7fa8711041e04026dac4c302b531e60b2908898df31bc6da816318f131be0b2815f18dd48c626a921ea2171364885522f8bee1902916c4190b2948ae13e82cca453112c27352278fea1292912d053081d488e23684a4a4430e6c207516b832a45aa90fc0b500463dcc0ad521d8f0a486e36982e4a43348545b18b4102c22d8290ad215168e058c5cc521582ca057c5a2521383ea168428f5089812e4224076520980da01bc5c38195031e2e845d981711f1147e614e828f182616e45fa481590ea20548fc51fb869648221dfc03f00f60efc37c8662a37316848dc4391869a0b2c1c850bb8c1a0ca4313508388821192786c2d121053b9e2428d609dc70e5485d4d9780e601c40368be11afb38741198e74905f20c424a88528feb3d243fa4823844e08a45fe4813a3460b92406c07300da30f429b8c2e8feb208c40680711d5a1fd44098231045a3d44410c5bd1dcd203641187f5102620bc039807100de20846be8d9f07ee0cac4068faf23f5364637c83bc902b2054108887490431fd42428823102601c40398ea1046208b47a385bd1dc5204e039806f00da30e45c9848518611fd641780b7016a36443fa832d06560dac78a88128feb208c4178d910fea0ca440982111f5e216a3fac06f105e02dc05a88210fea0cac1b5881306ae365a3fac821105e364419588130fea08b411482f305e2420a6c8c0b7016a01c4196832b10420dac40983571d1d20be0368f49181e208c7a4806f00e63c347828d9107ee12144174f49816a13aa78ac06f00da2e4c1798c1c909b20e47598ea10a623ad241cc8391e8e14cc7a448398a6a14dc7aa48239046188c05a807109d63a1c4118839016a13ac31180730b6e3c1429b8f149073208c31180b5094613ac01380170af215ec41c884d110a0f4c1dd8efa904702dc05a9215065a0cac1b5881500da208c3fd83572425485605a84eb242a189c3058831242f21d41ed8852a42b01cc782521385a2180c7e087a70f521b4c37082e505f208a41158c1ea4230d5c7e0920f86e21bcc3d6520d844e3002905c35101420a2289bc351226d482626b81530305481e1178bc6a40b2eb41178bb0a40708c411c8de6a403349c5b482311a0947fe038806d17b639c41198e1aa3fb08b41148e30a3f7084441c51f980e601c42b583db1d4547de039807123eb13e42ac51f380e601b460491f1845a3b2a8f7c017004a080a860c63721810d6e0c8835aa3db17742f081e4a3d70d2419f51e9872a0fbc1ee51e7803e009c01680331ec211e28f2c54d22e9478e6fe822d1bdd478614980c11ffd1a767ec821c800b10442d687430e31000e12e8005028e000c0088672800b1a7434d86c30ce209140028094a3bf3dcc05151dd895a0532339c28d0ce5476e033819d0cf90af61d885e2842b0a5410a424780d614dc0438585039e0af412386c50dd216b215ec2bd233b46742d651d987a2016c29551d78ef61d942c35139868e44e28eac3470c75474e8d182e6a3a3172417451cf877647362798516a32f170c2e29196a39706948aa51c9883210c28e3c35101420a128e2c5a103e20aec13551c386ae0dca77fceff18260fcc78451c197b639fc1f98e80a37f1d4c35d823ca37b39ac74185851d1546be047808d235d46ee30384f71ee1328e1308ca2a37307c428f51b78c16189a8dac02b043946ce3b591b18e4a11928d7c5d70b3546b62d28642a3571d1c8834cf38e8e1e1430d4ce799e6339c0b08c50a353080c14351a78ade3dba8d2c5192347) (ReplayFast.packedGroup 6 0x2dc600b8b6d84ea028a5b1c06d00e629fc7b94b5f810a073c3254841808220be05f80968d0301cc0368681026a30ba340c82f00da01cc07288410d022d5453f801716be028c21690e496bf01b4039806f0d022d5424980e5027601b40398a7f06451a06036807300de2e340658681174a065483d8b5e8d030104036807300de2e34065807117c202dc05a802302b6057407686810d0a1a2433786e50206305c052818f067602545dc8bf104b209748b88bfa9083124c88c884096bf01040b180ec91171a1434c487f82ca423242fc017004a09fc0fe481580821d1605f8c788c43149c2adc5dd08f510261e58b68852b041c0368073181203942ad8871052a15c4619429580e601b40378b8d052a30bc604855f0c46102443f870d0bf61e2c30a455b80e601b40378b8d052a30bc05a855b094a13641e5847b0896139c42f84e11861156e3118621065647dc40a4295890609de24c87f510fd091e20f847a820f01cc036855b020e0a543a2824716e201b413b812f16d909de13b806d07e204bc5bb427780de01b409a812f16be2d8c245888a848f1d1414a855b00e601c4037806d00c629e45b58c0917b62e1c603843923e2067424583950b6e16f48fc8eff17ea14dc1f28709177a2d4421684230c76302c91c824704ee2fba5dec081051e030433f4b71825e2dba3a2c10700e601c43a28b711d0204bc6854b7196e20ffc3a2810723e601cc0978d410b7a08b46914b7384c202625b8c073052a1d1477a8107025e34d25b4c4f90a4d2d8614790048e8b0fcc14a807300e21d143b7cd0d24791d16083829507e60fe40978ce519ba34e2387c4e30e8a1a4a14ac76f020e04bc14a42f580de01b40c9819d16f90a56036870f23320ed42ad806f052a122c5af83f919ba338a14ac55b0e1e1dbc8cc83b5020e0bd41fc8cdd052921ae05b90a9213a0b3214ac2f5087201c40378d1119c6107c215819d1a8a317c1cd829522de353c2dd822d1a4d0a5605e808700e2344405b8063004a1c0438387130cda3ffc2088771052a15fc12c82571a390bd60368439016a01c4037806300462d7c5b382f50852107c215819d16e22d041cd886b16ee14d43c087010e26103c25384ad16c2218c0ad8135031121ae036807116ce018c2db85bd16f22da48b7870723c1218e05a802310a30d2c0ad470f820e156c26f876f00e604bc20f8d3b10a24664214846d0986128c1e583b509262dcc431886b0ada186c387840296e701cc256921f19d5214609784a500da01cc5b780711a16188c406c2311a811dbe3b7806d00e647cc604478d8db60baa3b7c76f085201b42ad880d16d601b420f8c0b2332214460890610b7a1e345e44851873601b40378b8700e22f6c21c80630a6a1e043808713081e12b45d092370c7520362ad8439085601c403783f9101a364c7448cc1033a122c05e8851045a3b42428c0711d1201bc6c9841f1e16018c2dd8f17053a00348b7480d8ede41842de91fe8edf01b4083807300e211c45b58d2d1a0e0fe469885bd1a3d041e083876f101a10a4039806d10a230241fe8ef490a30fdc1f78c06901b1dbc083807300da3034781842907e63be23b7c10700de01b421484d909ba2034428876f02760cb47c4485180e601b45b98d3d07e634da406d20d020d1dbe41788511081041e3b7855b101a041a541c61710bb3f3c173480d80e601c4406885d150620341f9924719ba2ef41168071004a348474c4bbd80e601c40128d211dad2a0e406807115060fe4774822d1d5d2a0e406807300e22176770885b845a3a7a406c85307ee01cc038806f0906362c1168d768f673a141168ecc820f156c039806d020e30249268c0c820f48d43b7855b020e4934039806f00da4942083c07300e201bc0368bfd185e2e445f28439033a122c083822f1875041e3d9806d150601c45f2806f172201cc61780630abe16dc0938c3d101a2ef442d80c71f5e041c42e524b87ea0fec61152358ab601cc037806d16de492c5af476f80e601b43b7923516de2dcc1fa85bd16ed48d63b7923507f20fdc2de8d48a46b01cc69e84010b7a35023b7c55b246a493c039807100de00943b785bd0b76155c92983f907ee3abc6d38f53091614dc42d525380e601c492984011cb608a474f525380e601c472f82291d45493e039806f00da16f42dd924f185e49465c6848310a5493e03880730aae01bc036924d17222f94406848b10b5493624088529e5f493479784011e6549361fe83ff1e8548d6039863b233248d42de8f3b16620ff45934f3b87e60fe41fb8f3aa497122c42952498b4207d417591a30a3d491e8cc8b2a8edf09e43b7485189321254428523b856e08b46cb47a38f46407a614cc3307de30a291cc017247148d6039806d150a29fc1f78a7aa45345f48d052178e1a102a8ccc027002e34962f985f107a534560a982d9067d340e26691988ab7345490b855b1a2a340c9148d2500e201b491a8bdb0b7a15d45fa822723de2f2291acd03025e156a914cd250fea01b491a812f23e330441f88c069a4b1fd40398d25025e48d491e4d25804e005c69284710aea0f4a692c3f300e204bc686ce7f0b7a48ea681cd150ab6340c1fc83f71db634946864d03816a01b468184eb18713b6e1fc83f300e23cec74c85bd045a3b6a68ac7f510fe01cc038806d1a2a47c4422849b244e))) (q (q (ReplayFast.packedGroup 6 0x41c065829500c63b745898ed90b6e18ec043843307363b7c3d8829d1b92194c33b871102be0bcc178864b039603aa106c063045a0fe41f987730f7a32c410682291c691ef60c780c3019616f42dd8ccb1e7a059421d90888ee708b41fc803b23321dcc345866d105e08a43de85bd0c762d5413c8c8e8f7b32e49198c828ee7107c8cc8063045a0fe406580b5076e1dcc37287f507ae0f64252821308da1ef427384c90c761f2c1998cae8f9716f41998cc28f7b335c2de8cb68edf0a541fc83f3020e0df40bc818f018600ec038876f0f6e1ef443f8c9e8f7b107c8cc818f018600ec06580710c4616dc2de863b101e1ef4649904918f11ef603887eb0f961ef2407c43b08663aaa3f5c081010e326a3e5c07105220a4c1468e93066239ba3dec0c3007601c403186770cda20bc919823318fd1ede03880631d36325c2db85bd010220bc74e8e730cd610ec14987108edf063c061803b019601c4031842b08463a6c5828e970c4616dc435863b010e10cc74e8e730f620a4c6e2867702be1dba106c1650102030c01d8063002e0094106868b0cda41ac04a420d831e030c01d80cb0efa1dcc107820d07ae0f64326476f9fd641321c1c16502be31c21bec29506fa0fdc1f99247020e05e407280b500de01b476d813b085218ec1c1834b038d0df61be8295090a214a340c6ef073f1e1c80f437f88462d4a1bec10701ca01bc036813b00da2a140388be502f2041c1bf837d0706306c31d82f3064e071426c880f0f6e03a43f5437f80da02d40e3885f150a0e7a105c5d90bc20c920bcc20b06fe05e43498709052a01b4603839523e201bc5c3807117b602d403985b71dfe10ec29b83e5091613ac6074179852a01b4039837f041647c43de85b71dfe10ec2de8bf500e22f6c8fc806f170e041c06586e5180a301c0248a79016a018c0bc8b5101021a0406084210c760de490481c70e2205748514179885a18ec0bc83791f111a0614a806d0416302c2198087020e0dfc6038049072a47c40378b87019601c45ed8a7900c602443b784310c7247e42de868117ea2e8406081950ced0dfe083806d00de082c5c380cb00e22f6c53c829508562d44020841f0852302c219839b0ede1a2c372837f180a06545d083330c751dbe040807100da2f6c05b8063004a1c4c336864b16be10440e58bef0afe2f2412b825904da02640608bf486ff082c0368063020e01c45ed806f170e29e42158b51052a107c60584330736084c5d980cb0dca040c60284850916303460787f51f0212942258dd106663ec2109c0410102032c0c7882f017e19bc3358ff50c9e1c44109810084170a5403983f9041602f41bf923d085633021bfc20b018a02f414a83f30b7a3b242158cac84170a541f9807300e21dbc10585bd246647fa105d199052a0fe4105841f1e15082e14a83f9020e01c4744822d1da208a4724806f1b26032c01d8063010e10cc1cd820b0d161b94779837f1c021df40c78bf1041e3ffa1bfc0b7016a0dfc0e3885f1ef20b32105c06f1b2601c474480b700c6192c5af820d04163ae4329826d031e066c1668e0106fe3bca1dbc19d0916040a14ac3b723e60a521dbc3b7052a01cc3e58a99187a216c77084011dca01cc0388e75045248cc71b485b987a2a641db829500e601c45dc885b080232661168ea297731f2c9198bb8987b04d41db4bbd84c2025254cc3b715320a5242dc07300e2216a54cc7cb00e601c409a8ed710b601cc03883fd045a3a523e5ca990b7a1f2a564c27916c52a661c3885f016a18ec0e38351016e45c242fc0b509ba071a3e5c07323322ccc1ff8b26876f0a5403983b70f9637e403980711bda08c42de8e068f970a541db807300e208b46f6472d8bf6123c39690f28f7b041c072806f00da04e23d8c01702ee0d2405143b780e601bc1db818f031a06446ab8d9506660edc0c7806f00e606346ab806f00e62b24340d2310c750ede14a8107018600ec05a807300461a0442f8bbd0f9618ec26c84dd09aa10a40ad8c6f0f621ef454c83ff076e30f4337882f199e16f41168cb2987b00ec039806f00c608b45f88da10b7a362a5f8cff501961df4106864e953301cc0378cc71b32374c801882e8f970394039806f0be218d48cc8ac9164e2a640c480cb02ca31e41dd87ca977b01cc215842d0c7617cc2f78b2707fa1294598485f852a01cc0838071160e217c8088c9890bf030c01d887e8d030a54083807300e2005c012885f0d0216f45de8e7524760d240fe4bbd8b7a01cc03791f3045a08a45dc8cb31b162ef48f78259069a15ec83f90c88d03217c3408295020e030c039807117e232640b281be985b1c9c7ce4bf1852a01cc8f9822d045208c45de8ee504f2397a5dec6390c6e01cc5b18b551c6d217e14a86390c6e02dc8f9885f177242a49154bb9a47601cc5dc4681852a041c061803b0d5619b403986370c721a04861825923e62d545b1923b1773365c5b8c2291c6d2d8e00b907496ab02dc85482cc8d0301cc0388c99045a08c465985bd199d0a56036807300de2e340838c09052a1a045dc818f0196040c345806d00e62ee45b18b71008201245aa842b18452dc6336806d00e601bc5c680cb00e22f84031882f16aa10ac611842316e230b45f8839716bd2dc600b80a300e201cc0368be116e209c45e68ba5844e2fea417c165105d) (ReplayFast.packedGroup 6 0x22440f9889a82f307bc0f888aa828f06bc1b5410783a6089205ac24f050102b68af8616801701c40378295015a002c05a83f707f235ec6d385bd045a363205ac06f00da2e44429848104ed002e037806d015a05e414a800b016a041c09a8b7c820f0fcc0a3806f026a10a46ae40b5801602b414a8107016a00ec1f983f90c960df431d864b00de01c403184d5243e10a42108d751b3a31946aa8d9b0b7a02042198b611b110df6216814787e6192c31d40b5820e02b4037806d016a2d0c0b2804114de002c417866b0d2a0df426a921f028d0df6036806f14de18ea17ac4dd031102d6056800b00da01bc5379010801702b40bc8295020e02d4038806f00da04d43a283b507e601241f88b8116fa2e542de85b7170a2e5c063828f08760bd43d8842316f62e3c066815f031a002c25684a709d22e4a17ac06d00de01c45c085bd170a0a3c5be80c706fa18e40318b4308620594802837f16f60bd443184c117251d160bc813500de01b40568295020e1d145be8b8b0856107c5a18b8f00820594219839b105e19ac34a86f5081e129c431814796f603340c681468edf05945de474587f21d1403783f900e601c43b78d7f045208b46b68ac921891dbe03780710b7a48cc3b78229046635c23b7c07100de35841168d648e8b01bc0388d751b3a16f41168d888c9701bc8cc8ac686ff01b403780711702018c2de8b85051e19dc3368bbd012a2dfc12c8b6286fb01bc036808501062e0c19c8b7a84fb136423d420d899a110c23240eb808221fa056c37d020e05e414a80eb041a0dfc09a876f004e005c1e984a30c96005c01383d308ae032c038806d008202b43a28bac815b024405a806d00c602b45dd843307361dcc3de8bb122d209f40ce84eb177d1ef6039807100da16f42dd8bc10aae22123b9c28f053a2ec42dd8bc28edf1dbc09a807300e201b403183cb0ee616f42dd85570f7a02b45e0853510e91ef6038804100da1ef23b9c04100e201b43b987bd975a063c05f887e8ee702440368063015a2ec45dd9169051e10cc1cd827d033a489a13ec063015a01040488081019601b4329827d05e619b45af8bb5012e2ebc19d9214815b010404080cb031e02fc056882e8edf04d4325c0cb016a01c4036806308562d5c5a38b4b010e10cc1cd818f0c962d3c063828f10b609f4245871316b242cc207464b80da01c42158b4b00e616f45ad85bb0a6a155c43a437f883e0832056c66f0cda3fd413e8103015a0f5c109435b8982056a106c0eb06fa05e409a810701960a54038806d00c608343de87c106b60dfc0c784230c962f7c5fc8b53051e031c0b288410cda09f2325c423031e032c0368063072a01241f8864b09be1fd43b780ad015210ec13e866d105e2d6c2db8b5c8edf108c0c7807100da018c3b78b4b169e29ac14780c70f961dcc19992148edf063c038806d00c6059405f82130ee62fa45ec829310bd192e024839500e201b4031864b09160f645ac821317cd192e0c780cb00e201b4081868b0cda20bc5a58b4f16b20a3c21c885a86ff0d6c0368bb700920fc40368a7117821f2c2db8423178610ec199880e86b7032c036837f072a0fc432580ab08760f6408186910dce1dbc435835b178216dc5e1486b80da30042db8c0286b701c4036835b17d2217e2db8bea8edf01b460f85b718410d6e179835a86ff032c038806d00c62f7c5db8bf9182a0a3c0c780c706de1dbc0de816506fd192e065807100da018c024885f175a2ec45da828f03361b9417986530d1645a43258b5f03962ebc81e8baa90bf0124065807100da018c0c7885f17ee2f6437282f305361a2c329864b16be02fc0e58bed169e40f45e3485f831e0fc406580e5016a01c40368063018e217c5f48bdd0c460dbc148885b0ede122c0de8be702ca12942738b4b085a444242fc0c7031e032c05a8063051e194c42d848b09d63c523e0c7c110be18dc00b834923bd217e31c843090b7063c06386ce8fd707f429547c1852a05e41be80eb026a041c03687eb086218d426e84d509b2487c90a885b0fea122c3e0485b894a0df2407c06d242a01c40318bad17622f045cc9169051e188c0ca87728fd710b431d87cf8be617bc25247bd8f9e1ef4043806d085a108c85a47cf8f7a021c040806d14d62d5c3e5c4210c751ef60418081010a01b43de8b4506722d323dec083010e01b43d88423174d09f6345827d0ced1ede26a815a8ee7032c38890548edf1ab43548ff50e2209f61ec8102841b03ac1be8179052a083408342798a920f92106c13500e601c403685bd041a16ec2ab8c2b04f218e47d8921f09ba10b490a87cf0a6214dc5f4427980da16f4106863b00da08341a48b54841b2a241f88a7a81d703ac14a83f907e60df40bc813500e208346f78deb246637542de82331bcd0836075829507f20fcc1be8179026a083413c85bd1c0509e61fc8135233210a42de82291bc618ec13c8b54841b03ac1be8179052a083409a822d07f237f411492331bb10836075829507e60df40bc8135045a37da075c29507f20fcc083803b0196018c061818f01d610a421684210f6e08b43de8cb11db20594219908881d7030c14a83f907e6041c01d837d02f202dc012876f045a0834215842301d616f42dd8b2d1e6e3cf431d8433073614dc14e800504fa15fc2c282571d8103ae211842b031e)) (q (ReplayFast.packedGroup 6 0x41f451c4c658496092412184151dae023c206884512fa28dc2fb80bb006a21ec74984c506d210fc2ee89bd17f20b4451984f317de3662601c01709961344601834918ca41f44744c03802e134404784cb082a3194317824b04923b5c45487c711ce02ec01a887b0bee3a4c2628369087e177446c88b717f2125c16888e31806186275cc2d11db528be75c8a2e9e6f0d5c3cf4f2fa3460ba269ad1971a693c5624b89869dff3db430d4edf8bd646aa76ec5a71bd52ed67d7849317693b6e0f382e49db313e42ba85289daf114c0ac84c49d8307cc8994baf975e11a275cc499141d33c62bc8cf09d3b17b48114e9785b2140a749c4c50bc247aa418c421106139ce2ce87469cdf16946f54d7585b20da419e483190620d240318d75035639ba6bac3491aea0cf2418c34900c620c4737c3431aeb17548724831802e35d40ad401789aa005c2f890e48017002c4184deda1ce37b40fc82809bf315bc71a401780c60d246fc8423002e00948d44e3589e61674701cf8f0a3137f6168921c9bf3018c1a4808f09aa2b240ab8df7a1ce415a6f6d0e7006a027c1424deb89e616748eb4dd389b2107c23a844d089610726e4ccc70c3137161d18d9c9b6f0d3483e4d9d894611d26cbc5e70bd2268a524c4991491362626c85f321c920f6005883c9077002c41d4d75806210725dec0e505cd260e16882e88e7b0adc1ba406380c62ef44c182490486103464b8d751b12365c39e8d9d1465369e81486189b3b17b41218ba68e7b17dc0508351081a1cf46cc8d5d89ba366c2218d5c9b37125c5224d9786a2137483e85ed081a365c5d38a3e9b2f103439e8d971b3316748684d9786a213746cad07d14bd362664b85ed048610345d38a52996332c4013c027083935d60318bbd14ae35d451b4d7d828a433a6bac44306a21374050840d1aea17dc69e8d5c9aeb0d4426e8767a0fa299239ec0a106a21374047840d0ece1cf48678145083a009c6ba4d7b8c060d5c3214d75830a070405d4983992e260a6aec6190f0a1c7c39b8467219e03940a28186992f13741a8919a9307090c20689830bd6325c4cd4cb189ba023c658814f017502b627b85f90159355e7f4851a9aab1c943a84d4583c60754294439f873e1ea269ec497149134ee1ab91a11f6e190a69cc31f1a6f06a406e815a9a6b1864693c7850da61c7c5da4d238e4e119a690c15b23d5347e3a387750f0a3eac92286169a3b15dc27c8cf09a1b1e5439a84b109c229225b4c57716d133c6305855299cb1d8c7d582ea99c71b441724cc799e21e1265cc495130d32be2708a46977b018c5de8cb908421074013808f21ce00c400f80fd195e0d24124907d0c7617547c191eb06d2472c8508cb2977b018c20e8031003e03f41a4815b035206846638bbc99bb16742798ccb8ade412a663c42120f932e6031824b0692108c1448cb90be21f2a61ec4411879330e2ce89f89973107465bc01f040532ce1978138995f0d24124808f059610740138031195e1084658c0bb1f220d842ea91ea995f0cec0ad81a10719018e6328062901f203c0a04c97974e265a632c4d502a63df4262406380c63192649c3db0a7131f62bd852898f313dc2d3858e98e30eec7ce40b7816e00d261ec0e91879319626a84c50ba6439261ec5fb220130ae36d82e698071e14279877698033d247b1485d85a203a442e8f6297f30f3c5fbc1fb0a552fc62e482e697df1db43b14ab1834202ea438c7470f0a407a2f2c5ed174e1dd48848a3311c63eac2e480e905cd018e26a8243081a0d2431d85e50be2018c5198ba7146d018e19d808f04b2107c43d85f1028a005c031806d00e201cc3fd87c710e22adc0748ab097db019c7fb4bc381d211ac39382ea9057002c4154bbd894a3e0c09d4bbb9f0604e25dcc4a502752e6615685be956f035c07e4ab38342071a558cab7155e2ac45548ab314da067c022829b087202f43c8487b8492055c05d487190e221ec3fd87c7108a16745cc498392fe260c5dbc5e9174f16745d34bb588ce2ebe2e582e6974f13cc8844b998bd603a48934b91865e2c6a002c4370009000e1488002971706c4087476f818e1dba075c0bf01d519ce060867296e7480c8f148758bbe21d2248c5fb09211ef604487bc8087010c5b94b7d9e763cba0ccc19923b92dc62ce91ce96c713548e44b61887645b25afc0d120812d5e02090c296ab111c8894b538696443a435c29704891e2614c87888f0301ac3c047b189a61ec20eec1dd10d50a560d6829486b706b41ad482f808220ba28ec59d0a392d3e1ab8fc0969b06cc8384b47834e071a3bec0670ef91dc605e8770968b06b485b48d3968a020404287df10e6234c43e4b458fbe2c4e0fa8872960b054c564c4c50bc20d0a563c1f504d11ec60a987b09533074c10e48d384d21b1c86a489185b20c72442c56503e21684899487f8546088a33ac02f0036080a000c6750002003c85c4875867e0d141a48fa690d70c041104863870e071a42fc1d30441214e2ef85589083178419043e1872a0f82407d091028508560e782148feb016c07e4491892e11042484383870631f46db47c192e2283407488d28f7b01b4828420183aa08023d8c44b09891dce2f183a70a0a00d23a2c36b068e0d0a325c54507d90dfe0ed8fa086fb35f41168b70852b130427442778a0e105c2ca417982f2) (ReplayFast.packedGroup 6 0x17b42cf87750f0e17dc30b889f913e28ca404c809115718c451b8a33147224bc0fa84f30bee3dbc44fc56d14152026404889f147a29042d087fa913f20242cf87fb147120264988935126e16743fdc5f71d391f1e3c282071bed162e58280170b1622ac3fd87c71012124c44f863111ce15ec2f5840d2006236445b84410c020b4420f8b690a4e23942778bef1bed20262bd86250bae202244fc017115617ac801889911ce236445b859f08820b443b391bb076a2da447247c7960a005c2c588ab011e135476b87fb082a103444f86310f8e234447488e7093617dc30c87850da6081c6fb88e509f215d476c852703ce0f3c79e82e5006a22dc2e482190c1e406c2c3489f913e275c7bc489f8bd6103447888d5113e167c3bf877b0e4a1d946fb88ef09f215d429383b51f3a237a7bcc5f71d3a34ee44c859f11cd2c162c587fb002e22a4455c34b09aa054c58284c50bba17847cc833f0a560aac2138257030a00948e547fb802e13542c584d10be247542f5840d1ef21fec07488ab123627f44ff859f0efe1dec39287651bee27ec7d78b6909260ed423548ab8ff603a400b8f790b1613442f59023115615ec69d9003208226cc24a89c2a083400c8204d3b8c060d5c8d08d3b0da616943768fcd0b7d41062f589c3139e11042cf90f091571034532859f0ef61d946fb88ab14c5408e4a389272046125449c502381d213448018939122240162208d2323411fee00b84d51ef2023c76b858b09a217c42f58415081a23f44ce899b0ff6167c3bf877b0e4a1d946fb89991db23ebc3058b6909260ed41e78465006a10fc0ec5003865644ba7bccf7901d2134469a8fe5892e126c5094f79802e13442f588fd133625bc2cf849b0ae633ca455c4f90aea202620f85268ecf17ac88d458b9012162c26a88ab11ce0d2c3b348ab9012162c26a8017081a22ac7bc834b02a62c1483e84c5048617846cc833f0ec60aac7d58257004a45541b4899d13a23d244a34f79881a22a444c81f51bfa23a47bc845b1b2a22da22dc4f30bd60b443018f3d0dae1b443a7865708b614727bcc4f30b3a157c2bc851911ca3b7e3a4875f1bed37f60fa859d0bd618cc3bd8e350db61d3c2af8f3d0a3a0eec46a88b11b2b18347d048ab91c60d2c6ca48098b16005c40488ab09aa2974473834b02a62c1426285e1067e0aac12b802522aa0da469e89451ef2273a457cdfd1ec522ae45588090b16135400b8c6509aa22bc26a89d71dbe226445b8f798bee07d4168921d0c313b7e81188c498030dfc80248af98ca238a455c8090b16005c26a808f081a22ac457834b02a62c1426282430bc2366419f87630ed20d4c1558fab0de6095c1b98025036e060c05d80e506d20bac17381f505a22442457c8af13af125c46c48af8b3a3b7c44c85f703ea18643c2874b0da6147423182ea915713544718153160a13142f08d9b06960cfc1558257004a02ec8e583690306039460089ca9013162c26a880918ca22ba404c58b09aa103440488ab1152255c58289870486125c6cc90d31ec522ae63288aa901320241a588a890130b6445487fb02a62c1419f82ab06d245822c5c0170b1620244eb4bb583ea16845d3c0e905d613442f58f8c93af03a426885eb14ba25140fa85a10f19202600b858b01d213442f5840d10122e9c4eb859d0eea1dec7d587210eca3a4c07484d1128e46842ce89091bee0eec48a8f7908d5275e5d380e909a217ac20689410b3e1dd43bd8fab0e421d948d089d71bee2ed44e94ba7974e17ac268859d0eea3eac0748f3b83e60baa5d3c0e909a217ac26a8ba71e76167c3ba8fab1e2b07bc1754ba785b210344a085eb09a2167c31986a70eea3eac07482eb05ce1724884824304be096c8708f7f028a0d4c1a24809802e162c07484d10bd620244c6c59d0eea3eac3c3872105d60b9c2e585c508d2144c30b4809802e20242c5497581d213442f589cb128246842cf8f8c901303a42688d9b1a69162e26885eb0b16240c4d085a10eea1c844ba83bb1f3a2632400c1b706e9162e20690032082162c2ce84d10bd61354047840d1e2a2e9c6f58775048616943a6872110020d1c83e8ac9101225dc0ab8b711f523f92400c4d112ba0eec7ce89608b17103482084d10bd61354047880111fe25644b2859f0c060d1c8ea907d0ba617544d184c502ae1d1c3bd8fa90f4e1d9482485a50b1644f432150498bd616fc2af8971093633ca820c9970b3a13442f58deb0eea1e1c8249040a09b17841a250418bd613442ce85a51f9e26742bc85bf056e41047bf504992de255c24d8f62a0830d5c4ab50298ada2dc2811d13906ba47541bf85cf200b0c9c4485003881a265c78a859d09a217ac6f587750e9a3fdc30790030abe3e844ce50038bd638d45b881f111ed3fde2d389730ae22dc278ac4d11e2a15b44b74f158b3a17ac78a8cf29f9f169c4cc4fa78af23e8619586269f130ed44b7856d23993de62498fae9e9307d479ec2d105c92c1626b834b16090af61d782bc8f1b1e343194f3b923a253476dc34720f93a4e0fa82ea8c5f00cc00f862e9bef13dc2d3858698cb0d2c0a984c51807174c31d4845a23a18ca3f5c34705b20d7419f462f87620e8c3f54017802e132c1a4862f1592055c0a98c030692023c4228df6980713441a4808f0f8e37da317cc03002e132c3178c650692)))) (q (q (q (ReplayFast.packedGroup 6 0x7d4883858789a6112c76e43b989e6134c22587dd124e15b430d87850e961b4c10385190a2e36642c381ed03ee0ed41dc829908f6091407286bf05ce0b543274247802e25ec35287fb048e374a7b8c4991489091e249894103de134c22585f70c321e1436982eb01ca091a76ec74b0da62fc628e8bf105d51fee31889970ff6374c00b4e6f8932261a3fdc8fd12de15b424984f30c361e143a581f10a311a964bd80171cde1a9400b87b111361fec2498dd2913716742cf889a8eff179c24991aa8d4b179c22584d3081a3b743ba874d0d4a1fec2498475076a473428e856d03ea249a352c5e70896134c26281450d4a039423b84930ff51a963bf86a50eea3eac0b582eb05ce25042e4825f22113b762ce8e938b3e2502737c97b1012005c2f387750f0e1d344cb84d30896438c7c4847497e30ed4072847a92ff0b641b3833c92f7362400b48ef9bee298a452c4d30896017c02d847a804f3f440a290fc802f009c00b8a36913f17b442243b186ae3dfa00bc017114a348c1d888a5113e009c00b85ef1ee632c447748a597e2227a1d8c027113e17bc7b988a5002e25ec267897f0bd23e5c206841d07623a4c7378cf09d27009c44f85ef1ee6005c4bd88a5099e25fc4c085e9081a3b726feca33110a24ba6fcc5ef05b218342f14d7d8bb61562600c35d180132c651884cf11ad227e00b889f0be210845dbc41d21ca18ba44fc027176e32c444f8a389abb0b641a2489f89e6167444f85f7209534361ab8f0c99ff16748b191cc9963009c5194801856e20025dbc02712f926562d08746906320c48e6499187762dc4418d1b10ea117962688cfe842701a410944599f1e4732013c459002e009c69185e5081a295c22185eb14ba25142d08d0c80c71b6c4ca40278692005c22c85e5004e023c5db899100c620c487285d50686053c87345e5899a295a22cc4590bca005c6588d230bde184c7b988e3115222646fe8cff899a2382658c45917e317bc8728bb7899613744184a198e9a1bba4c6c05f07a5116600b84591a46263422c49a18b4e17fc320498d8bca005c4c684cd192e23824c6cc9710612626168877721d925d62708a44927f07c47b744599312179400b840d1342116422184cd0bd624fc52f859d09e637ac5db879504861cd425890cf11d218f40a2834b1ef23dc249fc443099a17ac2fb893f0b3a13cc4ba87750ff63dc4230874d143124fe4a0859f1b361fea22cc4590c62296449e8a530bee07d427991a688b317ac22c893f14be07d44c644598bd617dc529859d09e625d43ba87fb08b21d343b6846114330b8c28e49a19206263c4ce8443101217ac2fb88a9132e0d2c27991090f2a3dc41218735059e35f24cac5c505c926262f2801713120b2c4c884cd11c2471c1248cb0932320c403191c6931317942f58017081a262447489ff14be29642ce84cd0886018c6f58795238e1cd415b89910961263671a8571143126261a48017081a17dc4c48631099a238452984f3131a090c6cc87630f0e15bc30b498d81420a1c0f391a693130d242f58017081a20c403180a1050e079c6fc85f71aba294a481c4cd131d179600b89891a4605742f280171312240c074841d006600c400f83a3040a03f452e894503ea33fc1dd8a1e920713442f5840d132a268448184430b421e5439a901909612626268815d10611796268815d1062005c69185e509a205744188989002e03a426885eb081a26342ce8deb0eea16942d38fab1d263e5c4a3841d076233c44a1498d8bd63e5c2068a5f083a0ec44a0859f0eea1e547d5875f1bee26342d28bf10b0d26366788a5a8bcb005c268898901d2057441889751a4617924bac5eb13191796268815d0bd610344ba841d128200c41d7859f0f2a17943af82431bee3f3431b8e9714b53f3616c83431aea056a2f2c4d102ba17924c8c63f1efd2626268815d002e264441889889dbf173c2e88552931313442f58f97081a3b7c3ba87950e9a1cd469189891bd6169420e83b11fee33c44ce4d7d9afa0d0a7bcc2cf0685264626885eb132216743ba874d205225ba4c8c4d102ba17ac00b840d10623b7c3ca87351a4626262688991088626242584edf9012348e317841c931313844c44c65a32a11aa49ac3db0ace126449a4bef892a11046914935926a186251fc7550f0524d63c5875b0a7123fe27885f9202d23c616886070cad20ae10883db1ce920262ce859f11fd162e2fc895a802f005c2c584d518ca235a3b4c4f70b4e324a00bc58b09aa20242f891d5002e3b5c47889eb146e10344be892f011e10542bd882b1482079c2cf841f16d228d46fb8769057624c2478c8090b1628e400b892f146e10342cf8935083e149c27c8a3f0bee23c430c4b058ae6282a498c6f30d9a1b6c1ba893104d529062968529079e43da51fca0b093228a249bc3531f9924d62fb855f0aea185c478c785040e37dc51a48098b16135400b840d101217bc8ea88f113d524c60b282ea91e325f44778631146e28cc49781f509e623c450589310ae21462498c6310e921d4c3af86f30d9a161c2d285bf056e09ac0b4837491e313cc2af85790a323b7c51a48ef946e17b44978a3303ea38d42b88a0a9013005c2c5880891570d7c05d480992fa22ac40488ef145e2902477c5ed101224bc2cf877b0e9e23bc51f81f51c6a14741fd8a1091df) (ReplayFast.packedGroup 6 0x78e0f18fbd133a2994279894f159217a41a5846320e241843a387950eea1e9c3af876d1e1a274453191390c1e3002231cfbd128e07d4532894f0bd20d2c0a987eb067e27441a982d10c0625ec2318a4a83c73ef44a3899d03ea29944a78ac90bd2078c838877b0e9e14741dd8a2083c73ef44ff8a6509e626744a388830696054c87c833f06863e6440489d106d20dfc0f1901a8edb0b44301876ca20f174c7b951018d921bb24a7c5a10b3a253a564cfbd147122ae1b088aa92f7135c0a9860305a20d2c4bd865f0486137c56450f983ea17a47a482d10c064354368865709be10fc87c50fd8dea19aa70bce170c3526262fe89889edb185470bcf6d1c2d43de30585790c4d407639384688ed71824168876a88c713cc2f484410cae1d24368851d08c60ba2322c601088e138480e8644a1e7027417a50ed865a45fa871c1f521bf0aec1324fa78c163e9a86acb4f1f6f3edc79e458989e61622869c1f321894346366875299cb054c1a590f919ca13aa862cf3d2346385a409c8131c2d430e3bd84f3231542e6108853a857b0af420e4d5588d235548e650b7a1620fb271ac5e91c69147e6aa851ea16b0ac434e50b38a4e017c0fe4f699ed21862854c2bb1ead428e7f58700a1230d0c896833e8c831d1c3d38640a11b0ac410e5089876a0ee283fc5f109f2451a83dc5fd0bf226fa83ac2d10bfa0be2838c4cd14b141ae15d8370a0c329642218a38a0af267482ac96f093625f2828c9bd093626ca825c4cd13e933960588ce4a093022c0109018a083404c19e501b804a079412880ba9fcb41047f2901aa08328a451c84991415408e7c58556a037288424a8a4a99e7179c6795019867e0d040469012a02f022c0468340a0270b7c1708034830f022c04481869fef13fc0f24fb58bda3ed27e9c41d08613f3e15082569f9b17ec2fe89c29f5b128c196862c9e1b13dc2d3913f22cd2ef621f85cb17793b7690786429d3b07bc1724dc589c248ba6cecf8b0ab1339605c81b31f59332e2f88f7297e335ec1ab920e977b2ef423d4bb783b207f24bdc5ed0eea1dec7d586cb05d209a4048919e92eb07bc79e4773806a0b7c3b949318bf63a72477d01f1ede1e142e4921a8ff7171440947b180aa028a0b3ccc70c35005e0b3899b12f61fec0b380170f6237146728a6517e2136452b88e7128a297426785a1083e25d23fdc0170f6213642f98bb68f63059c4cd87fb002e1ec40b38edd11ce3664269844b0be643944fe8a5d128a287c0fa88ef139e0d5c15d8f0c91df07d42d08df909de0aec2b889310ea6146244ec5a111dd20ee47685a111391fee00b84d30896059c6c4841f08f603946e984930ff60ee441d47fb802e112c269841f08f603940b3808f1ba6124c20a85f30ff6439441dca651336297466589448ff7112c269847b098a20ec0ab80bb1dae17cc3fd80fb006a0b7c27f82510bc6149c29586110b6e16f480983670569059e0b380171b3a371626c841d075e37126cec01702ce107c6ce4fc9865622427c7c60d09463f226cec4d3089636727c4c5790b66155c7bcc2a30b7d3b76269844b079636723bfcfab23a1059e3bf899d002e17cc7b9816691df07d444f45038c1e14142f14167802e1dfc0b38edd17e23d8c2f6859d0eea3eac281841f09b211ec07291a113a1140e2f6859d05b23d8c3bd87650be6103420e850311dd3b7600b8d891db93dc62708a4a9ec7296426788e89dbb1dfc0b38d2314bd3a4e2f98f728eff005c6c4877e9bef0b647e680d706851dfe00b816719ca1dfa404c343067e0aac12b477f8efe059c69188091bee005c69189970bce37b43ba87871bda179c6e9849319e615b47b189509bef103400b877f02ce37b469189970bce37ac2f9841d075e3a5c7e74ded9152133c4c74d998be613648ea4ccb8bee07d46e4477f91a6059c3bf80171b12332c672cce517e2136407c847a99cb0e8c20e4ccb9a46238a3bfc8d30efd2fc6226841c92eb179c3ba8fab08ea11ec24980e5248a3a72469c4f30b3a17dc665477f82ce005c2f984d921ca1dfa3e3c5df06791dfe3bf8d231d261f1a41ec97514a51f1e2fb8a1b1ee23a723bfc4cf1a46294a0b3c0170be6134c8ea81668d4b3db430a424781ca46820b3c247133a005c22584d3098a105412381671dae023c352883d0ff51a9635283cb081a17b41dc89470b3e437c47746a58896134c26284151dae023c3bf84d30796112c23d863101ca0ee4206894703de3394477424782ce005c22584d3098a3b5c047840d048e1054352877f09a60f2c225847b01ca11d42498631220e0ee4369820705d637dc0f789428eff002c3fd46a58896134c1e5847509260ee4318840d13321f1c352424782ce005c12383cb0896134c3bf847490f7179c8d547fb82ae0d2443d8dec8d4b26647e9896e848f005c22584d302ce0f2c1dc847b01ca11d4249824712f6167c2fb86190f0a1b4c1738943124e17242d389351271091e4bd8246877313e42ba8526848f167c47e4167802e091c0b387b111d1059e00b897b048e26741dc8a5f128e059c4ff4587a0da155a0b3c1f50b0e1bb435b81f502ce05a417586d70d9647121dcc01712f6091c4ce83b9128e07d42ce85ed09a6112c3ba8fab0e9a2fc21dcca5f048f1a9400b897b0ff618c420682470772374a3eec49912710ee624988d30772)) (q (ReplayFast.packedGroup 6 0x4a860cd91e092ef17bc2f98a1112ee03a446a529f802e130a22cc59d08b14a7647480e914714a6e2f785f320ae17c44a381f514bd1e962f885f30f494a662d980baa52f1c4c207525b8092496a85cc60721714a56477929390fe16fa810d02123154a46168860704223a7429d87550da112f60f89240875f0ebc25e841ca51f036401a528b8bc615747ec928aa51b092c7ca528b855e0c3e187821ca5130abc181869ca50f07cc3fd520989b20f2c23a4e3b835a48226acce3b1ab22f5271dd287045a08a471d52879c4a08cc73d4b8d80ca019c0358b8ca50708d41138be8804b00cc0158025003a0d2c8204f6d8bee16847b65029a052126c352520d80ba11d26d8c501241931ae9418db118d54a162d790bea507059463551278bb2449a940d2811c923b441138e88a5034a0411a822b1ce14a06718822f1c3536ce26c847c98ef17ac268874698db31b40b1815f18ed31b663681651b6531d663a8c5699f33e2c00f8f8299df316c677816119f133ae674816119e931d667b816119d531ae63a815f18d523361f78461119936c60b18db0934707bc0f889a2a4ff49fc4ac81ef122549fe0f981f111e546d68da80baa4fb00f403d527b8446087c1858fd8a4f32f541fb8e5e82070344081527781a2052293ac34f0309076e0ed8547043d484e01c807a98d302140418c689e5f3cbc9095273916e0844472527189f215dc29442a983b60aa410e526f80ce01a417e4d3588323742477c2b104451fee47785c10ff52ac607484d11a6926262f689888f2f1e5c79e438f843207f21b2c1c306ca0e3a3d5c75b0f551b061a3834115620e320e8c1d10d820912823c34d208d430e2f490c2a2bf01d4868915ea363180c8d8526d895a370a935c5370a663c1a934c2530492078a82dc1a120b5012e1cb804b0ca1499e7ec8220a45f00ec066815f01860524917807aa4cb07741f690b700660c2c1105263833a120c8f05261887247a27f5c68b1fd603ba84bc06d212d497e219839b07b94976066818d02911a0e01d868286f30de431d525b872a0fbc23083bca18f20bc863877ca4b313ec2cb52578a02437292ac1530bc20cfa929c0c3000149460a9924f86960cfa926c0e92341491e268846aa48b35ec8898f9e8b1316743a58207226616240f38243050148f616585bea1b30d2486c455b8ab614aa786d0dd049e1f1a3b7c0410edd32c6050910e89af135c78645898b3a16222f2c5e5196147362ce91cc8f7b06cc3de40b5869202d2021c0c100852d5e05f8b56a257134c8954d978bda365a329c0670ca50036033800ca477063c8f0516b810645aa91cc0511f8926562f489949a7b0a9c8654a2f9a7a28ba91bc089011e10c2617c08b011e1322612cb7d184a30bc61d52359ea23d041fc8c38a4670c1c2f1509b8736467a824c34b0116023405880b321364122918c4fd0792149a001c0c10005279e4f285a713cd02de05980b6a45f1a5c331522b888611a2913c60f0ab1414682889d0a43f13fc0fc8528a43b25f4106898ea123069484852158792113423d520f87960ee2906c5af0b2d3ade045808d0685328e75b8ca31c5147be04791eea41306cc19f52038b6e43fa8ffc0b3059947f627584c6a3f30a841538596a2df13ec294916f23ef017c29351f38ad228728f8c0b9059942ce2ef81d72165433601790cca3df0e8c01a51e3842228d28f0c0cb0205477e1658288a3bb002c7b051d78b6e165a8e8cf7114b11b5636a82e4a39f0c740918324a3930abc10f51bb817213aa17dc60305f530be1f88c2ea3633cf43cb82fa8f671ecc60641b5829e0da40e0810d036946ae30782dd0bc546a601d807aa34f0e6c298919f8b0a00125facbf5199146660f791958576098a8c5c1ef047945be27d859b207614a28b1c20d12790b7616d82dc9cf3042c09d40ad8bce02b25fad16317e90b7616e803497ff39d42458d7097cf2ffc73c823917cd2ffe117823117fd45b6158821e9ed317dc7b45169817216d289ed13d028526b64d685a71355458e119822717b54586608915f9da208b47445147888e13847e5513f89be0e7a89ec32f225b043409d51278bc20c7288ec9eb093627826ffcef11d9a0dbc6ff511b945213845184bf59ce247f45fa400180d60002889c6e10f51036606c80db0bc543468688e7104622fd2887c4dd08614426195831c9f6f3edc6bd510784223e7a87cc21114c54346117823917b50e7e1cf922e88bf17dc2f48cff08be21c2491c92f0936125c49150618776116280dc2e308d13db60fa88ee9dff090c77f4f0d82a6132277fc40d0b1933967148e4b0b0a390a664cbc91c3608b47184c01854a0daa2e6c35706e112a60fa85e90c06227c7a490d505a21b6c25485cc9593332472a4931a1a209aa3afc88521a247120f1ce9303c6332c4988a33099a1d7c529493183c6332c4988fbd14be29765228499143524c60f18ccb14ba25042cf8fbd14be265c4988a44927f13344e447fb8ff614620f1ce93127e2b244a281f50b42078c2fb856f11dd2b2649f88d303c524fe4cd88fd127e17dc22d402789c2009a4bdc3c508f524fe7de899c804f1e143c187371ece009c259445b89e6167422d476d9dfe14623afd10719c9118e2ce8f6c88b715bc49f41e383c63ef46658a5e83c73ef4564894f14ca251c4ce81e303ea0b644e8845b113d) (ReplayFast.packedGroup 6 0x2a6a441ca6f07fe2b3a436ca9d0c7e2a52433c137163d215e02c87a490a71b3c006884580260f7241fc83f1c923a241148c10907f20fc118822b179120fe70d823717b520d67ca81ab067920a6868916084df17bc1378fb2903f2dcc9028bc0903b42cc0ff480b826e12ca274c4e90fcf37541188baa89d308dc1158bac870313a43cb80ba84df1f9c313838104de16fc2d7832b25290e063f386250c4e04dc405826f8b760e04272841909d6166413791f0901712cc27284eb035a106469a85dd0b3609cc8b781fe8f0348043c08b77045a34423c0c781045e2d9a259cd59103a12cc4058d59103a12cc5e3481d9ab208d411b822b17b1202e1178bc4900b111c24747e9a3f216c42df47e78bb2139427581ad1a691f960688ffc8fa7007401983d2802300442b988348fa3110424b846687070e0c67747bb89b20f2c91b47998bee3f6a3cbc0b1011e022c8fe4781846208e46824011805a3e2c0084745811200a400c808b01fa049c0c24719868e3ada38bc5e91bd5089610e85548043176c2ef85528023004411280210d87183496a4021804202c405991b50d860064015836b20c60b340fe84b28d8702c4059855f2176023404592cd0e8a176c42b44b3846208e411b8e18844b004411b8239046202cc00c808d0056022c25982251aba081416681fd1c320c0c7184225802208c411b84b3016602c4010855f236a0cbc8af82cd0d86089483144b39016022c3f592cd103e0d4c16886030f310dde22384b2847702f481b414b8a6a30d2008c14b0abe36540084205811a022c16c8f9480230044446856b107d0046008801900563b640fe80111db2079c0a5855f09f2489c10282b704120234045903925ae20a411d86b90de20dc41a98d5c840b3b6410291908297157c0a58377016602c4010871720c646d41124717a3fe00ac966902704490dde0a580110abe1c5c0598019011a00ac04582cd259a0ddc1a181fd0bbe14a238bd0150d861c64044808b0abe1894313812f026a05fc90c87168d870224046881f111a202c303821105a2418c1a48353050e0be40f38796829740540a544a998de31d2102c089011a1b0a0a5c4a9040a02cc058808d0116157c1b587450296176c42b888c89530814059802b0abe0874112c0b30162023404584a90e890816008855f202a1eec11292bf01661e04102422580224afc447881f01660234015808b0abe223411287d1068a0d04831880b0bc2177c31c834b0fd230bc29487d30b3e21b40f384cf10891f4653e853514e91eee00892bf0166157c3dd85b50b7d052e0598011257e16d4015822502964b3a3ddc0b30f75052e29a814a8f7713e430585590f032a6491f47178fa215ac3dd46c386920a12254c5db10a508162ab808d01160d1443a8d7c802340542548011259602cc00c808d0056022c16c8f95040a1b0c29a85650fca201410f8bc48d870064015808d01160b647ca8205227202cc44388070fce07d410f82cd240e2f12254c011259602cc058855f0e32052c29a8887111a207436187811112167427987170bc212a41b58857865a189a254c807011a022c1a09063259a18e43f38827185e12a44334781811e02342cc46c3816602c4046808b0d85052e05980b1011a022c0a586c38b6a0c3c2ef86c2829702cc0158225011e2f8c046814b17d614c42cc88888e834a5c3a047198bb61c5e05980b1011a022c361c74506890c3e047808d0b35052e5eb858517d5004605980b1011a022c008814b0bb6183c3a2414b802202cc058808d0116157c0a585df0e8a3e84441414b802202cc015855f0ab20c3c2af855900224b443138882812705840df4011a59601ac047808900fe023404592d325ae46343c092251aa6215c5bd8b4317062e4c5c784ad08720e6c2078297095a1c6438b871b0d861a6c33f81990296024c008886a90af4b5c96c918d0f02066c297806b011e022403f808d0116215c61b8b5917522fcc219829717121c0438386971ffe456405f8163177e049c5ba4b89811e30dc1cd8433005a00642af83e507be12141f89235184e128c1e948578916215a3c0c52f011e022c60c8ba3244a2e243c08c1ca44b02c42754781873610cc25692250f014b66305855f0c4d4b5e30592d58abe3e82969d2d3011602346ae52d3a5a64b3419752d3811a022c6ae881f25a64b3441452d386ae3012966c08d01164b32831c08d0116418a966c34706814b2e96692cb11054b4605980b1011a022c1818744a597157c3058627065602cc015821d17c2006496552cf986a14cc5f052cd81660064015821f17c24b2e11582031799490e92182e8a59315bc0f98cc7998e407a963c4d90796156a869c59d21a530ae8e68cff0ea6171461546a58d4a4732152c34904e20a941a181ab01754b1631892c38ade4a1a960c8c5099e27d295fc08d011e422a5fbc3d117ed3d2e27f81f92209039e16a80e705cd3cd679a8f4b07f63d12956c5f125594af61389000a577047418f521ba436172428d52b989823e02560c5bd15812bc62de8af0a56f17bc2f98fe4a56b364433152b38bfa45f479e52b1932e07c447e508580be42141e952af83e607bc4a052ad84f607fa955c5c905c94aa67b6892ea54f05940bc472f8dfe1cba82cc5f10be628cc0f9897c9fd3416492f45179fd2145a952c66d105d4a8e50580e911a1))) (q (q (ReplayFast.packedGroup 6 0xfd235fcae715761afc56943f58bde0b2c359804b065e20dc08a83f5046e16f459243f58096073428980750bde0b2c35987a1027617cc011879d02e60cbc176825907ea2b2c56e86bf8f823fba1fac04b039a00f412c83f510d61afc332807b110e08921fac19100960b2c2f786b3065e0bb401e83f5141a041208ac1150612215a41bc7a1059617bc359832f00ea039409d912d00de04223d0c6b30bde0b2c08d8135024e0cbc176851304e2012c12c87a1156a2aac55183f5039a20dc0ae816f16be2a9242bc229155120de431818b034a041455787c18d16401c43547a18d6617bc165811b026a0cbc176851304e2012c12c92b7161e2b2c0e680cb106e040434590070142218c0d2886b16451ace02582370b7a2c7a289c8570096096411d85bd046e2a7a025c85700961e8435987c10b7617442de8a9f0be2461c2e782c710da1de42a991790a2521b655081a5034e21b23e0c25904751e860258259152202f442b90368f3b015407e42458be217cc4bb856f0f81012e3d0827b04e22bbc16382b704b22bc42dd804b044a2bfc14c824504e202242ea86370f391e8613d827115de02242ea8637058e0adc12c80a715e2089421582450f3b20d43bc424595ea16ec57f8afd0ba2173c57b8553072a450c3ce8701043e401c0e482448d670b1c16586b3018602f4570902b151d1e2602e80fc8d67012c2de85bb0ba2173c359852f0aa618d42f88f8b20da00cc00f820315ea1e2413884308f132bfc31b828715de0a642118af9072e467a359c5bd044a16ec2f885ef058e1acc8bc821f15fa2bfc01983ed15ee14c43d046b3809616f411285bb058e0b2c3ce902b04da22341f68513165a223c59f8b0b16222ccc176839508761e2429b86b28a2717c42f785130f43289c2b78a228f3b2bf41188aec821317c431b90e70e0602248c4404b8b7a089412c842b14ea09b481b8a90804717c42f782cb056e032433a804b0212035406b8023065e049c176879d157a2b5457081951fde030c2a0866715e2089457e92131fda2a442158af48f3b00c400d85f10be60f4c02580230212049c2f886750f421e7411b85bd16591e8606185bd0f411e7616585ef00460cbc176810901ae035402588830f39221e15b8ac0910708dc441479d859617bc011832f05da042409780d701aa012c56e885715961e7493e488387fa49f433086890b7a2b3c7f78ade8f43278c5704023804600a4873810901aa2b0c06b8ad90be219d4579804b004600a401786350ba60b1c44181b3215e2c742628ae50186285458a88870f4219840e5868916063fbc1769026942b00c400d8d248f43012c0118029058e00bc08480d50be219d457980d715b2220c8578ae501862b0c041803d00ca032401888870cc2199c34486470f420edc1cb8161162e2c6454983ed1f2e09c46d8488790ae49f23d0c1950f41220e2e785d5063e08741148b028213012c03a85f10cea03242ea85ef0ba60b2c441818b0212038c0d08139065e0bb44438aa7157a2b8401d8101018628362a085bd0cce089403d4887910617542e9810901c606ac16585ef009601d40d08139065e0bb40d680c90b7a16ec11288870cc249f406189e3846e2baa443c18b0d1204045688ac50c7e2b32441c0230052439a42bc5bd044920de0cd822916460c0c584463d8bde2e42025c01b1f06012a1fac63d0bde0fd482c463d8be217bc82c849703e6297a289c5130a6614d459a4513961a14c4583404b81920b2c00d87a5021629bc17682c70b7a089431e8a71031e04042a08a890b76019c2f8867514e600c42e885cf0bde17cc1e98a7b0a2625c4512883703d215a40258a23150241b42a9463d8b762a2c2de8a890be219d4539801b0062008c01485ef0be60adc0db90cb150e0f4c53d851313c62894506863d1b4e125c50a47a58bde0cbc53c43f5892e2672112c2cb110608943d285d10b9e175431b85bb0aa6215c5968b2707ea0fe45958a7b026e1a3c09088890641215e1128fdd0bde17cc252888710ad29d62f886370be60a1c446898c911345ec8bc8286910f17bc2f98fe516620fe4542485795122ccc1fb8b3c8f4b17bc197888f162e2c541fc8fdd14f1089644185d10b9e17bc16382cb0b76215c1978b150f4a3e1400e822490af29d467c8883110e09ec42b8af5046e29ea443ccf91106221c1f38a7a910f0bb444183e720da2a5c5948a7d14ea100416380110ef2220c85081ab1112221c1f38fef15b529f653a82c70b76220c12c8a7d07ce2cba53ec039017a01940088779031610dc3c8829f07ce2c8253accf911060b1c1658259165a2a2444787a510ae16ec032841f003200dc54f8b3f16721de405e843703161e441b4829f1649220e165825914ea01d403283fd07fe2cf444782ed14fa048c097813511062ae457580cb0efa43242a08a9f04e209ec5888afd084602140e6804b167129f653a83ff163d29d62e885cf0baa18dc1658a751512223c2dd8ffb0d1e33e42a98287166645ec1f78b3d026e04841904a758bde0b2c1f88a75065e2c5c67c8a7894eb0fec1f885d10b9e175431b8a7514fe2cc42dd81371ff61a3c0908553064245ec1434a7587f617bc2f98cf9094a2a12447c5ef065e2c7a446c033003e4302444c7cf1595221e20085ef0be60964444888710ae129459548898d1619b43b848878f9e) (ReplayFast.packedGroup 6 0x14bc1f54001829a00041128c4a80030664038814d000e00345a0806500022a347fc8c59010e0bd462b8433073608e41198c5f04e231246288c6122ea3fcc54c830906020c2c149852f0a86314c62185e303363ffc38383df07ee0fcc62d8c550c46488a17ac071000202ec01680110d66317a0a6cc4f0d7e00440068b41000208c40a642bd9fb2087a13cc2931ffd091689483ed075a165211ac4fb0a55076e1d0864a83330abc2898c52829b40bc6254109a3d6095a082d1eb06fe0d12009c71b0825003e061807a801b0bd40068013189e003c62f40138002317c008902f0212312a006c001001a313c80a902f0e8a312a006cfdd1ff633e462b806d000231541ca83ef0026316404780bb18a2076c1fa8c47018e312408f8c43031e1214006843b18c20ac41138c4a801b00341ee401399f2315c62a83ef03b60fd462380c7010e10cc628811f1886063c24288528003000462580131682041462f810984561df2082c0011896004c5a08ffb1892089c2a840138002312c0098c5f045a1542009c0010462312a003c0c7018a311c1fa8b408003001c62181090001001e00980070001004e05c821d003a3e0c0004007800e004c2a3854d18c2315c21d82ed07ea311c13c8c53048a031c2a8401398be1e84627800f846a1df2003c0b900fa087a000c0b91682000462f800722ea16e2003c00118be151c6308007188606bc0d8867918a5001e0008c5f0a8e31842a68c5708762d04009800f18ba06cc0d380068027000462f80b9043a074c6248c51002615e41974013968231441198c4f070e0dec003c007188d003e62b848b18c214bc0c582ed020a1a4c38483e307ca01e400780130ca60a7c14c85cf18a500065a0818b01722a343e08237047231746248c51189e2a648ba830906060c04176830b1886000462381a122e231148a7826d1fde36c434586970332053462c84a705791f060d881b3034e310c0008c4687c7122c1f140078002317c5a080b9000e0bb454c85b9989208cc2a8c5bd189d001e0008c5f1682030c6298a8d000e31241198c4f18a216e4630824518ae1534932424583160a7c21d8245091631740d68c45229e020c3294245801a2fb4042800f189a0f94297917a800f000462f8b41018602e40e991e522ea315c297854718c210ec771914b18a900065a080c318a6062c05c824518c21f0411b8c49153245e42a882ed0a5e315c1fc800118ba06b4622914f1fde3fb4349854118aa1c24333807b000e0f7c21991528f832d0411c8c4e848b2d040618c53048a31140d686798c7e31722a8c0b90aa245d2000c0c303160fe4245843900020a7c1488c610b76313a122c7c11682091462b843b106a19e2122cb41048a20d60e98834848b1f045a08679086e091233cc0d10106062c05c86788f832d0414f829318a6313c3e08835846e31223e0c3691fc51e960d7810e8b9f173c62647a1854601c462883030602314c19382cd0b76318431f8c5d20be47aa189c0710626178c1d380df1ec2115213cc2af07ea311c0c790151fba3e0c84b8c55003a31741ca821f091614bc13c81048a270ac463080b90c7e144a3becffb18911d167fd8c49044e08ac62786bf8b7a317a359c54d07d918f68588f8a851f0e9c8a441db85160a341478293189a312c0ed8c608b9f0aa41818c508a2713ac62e43f582623142112c227045a089462442f598b604dc62842718b6e317a122d06d18b108967fd8b40822b0d2c17a4109823e3142039d06b22763a72037cc6b19cd012e1a48834807b00f471382911c5500f614682971c65008e011803d009629c4039813500dd01ce0118a79009700f40258131026e4adc574404b807a2b9495b8133163500f601182cb007a0bb43d2902d059600f417685ef065e06dc31a8637155a012c0c485bd044a0914447404b859600f41768023009500f63e7803d004601be95b8a84807b00f42e885cf0c6e16f42dd8cf90aa61a3c444403d804600f453b806f256e2c22037c137160500f601e807300de0b2c01187a5021a0422039c03d0242047c95b8b1a807b096401e8073022a09c409b8ac3219204b409b8aac84e304dc549411580e600f41658259256e173c2ea863d04e204ac190407380e600f401185cf0baa0b2c12c87a514de29fc5358321031e4324536812f150a121408286930e1216f42dd822516c22a2a039c03d004618d42e785d50c6e17bc2f982cb04b20454197832507ea29bc53590c914da1d140978a8500e617442e785bd0b764264544855515162a1c2998483148d0fd62e785d10b7a16ec2aa827b9f06007c1f6427195362b2c8648ab4822b008c2e785d50596096419087a515262b0c864902d155900f62de803c80971a3c3d2403d84f6008c01e868f04562a2201ec68f14e5008e2de811501861acc16585ef065e00f4182830305da144c0258023044a49f43308689045217cc55f877d1fde2aa456b81730f39045635982cb0bde0cbc01e83030f42012c1148ae2807b1e84025803d0b7a278a01ec6b3022a048c15b803d15821acc08a8123007a012c11b8ace807b012c3598115025e00f42de8237157100f6061804b059617bc359832f05da00f4506877c822b144c138804b022a08dc2de8b10822b144c03a85ef05961acc3d0804b065e20dc08a813b0be6008c3ce817305da09640e686bf0186)) (q (ReplayFast.packedGroup 6 0x2c5974931801624c23a2c00b0e89369e0058ff8851f002c14742f580160bd2152c00b0549362e00591aa9afb002c875438180160e026b8c00b2531357e005904e9ab3002c8204d558016416a69ec00b1a791b0600586c09aa7002c8f748ab801622aa16ec00b05b9349600590129a3f002c80c477380161dca520c00b1481345600591ca8e07002c3814cef80164552673c00b21cd338e00590ca9987002c84a4c7580164262637c00b1f5102ee00580ba806b002c01a4c6b8eae42e2634c4d111a123c60f984f105a223c46714c61869e3eea62ac5f118be176462a4c5f801634d40ab90fb083213541c0874504a6166262ec00b1a6a43ec20c833b212a16623e3c24f0f8e0eb262dc34b24aa135a62ac00b18b24afc27d8fb118aa222262cc34b1f71315e2b490a898ab0e1c1e78255066a2e3a1c6c00b1a6a05641c64c53989e178a628c4d32219313e0059066901f071c4074c4d889643ea611c3c515012f7e5ef85371845312e1ca83bc98933c0c74285371e21311e2699110978308a46b844e989d2378c5e082291bdd31161a58d1498871b748834b1785a22c5a61ac4f10d650296052807a94cf299c7204c278c1618a25f2ce411c36299e29b8e4a944f48b42ee90fa944b08cc5f245598ab2299c2b88a268ab315ac2b28a248043177c2ed85e10ab242d40104c119c62188c71c4621879613643104bf38b4a3eda203c4f10ae2101a5f6c5651ead2f8e26d847c97b33cb479185851d7d2f0e27f81d30a512efe95792b09763238427088d8975b05840014b5f96be263a5d4ccc102ca380212dc25b19092e8e14990bc97270d2419e4b91810a02040438ca688f73d8423d43c188c201241e04b8f8bc62e26229845100692e0e033806b1b152dee24286ce96eb036c3fa470d8fea1e2429544078e9e1c343ad851b080e08a429e4b7380ae080a5b6c509049a165a5b1c349049e0a12325c64b06892d864d989cd07b6270a58ec4f103e62c725afc4e1130d2d662f9907296870d1c19e4b41802e215a59fce3f045639fa59cc193033a357a036c06d009e4a3a59acf1724d63a2241cc8391d652cbe16e9232965315240814b2595b6414c92f4b23849e4962534c5a1057607c442845558bb6177c2aa494f929e25342cf8a689643106485f455d8c7a157258ec5650a352c6690485dd220929de53b837288b317a422c4b178bfa2a0a58ac23b04812c4646884cf142d2c3e2f38d1e961b17e42b486169617391476682271d092c2627b90b8960f10ac5434aff87ee08fa340c68106e52bf6018801f01f92be62fb8a8295ef16e4157884095eb177c53d481383e6204a578c9eb09a22312577ca330b3a28da576ccc313f92bae065881485370a6c14b8e6a8e4f1c9c1744ae7888e13842474ae381e603ec01a4093831a024a570c18d245d2b7e119928295bb13448704003832e000a56dc43324412abe2e88aae92f713644bd4ad9817a484a0c0c2cb03012b5e240926095ab057c92e4365864e0d92562c02d1589215e26990e882db05b442b4ad3810231a222fc59d08bd2b460369238959f17ac8d948138b3a204a566c59d1aa920c62ce8830926b17ec49a4acb8b3a4312563c5a1158d2b1600c904895870d348ef450385b6140a560c3a1075611ea387c70f23c12afe1a39018832b016c7e24093817e024a081c19502052af6033819b0cf92aee260841c95730ab42c990d6908317644204aaf8bae177c85b4aab855e088a554c6e105f12a9e2bd90ba954b16fc7f183e70aad2a8e2bc832d236d2a86165903f23bd2a7e3058d1d23ea48fc1588a98893b0d3c24e4a9d910a286435b41e584320792438c5e710e12a5e3058fd4952b13c485c4a918e8616b2547c56b04223a8a038c34d00e12a3607492469517135420a83c708612a1e1a482889503136423a46bd810a1af253fd0cd0fe929f612a81e494f70c7c19082af057929e62f590f094ef3efc17c4a758bfa29c62f3902494df1ad411f4a6d8eb242e250ac71f0bda406c3bb477b8bda1dec319874f0db62852535c5a103ea1d2c3698a15a5561462506c4ef0b8246b42cb49e3870e177469a4977836213aa498cfa9044922362ce9060911313ec1c3823516c6015c5b645478a8e23ba443c5610bf240320ccc43703310246048825d1945220e02e83188e5f13445e1449d864e45fa1eec43909020f74397849c81531c0433183dd015201ea271c43509c51a0e066868290d710d48ae468d839e1a34435486d8cf61b8c19e486381ae056a42bc0d70342056a429c59b084e0a1a359c1f30d660baa0a4c14910a62ec41148de690a708cc1138bac829337645d5822d1ba9011602280bf02c242ac0a448519262146241bc24f06920a1a41ac4d920f91f062bd912100be429a3d0c59d21851df62d792568e8b16c405d46bf879a09f2359d1a30a3519e602d8051027d192e428833c8b9f0d1c1c545b98bb2178418f4551a2da165a038c2cb07110036038800c8a9b098c81a82e4804f111c013451392ea25f2209cf8d12e90fd61ab906a87c7079c88243df9c7613aa1d6c24f0b350e3601a850904aa0e1e20c859a86f723a42688a38861741c451c409d89b602741e684308603177c2eb831c85eb0acc8564279a01213747d1902a84e3031c13c4225869e0e320ccc39722b505361978623027500360e9828e800f) (ReplayFast.packedGroup 6 0x32c4248439991b2133c52140158bfa185c3c286d323424acc02387830dba0b4493782070bce1674279911719fe07b47f18c7714ea1ddc07384cf0732194400a84490dfa12641de4fe3808e185c3c282070bce13cc88b8cff03da1ddc067839920ee41e27dfc1f90a5528f651e8f8d83e63cf23b6c957139613cc2ce81f30ed93bfe27b8efe9e37079c9634eff84220f6c29e491b8da63cf46a291a091eb008c31d46a583e607c447a449192c63d2448d44638b3a118a056c4410bfa02b2231c46309e61a94178c1e7076a32c2056c4f7015a0f6c29e82f1092135160f380e5258d2b9e1f683ab08e9055601481548adf0da47c645598ade156254fc60115cd1f1e1a487c692f713f46a24851889a25ea360d2cd0d811f962d08850854b02241524197832e1f92405c577153d024615b809089c7064c271429790164a020e8c29703a1248e49189469c2f16848714d59a02e3562658cdeb1dfe32c24c8c61b0f0a1b4c3a584f31c2e47322e1d0290b8626422aec5d90ab9307e78f8c1f07e63c6a49fc93f13792616106908313093da612191ec9a3f050468f87a49b3728d426888e48fa303a43e84d1f828603540a04ce782ae132426385e11c7513260ab84c897e7339c136804a82ab0d24018801b1ab2347c1248154954b005c26340218baa00824d8cd9b1465162e2fe858a935f32bc52a496b9fba14b244dc8af12c520ee7b489bc8f6f226c41d44099f7e28ca186c57323e6157c18684091fc5125e8c19074861b3f8c0288ed903ce1edc186857313ba26bc4b4901505a24094686430d9fc6157c3db8ed903ce0ee4028830d0936125c552911d13622fcc4b55025845e406e36886dd1f3d0c367f18ed903ce0ee41da8ccb0ae631a42fb90ef061a1e142e586d305ca25ba80cc6131fc93e664cd859f11f11ede7cc87b6a02b26bc79e8968a027132c8ea4f999fc63de651183b88f6f3f8c76c83b900be332c2af85f123aa0d1c866903b21663e645a183610f6d3da626888b69b93070c05d4523879614b2181c5f10a460c0a6c5c92f099a24f26a2c3c70a4d29068bd8a40971313e48fa83a11b3922a6454897c87a30f241e84b078796149a557cb89098529ee05c90d69483087c151828087a313e41e88d8a941f129409f4621960e14b22a8d17b0aa111ae10f916d1ef10c3687a8464860711b42f140e38bbe038a10cc52d078e2902071d0b30a5101460288fdd0c263f8c665862100a20f3c53d80e30a463f9487787850e3e0f1c1da85f10022157c10c810b061a00d40ec8d4503f210fc22a83870ae631a42328aaf141d08663098fe3199608643108051079e29ec071846b064e00441e382dd094a04ec7c39175060617641928b75834a02ea181ca7b064e184c7f18ccb0432188402883cf01c611ac252813b1fca43bc3c2871f083e10a45a384c30ae60c0a235cb7508d5038e53d832700223f8c02883c7079e0b743098621094a0864665855f0a5229042ee810b08d6038c5598fdd027511ae7c2855f01ca04ac55b846a955f21ec2cf892088d7184c7f290ef0f0a1c7c1da84a5083e374427285e508d6446c91a830294f700447f18051078e0f3c16e82190c2618842528ccb14f6148c5578dc9021604343868fdd0c26129400881431f0e02ea6e4c01105ba29ec33c86210abe29fc90f900d1f0e087c3cd831a94f717c4008855f0a5229042ee85d7021629ea557cfe300a20f3c180903b227119e67fd813e86030e44008855f05eb48f417a807080a308647f1855f0a4e2abc2eb85df0bba14b40f390a70c2618847f284a50bee332c2f8801100a235f40858a7b06023e0c53d8327184a3da2180c0e5025630946e4896e80a308647f1855f0a4e2abc2eb85df0bba429c29686130c423f942528ccb0be2016c0288c25060219e487787850e3e3da408684eb0c263f9418184d5253d3da6877878f0de604ec0db8f8724f60c941a9837313ce3da233cc05100b619e40a1810d038d0c062af852d0a4e13fc00883270cf20434809830106c70d8c05d5013a2da45e42df46218022157c23dd23107961884293831389fe2b8a181c47b141508667f1855f07720f1c30784f91b3a086476c805f002200d416e8613079612947fd907f01c217c406c8b8f062604fc18191eb03f9288e1a68429233516e62dc82bc8adf15bc2b98a22a01b04f4816814095430d3455050098be6112c2f1430582760c140a14d8b8be647746c5500791b228a455889869ffb0d9c1b480ba9ff313647f7847708ea0f145714fef89b211348ee8ae3079a11f27f6c4eb035a13227f1c56f0ae6286a0aac15501753f660ab80ba96e70a045b982849fab483423b48a989a222a27e2c1b3017534e616c835d1a721faa2e7c35d0b9d30f62688c3c8e4f1104074872708cd3efe26888e29e1b0d247864fbb82d209aa492c895099e2492634cc6914153ece50b8fa989c2284a7d1c351030b028426e81849f430aa42c34f97850a07645b94f8d85b206c40d6810506493d8669b83249e2318f42ab4e2b869a2d62511c5691445200679e91a103ce03944004e17876a2ef44c44801a26e20049054def9c2e266a6f5c351206515762ee85e10ab9379e0f8888505762fb63a986bb17d911ee4b78a172546340a005c00b08f52e3e0058b8e9713002c5c4419580160652571c00b15c52afe0058abe965f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd740384c29985229c2762cbc907e63902761c61320ae3db44914225838a0892739c1df0b2d31be1a38c6f11560e22737c08b011e131a6a9c01d04412abe6a98aae862717c42f1831308ed29265248a1e9c430df45d28bcc91f723e484188fa95eb177457a42dba2721fac8bd8d370635079616d81e48f33179c3cc4e0fa2c624ba693c0e9232e349c30a4c0d81d2407492648539c8a30341198ecc82870d241278852827f050c09f81a3021d242644a8909249a23da701cf6123d537fe8bd8bf49b4716dc20f90fe9a93126c1064d1f8abe436c186470f833a1c3a67bc5bf19eb1fa4166424d849a214a4a2c9450b3a2502675c5b712c12e961be8ba517c133a6132910120d53376025815a8a1707642854c6b8736368c56d42ab858e0aac216828498a307c45e845898aca13cc2c48c6a8ab731442ad49dd844227745e14a8f87b62a3a66ac55f214e0c32636cc6d19d60002658c7450b2d30ee01683d3246d307e60f830e949b17ec2fc8a4c985317045e84c1f8bba30ba513c4df0b4a289a503c33d06d606ae19e81ab0685276e503835713b5305660f8c29182a0fe478c4c2987fe0fc460b4c259e5a3c841fc8c20955314cc2988e8c8c87180c3218aa90f512f462f48e0296fb105c2cd4aed9d863cfc2c28f4492c330945be924b12c128f6254921907e631b40008a3d02c233a251fc0cb1fd6478251eccf507e633da512c03107a527a62d792851f4236c217ac2f507212776154854724b126c67f091790711264626c84309313262429985351e11262674085311d15052e0a58be10a622faa4b4d06d0a8a43fa411c96910462f441168e3892d339dc5128e208ce701741e941cf9a923b147078c3b19aa3abc77481cf02ca25a433942f5a0720bd20a5c533029526161fe83f71de925e668f838a92d300ec01c800092c32df4614488d8bd22232476cf091d1614d478b48c38bd20eec22085168a3f0eec28f8c7090c71ad4120476d947e185a2add2c70f760f2c26c92151fa6015c0058f4b014503ee31886b7057607bc7dd4015802a273c00a8f5901f50f8e45b84cf139103ee1f180150eda03ec665883a81f70c3400a861b09960f2c2ad81e301e6079c4ab88b702ce133c0728c47139103ce3dd92c7220a03cc07d8d7c8ab71eec1e587850da63d2c2ad8ae301ca13f488281e705d6255a3b6c015061a3d643b643e387c6218c00a89bd12ae270c61e8ccb116d0f8e00a8f59002a218c3dd83cb09b20c34679859f12ae24447a5855b01ca03cc07d81671afa0f8a2adc8c30ab5218e00a830d139616747e68a70900328dc26888e6802b0054400899b0bfa0c3430b87850da625d44a248018bfa0054186899b05a22a0c4768863100203a451b4801802a2004473486385a217f4186886309262a0c6a288ae91db00544cd82d1100217f4186861715061e143698d8911da03a451e48ed91da17f418686170f0a1b4c7c6899a92bf1b4c7c648c18b8e11a2400c0150bfa0c3446086170f0a1e3c36986f31002266a48dd2c707963d2c461c1fb0015230600a89fc91371a3c5ed42f189e633fc178924089df13dc2d390b8892f0f1c1e7803488bb28cc2668a52815b294c26788e2802b02b400a84499cde25ba00ac0ad002a0c3495981e709262c6480c40ad913600542fe8449061a185c3c286d30c2613bc24b84a5015a4acc0f38ed908b902b62fe830d0c2e1e1438f88a914ea167c7cc88fb015a4224841449789de226c00a85f10bfa112418686170f0a1c7c3098497115212941978f0f0aea230c460885f1d0a08444cc48c3876a3e1478188c3130a135487248c392f225a41ed8980918339142ba85f10a5617742eb92671d0a16f41138ecc892f17f430b87850da6184c95981e71db2129422ec32f08ba0ed47c28f03092e23046348d9b07b6401a24bc5fd092e3a141a9887f04463e1c6ff48c18bfa185c3c2871f23c62ac4841821111b911768d085f10a5611742ee85d724ce478c74244ef99960052056c5fd061a185c3c187290f161d6c2cf8f99120202b447b445d8a563be4277845d1311226e44d8015061a261c2fe86170f161d6c1e583b912de3bfc4cc489b861a0054231c5fd0c2e1e1436991a101ca3c6c9594015861a23042319055002a26c2231c8c1061a118c46188a91136265a461c4631182230c5198ab111c5230e2fe8cdc88c7118c4cb84490bfa0c3430b878f0de61e14369880103c5118e2fe830d0c2e1e14103846303c523066c485fd061a185c3c286d3118225044ba8996918317f42ce84f3177e3dba44dc59d14e9218e3dd8f4b1fde482237ec3490df912462798516889311241868f5b10c6226c57885fd0c2a1e0c394878b0eb61e1438f88c112c225744af84911f3923062fe86150f061ca43c5875b0f0a1b4c79e81e71db2230492689dd13d23bfc4f648c1917e230c46080ad1191226e431830d0bfa3d6c30a878b0eb6226c4b0895d07960ee477f896691370c342fe8f5b0c2a246c3c24863861a17f47ad86150f0a218c4b1830d1eb613644c889f890c72bc44fc85e71ce51bf616f824b0686012c4314491876a02b41dc89668893332c224830d0bfa447430a8785040e1d2c4fc8aed09e6473492083b503ce32c40f144499eb6112407c92c703ce226a224c30d0bfa18543c282070da61d2c4fc8aed09e6473492083b503ce) (ReplayFast.packedGroup 6 0x154e30784f9077215d41f385529c73135483e49718bd217b44b84bc7978e38dc1fb8e389d3f128c7d74e7583f607e401a4c999a4a0d1260dc81d06892fee60d8f2704723b525f0cbfb193230cc1178be0993308e464c4bfb9dca2fec1188e749aef3a7c2418d769d8b3f74295496580d6021c2198ffe8d4b1a944b281ef12393b0e2bc89e89bdf1fec6f74e8f8142005272dc05101e1302e6058c0f095a2e82614c05118512f06186887092c30fb44b04a75999607fa422c57513d11b061a484fb1646093c5fc8b7d1ab2349415986c08f1b17b43c64497892e29d237fc54507d51a2634486ff091610e442283b6974b2f0472d8e8f044e2e942428b809d1f2f342428b7e9cb70df4119822d1dcd32f674f82271cb52f0665e84851aca2f045c24ce9857633a2141c2a910fe0a0a707d09123d5289600d8a24983b3a3c60e82311e5135f68ee8478997b2e9471b4cbb997a2d441f98cba9a7301940358c089a6b10f421d8f048d6302f43584cb79d8a38fa451c055114531b68be82ea98bf3a0421c8e86895301447b5424b849607921c1cc6d07060fbc2544c53a2f6472419e4a7594ea14aa5fbd21f006a07ec10c4bb789fe3efa5b8c5dd17ee4772562c4d51b6d1f4626887d0949f028c00d8057043124ee2d3859f0c81229649d859f149d0e3e30783b90aea3b645c4805f071d0f2622585f3114a2eda189c4fb24590b76225912b1faa0f2416e83128aa3074c2a84a7580c235f2513c3c7079e0b7250ac4eb09850b6e16d860f1a71060e2d08182940f07cc71a499583e62402498c92f09a2226248cc3db18e2101c391404581a201122dcc60d0bde16e418d49038c0a158c5b891310ed123e62d088f88b9f0b641ae92bb0b9d23ee16c90d891f307d45e848f380ae028a462c4410c0a2b3a451c0a313210e1e87d922d070e34d40d68d5e830707d42f48182913b412c4f5483781ee078a26ec0191875135e71a899a8383008c7bd40f181420054309850d01e2157c4f4855881e3039c05080f1111e3dca078c0e701420054562834b09ba16dc31d85d101e2070441b40f18696137407840f789ba0d2c60184d681e303dc07888468eff240c4be41838eea1dfc5e840f182a203c40c147efa3ba314a050c0e7038a039c3f780a109ba49d416590470676471a449c1f313351fbe3f78892912b15f42df489383c6039a423c2770b2e095401a40f781ee43ca26bc41909ad20de2cb87f1a4d202ea3f7c0e7038a3e9418788ab09ba0d3c31d85d5249e053c7d2830f1261173677c8b308b6300cc65b45878b423142287c34d1e350a961da851a83773c7c29b8e9081cf16c400a82a50b5e4a143be85b1002a140491680e70ac215b42af857f0b0e082428789b303760b447cf86df0da63d2449341bb91ee228c3f78ded0fe216840dd450f92ba269448c92c111390a9607385610ada287204fc349049e02d441b8b7d0112027c69282a51ab1039e2878d89112616c428780150efa17dc30b87830f1e3d9c07388c48a2b20dc49b809f1a49039e2d885f70c2e1e1436988950bca21c430b878f0de61e0c36e8f670f0a1c7c369851501ce23cc3cc89bd108e28d46bd82fb169e17348e185ab0b52138442d48f39392493451845158c2e1e142f288b711c2239446b92b309e2110c28a8a14918b16c428686f3002a093c1a4896312ae35ec2e685a5056e3c2244ac9eb134e493446248938b62005479b850e90f735ec5138b4e8d83093c503450f8a1e16c42fb86170f0a0054360861711fa1e143698f8d12211b0626c8f6d132a37b43cb844b18bd143e2fb86170f0a1c7c360850f125e3b0c43d88f71562225243dc3bb1c1d143e2d8801508324a142fb84a70d8221ec4498ec30c2612941f58f430a1e3d3a449c6311e322262287c08700d6185c3c2871f0f0617a443888f311262c5c95982d1008e143c0f68657019e31aa479c8f711f20eec47d487b883216dc781922d0b32177419c8d348d8316847b68a748b6323cc18680110abe21ec165923d0b6222ac12786c090f73664479856d0c2631a443d905712462274828487b8ada31a4877887b0f0a168428886d312223cf447b4a75915229d44ab4f3789aa1e5c62e4f1b89aa10647d885d30ba2130c6e8922d035a1d12485cded0bd21d1a479d01f0f0a1d2c485924103ce23cc1a6903903022b0c124842d0c7622ac2ea90471aaa0cfa485c90b1336407c3c286d31f1a273a78cd01f0f0a17a463b8747255222a262ec419075a1f1c2ee8c5c9e2f22ac86c4993927a133c44c490b93261df447948939126349c485499391e60d345ac901f0f0a1b4c4c98f8d137a22dc07492c893270d347818b590596407c3c5875b12ae264c4be901f0f0a1c7c77f896e932714344c984f1217216941278f0996da2dca781cfb10ba6174478148f3a03e1e142f488f30e8e4a1c6cc88a891e7407c3c286d30b423c247c688f311253c262d088fc9e0748b487d85a5227d23ce47992c901d236644854eff87763522282c2df0a09315616c8937a1b224dc05a479981d20bac28a8bae8377179c79b83571efe06e40dd879920160a4c21e919c952b4afc62a4a7d8aca2a52282c50914f9079628281e496fb141c5be4c23889a308a28bc5e90a2d1c9e268872691e317b44784045831a011213cd2ad04f13be61f98b2a9dd3126c6934ecd864e)) (q (ReplayFast.packedGroup 6 0x370c93b8adb02c23a0c0bec423192905ee20480fd025a2f6c061849d02f605f483e449d80ba39fc07e812d17b600fc0ae8409192a025c3378665208a2b6474491c10af244a4887440981fa0444252416d85a2406c8d040fd9d0a04447f281751d0e184c742805d1cfe12847d783eb1d01017602e83e71d0203f474284091d0e12040b6440981fa05d627590650362403207ec111094a107c07e81750af6189c2ec84c482eb03f408881171ae604b45ed84a507ce127474040fd87ce3a0420f8e83073610ac64a8429022204b45ed840900ba2c0c3408e870c7603f40ae81751532370a340c1110ce60e9420f84c589ca13ac0d68dd0893b15ec7438e8909160fe450944098222289406a8d7301ae036c1f38e8100ba2c0c2048e85094a04b45ed849d01b21484313449d8c3a3a241fc8a1309163a1c272845d883e3742204c48502db284c1fb816c872710ac64a416d9f062f6a088c39302223a041f38b03150217642f0863c82274744078883c82230e4c6118e85022239fc895840882230e4c7428457083e3a0c1cd811102262f6c1fb83dd12ee3a1a092c3f708b9044608883931fba0502088c3931d0a05b4215841f192a3a0c092811117b635cc1fb848508bb3fa456c416d9d0a39fc8958f8102da04447438dc31ae6120c5948ad6872711c473f812d17b6115c0948de907260ffc8e08e891f160fac2ba85bd0b622fd2204cf8b1d020fbc5098485090235cc7c98e868727030c01f807b0cc61be462583bd1d020e4c7c5437b8b7639c2185c5b71d150b161f38e8084d72b846e1423b831e076e0908d72830b0ff420083f71cfe3a240ed8e80808708ec021825904ba386c55c8e6a82a72f0c846401182a60bb4008825906f6132c1a58837058a1174078818482a7054c1bd801104b220dc49f415382a610241bd4153893a054a10aca191109054e135830b02a62274008837b02ba08543bf449d9f7a0dea135c37b00a23ef4185421583de18c415d849d0c2e2c342e28e9d0dae1ae4365918b04820994135821500721ac224ec2bb03de18c43c2878f0d921b4c76a826a88bf46fc442415386f6054c204c01104b220da0a9c01104b2054c0ff82c599960dea0a9c37b069e132c0a98185a0fa0c2a0a9c77f002207bc12c837b08be117468f92b3093a24fa008c40900220c2c1bd8801192e117c22e401186f6054c265879706f62004008834f030a131467182c50492471a262c01106f6132c7bb84c488bf18c441d401188122004340845f01e227444ff830b0d0200441bd835101ee054c5a9899d14ca06140728acb036e46840f386d324161bb439e445f88122004340845f10f627fa22fc40910021a04008845e90774b0c3bf445f85b220ec127837b06a2132c22f81e711ea482a22fc6310ff637bc4be845f133520ee1bd83510c6237ac1a181e702a61fec3bf468186f6332c00889f914be20ec1bd8ccb08ba0d440a98c45030a0d4c0db868090770dec6658a5f08ba03dc00a401186f620ec6658a5f107627fc008887b933a0c2c1bd835102a62d4c622818501ca0d4c0db83730dda1b4c79d401190760c2c4ff801106f60d444e8815316a6061407281b7133a468436986ed06e60dd41a982b724a2316c90585e10baa176c1708415032920ee028837b1076332c078845c90770c3407b837a90030dec41b8d8a8fcb01443d145e58c1a4422204c5ef06f6132c204912506f63ee46c5440986960dee26587e51a3a1024073837b0bde179487289308bcb1f9468e840901ce0dec2f28c6f0b4a20ec6348af106ae367443d88010b4e366c2bc85bf056e0dc437686d31e9222a2634c7e51a3a1024073837b099641f463587e51a3a1024073837b18d220ec7c685710dae434c3a78801110a3b0c6cd4c6f8fca347420480e706f6132c6378edb15e131be3f2883b1af6367449883490fca347420480e718de0dea6cec7ad0de61f941fa883a9a3b34742f890129a3b1f942f28d1d06f62a5400a4d1d8fca20ec578835711520b4463780731a3931be265907c8fcb31bc20484cb0fca41f41bd92c5115131be265919b0fcb1f9445448c38c62230a3f2cd1d1b3a31bc6cd82bb03de3c2420484f10aca22143f287530db63b5676a82ea9e1331bc6cd8f170f0a3c2278bcc6f1b3636740f782bb0c621b24369826b05d63b543c78f09961a400c1bd4ed58de641ac35b819101d531be6378d9d868e2bc2637cc6f1a3b0d244984c6f8c1e3b54454863108124b0c1bd86c3057629ac35a86ed23160dc410483531f9131ae1a788a896ef34045bb82291a212e960438c6a970f0b4417c4a0984920a12460c725118119260618648919f28244b680e9119d1cc65d28822894312041f78ad70e0a1cc42504a99807202f443589a3a1fa025a4a6cb87062a2f6a3f5c71315b51c6625384e4893b078c1aec35d093a44e416c82530e321fac7ec82db86ba0c9c16d438b864e0d1c16c87190fd60d741c581a118dd24164a689a303e624124a6c9a31299066638d8198857f10f41498193057e1922031c63300c629c22e7c60d0652173c7e3414389f6050c11a45778c060be48898fc085633f7c27c85770c16367454c82b11f163472405cb6907ce202a63bc71f0da631dc3ccc4d10f313c0e108902112e93be61a3824f05962dcc16f8f169dcf0b645c94ed584b20e3a678d06d19e1) (ReplayFast.packedGroup 6 0xa4414682931cfa39ac745808d211d025602e8d07247602545ed8801040102562a08667014e003c73f904501273a24044c5bd0b6e05ea007c1b700ba003c7ee8138801f3f745ed80931b86019400780431d06002421a8193010e19240d4808b0111024e5ed80c300ba341c01d8065001e010c7418009086a064c04384ad15aa1a6c34a8671015e1aa414581bd06da0ae473885bd059a03f412c80951929022614580ba801f0174683816507250026743809300863a0c00484331d0210dc745800f1d0a017468383e71cfe118401f81b107d63e2c37f862b0062479c7448a1100a2043a01fc05d036e04f2007ce8507ce39fc1fd800e801300fc74580931d0a00240c28bdb011203b67ee8e7e811300fc74580931d0a00241f783fb1d02003e37f8e88801300fc74581011cfa06440498e851d0e010c741808700ba341c0048bdb0076030c00782730cce0a6c3578d5f047606b464a8dc302be1a0c0cc4009807e3a2c0808e7d01263a1c0db805d037e0024044829b1abe06c409e400981263a1402e8d0700ce00240358d731d020f9c73f846101d906fe063837a81133a1c01f8e8b020239f40c880431d06021c02e8d070cfa1c4432a86a904763254044804d037e05740af80a31b8609640d680bb054e0b0c73841bf8322010c74180870e221aa40df423b832201746838165037f1a041bd403f820239f40c880431d06021c02e8d07053e00fc73f823b192a010405f81bf081209ce0328272837f00fc73f80931d0a0b140df8bda858b08ec64a805d1a0e059405f803f1cfe040473e829f0322010c741808707ce3a0403586770cda3fec4548b5684e73f9c007423b807e06662158e7e807f040473e829f0322024c74280431d06021c02e8d0708c200fc5ed81990012205410040ed80863a0c1cb805d1a0e01241de86f70df61bd4343840f01da129c0ae815f1a6e370a0ccc0431d06021c0498e85020239f40c8829f007e2f6c02e8d070d1e325405f92a50ced00fe03283fd01863f9c01f410181263a140218e8300ba341c0808e7f009211841cb819917b60ff495a803e8333017468380931d0a040473f84611d0e066474587bd198632540458815019a370a0ccc05d1a0e040473f80491d0e06cc6778e6b036e0a640cc8c75011602246e1817f00de32543d78d288333010c7418e6b0b0a39fc7388ffb1c3645140cc86c4820310240498e85020206fe1fb82c482030174683842b192a059444e409382023a1c0218e8301263a04219806b010e017468381bf1cfe47041f8823b1d1216f42db8e711d16031c14986770cda20bc100c68f192906fe743810100863a0c0498e81073610cc02e8d07085210ac64a882f0cd61bd420881bf047603aa0dfc04316062f6c1fc8e890b7a16dc31d8bf5237a017c292827304010406743805d1a0e04040df8bdb0076030c03d86630cda10ac3bf41bf9fba0406080817d817e030c44d8c948203010c74180931d0210cc1cd8e7f02fa1aac345866300ba341c024806b010e01ec5ed823b0cee0a2c0908d73019604040df808901763f140d68e7d1b860d5480741bf80ba341c73f804900863a0c0498e8108660e6c0be866300f62f6c090887b192905f638980431d061c64207409380ba024a088cfed09c9024e7c583eb09ca135456090f70949010e8368423192a010c6f4805d1a0e059420f8e7f0092024c5ed91c10221010e0be841f008604cc0df906d238106fe02e8043083e341c0df8dc302c604cc5ed8e7f009204420dfc08100860174683811d1ae6032c95c8e87033a3554145906d1d02317c24586cf017a1272055c3b709161a4c3849092808705f40218de9037e3a1c05582951b8502ae0218de90d321a143cb40439d0a017468380ab17b602f40218dc302c61a0c39e40438156103402192b91d0d02ae836873d1d023a1408c8d73090a0174683839507de152405591e91d1210ec18542d3823235ca055ce81072a0174683846100d6010404080cb090a0e1474381a70a9247a41f080ab1312478451f90811abe1a2c34982d31cd61be439981cd0782221c24f454988c201046c88700870b498c2a48ad6837f01746838e85017e064c0b281bf083e1ab473f870715ae1ac2021cbdb017a010c741426b80ba341c0d181a904d637a2021ce8517b60174683803b1606108c210841f192a39fc1fe807b0222198c0ae816502c619b46f48dc315660e141bc8e711cfa010c31f8e8a91eb3fa403d48a9913a386c1308e7104b22c0c2de8e891ee63f745ed83f91d023e1476c8178913b102402e8d070082044208ac1151a6d21ee02e8d071ae6063c075483f99f23a02400c05d1a0e1e4e91d92a50d15024e2118793192a19bc338866d010202fc7fa86af0126370c8368295100120ee91d8d7290033a04035805d1a0e3a1c62f819303b619dc8f0828b1ae606a46d3479780ba341c0af80cd1d0a41e439e479380ba341c211877f905e325234cc05d1a0e1a64834473d883e39fa358d06d1d011a06063905c898b2b5c85190788943032c1db41db8902122c0ed8e84893b04cc5ed403f807e003a204cfdd17b505ee74582931ce1044656c80bd0f2503f613c883e80bb03f402e81291bd101760bd80fd025a2f6c061805d1cfe00fc0888afd022e35cc0c78f8b1d02470403d8a130cc2122c34a86f51d0e13ac27281ad094e))) (q (q (ReplayFast.packedGroup 6 0x28e4078807b80f628dc51c8051002217dc80f88710f162bbc3ad8093146a28a43b48a0a812717c4028901f05b201344978349109200443078ed9077241fc0fc828f08a628a40138a3080f7013449788491ffa23ea035c04d125e3de4577404d809a27ac008806b146616840f8807b147230a4050407b809a27ac03d85cf137901ee0358a33141615c44be81f10b420bb44ba90d30dae28dc3a78ec3226628d2035c06b009a27ac12c807b009a27ac0358aa7137a15ec8f1929501130cb4004407b954e0ac476c406b809a27ac0088a3900d60144438859f06ba28da035ca3904b226f403583b91db2017c0f3897d20764acc6d8830c80d728e44de8a3500f62c32026c04d137a01ac51c85fd141615cc30b807b8f0a1b4c289406b8112024c035807b057601344de836d04b2167c51b89e913ba13ec8f18e7b23f247c41ab836b1d21024e03d804d00d6167c51b8a0b13d215ac51a406b809a26f4008806a811328cc2d085e9002218cc0f8804d137a1b6c79e897c80f70aec02689bd04b2157c2bd8579146628d48f181f1237e37f2035c97d0bda104a026c04d0d8601344be81ef002201ec3bd806a80f71684035d003146501360268a3700d61684519807b147201441cf8a95223501ee035804d146e16845198a3900a200442d290ff062610345188ccb0bee407c46b87850f1e1cdc37982bb12fa0dc41ba863f096a12c40af85cb150501ae51c8051002221c2026c57f0b3e0134306801106563e9c8978627146a28cc2af84f718a101360088bc11471012615d83571db9011e3bd84d6808336ec70c8e271c66410c6b2403f973636e41168dba807700ec016d26b11d9003e6a78dad1eaa385466d819d01d500260048de9001e0104016400f801e3e2c1d583eb007e39fc01d8bdb00ba0ffc1fe8e891d0a09f404a4041801e3e2c00f805d1a0e00ec5ed80091bd22c0c02091a915b2031464a8e71085a0c8c84e80a28083010c7418435007e39fc1cb86610dea3ea4207403f87ce003a01dc0091bd204cc7ee80091bd20b4c7428e7f1ff6386c02e8d070196019c23080431d060e5c024808700760f0c01f86510d0e07cc077403f80863a0c1cb805d1a0e1184024803b03d60f0a01dc05d1a0e032c033846100863a0c1cb8049010e1bdc37d86470d0e07a4077400f807e00246f4800f00863a0c740839b00ba341c08c8bdb023a00ec742812507ee3254054842b0df2496c73f403f801237a400781a31d0200fc742848109d63a1a01fc0091bd20474007ce81001237a46b9800f007e12140998e84807f003c6b98e81007e3a1c0048de900ba341c0998e85070a03b201fce8100863a0c1cd84331ae601ec1f2803f0d161c4c20884f70afe2b6c25386910dce19b434b852f001e00246f481a700d6357c7358041008e1b8c73e804d1b86056c00d8031068e3562026c36d0b4a010c741805d1a0e2c04257906f229a181c1778c950e3a013418080a28083017468380cb02ba01046e1909f09da39f2020c15d001237a402e8d07011605bc69e8c951ce20104060809680d73a040218e83073610cc6b9807b07ca00fc34587130822169c745404780122d1c6f4403f80863a0c7408d73073610cc007805d1a0e032c0358087076e040c9508e871b8639f47fd8e1b008e00fc20887150c9e073419d8e6a807f022c6618043007d01ee02e8d070196010c741839b08661c0438287130a8210441db810325423a1c6e18e7d0116330c01fc33b2379003e6b98e8100863a0c02e8d0717b600ec03d803f001e497a01fc07b007e2f6c6b980431d063a0421983f91d12017468380cb001237a40218e83010e2c0c21584290c76022464a80bd0d9e45ac0cd8dc31cfa05c41bc8ab280f735cc74080091bd2122c016403f80ba341c6b980cb00863a0c7408433001237a473f91c1015600b68328e86801f1c1438485410cd202948f040098012064c02e8d07001e03ac64a400f807e00b400780090326010c741805d1a0e024c740817d12ca01ec7fa80a72381024e05780fc80f700b402e8d07001e39fc02480090326010c741817d12ca1c1c332807b24be024c5ed40af96063e2c00f842d0c7605dc05740fd80863a0c0078e7f072e002402e8d071b8612b456a869f0e3621aa057d0e50145029e09081db107502562bc84a4807f010c741800f1cfe00240db805d1a0e2c0c74280951b86029c253803f1a6e0d2c8088114814f3a1402e8d0700863a0c004800f1cfe02546e18435072e00fc053874109c5029e581848122823a047c583eb07563a5a04ac0cd02be12b483c888b15a900b604a802d17b620fc049c1db001100b60078e7f005a0ffc049402d801e01d4145805d1cfe00240db80a71d023e2c01680bb01fa04e2053c05d1a0e0124053807b0cc2010c741843507aa3b8c3448d73015e39c42dd8989012503f60218e83035249b41354095814e0174683800f1cfe01240218e83012a35cc07e8bdb02023a048e088f482030a2c7c583eb142600b41ff90a11d1239f42a2829f1d1503f604a8d730516003c73f805d1a0e03f40668dc3011606a43bc8e8114260fbc08040fd812a35cc0578e7101fa39ac14c85bb1d1503f604a8d73015e39c4145800f1cfe002402e8d07011a16ec745829f1cfa06bc3bc8e8101fa1314080c1211d0903f602e8d0702ba059495e8c94815f) (ReplayFast.packedGroup 6 0x112029c01513a10116197822304423e1c27f91050e1a2e2c09c402d89aa000c2f891d50082005476c8aa5008a0cbc531802d00da17742eb84fd00a6499c1f68061001101b676c84d50be2475400a804514c60cbc294852b078e0f3c1f685b700c200247af8223155602cc64c40618452299a016c00309aa17c48ea8aa5008a332c0798b47005901162bd8c7d0a5a177422e402d89aa2a9400185f123aa010400a8ccb1db20cbc531804507d6018400184d50be24754020832f005a3b12030cbb317422d446048161018900b676c84d515160fb42f891d5002a298c2ee85d700a6499c004802d0b7a3f942528b0a808b000c76c84d50be2475400a8a631996040480080451741014e5a68874808b04040018ccb20022ecc76c83eb181203140af87b116d5010602082d909aa000c02292370a563ff42ee85d7064a0434275929e808b0b6426a80032336107c1e383cf008a30bc6e8833902b23fdc01a404589aa000c8cd841f078e0f3c02285d90ade13aa022ce6f1dae131c2618035067247b2020c4d50006332c76c810122f60104022808b02ae056402984c310ae1774386852b017610ac7ee8217092d014e26a8b450221011626a84c71aba06cc1b38380808345ec2f8862f002e2aec1d78d5d06ce045201ecffd1ab9000e001805302de05dc084400380a605bc08484d5002e105455d808d036635741d780b9068a176c34e82df0bbe04040f18125193247548f881a70362062c2538423083e41b4001832f00c23ebc8b4806d177e2b4c01e8041018e05d40bc8dbf1ad2011472640419b7601040b08c8282eb2b4c063836f02f205d46b189a682f3319c6488c8918c63234068843b16f505d61b78bad04ba3544483406d977e36bc6ea8ddd1ab637646eb8c7304ba1a32030c137025e0182001c06d02f236f471e8e291c62000c642406d80de2efc0368cc88213014c09284d502ea02e40ab81091f8a131a092c4d5024905d6029816f0202135405d817b02ea0d1c31b85b323fa0cdc199817d0436183c15a85bd1e2105f62d9817d1f12182c31e417d802a0cbc4828e3d19ca276a0bac05302de1354080907d0c7625fc0ba835f065e00544828af282f713548fe817b0baa0cdc31d417b89aa0404029816f017605ec8fe81e302fa16dc2de857d0bde41f419982b5030a0884933801d0896028c18c8430830b13548fe907d066616dc080818506560c7a0c2c30909d62efc7258e3d0c7e391a0bec10100a6061426a80bb02f605f47fe8199063a13ac42b832b239e3f942ac8bbf1ccd066610b846a830b22ac5a1417d80a605bc94a84d5020202ec0bd91fd0516078c25381c702fa15642f7907d0c4a189c1998137216e13ac8a08bbf030a1f9c0c881991c462f1470e8d611c3e10d424583f924a506660cc823116fd06661798b6104622f320c2ce511ca6393c5e58d6909160fe4592417d911e129c5df8e49065e42dc27591410c4a04bc72f8e691ada340421c848b0e1d05ee2ec8a1482eb18ec2ea833c82df135420c8c1f13c616640ab8744824b00648c98c3a8213055c82684c8811b18dc2ea834280a702341a3863700a610640928017075e0424080837f02f602e48f8825722ee00747c181750afa140c0b741758c3a187c0ba417b80a610640bbc4eb002d05be1978bf4811b135402984190202049431d85d51012094400b8e3b011a02ea09ec4d11a4d0496260801682130404029841909aa105400b83af09be040c12881e1003a0dfc046841f01763f1471d8abf0c6e45dc2fa81090c16183c8118d97002a16942dd894f024a0a5c23a412580221902084c10304a2078433d85bf1c760d1c166410384ae3f3c5cc4053820213540818c590c76475419a83310672131c6e885d9089611440928431168e220c1e9801d00a60422092c4d50202040c62c863b0672131c6e8845308960cc419a91d520021e74051801d168e042608485b7055a357c12b81b104de2ee2084cdd10bba1354263922d23760422081c5d309aa3fb42614101820613541a48ce709d6040208ac3170579040e080834909aa130431d83490baa38ec8f58cef0685040626a8e6f18ba005c26a83491806130a07ec8390c7e06ea077c30d19fd03b6108800881d7107c85340c591be0f6c46a40bda3e21c0a057c4e113ed02ae07488e2815317e43b6853a81373e0c00d804f0f4a04f2049c09b050901ae4be804d146601ac8018092814f10941d640a5809a28cc0498aa700d501365058571009a24bc0f98093002238d451b82d911f63cdc8818353146205143228a28812b4a547124093937a02948f1804d125e02541a6806b01260cb40048f5f10fe0a02052c04d125e01ac04a8579059616fc2d78a3712fa282c0528a3314462da2052c9bd0ae2434a04ac9bd00d6004404a8a33014a15e44be81f3113e27a457740a5812a28cc4de80a50dbe1b4c7c6897c814b27ac4de897d146a0b448834095814e079c04a804d125e029c0f3806b0af6487c5b4860b014a409c5c440a780d615ec4de92710a5a28d494a8a0b1f0a2a3c51440a5937a27ac03585790b7e16947db897c812b27ac51a89bd12fa0b4479e8c430da1024e4de91e310be0224035c06b012628ca035ca3900f626f4026892f12fa2c1495981e7028628e4582807b137a17f430b878b0eb600444388a37002a01ac2778a348127)) (q (ReplayFast.packedGroup 6 0x90c1a98ee680db041c2bd899700da25bc2ff8f8f02af01ac1dd8011130e32e448c412581120d4c47d41079b2a01b64b7852f12ae01b494a898707d62a3a036c10700d6258c4ab896f011214bc2bd899709e20eec03682111336027c0f385b1131a217c28d83ed00121d4c74a86230d762bfc74c410781120d2441a408982f626640bb8159133a23f4044857b132e25bc27888850e921d5408381250b2a16940b78986824b05644ce80890af6265c47e85a1177e25bc2af85d702ae041c0ac899d011215ec4cb817b133223f444287530d9a16845df817712c60aec13282430b6e1662083c159133a02242bd899702f6266447e88850ea61aec0ff8bbf0abe05dc894812512c6041c0b082bb0b22255c11e832b14cd04960bd8159133a0224894857b03fe2efc4b78999065a0494720410782b22674044857b132e05ec4cc88fd110a1d4c36685a1177e05dc4b182bb04ca090c8eb408982ee05ec4cc8159133a23f42ff817d09f6436c3e0808912c6154440e903b057649642d280491dba255c1a9860d068a0cf41a58a951ec102260bb817d21b605644ce84fb0fd205ec85d810712ae2664108808882fb05f40bd899912de265c2b18159133a05dc1378011130e0fac1ed8f47189a2d7a0bec17b133225bc4cb856309e223f42d08bbf17a105ee0bb8159133a05ec0be81858a0215e467b417d8b5e05da0bdc159133a05f4194817a82fb056487b899c82af3f5c0ab417b82b22674761817782ee26640bd899707720ed40ac899d0af213e402f87ff1db23ebc249860b11fa266c2cf85ef219a20747ef8773060610fc008876700d505ee0f18159133a05dc4cc8faf11fa266c2cf800d1bda07c4251896f130e01ac2b8851e82ef05dc0f18159133a15ec4cd88fd0ffe00346f685ff08f601ac2f58b5f127505de4b7856b1336265c5df81771c6905be302856b1925058647e82bb0a1a23f45df8bed110905660ac89990bf223f40b0816f132e15842d0817514e105be0b08159133217e447e816f19aa05ec4cd859f02ee29c20bdccd5133217e44b786170f061ca4444898f130e11248a3416191fa05ec0ac8999199605844cb417b8b42332c4cb417981e2265a0acc5e711fa1fe43fe8179132e16840ac895701ce02842fe815d12c60d5c74980110cbe0ec47ed82bf0f3d05660bc8bbf00a223f44cb85a10c2617dc80f845b0f0a266c3648db102b2090c86f896282f305bc1dc417783c605d60068dec82df23f4309816f13360c342cf83cb0022415c679416f876a17dc30983cb20ae2a5487a921c82c32efc47f4159933a014480f8785132e0564942887100221064749890a82b301443ff85a10b3a23f44cd834d0a1e25bc5ac898f203e01ac32d8efe82af261c008851f00d504961ed8986821b0d241638a08821303a4035410380a2407a080c4d9123503160f982bb14d6218a059c3bb080d023e006841c811b0d74050407d9ff625aa036c5a709de1eac6bd406197e616fa02fd1f70a51014e1158b4a808b323c64f822916b5010e16c8e02808326fc4c08975126500f627e852a80733b4c7258233182500b605985b48027262459a400d82021354253802d106e07fc86685f123362a548ea803d1cde005c5a08aa50986010453f815706720cdc19985d900be1494557800d17123e140e48fdd085602ec0e3828b002616ec01c8be11722014c02280431dd608b461f40438872010c6c7822d172901166888eb31afe10e4022405397ce2e44029806107f2284c11c8bfe80c310e45b380451701014e5c8823100a608bc5c240538872010e02287808073450480191cf1fca207c0e7805117f627fc1b78bfd046239da009c0130416449c80181231fca00e4029805100862bb453240539ea618fc793404380a2298c29885351d6100e661c8f5104623ab2009c10f002600e46a18d3f1a9635348d38d1a807300e46a78b790462344a01cc0390086342c4068b6e8087122c509804316ce0fe468840438a6e18fc5288d330b0a345a01cc63f19bd004e5c88043002600e421e8053008a35fc6b791a71af10116065804480a718fc7464045833a122c1db86cf0d161fac63d4039971a32845f58eab1b023a9401c80cb1749004e5c68013008a018406580531e4a33146108f2100722e92029c0cb0dca014c3458e0b0fd63822030c231172d014e17990c704622d72022ccdb1e5a36b40228e148027004c0298d871bea3afc0228caa80a710f431f8df11b063aec65280530736084a009c0130c7e014c8d382311831014e1188c1680272e3459c8013199e368478f80451c0d004e5c885370026426c63d4013887a18fc33f8bd900263c8a021c04300a601b403e806119ae36a479480451c2101f678e8e051b3e0114666406d9c2636ac795804519b101868d38231186d014e6c28ca91d7a37cc022c2f3218d010e7598ea91d6a39b48d38ea0807b00b408084d5106e07fc01e80410a4a017c81d8111097e018201ec4d5005a04040ff85f123aa2a547ef808f157601142ba857b008613ac53d803c8087005442f832f14c6014c1088042808b0114030cfc3183501160ea8102808323cc218402d80062a5426a80030be247546658041005a022c0ab8159043215ec1978045002e2d0426185dd0a563f74252880e808b3b6400a808b043215ec531832f00a60844004822100fa) (ReplayFast.packedGroup 6 0xace0b080b30c5a157c6138fc7076a0acc2bd82b4857b0fdc72042b5939a296c4a182d103ea3cba159c34d184e3f1c2f782b31fba38ac15e82bf158a3dec27289af0f1219d415a42bf857a38ac7ee8fc7144a04fa15ec57b0c590ad602e8e470452303a059c0b3184e0ad415f8981100e0af4316855f0af625cc4cf83bb013622b42688f9d0e461d3c8dc8901069a0e44038907d05562dd215fc2b50166309c04d81098212239215ec0b301ca309c15f82bd14590afe61380b3131603a404d88dc856b18a407282b4816718a407285d9210e02cc03542b3955621fc1c442b1984e3f1c108800910be088443f801d1f06214a059c16101d202cc04d88d8838b08440f9800910be391204dcfc7013502ce0b080e9016611043168fc70af60ac404dc34f038a43b404d8978856323c447140b38c5203942fa8c270c5a3f1c2bd82b312aa256c4a8895907b60af44a982b1088212541dd84d108ca02cc39142b381ca18a42ec908705650af631482b58bb2421a159c06b0c5a15ec31485f5184e3f1c07485ef18c222ec45982ad11620f6c24a83bb01661c8c809908285633f1c63088a0855b256407488b881df406415680e501de124c1868a4908922c3c2ce8a5d1632079c66342ad892603bc18682ad1492297422c83b51b650ab615680ef09260c346d9855b14920ed422c8a5c855b124c1e58be2854f113c2268e75163103be07782a70022132c249830d2326446489580e5076a29240ab8b171eb230ac52e8b1905ba079c2fa8c6c81df00442658493149203e423e85f7076a03bc00883cb14b90a9e1cc849916210a6e3b0893c853300fc5cf822717390a5e32c8f568523485c391428d85a243541ab9211044e15da10dc4a3051a143461184d9152e0cb45b083ed1b6e086a146c291076a0a32148c9b309b215c42f984a308fa11d407285d90bba178417586d70e9e3ebc9208629139a42dc4e7812b110a33ac86e8910851b128c4e189a709b226cc2b8850d0be620647d789cd16c213c458e86050d661d243a980e50eaa1b3487290870a7a24440ff8ff904123da470b428392f616c2014c02f00523fe451242739b320f2c853801484df13c447c426d8b8a09ae028861684cb13c47c681f30aca469212bc565057607c422f4215842a41aa128c4d1047703a411cc1f305d61acc46086d8844b1d2c0f9921a843707fc720421989f62c1a10bd11f2105084e5a98836839f17a40e742018ba615720c2c5af03090126301804881270d4404941538a8e054a0fdc85f050507362eb81cc83d70c3c65841e1899a48aa080c7bb0201076e3dd847a839f167424841cd8ba22bd20e4c4d11819018e2f38062837f167417841b38cea056a0c0c2cb158606043478dfe836327341ab89fa83472e4c0ccc26d0cf616fa030c34910da3adc030417582aa15ec2ba832f02ea2edc110800902fa00540bdd2bf0d8105d62ba857b0a4a05d4004817b02fb43e44e8417b828600520bac42b050505560aa817b02ea055c2ba857b14c62744303821105a20d4c17c86df0da605f464b88e882fb0d349268b5900d505d60aa857b0aea05ec4e88a63042205bc0ba8a21059640e41a68157208e089409a8127026223a48cd817d01d201ac0cc8bb716e211e20ccc525085e2b0a0becd0f16ce34141fe82331a12149467d4155a07205f44bd8bf7036205520bed23d0b6640e405d9039247a05f41b0904682f73de40bd417d838635c20bdc2cb02ea05ec0cc81a305ea05f403581b1208e089409a92730ad2275c75741b1a47a0acc2da8a23214d068e2af819902f617e40ab81a306a6332c45b9273230241d20d1c19902f617e40ba82cb02ae01c48238225026a049c09888b724e623440d180f3104606be24d806a83470d348cd82d10f8a157c165903904b207ec0fc8525230235f483a82fd00d616dc210842d0336275c7538e77193a3a647588437174506660cc815702f6157c2fc834d16b201ac0bc80e9245226ca0ccc15702f617e430982cb247a169431081e702fa01ac07482eb0dae1b6c3ad878f144633548538615145e2c24828417da07211ea0bdd03902ae05ec64b817d08f601aa0bec2cb0c42079c4e682d111ca0b9436c87250fa2291a0bdc17b199623920bdca1d0abe055c4e6846302f30044774806a82ef08440b7415782c22674044806d02ae05dc0508f79132d05de044806d05961ffc1b2832706c601c20abc96f133205844ce808900da0d345ac806b20ae055c4cb919b09aa263c221898707b62d7c396415782c226744cc85f902ad05860368089069a25bc0b089990bfe0cb417a857b132e20d40ab417590be3d7c0c0416f80e22aac0044161954601b2092c0110ee901b60368999024a1df40444159a50a16bc2808cf0824b04944ce8015061a266c036899902b205849078997089216740ba8cf282c3183c4ce896f01121ffc008806b20ae223430d89970f0a17c427c83b91db21c7c5fc83b5144e07e45c7921c82b325bc6658449132e3a4c00885c300d5049603689991f5e128c036899912de266c008806b1f4e202c4cb8571111901b6036856b12dd01b64b1806d133a407c3c18f67024a255c6bd85a5011200545918178824b01b44ce901f0f063d9c092899b134200345af41258a5e01b44ce901f0f1e1bcc4b18089024a12a41b885a5056e093c92c8894820f)))) (q (q (q (ReplayFast.packedGroup 6 0x3dcc39b86c90106021c0408085006100ce26c86d3079a2ef439b86c90106021c0408085013a264402a8c47006300cc56387db00621ed2019c083010e21943e68031899e12da005c07f0da607140d981850be6002c0198031089a09dc20b8507078a0ecc3f7854f07d5002e03f81c502d613640d587370e9606140418087010207742e485cb05a200d412a91dd01464b1c00582b3076a01441c680a900020b8c28d8c8b18ce21942c9833b0972324431f8c868153136403f8185006a09540058083010e09342138ced05c63702051c03500fe061412a8ae2806b0b442e4818500fe079407a80a315a6035c6278035220a02a415940f5830a01fc0418087010a371c2cd80d7189d028e0c2807f084e08d415980a9006a03d405142b3856a05aa0f2c2d10b9213640b5807f258e07941598427001602a415ac0f110350ace04380851c5e0b8c68c41e58102021464082e3000102a60b58051030a01fc01785050a120794423820910ee169405441dd838a1b4c17380e5258e0772126c33916b1077636982e50e6e07cc15a41b38bc20b3c17380e510a21afc69241ab811a07143c786f30da6061403f824f16fa14540c2834900fe31740468101049e079c17582e501ca0b3c88190d903560d4c1b981b7226e06ca080c14303ce0bac0728100838b0614046836d02d601fc0ee81c518ba09344258ccb0d821fcc3df805102f220b2126c16b038a03c402881dd0f1e1bcc42187f30e6e1b4c0b58083010e0acc0f382e50ff6172c31884b6838b077439b86a3030a020c0438081219e09340e28add049e1f0c0e0c1c1238d0ace0c2816b011a3154078424d849a06120eec1dd01ed08de0f386c9011a0204042919481ef1b240468081046e03dc8e287d881ef08dc364808d010247143ea808701061cdc86787db0d4606140408add01ee1ed20eec6a3010602040ee86c9011a020404282b323321fca159c08701061cdc867800d10c108de39b8083010e212c867800d10c9061611b816b061a21f40c29116846f21f40b5830d046e06163b18787030908de0b5808d06da005415988770106021c11b85c10b8e172413587850da61cdc15a920f1db200440f384b705ca00343fb42b58106021c006886516aa216211bc16b011a0db400a82b310ee021c042858d0b1e167c2d282b50fc608dc3c28102846f020c04387370692003411b42b582d602341b6855300290ace043808518f10ac60b585f702060ac2046c08d02d6040c0b585f7011a0ac60b58617161a157c18689e910ed08c6081816a811b2094118800d011a1e12131c81b1e7a200a046c2070e6e05ac0418087068e098c88b808d10d2433c5ac884e84c70d1c0418087046f21948678b59109508c61c58ccb001a0d1c5ac878504621cdc36986a3038a08dc75c85f123aa10b45614231868e1cdc36986a3199608c427d800d16b2071411b8f3d03ce14ac6d190da846317c48ea816b1996023c118837f061a0d1c39b86a3010e02040068b59038a10b46688c9b0aea21dc1088237810602043dc8add102108c60438081010a10b4653408f8c5e023a10dc00d05b507160418087038907763ea87d915ba332c3da41c58fe6433c3fb418581de186a0b5c1dd104a05ac3ef818503de05844404185830a086c0e2881684370aec040808504c61b2c378818507ea1fb20c2c8812006086c5898184843708c43fe41858102061443b875f100506160b5888103ba06144cd88030576086a118c16b046e07fc44082b102d608c404380811f1e0cac7d38e43190a44a42139001196e20b45da8a1a846f400c44041c585a2020404282bb03de15320b5c2370106021c430816b0d421cd40e2416b846e020c430808702d607165aa885482d722041588083010208dc43084cf02d603941a482b300d6128c118807f0e761d940808873222e071443e42b390c2020c0438081219e1cfc3538add02ad0ac611887c8838b3fe46d9802f00a60712133c24f2206436425d8353235a1662126c07f18b908de1a48e39110108c67de88808437167c040808503e2445c363826683bb077444088611db6173c40b816110aa180c26580290926020c043844709c22d5439c87210e56128c2478833014a0f6c7ce8c7110ee0ed45b4887283bb220426a8eda83af0f5c00241d59cb63db40ab41c58a1209320c1cf97050105de01a8d25251905be27885650b0d04fe556863a80a7075c0ea8cdd1f3501160228053169208c463f4053846e014a014c32d005101661e98059051102ce7af81dd15562e4a014c02902c1026e1f58f40805318b42bd82b3184e3f1c04d89cb02ee18b42bd81ff177e18b42bd809b143600a415980b30abe3f1c4e582d104220ac492183fd1c7d026e31485d900520afc316857b056602cc2af8c271f8e026c8d78ef902de2214488813f124d05be0f987510ea61c9436d89831366086c4e18c7100d5026e7e38c270c5218b42af80b30566176401482bf013607cc09f89c30436273c481806a827f07cc1688211038a490c1f589848137281c4db8211030605bc49440299f8e18b47ee857b005204fc04d878908e63b6a159c62d0af618a42ec82b3057e05840598c271f8e0ad44e68a5b05a216847da42bf899611d400842b5984e3f1c4e68161016618b42af8c27056a07cc4c186d70e9e490443c89431df2298215acc2714b5) (ReplayFast.packedGroup 6 0x291c02086df0dda085a016c017014e13ec2bd8cf4804b005c05391f10af6448c31285d700be40ec0fe85270bb630048ff841f22463f7c0128c99067a18e406d4017814e15ec2df8d95101600b40a980e3016203540f186e322d2005c4368639149e0034218864b1fba433425940dba246189486685d91b6903562bd80a70b7e365440580b101d6422a058c67b0b2645ba053c5f121ca029c27d8020814f010c29380a70041028e20f811080c3067408c40218086055405185290a4e00840308b890bb6182c307832f06923adc5f98fdd1051018605180430a52018414183490086017c29481991ab101860aa80d50086028c02f85270a520a0c030836b08560432030c0b11a4a018206ac0430146149c29485f105b2036c06a9231074a0e9c6fc8311060e332c2528afd0cf103561b482d9040a010c02f852902aa17c473a80df1f2a054407080dd01ae2cbc06a40df8086066429440db85b2010c05181a30a5100860218349243e008411082d918a50086021805f0a4e0d2490f80db22a20aa419e8d590742008206dc0430a523fec293921f0be2081416c860f20fe0f4414780d901c2037c0828ff321ee283a061c56b16ed028e27c83490bbe21b475b80430be243942df8bf3085214b202ecd471c1a334c8648da480870d2402185f10b6e1f2c87f404382ea036c08187850da6332c021852503ce15ec2ba81550a1a0d2400682d900ba03bc7fd82690186028c25240c389ca030c5af82eb01ca0b6489e83051cf23482061cc391e9a3ce470680c3072e0efc1f9809a81b705d402181f90af615d41a4800d05b2028c6298fe5094a13948e88ffb18723ab4116882081ab3fec0e3813880bb003400b8e3b09cd010e1a4857500ba2edc52081430af605540218015065e298c06a8493163203b482840d582aa15d42bd804302860d2402e8bb714820cbc29585df09fa177400a8a630be221b41f482631891010e665834900ba14ac2eb8575176e29048c7800d1ffa010a02ec349231e050c0068ccb0af615d40aa85f10a420f1c1e583cf1fba3494134813b0dfa1c3406d8ab701aa314c19f805d165e098c0a0405d802a0cbc0be805c827705546658349231e0f3c1e38d2504d23f74006857b02ee34dc131813a82ef05546658349231e0f3c1e38d2504d23f742bd8f95067e05dc124826b065e051c09c426b84c639e2134c3491f0e35540e38e0f06d20cfa131c0f3094900b695f802c82ab3b340aa42618d1e2b0a12fc35705a21bcc36d865d06e23cf41138f9e80c70144031425d85a201ac39388e483772aa40dd41f583ea0242126c565140d092e7da85cb14f1085e10b89ab20d6245210bc0110c12085c4b3824b170d085e1b8906b15be240410b893280831b4c38f9083008101ce16880728497084416889e513e6247c4f68c2d1d3908de16685be8463156c451899083bb17c427c860f05b2178c0ee838f040a08c45b841dd871e07742f884f90c1e0b642f1843f02061e1438f80510c262fe41028231171e15d41dc8011094a0ed4272846522363d42118c1f9049507962728613094a00445098fb31a8e009c46741dd8c263f9407792bf092617c427c860f05b2178c153838e838b040c88a8784837b07cc4a841b3851a46c424388f08017002c84041ad801619220d5c00b1579069e0058270832f002c32641858016216a0b5c00b23b5057600586528233002c36740f7801619fa07ac00b0ced03360058710816f002c32740a9816e087a051c5f120e502762518028812f13844e140918b421dea046d24d01d22fba043c2271d9500c617586310dae1d3c0184085925a225c0748af8810708442b5895f03e629ba040c25d04c238b203fcca30122097c718401980161a3c6608f831ff63f740278e491dfa34c400c8f1319f23c1c21c807f0cde1ab40408f0f024204cc6c98b391c022ea4065848b017e1dbc5ab81bd0d9e3b4412c836d05160b32040c39508c20fbc1ee40198d1e3f747c1801b003e013c0408019163e3dca040cd311dfa33040ae8ba902c604cc08c81a71b9e3c3c6c9815b06b6129c7858f8b1e0e0fbc2428b2480333e0c00f80191f163c1a00ccf83009e34c47ee8efd006e006c00c801d0d1e33041ca80811c0202fc0418dcf035a056c1ad84a71e1610cc4d1840e8107002c3478cc11f06007400c8fdd1dfa013c69880811c0202fc1ca8ffb1c9200dc06680831e1e04846c990c7012e0bb4335819722e63bcc8a880088107118440a408182663c3c7fc88cc80ff1c1c7fa8ad71e1e04842508d9280ab2fa46198537188100d678985351e0900ce8bd8e73044100c62b28ec08017002c3c282b08017002c0f38033013e0612005c031001600cc3698185011a0db40b5807f0d82039c131403180161b4c66580308017002c1184033801600cc040803501ee08dc02a408183ce00cc00580f700ab05ac68f901f02d500d600586d302d61f5479e82e504da1f5a019c00b02d61f7c0ea8873006621dc2fc826b0c2e157c139403382d61f7c0ea920f10e500c60b580f104c5002e005808d06da01b2005c1ab038a002c01883cb03fd00c60e286d3011a002c0f382eb01ca0b942e581ab0d9202040428c4714ea00c48ca87da80631cdc3648083010e020404284b70c62133c13487b48017071426c8185035617cc369800b079a08d45de80330832)) (q (ReplayFast.packedGroup 6 0x33c57d8a9b01ae2ba206dc0230c6e0a2401286350be22c6c579813f152604cc57280d783124a9a067c025026e033a069cffb0049033e0958ab4804b4adc01287cf1509009606780250c6a174c8368110819f033c00087cf01b5033e01286350ba6028a012c6350be217bc2f985d3019e000406987cf01ae036c1da841f0856130c7f28b31166e2a6c21c83f90736009441e91d103aa040c3b887850cd61d2c37a91cd0821036e2e683fd07ee2c9a06bc7cf01a6000431a85f10be6174c1f38f8b0752130c95b8b2b107a0eec88d40d5a56e2bea069c5ef0be61f3c7f28b3a819f17bc2f987cf1fca2a12053c0010be606bc94d4061833e1e42011c5bb00c200042f885ef004615f42ac8a891fba3e0c596801f07da2ccc1f788671679008e2de80610be217442f78edf20da165467c8a89061a008c0ff890514e501862f985ef0002033c1f385bd014e129403040cf800217bc2f985bd019e2ccc1fb84a51679033e2de85f10bde15642dd8ede814f10041fe8b2c80c32cac1ff8b3c804b17c42f7811280030094030832b0002287487b802480c300940308aa313c2018401280a7136605842f680531d3e0042053c061004a035c50d859d02b2287a030c0011439014e12f86328003009405380db04b217fc029836d069a000427b85a700c22b144b680d7143625c42ce87a10e2e1e543208fdb0956195c0cf82cb0b120742030c001014e035c1268a1a8003000450f405380a60184000899a80a7009400b8a1b019e15943ab8053014e38d427781bc819f009400b8a1b0bd2018400080a70e8e16744cd406180a60004297802513660b4403086df0eae441c4f38a7d01a9018602989b3004a1b4c7c680d480a717fc00080db014e009400b8a1b12e213c42b2805300c2266c2ce9185020e3f6a030c025002e286c5038a1e80a700042d38a1e8003009406d8001002e40e477c4001804a005c50d8565019e01840f380db04b217bc8728349049e3dec00684d9117e19d44ae805300d61fd41018b7318ee03a402b82b70d6a2c5400040cf813e036a030c025002e286c1b681e701ba034c03682111a1a3edc478828d236206cc0b682b9058216a4067806081bb0d2406d40d39366009400b8a1b09e217fc06d85ef1ef62344012801703ce19d401285ef16b23ec450b806b004a005c4b8836d088601b407482eb0da2195c167910311f60da40ad400b83e617fc478821105a20d5c00591b11a1a06cc53b85ab0b52034c0c2400b86ae0b442ff84f10bd2459c7db87a70f521eb40fb81ed0a221b4c3bb86e10eb21bcc29c91a1019e0bec1b9839d0912063c00540db81ae286c06d88f7014e05ba06dc025002e029c50d856504de249a06bc0170049029e05384cb004a17bc872907d0696003449240a7814e25bc0128017143622143a986db1d3a0b3c36686f309963b6c83e834b01ae036c45f821504ae0d4c10485e481b7132c0128edb01f6133c00689de81af269407d88b0814f009405380d5802e286a053c4cb0c6200941328de71db62572012c96f014e286c6658a21004a0c340538a1b01aa004406d855b0f763d2c07280ef16e2059c06b920881b700940538a1b01aa004451080db02061e14369815703c6249c2ad80e51e29036e01280a714360354510830d136617f430b87850da6332c008896f048e156a06aca21004a035405385e701b6040c3c28747143e167c49340db9442009450d830d199626cc2fe8a710c2e1e1436980db0b3e25d44cd40db91ee242479e91a11a8a248206bc1e704c503560538a1b004a0082053c0251442179c74781030f0e029c3ba859d143d029e51081d5124e28840128e8f02061e141868a130bf6029c962899a814f081c3a581bf001a2c42012c0251436288407880251442029c06a89271442040c16c8349001a284c0138a1681ab288450d92c512dd030e1b380ba81630d2c19f833d029e1fc2053c1d514350096510802502061e1436980a702ae07bc1758ccb001a234451081030f0a1e3c37987370716285c58889e10d6e284c7d9815f06ed029e0ab89270086009427d8a2102061e14369852903ce0b9416782eb01ca332c0808349001a3f940f24025804a01bc4934025804a28844d985fd0abe185c3c286d312ea055a012ca21004a26cc0ab807f89f614a40f38fe5115d00964d984fb220a079c0128b070abe4acc6cc895c804b44140f389b3241e2c1c2af92b3004a25ca03ec24f038101be0aa817b0041006609b801880b335040978f0680ab328c03f825b195901162fe85f920f6162c45d89b5093604f2020c98d00b100d615d829707e9009662b90311619005e00b800d09c9005e012802900820474553857b22823eb4053832d0c4e175c63e90cd0a4e25ec6308789002e0b2413c81e7001a202c1f69295092600240378bb1006a291c456825d11750106012857b1f5a029c19686270bae31f4866852718c21e248c8801700fa0b246e48138805b052c02a40258af63654053857b01c6005c8f88c0110164a541f5802d214a08dc150804100fa47fc0f1800d068a3e1c527864b01ae433402284e9004a2ec44d781650185009600b80a70af6202c8529295004a0fac42681b08083003450e8fb31099009600b80a70af6202c85280250946124c1f591f1180201f494a8c1d008200347d940418022305461283b50376) (ReplayFast.packedGroup 6 0x124c09485b70c46047425184030816004467e8e4b1ace01e421d80cb0852107c06d8e430736030407583db09120134418800481d704648b5818b1b7a0d1c0b881c681830a4c14e823c810307cc0008fdd016e0f9c001813d0a1a03dc0a0850d03e600042b880b7076a089438580031fba0f9c09e80f70d6a049c08d832b0c3e02042de8fdd00020f9c5e38029076a10a420f842b01b603ac710873107ee27bc15c80c0810302dc001832b03e600047ee83e7027a046c093850d0ae20ed4112870b01ee1ad414584290102107c21580db01820fdc2de8e20818309042028b6516fe2f3c5a48485019610cc060811922d6066c5cd8333179502061458fdd07ce2e3400082090a8e0aa4157823f047a01dc03c83f71cc235ac727819b083e10ac72c8c89086e02043c840f780523914195861f01ee3e1c214834b20f903de7ee85bd104603ae11180eb043a0e9400e8e9f07a5000e00181f31bb600047ee8bab07ce377c1fb8de10246356c05b850d0b7a37642db8de5052610ec2be81490a9601e42978571094a11b40a180f7059e052c6ee4003816e14342db85bd0afa14bc1f380010ae20ed4112878502761c2c35a81f31fba0514201840b00f2000c09a811d094a392c7188bf51ace11b421d82930a96150c0a180fb059e38f40a5c813152206aa001c0031f024744732414587ce3f74000814507ee390409384931fca44647c091d11cb90516249823f179208240938fe50402421a09ecbab1bb6377c31183f71bc102de0f980010ae239240a28e67016e04d46f140b783e600042b881451cce3f745ea807700ca39241f38e5f0002107c2158e63191e0e6c09781231a0235b441780cb0f26431c3378815016e123416884f5027905167ee80010ae207cc1f392788287150c2a580de82830af45e4413f9df63bdc2568dca827b0eec24a844111862b3a09dc103008904563cc88708047008c0c1411380460452086c0230f95041e011850a820b008c0ca4101804618f207dc023251503de011928881e7008c56840d980460362076c0231f2103ae011869c81c7008c13f40e18046076206fc0230bc5036e011863a81af37b496280ac813b25a41f5404581aa000404e8ccb008a035c27c80db035e0c3430d878b0eb605e447388e509de22da06ec4d50015035e06a804500420274665800101ae14ac0f381af061a17dc06f40d7800202740d78045061a17dc30a83b5001a035a06dc0210111035e3c2871f035e0372022c0d500de035406b857501b608d404e8ccb03ce00040d7855f008a037e30a87850da6022479e8179116d0376005820d00d5036e06a8da301af0354853841f22dd027606a80db01ae15d404e84fb220a3f7c1f6852503ce17dc2af8613199600044448ffb0c2203746d9827d092610fc30a87850da61cdc06f903d1322103407080891e7a22da070c00b099e12c425b8b5f028a0bac51e8163026a32ea06fc5b724b1037601190cd1fbe13ec95f91d9032a40ec2378ceb24b1036e06a809d01ae15d43098ccb0796156c3d889911a4603cc30883c881af008c06a9231013a332c2919191219a086406b85dd0bae06542ad40d7960e035204ec09d01ab03c4050c0a113f202844e5806d14ba43bc12f878e804b00944e540a18002055c6cc80a5035e0282052c0231ee9028605089cb11c6217405240d385a20d5c36a40cf80463dea053c0231ee502361a582d91ffa0cf49278253029e02ea005c0231ee6002a042c1f509e22a740b48a6880ff0eec000405380464392005c157010a005c529808500163e3c6ca80110abe000403583bb04762382005c0850bda01fc02986d10db61b74005863307c600441688f9f094608447d78a548017014c36986ed0da21b747b3807f0b3a272416883570c062d3c6bd82fb1f3e0dcc1b8926f087a067414e80c700d2002c2d6405380a616847c688b5121e07cc01182eb01d2439426c89ba80a701fc0298f8d07c5014e2f68053139101fe03f89f4810b01fc4fa815711c22964042830d011a05e4000408d94ae055c04788d314a5021652c80010bee021430c8499148502160ab88e114b2029c04284fb220a079c28680010f0a1e0c3c786d30e521bcc79e82e5020227242e485cb127a290c0468499126a3f2c31f906a810b0004529808503aa15b4081893d0f0a1e3c3a586f3049e0b641a4877d1aea0d0c6fb893714aa3d940f384f1054a09f2053c06b187a290a047c021011e0f2c118409d8086076a046ca5503ba294a03fc2db011a296403f808581ce294a03fc07f011a296203fc15702aa01fc18689c905a24acc231808480ff05540468d99000206bc87787850e3e01fc2af809d05a24acc042c1ef0109027645a8ab1137501fe00081af214e01fc1da88b5151a26ea046c09d002200040b088e1139201ac0468a42804b0bb407389f905da0054012855f0c26156417689e8804b00941ab82ed002a17f430b8f6b0f461e0c3c786dd0de60dc4149843d06ae15fc8e18193018e16b4034c6e90e8603dc0b5806905ed0096176802501ce17f430b878f0de61e0c36e878b0eb60d5c7b585a90f4621bc47191c306e206e40d38ff50422441c17b85c905ae0edc29e40258ace0002011c0d3019e124c06a8637004a008c34780d30512029c067c0251ff6009401186350be218dc3478f830512013c06d81370262))) (q (q (ReplayFast.packedGroup 6 0x176316812b0ad63fec02e82111d5e0fbc74d405da4fe26e46808e5708c2399a01dc3db0001006e0098043004a23bc13d800f002e00047fd83db151e15ac93f8e5e802700940218019007618942ed8013001e3e0c00d805d001a16fc8f880bd0c9501768ab85be807709ec09b8f831aa600ea021cfaf026e43da00cc0010026003c0128075003215c40ab8943018a27ea00cc0171402274c1ab8042802700947ee8029026e00047c18ffb21ee007413d82210032002459f822b07e23902007c05d001e0bd409b8028801f0d2402e80251fba003c09b8ffb0d1e43dc144827b252a16ec00684e5002626bc00080191e0a0fc477d400f80a60d2402e80251fba005c03a8faf0c4a18b413d92950bb2176c2eb812b08f2033c006810d085a09a41ef80011ff60eb4143811f10da003c05089af19c204240ab400f948e020c4268383107a0cec2b180fd001d028642683db05fe3cd46bb84830a663d0a02ec5bd00b9020e45988a70106236a012cd95004a3e0a02ecffb0d1e2a1a012c60d0af20cac3148121039a017457b802480bb0cac30686290242007410f82d90641010e4e98949140201cc4cf40419b12033c00680c30692010400f8259016e02bc021802112f6422c86d92bf02f6429c73a82ed1bee042c27684271fca1294050805c816f0004006800b018602dc0288db1015a158c27880d100d6027c0f3851b0ea21c9406581e081a30eec03540b78afe02da061c0410676093c0288fa3001a02240058d89004201ac22180010186032e00a8156818702bc1dd8acd0ae202ba05bc00d011201440108d89015e365c2ce87751f561c840ab806b002a0eec5d7404784ea080c02d80b68083069400f80cf038d007e058834d02aa007c0658041158616c406d8421008e4a142be80c2808f0d340aa82cb00822b0c14281e71c560044057903900a222ac2ce90470386357c91e855f008d01061a6842d01b5007e715834d05960554020801f08562a82065ce2b094902c67fd8260802b005494e40af802a297a056c01514c5028600a91d0811b00547b84089802a3d8a03dc015149501b600a88e880c700544a34051802a2992022c563000100f61e3803c804f112c005402585b2037a00ac0a7004a014402180010ae600540128219203e1e1438f81af0022429c1da84fb00c601aa012c045004a0d7400a4025802a009402888fb06a60d2416c824f02061e3c37987831ece01ec0138a4d09521f942d28b6d16e60adc1b889f1015e099c06d402580f60092031cd4908ca002c21f838680a30144044405f91b603a4515405180a201ec4a0805103fe184c013857d0ab201ec0f7800d107a13947344051802a017c0f7804502061e1436982eb01ca0b6427d92bf004e0034005800100a244141e58db3221615442ec8ffd239d0146028817903de004403181af0206028446c405f816200542bf8001203e1e143c187371ece1ca402f83cb1112032a02fc613124601ac5588898804f017c01380d480bf0b6400a85010c1e037c08187850e6e009c03d806d2012017c0058501061e10fc942840d09620234056406d802a140430780df087e040c3c28737004e01ec00885af250a2c84206800b107a12c202fc02700f620f2013c0150a023b642ba8db100be1df481d4015808a009c665821b01ae034401380e70042005408187850e3e0034000800b0936340c69d80e900d9039e01380d7011e01aa06bcccb004d03460138ccb002a0714013808f0021030e4b0800080cb01940d64027861a029c01380c30f6e21c400680d68187009c00080d50186003400540c38206133c077830d00f621c445280a18f063d9c3c28737018613847ae85831b89009e053807b01420c3416c834900f6407c522800d001602b401340b180a2011203dc61301e2040c3c2871f000202c4006807a8163362405840cd87da41b4942407b80163bfc03d40c98986002a061c7830e523d9c3c287371b8a1384064829f1fa102c605880c30afe00340ea800101ce040c3c187291ece1e1439b80510197264c005829b1fa20e7c14f87dd127203262238a9f1f96075c7ae40c38162003407381030f0a14342f381d5132625143a340b1816203241a580f103aa004408182d9106e002c013892a81630d2c07c84db030e03c410982d909ca06d406180b08193029c073845703aa004408187850e3e1b4c028861302ae01ec08a88988183005c52d40b7850a0cec0bf409983e6055a045c495000102060708202809b47ec00540058bda1e52001c003000215c41da82250d6a02dc7ee81f301020014060804c8103063c0408d66800b07cc28680010ae20ed47ee8bc907ce39041fb8e45000a10ac642807900ee34e400180b70116359c3c9924919fa1e44238867308660e8c721408b83e63f745e483e71c820fdc72280791a72045c67e882f0cd6033421d804d8b6e392a002c1f300023f745e483e71c820fdc722807900ee34e4001857107b20f5c0028d67022e33f40268081832606440c68e471c7a36f40459141062a31d45fa404d81ea19b4417842b190900167ee83e71a7207cc72083b5031e122c246848901ea391c389866d000a032416a80cb01a2073c9248cfd1b7a104404c84710f1205cc14a8cbe800b17a40ae819705a213d46ab400387ce00042b883b5044a1c2c35a80b703e63f74001813d0102) (ReplayFast.packedGroup 6 0x16c407391871ff6044c2de867503fe007c09c802f01c20204026831b1a2a024c001404d843e45ec04980fa805f002457b91751081007e00481cd01ce041402d88408013023c017801900f6048408e811700360fac004801f00c6013405e40638032124c5b5804f013e08a411680710b7a03e200fc08f005e006403d80092282047408b812100360fac0058719003e05fc05e8d2f00de032200fc4230856007a017c0a70032006c0058011011e018c064806b0032124c0ab82d1013200ba064c0110032124c03580c102ae02bc0174063811e039403180bd801201ac0ab80e924e502964ad80e91175018e111822101f600745dd402f93964014522402b81a2301200cc0ef013a00bc00683eb005602942ec8429083e0444064801909c2303c05e8f048033003401783eb005610a405285d90856039c005801900a607fa00cc05f17ea45ec00c81fb00aa018c1ab890c805f003401780ef8b7a03ba017c0a501ce02743d9885f10a500ae0158c0901423bd2015c083017a301a012c02f0056007462782550b2d000e001879a800b009400241139b2a0012009c0130009043e0018236821b0564002410b9d860012084c0030299040e0018c0081ff16e400240fd8006455a07dc0031f0d03e6608800481ef000c35240f3800626b2078c003028d03be316800481db0cac00240eb8c4a0012073c60d0009037e305800481b7000c4fd40d98006280a06bc003119103360018a048197000c41340c58006231a061c00313f102ee0018966816f000c4fe40b18006232a056c003135102a63118004814b18a400240858006247202dc00503a6016c42f80a90c1a0362038c5252109017e00189ee8053399c5ea80bd1cbd006e2518004802f13647c28ae6801f15940424003800a0cb40028017000a000c04780a502ae00a42498d99003601c45df800f076a3e145128e410f1233f402f803b11d61cbc51d400f800a006c047800f0135006e0478d99014a07fc33a90850b6202c43fa83ed015a013a001c08f02ae36640f9801b000607fc842834d01620b2c60389b11d9208b4004400382ae07cc00d80031c7d006e002808f005201fc00d80b7026604b434781211bb633f46428aeb1acd02de1da809b87d6026a038c08f0301006e0ff9187072201c40e1801b01d902be03f8238815b055c6cc80ab815601aa02fc1571b32017a04fcb6b1a5a02dc698401b803602ea04ec00f0009026e7208e3f00022f2204cc07f18c9023e87b8004811b030c002401f803e04fa03dc223044202e4017810e80df0844657406d8c7e3b3a031cc051de202f40508eef1f0a3bb2028c579000901066028e3d04663b1a00fcc0b000201b200ac0051cba399405e800f17a500367d780048017005c002c01f000a026400a83cb0016332c04740058132005400283cb00c6167c02884fb046a483c38c808d015a15447fd809f013200541e58041241e086404e84d91e0a3cc4618832f0142026c2db80db025e048c92c83310416442a002c0a7001a026400a83cb241e023c04680ad046a17fc0f381570f1a001407287291b66124c037807a8133029c062801f001a02bc0ab81f500c501be01d88048087009c02140419b320052010c5eb0882180432b4015814e01ac0ab800d004200547f2824a807b08443214021804202bc2d08063003f007c0204021804201442cf803d003e018a01ec02100a2167c02080628017002c27d80dd0a5610c405388f2804312947f28021007a033404c806f01960e3c42240cb815a027e01d807a8133002c8b7800b240501be04687191e8101b67828dcd095a3c02027c0cb1a5501066c4806b014e0084057804100a216740368099174e055a020c04120c60d2412788fb21b20d042f085db05c2013c04f806f034206a45be80f3196501be78690630e89013e3be80ad008217fc86c82e11e1a16940ab87c720c6027c07285db059e17840f3810505d2013c368808d22690086037804111f6008206ac2d10c0629da068ceed00023bba01ecfdf0079032e5b580011a59010e02180c88133026405740c5810e02ba061c0170112021c52d40c18112021c4e940bf86fa02f4411400187e6000205ec3f7000101de03b800080f301e400040b787f20002050c3fd000102262b58000810f15c4000408387de000202ec4a708a9002e20c800a809f106c005404389a6002a01bc5ed0ed5006600c8aaa803718e41554019855e044a006c00d0111003e7ee8025008609ec00c85b70b7a3e0c7fd801d009e006c6d98fdd004a003c021827b003216dc2de8ffb1f06007400d8221006e1a3c000801700ba021c0418b0b023e04c40508c11170637ec7708e77196a36340e5927f017e0f641eb820f031e03fc0cb40a1805201ac05082bb15920eec50040a1929226541dd8e548107020c000408787b6021c0418cbc810f0f6c415927f1c6d020e24a806a80bb3f74012800f008609ec00c85b70b7a3fec7c1801d0036005c0148a4713de29144e18de71271006e11080010abe005c03a84930c46128c004801b148e2f941088227137227141dd8ec88037002400d8be507b6021a00dc0c1002201ac63883bb0521006602180190086009400988ef0b76006c09b8ffb2501006e0218025002623bc2dd827b001e3f7400b86250c5a17640958479003600042b5805d1ff63b9475182271cbd)) (q (ReplayFast.packedGroup 6 0x5a006c01d001e0044035815701d21344000800d1396493436c872508ce1104522400d8926003452d40118032006c0078011000201ac0ab801d00260024052401b801e01ac00c810d02ae003c03f8011010e08ec503801d001222f200cc00f02ae17b403580c303e6006408680a700fe021c12880b10b3a14743a681248007007400140198186029c007800100d6035c268800f00d601fc000815701ae021c11d40018032033c005800f0042055c00f806b0036031426880e9249a1b5c36c875b0e4a003c03580010422181c04480228043007c00d8020803f002c00e81570036000400f89ca804714ec29f85c708ce020c23440198036002c01180850112006400e89128047003c053801d0036002c0358157011217fc0008023057602b4062821112ea4a4426880e90dae1b642e3875b0e4a072423380830a7d008e044801d0016006c0ab80231e0602b2011c1570036007400081ef00163edc4e5402180160074056401f85a20d5c01e401b801e01ac00e8157003e03a400d80a7116d007e0ab801303e600c200dc157008a01fc00082250eae29f200cc00104220d5c6bd86430f52172453640178c060a341688fb71e7a34348d880d3032610f414986d11f56031c033801501ea1dd42d185810cae00842228118802b003c0084013810e02ba007c00f002a037c0094015802a005c00d902d210d005e007800b07d61364029801b011a2efc0ff8028802b003c2ec8013803603aa007c01909b2002c0068053002e004c013800f08e9004e0ff8019001a00742af8719177e00542708caf00be025c01a8938801f028c20f8042801307cc0048fb6800f001c2d2800f001a042c249801b003e004c008805f00d601fc22090830e4a008c4cd80871061008e01b84f3016d007e00780070b4a030c009c15706ae014406f82d10b7e0adc1b886ef0dc23e7c10485570aaa0402007c00114b6003c2d28001000e004c2ce801f0196008c066401f803e001a009c013003f00240ab40138bd2000405d8f8d0db618cc2658052801f000400380db00020d5c00489010b420fd40f88ce90dda1bac121874b1ece003c4cd8a0d010e1462007c087097900261ab800105a23e340f9828d0da2034c686843d0dba064c14980c71f3e01a411788130b59001e4e58001139a000e0ab800d0036042c00881f3010e38d44e740018016169c0018001003a00242af85a90b5614bc00380f313aa266c00789c100fe004c61a400f89b2266c4ea8053122e003c10a801f1539001e00e85a5004a1694297801d00020024003803300ea00642de80be804b07fc8c38022801314bc1f58008802703a405388bc8013002c009801d0006169c004801303ce0074001927f0b4a00ba009c0130a5e169c0018001003a3fec42f8019001607fc01289d500563624038402b97be01fc4e084d91ba6038c21840258016461c0ff85a50045004e00e80030b4e02742978013179a3d7c11082230076077c05c81eb138d007e1ac806480272f1429b8bcc8003007400580030a5e0304000400991262752000c52f07d6002c00180010036136407580530bb207fc93f8477205a00a2000c5a50a5e4a4c1f58003014e01ac000842900a60022000c5a50a5e0fac009800b003e00b4000807f01420ab402c91648003169400080130059007e79985371d3500262d285bf021e03f415191bb037618fc426400382ae000c00482110055002600188f1003e006400182d1087e002403584d908ee11d407283b523a62c7200fc211000600ac00182d10bfe007c035805f00fe0114278808b088223143188516803f000c02284f105a217b42ff852f00be00ec29e87570eba1ddc32e82fd08fe0fac00d8f428013110402f40038b4e169400182590012002c06c801f05da14bc0ff80f70422022404a401f84b20b44176852f0abe00640ff80f705ca084436b86b9047e462c03a82b7004a091411080be8013000c1ab807280070b4417685a70b5216ac29785a5042200e41ab828d220e05b406a86df0dc203940db81930da61bbc79e837103ce07a415b82c10466002c00485a500060d242df8281013a092400f80f117b9002615b894b0fc203d435e8697013a41a4012822117ba2f5c19d80088073002c0614023a1ba0d24127802f0bba177c2eb8bf3004500be05a8f0d21ba093c08185df009500ae16883570bfe0be44af86de800702cc001401f8212000a00ec0ed000500660548002801300fc1198298800b07cc4714003811e002c002800900320fac69c81130006006c2db85bd003a10a43e984dd0856007c5fa803922f6087c8e48d3500aa0a2c020802b00f201dc0178c8500c2391a017c23300d900ae31f8c0e803f00248dd802e803b002400280030136044c2de83eb003a007c0158c0f23764894017c9771f8a03fa015c003000a002408985b70b7a026c01c801d17ea0fac00f8c09041218fc01581571fe2122c4a6401f800208cc765401d980e08cc7644005800a0022001c00b005e006400d8009210a07fc2d883ed1ff6044c0018117023a16f4027804d003a0b641a48c53003a007c023404d8032002407381ff003602047be80478156265a017c0190036143433a85b1005e01740ff80dd00a500be28680090b62039c08985bd03fe020402b80e705b22d8c083401f83fe002407383510126011c44840038012) (ReplayFast.packedGroup 2 0x16000400e815713960b4400c8007000900060008019000600240ab4001803a055c00c80070002272c168800597e23edc1139244800300740028157003207cc0438009002a055c00080911c6a245403e89d8800b003c0ab80190bda0044035800d003a22e40038049000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30235 : (runProg 6 (evenMask 217) (s30235,get4 s30235 0) p30235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30235 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4290 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),Z5638,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1838,Z6837,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7451 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4667 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u118 118),Z6006,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2194,Z6947,Z2194,Z2194⟩,⟨Z3412,(R Z7590 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z514 u12 12),(R Z5203 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1369,(R Z6409 u28 28),Z1369,Z1369⟩,⟨(R u121 Z2544 121),Z7093,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,(R Z7748 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z700,(R Z5377 u90 90),Z700,Z700⟩,⟨Z1643,Z6751,Z1643,Z1643⟩,⟨Z2720,Z7226,Z2720,Z2720⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4434 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5691 u48 48) u100 100) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6855,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3107,Z7497,Z3107,Z3107⟩⟩,⟨⟨(R u102 Z293 102),(R Z4937 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1158 71),Z6098,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6970,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3451,Z7615,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z581 76),(R Z5248 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1391,Z6570,Z1391,Z1391⟩,⟨Z2589,Z7120,Z2589,Z2589⟩,⟨Z3710,Z7781,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z733 71),(R Z5404 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z6769 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2790 62),Z7276,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4554 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5784,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2086 57),Z6883,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7524 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4981,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1199 20),Z6190,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2336,(R Z6999 u28 28),Z2336,Z2336⟩,⟨Z3522,Z7665,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5292 u48 48) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6713,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2642,Z7156,Z2642,Z2642⟩,⟨Z3752,Z7827,Z3752,Z3752⟩⟩,⟨⟨(R u76 Z785 76),Z5469,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1736,Z6791,Z1736,Z1736⟩,⟨(R u57 Z2939 57),Z7314,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z87,(R (R Z4623 u48 48) u112 112),Z87,Z87⟩,⟨Z1088,(R (R Z5843 u48 48) u112 112),Z1088,Z1088⟩,⟨Z2151,Z6900,Z2151,Z2151⟩,⟨Z3351,Z7551,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5029 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6294,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u63 Z2413 63),Z7050,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3575,Z7714,Z3575,Z3575⟩⟩,⟨⟨Z654,(R (R Z5343 u90 90) u107 107),Z654,Z654⟩,⟨(R u93 Z1582 93),Z6732,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2668,Z7202,Z2668,Z2668⟩,Z3803⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z6811,Z1789,Z1789⟩,⟨(R u121 Z2963 121),Z7407,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4306 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z5664 u100 100),Z917,Z917⟩,⟨(R Z1843 u40 40),(R Z6841 u28 28),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z3034 57),Z7473,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4696,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u118 118),Z6022,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2204,Z6952,Z2204,Z2204⟩,⟨Z3422,(R Z7595 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z520 76),(R Z5210 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1375,Z6434,Z1375,Z1375⟩,⟨(R u121 Z2551 121),Z7099,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,(R Z7753 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z704,(R (R Z5384 u90 90) u107 107),Z704,Z704⟩,⟨(R Z1654 u128 128),Z6755,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2741 u61 61),Z7240,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6861,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3120 u128 128),(R Z7502 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z6118,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2296,Z6979,Z2296,Z2296⟩,⟨Z3469,Z7620,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z585 76),(R Z5254 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1427,Z6606,Z1427,Z1427⟩,⟨(R Z2608 u118 118),Z7127,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3716,Z7794,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z742 71),Z5437,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z6776,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2842 63),Z7290,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4564 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1051 93),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2105,Z6887,Z2105,Z2105⟩,⟨Z3318,(R Z7529 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z387,Z4986,Z387,Z387⟩,⟨(R u120 Z1217 120),Z6206,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2346 u125 125),Z7012,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3528,(R Z7689 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z621,Z5298,Z621,Z621⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6717,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2647,Z7168,Z2647,Z2647⟩,⟨Z3775,Z7831,Z3775,Z3775⟩⟩,⟨⟨Z811,(R (R Z5481 u48 48) u112 112),Z811,Z811⟩,⟨Z1746,(R Z6796 u28 28),Z1746,Z1746⟩,⟨(R u57 Z2946 57),Z7345,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4635,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),Z5858,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2161,Z6920,Z2161,Z2161⟩,⟨Z3359,Z7564,Z3359,Z3359⟩⟩,⟨⟨Z459,(R (R Z5040 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1312 u28 28),Z6334,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z7060,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3613,Z7728,Z3613,Z3613⟩⟩,⟨⟨Z667,(R (R Z5353 u90 90) u100 100),Z667,Z667⟩,⟨(R u93 Z1591 93),Z6737,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u20 Z2675 20),Z7206,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3809⟩,⟨⟨(R u20 Z866 20),(R Z5608 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6816,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z926 20),(R Z5670 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1894 u38 38),(R Z6846 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7486,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z247,(R Z4921 u90 90),Z247,Z247⟩,⟨(R u7 Z1137 7),Z6046,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,Z6958,Z2213,Z2213⟩,⟨Z3428,Z7603,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5215 u48 48) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1379,Z6486,Z1379,Z1379⟩,⟨Z2573,Z7105,Z2573,Z2573⟩,⟨Z3661,(R Z7765 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),(R Z5391 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),Z6760,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2757,(R Z7254 u28 28),Z2757,Z2757⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z980 20),(R (R Z5761 u48 48) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6866,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 Z3191 62),(R Z7512 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4954 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z6138,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2316 u61 61),Z6984,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3500,Z7629,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z589 76),Z5271,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1475 93),Z6638,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2619,(R Z7135 u28 28),Z2619,Z2619⟩,⟨Z3729,Z7800,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5445 u100 100) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z6782,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2855 120),(R Z7297 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1060 93),(R Z5807 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2126 121),(R Z6891 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z7533,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z6230,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2367 62),Z7025,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3563,(R Z7695 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5315 u90 90) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1546 126),(R Z6721 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2658,Z7174,Z2658,Z2658⟩,⟨Z3782,Z7849,Z3782,Z3782⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5492 u48 48) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1758,Z6802,Z1758,Z1758⟩,⟨(R u121 Z2951 121),Z7367,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4104⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4650 u48 48) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5970,Z1105,Z1105⟩,⟨Z2177,Z6928,Z2177,Z2177⟩,⟨Z3376,(R Z7578 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z467 76),Z5052,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1355,Z6358,Z1355,Z1355⟩,⟨(R u57 Z2509 57),Z7069,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,(R Z7737 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z681,(R (R Z5357 u90 90) u100 100),Z681,Z681⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6742,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2682 20),Z7216,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3825⟩,⟨⟨(R u20 Z877 20),(R Z5619 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1821,Z6822,Z1821,Z1821⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7425,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4344 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5685 u100 100),Z958,Z958⟩,⟨(R u102 Z1905 102),Z6850,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7490,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4930 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1145 7),Z6074,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z6964,Z2250,Z2250⟩,⟨Z3445,Z7608,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z577 76),(R Z5235 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1386,(R Z6546 u28 28),Z1386,Z1386⟩,⟨Z2582,Z7112,Z2582,Z2582⟩,⟨Z3668,Z7769,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),Z6764,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7265,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4494 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),(R (R Z5772 u48 48) u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1995 7),Z6878,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),Z7518,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4960,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1187 20),Z6162,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2321 u61 61),Z6990,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3512,(R Z7650 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1481 93),Z6666,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2634,Z7150,Z2634,Z2634⟩,⟨Z3737,Z7812,Z3737,Z3737⟩⟩,⟨⟨Z761,(R Z5464 u107 107),Z761,Z761⟩,⟨Z1715,Z6786,Z1715,Z1715⟩,⟨(R u120 Z2911 120),Z7307,(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4599 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R Z5821 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2140,Z6895,Z2140,Z2140⟩,⟨Z3333,Z7546,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6254 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7035,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3569,Z7706,Z3569,Z3569⟩⟩,⟨⟨(R u93 Z644 93),(R Z5321 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u63 Z1563 63),Z6728,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2663,Z7185,Z2663,Z2663⟩,Z3787⟩,⟨⟨(R u65 Z847 65),Z5499,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,Z6807,Z1770,Z1770⟩,⟨(R u121 Z2956 121),Z7400,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4656 u48 48) u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1113,(R Z5990 u28 28),Z1113,Z1113⟩,⟨Z2186,Z6939,Z2186,Z2186⟩,⟨Z3385,Z7585,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z479 76),(R Z5198 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1363 u28 28),Z6378,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2535 121),Z7078,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7744 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z692,(R (R Z5373 u90 90) u107 107),Z692,Z692⟩,⟨Z1635,Z6747,Z1635,Z1635⟩,⟨(R u120 Z2697 120),Z7221,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3837⟩,⟨⟨Z897,(R (R Z5632 u48 48) u112 112),Z897,Z897⟩,⟨Z1828,Z6831,Z1828,Z1828⟩,⟨(R u57 Z3020 57),Z7437,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4285 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4291 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5639,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1839 u40 40),Z6838,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7466,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4668 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),Z6013,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2196,Z6948,Z2196,Z2196⟩,⟨Z3413,(R Z7591 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z515 u12 12),(R Z5204 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1372,(R Z6410 u28 28),Z1372,Z1372⟩,⟨(R u121 Z2547 121),Z7095,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7750 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z701,(R Z5378 u90 90),Z701,Z701⟩,⟨Z1644,Z6752,Z1644,Z1644⟩,⟨Z2722,Z7229,Z2722,Z2722⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4442 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z5693 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6856,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3117,Z7498,Z3117,Z3117⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4940 u90 90) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1161 71),Z6102,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2284 76),(R Z6972 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3452,Z7616,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5249 u100 100) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1392,Z6586,Z1392,Z1392⟩,⟨Z2596,Z7121,Z2596,Z2596⟩,⟨Z3712,Z7785,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z736 71),(R Z5406 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z6770,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7277,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4559,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6884,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7525 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4982 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R Z6194 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2342 u125 125),Z7007,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3524,Z7669,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5293 u48 48) u112 112),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6714,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2643,Z7160,Z2643,Z2643⟩,⟨Z3756,Z7828,Z3756,Z3756⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1737 u38 38),Z6792,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2940 57),(R Z7322 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4091⟩⟩,⟨⟨⟨Z88,Z4626,Z88,Z88⟩,⟨(R Z1097 u30 30),(R (R Z5845 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2154,Z6903,Z2154,Z2154⟩,⟨Z3352,Z7555,Z3352,Z3352⟩⟩,⟨⟨Z436,(R (R Z5036 u48 48) u112 112),Z436,Z436⟩,⟨Z1296,Z6298,Z1296,Z1296⟩,⟨(R Z2423 u48 48),Z7051,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3579,Z7715,Z3579,Z3579⟩⟩,⟨⟨Z657,(R (R (R Z5345 u48 48) u90 90) u112 112),Z657,Z657⟩,⟨Z1584,Z6733,Z1584,Z1584⟩,⟨Z2669,Z7203,Z2669,Z2669⟩,Z3805⟩,⟨⟨(R u65 Z856 65),(R Z5592 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z6812,Z1790,Z1790⟩,⟨(R (R u121 Z2964 121) u125 125),Z7409,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4308 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z918 20),(R (R (R Z5665 u48 48) u100 100) u112 112),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1844 u40 40),(R Z6842 u28 28),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z3046 121),Z7478,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4702,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z6026,Z1129,Z1129⟩,⟨Z2207,Z6953,Z2207,Z2207⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z522 76),Z5212,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1376,Z6442,Z1376,Z1376⟩,⟨Z2556,Z7100,Z2556,Z2556⟩,⟨Z3653,(R Z7757 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z705,(R (R Z5385 u90 90) u107 107),Z705,Z705⟩,⟨(R Z1655 u128 128),Z6756,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2743 u61 61),Z7241,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4474 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z974 20),(R Z5755 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6862,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3121,Z7503,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z315 7),(R Z4946 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z6122,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2306,Z6980,Z2306,Z2306⟩,⟨Z3470,Z7622,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z586 76),(R Z5268 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1430 76),Z6614,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2611 u118 118),(R Z7129 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3719,Z7795,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z745 71),Z5438,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z6779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2843 63),Z7291,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4567,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1054 93),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2115 121),Z6888,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z7530 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),Z4987,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1223 120),Z6218,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2348,Z7014,Z2348,Z2348⟩,⟨Z3531,(R Z7690 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z623 u29 29),Z5299,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6718,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2648,Z7170,Z2648,Z2648⟩,⟨Z3776,Z7832,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5488 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1755 102),Z6797,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2947 57),(R Z7354 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),Z5954,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2162,(R Z6922 u28 28),Z2162,Z2162⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z461 u12 12),Z5042,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6342,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z7061,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3614,Z7730,Z3614,Z3614⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1604 u127 127),(R Z6738 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u20 Z2676 20),Z7208,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3811⟩,⟨⟨(R u20 Z868 20),(R (R Z5610 u48 48) u112 112),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6817,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7415,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4334 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),Z928,Z928⟩,⟨(R Z1895 u38 38),(R Z6847 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3071,Z7487,Z3071,Z3071⟩⟩,⟨⟨Z261,Z4922,Z261,Z261⟩,⟨(R u7 Z1139 7),(R Z6062 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z6960,Z2242,Z2242⟩,⟨Z3430,Z7604,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z574 76),Z5216,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1381,Z6502,Z1381,Z1381⟩,⟨Z2576,Z7106,Z2576,Z2576⟩,⟨Z3663,(R Z7766 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),(R Z5392 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6761,Z1659,Z1659⟩,⟨Z2761,(R Z7255 u28 28),Z2761,Z2761⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4487 u48 48) u100 100) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z982 20),(R (R Z5768 u48 48) u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1990 7),Z6867,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7513,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4957 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z6142,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2318 u61 61),Z6985,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3505,Z7630,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z590 76),Z5272,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u93 Z1476 93),Z6646,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2620,Z7139,Z2620,Z2620⟩,⟨Z3732,Z7801,Z3732,Z3732⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z6783 u28 28),Z1706,Z1706⟩,⟨(R u120 Z2858 120),Z7299,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1064 93),(R (R Z5817 u48 48) u112 112),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2128 121),Z6892,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z7536,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z402 1),(R Z4996 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),Z6234,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2380 126),Z7031,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,(R Z7696 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u93 Z635 93),(R Z5317 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1553,Z6723,Z1553,Z1553⟩,⟨Z2660,Z7179,Z2660,Z2660⟩,⟨Z3783,Z7851,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z840 65),Z5494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u100 100),Z6803,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2952 121),Z7370,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4651 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z5974,Z1107,Z1107⟩,⟨Z2180,Z6932,Z2180,Z2180⟩,⟨Z3378,Z7580,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z470 76),(R Z5193 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,(R Z6362 u28 28),Z1358,Z1358⟩,⟨(R u57 Z2512 57),(R Z7072 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R Z7739 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z683,(R (R Z5358 u90 90) u100 100),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6744,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2686 20),(R Z7217 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3830⟩,⟨⟨(R u20 Z879 20),(R Z5620 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1822,Z6826,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7431,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4347,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R (R Z5687 u48 48) u100 100) u112 112),Z961,Z961⟩,⟨Z1914,Z6852,Z1914,Z1914⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7491 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z290,Z4931,Z290,Z290⟩,⟨(R u7 Z1146 7),Z6086,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,Z6965,Z2256,Z2256⟩,⟨Z3446,Z7610,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5240 u48 48) u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1388,(R Z6554 u28 28),Z1388,Z1388⟩,⟨Z2584,Z7115,Z2584,Z2584⟩,⟨Z3670,Z7774,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6765,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7266,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4498 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z991 20) u28 28),Z5774,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u7 Z1996 7),Z6879,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7520,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4961,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u20 Z1193 20),Z6174,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2330,(R Z6993 u28 28),Z2330,Z2330⟩,⟨Z3515,Z7654,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z594 76),(R Z5279 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1487 93),Z6690,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2635,Z7152,Z2635,Z2635⟩,⟨Z3738,Z7813,Z3738,Z3738⟩⟩,⟨⟨Z772,Z5465,Z772,Z772⟩,⟨Z1726,Z6787,Z1726,Z1726⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7309,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4602 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5838 u48 48) u112 112),Z1077,Z1077⟩,⟨Z2141,Z6897,Z2141,Z2141⟩,⟨Z3337,Z7548,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z5023 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z6262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),Z7036,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,Z7708,Z3570,Z3570⟩⟩,⟨⟨Z647,(R Z5322 u90 90),Z647,Z647⟩,⟨(R Z1574 u29 29),Z6729,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2664,Z7188,Z2664,Z2664⟩,Z3789⟩,⟨⟨(R u65 Z849 65),Z5504,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R Z6808 u28 28),Z1773,Z1773⟩,⟨(R u121 Z2957 121),(R Z7401 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4223⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4658 u48 48) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,Z5998,Z1114,Z1114⟩,⟨Z2187,Z6940,Z2187,Z2187⟩,⟨Z3386,Z7586,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5199 u90 90) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1364 u28 28),Z6386,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2538 121),Z7082,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3637,(R Z7745 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z695,(R Z5374 u90 90),Z695,Z695⟩,⟨Z1637,Z6748,Z1637,Z1637⟩,⟨(R u120 Z2703 120),Z7223,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3839⟩,⟨⟨Z909,(R (R Z5633 u48 48) u112 112),Z909,Z909⟩,⟨Z1832,Z6832,Z1832,Z1832⟩,⟨(R u57 Z3021 57),Z7440,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4286 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4292 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),Z5643,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1841 u40 40),(R Z6839 u28 28),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u57 Z3032 57),Z7471,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4674,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u118 118),Z6014,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2198,(R Z6949 u28 28),Z2198,Z2198⟩,⟨Z3415,(R Z7593 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z518 u12 12),(R Z5206 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1373,Z6418,Z1373,Z1373⟩,⟨(R u121 Z2548 121),Z7096,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7751 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z702,(R (R Z5382 u90 90) u107 107),Z702,Z702⟩,⟨Z1646,Z6753,Z1646,Z1646⟩,⟨Z2735,Z7235,Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4443 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5696 u100 100),Z969,Z969⟩,⟨(R u102 Z1955 102),Z6859,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z3118 u128 128),Z7499,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4942 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z6106,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6973,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3456,Z7617,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z583 76),(R Z5250 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1393,Z6594,Z1393,Z1393⟩,⟨Z2602,Z7122,Z2602,Z2602⟩,⟨Z3713,Z7786,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z739 71),(R Z5431 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z6772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z7287,Z2825,Z2825⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4562 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2093 57),Z6885,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7527 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4984 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,Z6198,Z1210,Z1210⟩,⟨(R Z2344 u125 125),Z7008,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3525,Z7683,Z3525,Z3525⟩⟩,⟨⟨Z599,(R (R Z5294 u48 48) u112 112),Z599,Z599⟩,⟨(R (R u93 Z1499 93) u125 125),Z6715,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2645,Z7161,Z2645,Z2645⟩,⟨Z3757,Z7829,Z3757,Z3757⟩⟩,⟨⟨(R u76 Z796 76),(R Z5475 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1743 102),Z6793,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2941 57),Z7324,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4093 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4627,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5848 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2157,Z6909,Z2157,Z2157⟩,⟨Z3353,Z7561,Z3353,Z3353⟩⟩,⟨⟨Z440,(R (R Z5037 u48 48) u112 112),Z440,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6310 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z7055,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3610,Z7716,Z3610,Z3610⟩⟩,⟨⟨Z663,(R Z5346 u90 90),Z663,Z663⟩,⟨Z1585,Z6734,Z1585,Z1585⟩,⟨(R u20 Z2670 20),Z7204,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3806⟩,⟨⟨Z859,(R Z5593 u100 100),Z859,Z859⟩,⟨Z1791,Z6814,Z1791,Z1791⟩,⟨Z2965,Z7410,Z2965,Z2965⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4322 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z919 20),(R Z5666 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1871,(R Z6844 u28 28),Z1871,Z1871⟩,⟨(R u121 Z3048 121),Z7483,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4704,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z6030,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2209,Z6955,Z2209,Z2209⟩,⟨Z3425,Z7598,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z525 76),(R Z5213 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1377,Z6446,Z1377,Z1377⟩,⟨Z2560,Z7101,Z2560,Z2560⟩,⟨Z3656,(R Z7763 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5386 u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),Z6757,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2744 u61 61),Z7244,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4475 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z976 20),(R Z5756 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6863,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3123 u128 128),Z7505,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4947 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z6130 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,(R Z6982 u28 28),Z2310,Z2310⟩,⟨Z3471,Z7627,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z587 76),Z5269,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1439 76),Z6622,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2612 u118 118),(R Z7130 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3722,Z7796,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z746 71),Z5439,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z6780,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2848 u56 56),Z7292,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,(R Z5802 u107 107),Z1056,Z1056⟩,⟨(R u121 Z2117 121),Z6889,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,Z7531,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z392 1),(R Z4992 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6222,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u62 Z2354 62),Z7019,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3534,(R Z7693 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z625 u29 29),Z5301,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1541 126),Z6719,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2649,Z7171,Z2649,Z2649⟩,⟨Z3778,Z7837,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5489 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1756 102),Z6799,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7355 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4099⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5958,Z1103,Z1103⟩,⟨Z2164,Z6924,Z2164,Z2164⟩,⟨Z3373,Z7575,Z3373,Z3373⟩⟩,⟨⟨(R Z462 u12 12),Z5043,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z7062,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3615,(R Z7733 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z679,(R (R Z5355 u90 90) u100 100),Z679,Z679⟩,⟨Z1606,Z6740,Z1606,Z1606⟩,⟨Z2680,Z7213,Z2680,Z2680⟩,Z3823⟩,⟨⟨Z873,Z5612,Z873,Z873⟩,⟨(R (R Z1817 u103 103) u107 107),Z6818,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7416,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4342 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z5674 u100 100) u107 107),Z943,Z943⟩,⟨(R u102 Z1902 102),Z6848,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z3092 u64 64),Z7488,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z268,(R Z4925 u100 100),Z268,Z268⟩,⟨(R u7 Z1141 7),Z6066,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R Z6961 u28 28),Z2244,Z2244⟩,⟨Z3441,Z7605,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z575 76),Z5217,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1384,(R Z6538 u28 28),Z1384,Z1384⟩,⟨Z2579,Z7107,Z2579,Z2579⟩,⟨Z3665,(R Z7767 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),(R Z5393 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6762,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7258,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4488 u48 48) u100 100) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z983 20),(R (R Z5769 u48 48) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1992 7),Z6868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),Z7514,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4958,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,Z6154,Z1177,Z1177⟩,⟨(R Z2319 u61 61),Z6988,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3509,Z7631,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z591 76),Z5273,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1478 93),Z6650,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2623,Z7145,Z2623,Z2623⟩,⟨Z3733,Z7802,Z3733,Z3733⟩⟩,⟨⟨Z754,(R Z5449 u100 100),Z754,Z754⟩,⟨Z1712,Z6784,Z1712,Z1712⟩,⟨(R (R Z2877 u103 103) u127 127),Z7300,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1067 93),(R (R Z5818 u48 48) u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2131 u107 107),Z6893,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3326,Z7542,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z5000 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z6238,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7032,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3566,Z7701,Z3566,Z3566⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z5318 u90 90) u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1558,Z6724,Z1558,Z1558⟩,⟨Z2661,Z7180,Z2661,Z2661⟩,⟨Z3784,Z7852,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z843 65),Z5495,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6804,Z1765,Z1765⟩,⟨(R u121 Z2953 121),Z7398,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4654 u48 48) u112 112),Z141,Z141⟩,⟨Z1108,Z5977,Z1108,Z1108⟩,⟨Z2183,(R Z6936 u28 28),Z2183,Z2183⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩,⟨⟨Z473,(R Z5195 u90 90),Z473,Z473⟩,⟨Z1361,Z6370,Z1361,Z1361⟩,⟨(R u57 Z2516 57),Z7074,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z684,(R (R Z5359 u90 90) u100 100),Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6745,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2693 120),Z7219,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3833⟩,⟨⟨Z882,(R (R Z5625 u48 48) u112 112),Z882,Z882⟩,⟨Z1826,(R Z6829 u28 28),Z1826,Z1826⟩,⟨Z3018,Z7432,Z3018,Z3018⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5688 u48 48) u100 100) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1923 u103 103),Z6853,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3105,Z7494,Z3105,Z3105⟩⟩,⟨⟨(R u102 Z291 102),Z4933,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1148 7),Z6090,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6967,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3447,Z7611,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z579 76),Z5241,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1389,(R Z6558 u28 28),Z1389,Z1389⟩,⟨Z2585,Z7116,Z2585,Z2585⟩,⟨Z3703,Z7779,Z3703,Z3703⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z6766,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2777 62),Z7270,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4506 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5775,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1997 7),Z6880,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z3228 63),(R Z7522 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4962,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1194 20),Z6178,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2332,(R Z6994 u28 28),Z2332,Z2332⟩,⟨Z3519,Z7657,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5285 u48 48) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6694,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2637,Z7154,Z2637,Z2637⟩,⟨Z3739,Z7817,Z3739,Z3739⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5466 u48 48) u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1734 u38 38),Z6789,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z7310 u28 28),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4614 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R (R Z5839 u48 48) u112 112),Z1079,Z1079⟩,⟨Z2145,Z6898,Z2145,Z2145⟩,⟨Z3339,Z7549,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z5024 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z6278,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7040,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3572,Z7710,Z3572,Z3572⟩⟩,⟨⟨Z652,(R (R Z5340 u90 90) u100 100),Z652,Z652⟩,⟨(R u93 Z1580 93),Z6730,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2665,Z7194,Z2665,Z2665⟩,Z3792⟩,⟨⟨(R u65 Z851 65),(R Z5588 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6809,Z1787,Z1787⟩,⟨(R u121 Z2961 121),Z7402,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4225 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4659 u48 48) u112 112),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1116,Z6001,Z1116,Z1116⟩,⟨Z2188,Z6942,Z2188,Z2188⟩,⟨Z3388,(R Z7588 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1365 u28 28),Z6394,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),(R Z7085 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R Z7746 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z696,(R (R (R Z5375 u48 48) u90 90) u112 112),Z696,Z696⟩,⟨Z1638,Z6749,Z1638,Z1638⟩,⟨(R (R Z2716 u84 84) u100 100),Z7224,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3840⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5634 u48 48) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z6835,Z1833,Z1833⟩,⟨(R u57 Z3022 57),Z7442,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4287 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4296 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5648,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1842,(R Z6840 u28 28),Z1842,Z1842⟩,⟨(R u57 Z3033 57),Z7472,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4676,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),Z6018,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2202,Z6950,Z2202,Z2202⟩,⟨Z3417,(R Z7594 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z519,Z5209,Z519,Z519⟩,⟨Z1374,Z6422,Z1374,Z1374⟩,⟨(R u121 Z2550 121),(R Z7097 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,(R Z7752 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z703,(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),Z703,Z703⟩,⟨Z1649,(R Z6754 u28 28),Z1649,Z1649⟩,⟨(R Z2740 u61 61),Z7236,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4452,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z971 20),(R Z5700 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1957 102),Z6860,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3119 u128 128),Z7501,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4943 u90 90) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z6114,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,⟨Z3458,Z7619,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5251 u48 48) u100 100) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1426 76),Z6602,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2607 u118 118),Z7126,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3715,Z7792,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5436 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z6773,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2836 63),Z7288,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4563 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6886,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z7528 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),Z4985,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),Z6202,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2345 u125 125),Z7009,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3527,(R Z7688 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5296 u48 48) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6716,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2646,Z7167,Z2646,Z2646⟩,⟨Z3763,Z7830,Z3763,Z3763⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z5477 u107 107),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u102 Z1744 102),Z6795,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2945 57),Z7337,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1099,Z5855,Z1099,Z1099⟩,⟨Z2159,Z6918,Z2159,Z2159⟩,⟨Z3355,Z7562,Z3355,Z3355⟩⟩,⟨⟨Z446,(R (R Z5038 u48 48) u112 112),Z446,Z446⟩,⟨(R (R Z1311 u28 28) u30 30),Z6314,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z7058 u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3611,Z7727,Z3611,Z3611⟩⟩,⟨⟨Z665,(R Z5347 u90 90),Z665,Z665⟩,⟨(R u93 Z1590 93),Z6735,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2674,(R Z7205 u28 28),Z2674,Z2674⟩,Z3808⟩,⟨⟨Z864,(R Z5594 u100 100),Z864,Z864⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6815,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7412,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4330,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),(R Z5668 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1893 u38 38),(R Z6845 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3059 121),Z7484,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4716,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z6042,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,Z6957,Z2210,Z2210⟩,⟨Z3427,Z7602,Z3427,Z3427⟩⟩,⟨⟨(R Z545 u107 107),Z5214,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1378,Z6478,Z1378,Z1378⟩,⟨Z2567,Z7103,Z2567,Z2567⟩,⟨Z3658,(R Z7764 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),Z6758,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2745 u61 61),Z7246,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4478 u100 100) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z977 20),(R Z5757 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 Z1968 102),Z6865,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 Z3189 62),Z7506,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4948 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z6134,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,Z6983,Z2313,Z2313⟩,⟨Z3472,Z7628,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5270 u48 48) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6626,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2613,(R Z7134 u28 28),Z2613,Z2613⟩,⟨Z3725,Z7799,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z748 71),(R Z5444 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z6781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2852 120),Z7293,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1058 93),(R Z5803 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2119 121),Z6890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7532,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z396 1),(R Z4994 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,Z6226,Z1235,Z1235⟩,⟨(R u62 Z2358 62),Z7020,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3550,(R Z7694 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u93 Z628 93),Z5308,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 Z1542 126),Z6720,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2656,Z7172,Z2656,Z2656⟩,⟨Z3780,Z7838,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5490 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),Z6800,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2949 121),(R Z7360 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4649 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,Z5962,Z1104,Z1104⟩,⟨Z2166,Z6925,Z2166,Z2166⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨(R Z464 u12 12),Z5049,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1353,Z6354,Z1353,Z1353⟩,⟨Z2507,Z7064,Z2507,Z2507⟩,⟨Z3616,(R Z7734 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z680,(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112),Z680,Z680⟩,⟨Z1614,Z6741,Z1614,Z1614⟩,⟨(R u20 Z2681 20),Z7215,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3824⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,(R Z6819 u28 28),Z1820,Z1820⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7421,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4265 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4343 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,(R (R (R Z5680 u48 48) u100 100) u112 112),Z954,Z954⟩,⟨(R u102 Z1903 102),Z6849,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7489,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z269 u38 38),Z4929,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1143 7),Z6070,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6963,Z2245,Z2245⟩,⟨Z3443,Z7606,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z576 76),Z5218,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1385,(R Z6542 u28 28),Z1385,Z1385⟩,⟨Z2581,Z7109,Z2581,Z2581⟩,⟨Z3666,(R Z7768 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6763,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7262,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4491 u100 100),Z35,Z35⟩,⟨(R u20 Z986 20),(R (R Z5770 u48 48) u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1993 7),Z6871,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),Z7515,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4959 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z6158,Z1182,Z1182⟩,⟨(R Z2320 u61 61),Z6989,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3510,(R Z7633 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z592 76),Z5275,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1479 93),Z6658,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2632,Z7148,Z2632,Z2632⟩,⟨Z3735,Z7806,Z3735,Z3735⟩⟩,⟨⟨Z758,(R Z5450 u100 100),Z758,Z758⟩,⟨Z1714,Z6785,Z1714,Z1714⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7303,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R (R Z5819 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2136,Z6894,Z2136,Z2136⟩,⟨Z3327,Z7544,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5014 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),Z6242,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2384 126),Z7034,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,Z7705,Z3568,Z3568⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u63 Z1560 63),Z6725,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2662,Z7181,Z2662,Z2662⟩,Z3786⟩,⟨⟨(R u65 Z845 65),Z5497,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1767,Z6806,Z1767,Z1767⟩,⟨(R u121 Z2955 121),Z7399,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4195⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4655 u48 48) u112 112),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1110,Z5978,Z1110,Z1110⟩,⟨Z2185,Z6938,Z2185,Z2185⟩,⟨Z3384,Z7584,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5196 u90 90) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1362 u28 28),Z6374,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2518 57),Z7075,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7742 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z686,(R (R Z5361 u90 90) u100 100),Z686,Z686⟩,⟨Z1634,Z6746,Z1634,Z1634⟩,⟨Z2694,Z7220,Z2694,Z2694⟩,Z3835⟩,⟨⟨Z884,Z5626,Z884,Z884⟩,⟨Z1827,Z6830,Z1827,Z1827⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7436,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5689 u48 48) u100 100) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6854,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3106,Z7495,Z3106,Z3106⟩⟩,⟨⟨(R u102 Z292 102),Z4935,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1149 7),Z6094,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2266 u12 12),Z6969,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3449,Z7614,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z580 76),Z5242,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1390,(R Z6562 u28 28),Z1390,Z1390⟩,⟨Z2586,(R Z7118 u28 28),Z2586,Z2586⟩,⟨Z3708,Z7780,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R Z5403 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),Z6768,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2781 62),Z7275,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4508 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z5777,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2083,Z6881,Z2083,Z2083⟩,⟨(R u63 Z3231 63),(R Z7523 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4979 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,Z6182,Z1196,Z1196⟩,⟨Z2334,(R Z6995 u28 28),Z2334,Z2334⟩,⟨Z3521,Z7658,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z596 76),Z5290,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6710,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2638,Z7155,Z2638,Z2638⟩,⟨Z3741,Z7819,Z3741,Z3741⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5468,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1735 u38 38),Z6790,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7311,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4622 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5841 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2147,Z6899,Z2147,Z2147⟩,⟨Z3341,Z7550,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R Z5027 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6286,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2401,Z7044,Z2401,Z2401⟩,⟨Z3574,Z7711,Z3574,Z3574⟩⟩,⟨⟨Z653,(R Z5342 u90 90),Z653,Z653⟩,⟨(R u93 Z1581 93),Z6731,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2666,Z7200,Z2666,Z2666⟩,Z3801⟩,⟨⟨(R u65 Z853 65),(R Z5590 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6810,Z1788,Z1788⟩,⟨(R u121 Z2962 121),Z7404,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z4666 u48 48) u112 112),Z194,Z194⟩,⟨Z1119,Z6002,Z1119,Z1119⟩,⟨Z2193,Z6946,Z2193,Z2193⟩,⟨Z3390,(R Z7589 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z509,(R Z5202 u90 90),Z509,Z509⟩,⟨(R Z1366 u28 28),Z6398,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2542 121),Z7087,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7747 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z699,(R Z5376 u90 90),Z699,Z699⟩,⟨Z1640,Z6750,Z1640,Z1640⟩,⟨Z2719,Z7225,Z2719,Z2719⟩,Z3841⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5636 u48 48) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1834,Z6836,Z1834,Z1834⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7449 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R (R Z4288 u48 48) u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30235 ok30235)
