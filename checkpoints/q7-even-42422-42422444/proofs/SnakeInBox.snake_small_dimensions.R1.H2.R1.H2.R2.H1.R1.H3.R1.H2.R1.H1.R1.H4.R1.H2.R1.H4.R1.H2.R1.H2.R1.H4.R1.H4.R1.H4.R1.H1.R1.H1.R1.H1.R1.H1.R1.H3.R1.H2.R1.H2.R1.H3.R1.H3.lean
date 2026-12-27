import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s36904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 882806692101259286) (lf 57349)) (node (lf 11476967587) (lf 1144014369366392860) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 1008926169741606964) (lf 14564335817) (lf 14564335817)) (node (lf 16040943823) (lf 5682263782215928414216) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740205152083120300038) (lf 100064618266664) (lf 7453376406470775062560) (lf 9740205152083120300038)) (node (lf 59926403964941) (lf 125351036813352) (lf 59926403964941) (lf 59926403964941)) (node (lf 981901281160872082) (lf 14630469696) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007723) (lf 828759097586614280) (lf 1007723) (lf 1007723))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 8781541983078813581350) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 1035947767908483112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909938767) (lf 128657088397396) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 7231817308207136849932) (lf 3277083) (lf 3277083))) (node (node (lf 972865490509791368) (lf 136348770959446) (lf 7453376426261984362564) (lf 972865490509791368)) (node (lf 15235326147) (lf 1144030862041055276) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 9150639022727563657306) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 7231844334202947633172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335429) (lf 3187075) (lf 828750302701420570) (lf 1335429)) (node (lf 55528894275589) (lf 14227767324) (lf 55528894275589) (lf 55528894275589)) (node (lf 1695823) (lf 900819986804178998) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 6493929528659879837704) (lf 974931) (lf 974931))) (node (node (lf 9887652990688889487364) (lf 128652189450280) (lf 7305703376888051138596) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 900819985864507432) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 1035953265466703936) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204243271870) (lf 7674701293364533772296) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10403111059) (lf 13422362635) (lf 882806693846089776) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 100059182432300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144037465621479630) (lf 125359358771296) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162407) (lf 7674584201973245181964) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521685) (lf 1144050653854679160) (lf 8781650087062056714310) (lf 51129505521685)) (node (lf 1026937276696404162) (lf 1053967664244621356) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 891787501265010696) (lf 16040911015) (lf 16040911015)) (node (lf 3342667) (lf 6494019607249497178132) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 9059926027) (lf 999917874867585050) (lf 4630585349)) (node (lf 56628540137507) (lf 119852807929884) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 8486457137089800208438) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 6272613635771236352008) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 125351036813323) (lf 7453376408669798318116) (lf 1187975)) (node (lf 1450033) (lf 139646432968744) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 8265096218100487585864) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 8191291192222633558024) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 1117002667811340360) (lf 972891880533131312) (lf 116558232961156)) (node (lf 12013887643) (lf 1026920777309929516) (lf 12013887643) (lf 12013887643)) (node (lf 123710025113761) (lf 1008922871206690900) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 891813890684928012) (lf 3391789) (lf 3391789))) (node (node (lf 6375596055) (lf 3490021404) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 109955995140148) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040009) (lf 101166210785318) (lf 2040009) (lf 2040009)) (node (lf 3424599) (lf 8781541973183208931348) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 109960223064092) (lf 7231916398394055458848) (lf 13221798021)) (node (lf 26940786663433) (lf 1035953265466703900) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206673) (lf 9150593966940080570422) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 7674584199774221926408) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 125353386082356) (lf 891813892429758502) (lf 2214731789)) (node (lf 3691405347) (lf 16643981352) (lf 3691405347) (lf 3691405347)) (node (lf 120410617757850) (lf 8412724213885960978504) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260687) (lf 7674512144379207122956) (lf 3260687) (lf 3260687))) (node (node (lf 12416458903) (lf 16644104312) (lf 1071967774337515594) (lf 12416458903)) (node (lf 140200551833775) (lf 14227767340) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 1144034160575987798) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 7231799298206673846292) (lf 3408183) (lf 3408183))) (node (node (lf 35736342732817) (lf 119852807651356) (lf 35736342732817) (lf 35736342732817)) (node (lf 114912455614661) (lf 704564) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071985919098699946) (lf 118760544362566) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3391845) (lf 6493992586751244533782) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548869) (lf 3359091) (lf 999900282413105174) (lf 548869)) (node (lf 12013854883) (lf 126450682822684) (lf 12013854883) (lf 12013854883)) (node (lf 7969930299079227113608) (lf 1117012562409111604) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718383) (lf 6493920521460625080328) (lf 17114718383) (lf 17114718383))) (node (node (lf 106507) (lf 1105960) (lf 8781541979780278698016) (lf 106507)) (node (lf 59926403915789) (lf 139646432804904) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879316) (lf 15704342592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958557) (lf 7674638242969750470664) (lf 958557) (lf 958557))) (node (node (lf 1204243) (lf 109960223064128) (lf 1071975469710950438) (lf 1204243)) (node (lf 105015777091751) (lf 1035951066443415592) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418591) (lf 15033172054) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440925) (lf 972862191302819852) (lf 3440925) (lf 3440925))) (node (node (lf 972878685320413320) (lf 1144034161180262490) (lf 972891881875308612) (lf 972878685320413320)) (node (lf 14161633475) (lf 136347495612460) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 9150621011627589025888) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 8191075026037589147668) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 3416479) (lf 7674566195271317061658) (lf 1597575)) (node (lf 11074289796) (lf 15301640220) (lf 11074289796) (lf 11074289796)) (node (lf 7449747535) (lf 8633977046484216512566) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 7674521149379438624776) (lf 1007667) (lf 1007667))) (node (node (lf 9463480452) (lf 139647037456424) (lf 855785095276511268) (lf 9463480452)) (node (lf 7449600047) (lf 981884780365135912) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 1144040757645852736) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 109960223178824) (lf 118759605272624) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 116553870114860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465621381278) (lf 139653010145376) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309863) (lf 7305658327697637818380) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875817996) (lf 4295295004) (lf 1071975472529522768) (lf 10478164982626875817996)) (node (lf 1026937276495052932) (lf 1117021358502264876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 101165002874900) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260753) (lf 972874286467776532) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483200005) (lf 109960223064075) (lf 7674584212968361459744) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 136347495612444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040845519) (lf 981884780365398070) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 7231844327605877866504) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 100059182432267) (lf 8781541981979301953572) (lf 1302667)) (node (lf 35737416605737) (lf 1008916274136809512) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133398278219) (lf 9150539933640156676168) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 47832447049751) (lf 14228185172) (lf 891817192172601406) (lf 47832447049751)) (node (lf 35738356211743) (lf 524332) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709957996704) (lf 8634058127770183745620) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522861) (lf 1071957875780075532) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 360476) (lf 10805829783) (lf 10805829783)) (node (lf 1035937878814244998) (lf 125351036977204) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076801099) (lf 936839990213214246) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 8191048005539336503318) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 116553869918215) (lf 882806692772347936) (lf 188423)) (node (lf 1333091880732491784) (lf 1144040757645852700) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107603027) (lf 9371999931821271629878) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 828753600028393480) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 139647037456436) (lf 999900283486847014) (lf 3288473609)) (node (lf 1466531) (lf 1035944469373550632) (lf 1466531) (lf 1466531)) (node (lf 6241869853) (lf 8486529204579442917448) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 5903633720499123699724) (lf 3195157) (lf 3195157))) (node (node (lf 14564139159) (lf 17046683659) (lf 130856380727406) (lf 14564139159)) (node (lf 175926223028272) (lf 15301640236) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1144039658134208598) (lf 15772442819) (lf 15772442819)) (node (lf 3162431) (lf 6051225691885624573972) (lf 3162431) (lf 3162431))) (node (node (lf 10625756950164884652048) (lf 136347495333916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119311039013063) (lf 15435874356) (lf 119311039013063) (lf 119311039013063)) (node (lf 1957999) (lf 5534653800828964536328) (lf 1957999) (lf 1957999)) (node (lf 3359079) (lf 7674584207470803320854) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 972885281718435862) (lf 548875)) (node (lf 1351717) (lf 13422362652) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1144039658134208564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958097) (lf 7305577260705321746440) (lf 1958097) (lf 1958097))) (node (node (lf 1155211) (lf 9060401192) (lf 828753601907441700) (lf 1155211)) (node (lf 11068532857727317475340) (lf 426024) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530437) (lf 1117009263874179136) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570207763) (lf 524299) (lf 891813892698193962) (lf 5570207763)) (node (lf 135802102669479) (lf 1035953265466703912) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658223678075989245982) (lf 16643981398) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490079) (lf 7010483400919983849484) (lf 3490079) (lf 3490079))) (node (node (lf 10404368998033136959498) (lf 1117015861950873696) (lf 7674755370644922777670) (lf 10404368998033136959498)) (node (lf 46734143692867) (lf 1035947767908483116) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219110) (lf 9371999957110039068772) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408201) (lf 7674584206371291693076) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 3539325) (lf 828753601236353050) (lf 1335443)) (node (lf 125355399856260) (lf 17046683676) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 119858981978166) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 6051225685288554807304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 253963) (lf 109960491499564) (lf 936849888569327652) (lf 253963)) (node (lf 16040468655) (lf 1116992771199516712) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248573974) (lf 13422477384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3285391) (lf 8781532959386884407304) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122323) (lf 1008916276754251848) (lf 7674728336952530599984) (lf 46732801122323)) (node (lf 1564843) (lf 125351036878892) (lf 1564843) (lf 1564843)) (node (lf 53332689952801) (lf 139653278580836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 972870987395973132) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 5771690012) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 900819985864507444) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805189808295) (lf 747685507328426016) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375445) (lf 7305766418486741418004) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 136348502523915) (lf 828753601639006240) (lf 10000343173)) (node (lf 127005875298467) (lf 1035947767908483100) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 1053942375477067830) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 8191075019440519381000) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433735) (lf 109960491499572) (lf 1071975469576732708) (lf 1433735)) (node (lf 11215841098488869093392) (lf 1117002666804314152) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584816600607743361050) (lf 1053952271081717832) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 6124985642184786214924) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 118760410644548) (lf 84023517546408279781031942)) (node (lf 11732417495893667069982) (lf 128649974513708) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 9150621005030519259220) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 972885281047347212) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 136347495268380) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 13422362676) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288167125515646877738) (lf 118759067967536) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342687) (lf 828750302432985110) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1237127) (lf 125353386082332) (lf 999900283084193824) (lf 1237127)) (node (lf 10994736874783047434250) (lf 100059182366760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839151123) (lf 981894675969933376) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161204) (lf 7674593206973476683784) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5436219409) (lf 900819990360948790) (lf 7305793449980110340134) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 119852807929896) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 9371981927318366765128) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 828744804203675660) (lf 3211543) (lf 3211543))) (node (node (lf 12416360585) (lf 1035944471588290644) (lf 972885284402790462) (lf 12416360585)) (node (lf 4765294659) (lf 17046683692) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 1144050653250650198) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935))) (node (node (lf 123156108132496) (lf 954863182198259740) (lf 123156108132496) (lf 123156108132496)) (node (lf 119310502125705) (lf 981901273039798324) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438291535) (lf 6272523563778688778248) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539303) (lf 972868789043773462) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 972891878788300822) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1008916274136809500) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053955576127045770) (lf 12214337590) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15973613744) (lf 8781316786604770230280) (lf 15973613744) (lf 15973613744))) (node (node (lf 1155085) (lf 125351036780551) (lf 828755800930730020) (lf 1155085)) (node (lf 3288719399) (lf 123151745187880) (lf 3288719399) (lf 3288719399)) (node (lf 118761551708308) (lf 1026940568519524416) (lf 118761551708308) (lf 118761551708308)) (node (lf 140204310388959) (lf 999900281473581064) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 136348502523968) (lf 7674737340853250474026) (lf 10134659219)) (node (lf 105015642742935) (lf 1144040757645852712) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862863) (lf 126458467762266) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 972865489837752332) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 1117019160485757030) (lf 972891882009526342) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 1035951066443415596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007367) (lf 666607519896076296) (lf 15504007367) (lf 15504007367)) (node (lf 3162443) (lf 7305658332095684329492) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 3441023) (lf 8191210137324945391642) (lf 1089541)) (node (lf 56627600613411) (lf 1035944469373550620) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027448519) (lf 128655075131446) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 7305604282303086018568) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 9060401196) (lf 8191210142822503530532) (lf 647199)) (node (lf 12819226791) (lf 125351036977192) (lf 12819226791) (lf 12819226791)) (node (lf 14564368585) (lf 126457259802696) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 8191246156226359771144) (lf 3350935) (lf 3350935))) (node (node (lf 10182836931262867980292) (lf 1035937874786959432) (lf 7674737344151785357360) (lf 10182836931262867980292)) (node (lf 1400987) (lf 12214255660) (lf 1400987) (lf 1400987)) (node (lf 1585320401457250336) (lf 136355146301546) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244331) (lf 7674638245168773726220) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 126450682626076) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 1026920777309929524) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892553) (lf 101166076616740) (lf 1892553) (lf 1892553)) (node (lf 3490133) (lf 8191237155624174780436) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 9060122652) (lf 972868789714862112) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1035951066443415580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085573321) (lf 8412697182392592056374) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798679) (lf 6493992579054663139336) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 9060401204) (lf 7674638259462424887334) (lf 1695919)) (node (lf 1466419) (lf 15033172008) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 8412697192288196706376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 7010429357724455305228) (lf 3326221) (lf 3326221))) (node (node (lf 819742003734659206) (lf 15436144742) (lf 936857586492899398) (lf 819742003734659206)) (node (lf 12819292319) (lf 1026930672914726956) (lf 12819292319) (lf 12819292319)) (node (lf 6913024035) (lf 1026940568519524438) (lf 6913024035) (lf 6913024035)) (node (lf 3473717) (lf 972891878117212172) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 109955995041820) (lf 14966841503) (lf 14966841503)) (node (lf 1477224663142154308) (lf 1026930672914726964) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 130857656139978) (lf 122058139721822) (lf 130857656139978) (lf 130857656139978)) (node (lf 3490145) (lf 972865490508840982) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926016521) (lf 2953117707) (lf 7674728328156437577760) (lf 40134926016521)) (node (lf 1053937981793255562) (lf 116553870049320) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916739) (lf 1117002666804314176) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 828755799051681800) (lf 16712130745) (lf 16712130745))) (node (node (lf 14026940557) (lf 100064618528822) (lf 7453376409769309945894) (lf 14026940557)) (node (lf 34638307581975) (lf 136347495612456) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 119860995244116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 6051225687487578062860) (lf 3326231) (lf 3326231))) (node (node (lf 14563942537) (lf 123154362794070) (lf 8191246185913173721150) (lf 14563942537)) (node (lf 5570617411) (lf 1026937269984591916) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076771388835266596) (lf 8486529214475047567450) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 6051252713483388846100) (lf 3473729) (lf 3473729))) (node (node (lf 2886000675) (lf 1026920777309929500) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 1144030862041055284) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538181550126) (lf 7305541231908302716936) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3457387) (lf 7231916392896497319958) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 891813891356016662) (lf 90117)) (node (lf 12013838499) (lf 109955995140124) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013001) (lf 1026940568519524404) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943791) (lf 5903624711100845686792) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731907717) (lf 100059182333963) (lf 7674737335355692335136) (lf 9731907717)) (node (lf 26941055082509) (lf 126450682658856) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 15033172032) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 7010555456314998652936) (lf 1007707) (lf 1007707))) (node (node (lf 14027071633) (lf 1116992772206690358) (lf 972891879862042662) (lf 14027071633)) (node (lf 11437512784544503480342) (lf 1117012562409111592) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451415) (lf 136353669906516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 7305604284502109274124) (lf 3293467) (lf 3293467))) (node (node (lf 972878685320429716) (lf 139647037456470) (lf 972886384317087812) (lf 972878685320429716)) (node (lf 13624729795) (lf 119852807929900) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 9371999951612480929882) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227973) (lf 7305631310497920057364) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597573) (lf 3219847) (lf 7010483408616565243930) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 704540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465227) (lf 8043681236124437119030) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 828744803935240200) (lf 974899) (lf 974899))) (node (node (lf 79174300680324) (lf 136348502523944) (lf 7674638258362913259556) (lf 79174300680324)) (node (lf 7449468971) (lf 12214255656) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 1053967664244621376) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243140798) (lf 972881982243979272) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013723795) (lf 13422911560) (lf 891813893100847152) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 4295393324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 126458870415456) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 972867688861040652) (lf 3211559) (lf 3211559))) (node (node (lf 51129505521677) (lf 2953117724) (lf 8191291228506517274698) (lf 51129505521677)) (node (lf 954873085387358340) (lf 1117018059967332396) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781959) (lf 118756383612936) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 7674611227969055965204) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 6125057710773940551712) (lf 1409392645)) (node (lf 56628540203047) (lf 123151745466396) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 8634031089679745056822) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 6493974564656153624584) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 128649974349831) (lf 7674737337554715590692) (lf 1302673)) (node (lf 26941189365801) (lf 13422362664) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117015867454554312) (lf 8412670170690432434248) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178761) (lf 8781587002582412951560) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 1117002666804314123) (lf 8191291214212866113584) (lf 1237015)) (node (lf 104465551409306) (lf 1116992771199516716) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709622460577) (lf 1026937269984608340) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 936849886958714892) (lf 3440941) (lf 3440941))) (node (node (lf 6375858207) (lf 100059182366748) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 524340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136354878750920) (lf 101166210834470) (lf 136354878750920) (lf 136354878750920)) (node (lf 3473751) (lf 972891878654083092) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7231862348606289805445) (lf 1105948) (lf 7305703374689027883040) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 1053967664244621340) (lf 26940786647049) (lf 26940786647049)) (node (lf 1008921229322158224) (lf 8486529194683838267446) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 972867688592605192) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 125351036878859) (lf 909828290939273254) (lf 3288473613)) (node (lf 1499315) (lf 17046683688) (lf 1499315) (lf 1499315)) (node (lf 999919527894007962) (lf 8486511190180933402696) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 972858892767887372) (lf 3293455) (lf 3293455))) (node (node (lf 14563942551) (lf 16643981323) (lf 118761215950928) (lf 14563942551)) (node (lf 140200551833759) (lf 704556) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772475619) (lf 1026943867054456918) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 7305586274501646270484) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293661) (lf 123151745187868) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125765) (lf 14630469684) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742821) (lf 118761215451216) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 828752501456273430) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3391859) (lf 8191210135125922136086) (lf 548871)) (node (lf 15235080355) (lf 128649974513692) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1144034160575987764) (lf 1663051) (lf 1663051)) (node (lf 140203773485263) (lf 828743704423596040) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 221195) (lf 327691) (lf 972891879459389472) (lf 221195)) (node (lf 11068262641749675245580) (lf 100059182432296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308434414017740820) (lf 16643981376) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 893021) (lf 972874285662470152) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 109955995140107) (lf 828759099868315690) (lf 1543675923)) (node (lf 105015777091735) (lf 1053965465221333032) (lf 105015777091735) (lf 105015777091735)) (node (lf 105784551419033653416149022) (lf 15301640278) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473693) (lf 6051252709085342334988) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 8191291225207982391364) (lf 1269787)) (node (lf 15235375299) (lf 139646433148972) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 9371981940512506298464) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 6272631656766815633428) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 3441021) (lf 972865490777276442) (lf 1204363)) (node (lf 15302172834) (lf 15435874332) (lf 15302172834) (lf 15302172834)) (node (lf 5302214727) (lf 9150485880549023481910) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 972859992011096072) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 139646432772107) (lf 882806693040783396) (lf 139275)) (node (lf 11879702699) (lf 1026920777309929512) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672326) (lf 1144042956669141056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 981894675969933319) (lf 1071957878195994672) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 5771788332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144036915530023070) (lf 126459138850916) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326247) (lf 7674593209172499939340) (lf 3326247) (lf 3326247))) (node (node (lf 10478164980977407000588) (lf 109955994943516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404100) (lf 1144042956669141036) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 127008828350631) (lf 118757188919316) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293521) (lf 882806691967041556) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 1105931) (lf 972867690203217952) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 139646433148956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 1008906378532274230) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 7305631303900850290696) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 9060220980) (lf 972888581192892452) (lf 1433739)) (node (lf 35737416605713) (lf 1026930672914726952) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232909840411) (lf 981894675970048072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 5682263784414951669772) (lf 3293449) (lf 3293449))) (node (node (lf 10256632915856606773254) (lf 1106006) (lf 118760007991358) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 116553870213164) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976446263456) (lf 9150566961834990714964) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178801) (lf 7305766414088694906892) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 125351036813340) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177416278150) (lf 126450682822708) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 118758396878886) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440987) (lf 6051252714582900473878) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 116557292929052) (lf 891813892027105312) (lf 319495)) (node (lf 1400875) (lf 1117021358502264860) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 13422362688) (lf 5704933443) (lf 5704933443)) (node (lf 1144050661371723958) (lf 7010510420318724866056) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5435957257) (lf 139646432870411) (lf 1071957877524906022) (lf 5435957257)) (node (lf 1466515) (lf 1053958868151468072) (lf 1466515) (lf 1466515)) (node (lf 6510321749) (lf 8634103157169387765832) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 6051207673089068548108) (lf 3227925) (lf 3227925))) (node (node (lf 10805747849) (lf 17046790270) (lf 1071978769453793374) (lf 10805747849)) (node (lf 175926223028256) (lf 15435874348) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1144040757645852758) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 6125012668180596998164) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207516225552) (lf 139646432870428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399367) (lf 15704342580) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324327) (lf 5682227753418909384712) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408231) (lf 972867689532129302) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7674737329858134196246) (lf 286739)) (node (lf 29139809902627) (lf 954873077803057180) (lf 29139809902627) (lf 29139809902627)) (node (lf 129207314800843) (lf 1144040757645852724) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958065) (lf 7674512142180183867400) (lf 1958065) (lf 1958065))) (node (node (lf 1269899) (lf 119852807553035) (lf 7305658340891777351716) (lf 1269899)) (node (lf 11068532859376786243596) (lf 116553870114856) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 1144030862041055296) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 909828288926007304) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 116557292929088) (lf 118759605223466) (lf 1812127763)) (node (lf 135802102669463) (lf 1117018059967332392) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195727) (lf 17046683734) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7231844329804901122060) (lf 3178785) (lf 3178785))) (node (node (lf 14698143899) (lf 1144037459715145824) (lf 972888583474593862) (lf 14698143899)) (node (lf 55530236715075) (lf 1117012562409111596) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400238163494748198) (lf 9372063008604333998182) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424585) (lf 972867689397911572) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597587) (lf 3359103) (lf 972868789312208922) (lf 1597587)) (node (lf 15302172804) (lf 116554004594716) (lf 15302172804) (lf 15302172804)) (node (lf 7449731143) (lf 123157516910646) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 6125012661583527231496) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 360459) (lf 118759605174308) (lf 385035)) (node (lf 11745452199) (lf 109955995140136) (lf 11745452199) (lf 11745452199)) (node (lf 123709622493385) (lf 119860189937736) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293443) (lf 7453376393276635529224) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465157) (lf 1026930675263766600) (lf 972885283463266352) (lf 29139004465157)) (node (lf 1564827) (lf 126450682724396) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 128658296356966) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522857) (lf 828759097855049740) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 119852807553052) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 12214255668) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 101165808181280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 7305793440084505690132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 9060024348) (lf 7231871362397781671968) (lf 11074084997)) (node (lf 819750800901554310) (lf 1053962166686400540) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513254010252492816) (lf 1116992771199778870) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800679) (lf 8781370829800298774536) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 1105972) (lf 828755801064947750) (lf 1695879)) (node (lf 11215908654132681342992) (lf 14227767336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066955) (lf 1117002666804428872) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 6272559594774731063308) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 15301927012) (lf 999906881764573252) (lf 12282159251)) (node (lf 96114251527134608588390430) (lf 13422362668) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181475939) (lf 9371981933915436531796) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 7453376395475658784780) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 139646432804892) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 109956934729780) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 108864000188486) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375457) (lf 7010483406417541988374) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1368199) (lf 136348502523932) (lf 7231979448788838760480) (lf 1368199)) (node (lf 129204361715875) (lf 4295327784) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107586627) (lf 1026930672914726976) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161204) (lf 972868788104249352) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9731940489) (lf 12214919222) (lf 7674728331454972461094) (lf 9731940489)) (node (lf 1387172460461588500) (lf 123151745466408) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690034775) (lf 9150639012831959007304) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 7231799293808627335180) (lf 3227927) (lf 3227927))) (node (node (lf 14563844233) (lf 1117009264881107028) (lf 7453376422963449479230) (lf 14563844233)) (node (lf 5033730115) (lf 116554004594732) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 8486511200076538052698) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375425) (lf 7305604288900155785236) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 100061329932316) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 1026937269984591924) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 6493884492663606050824) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359083) (lf 8191102048734865047574) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 999917874599149590) (lf 1106053)) (node (lf 55528894308389) (lf 1026930672914726940) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173398212746) (lf 1026920777310011446) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1007733) (lf 5903633718300100444168) (lf 1007733) (lf 1007733))) (node (node (lf 24740957921293) (lf 125353386082344) (lf 972870989006585892) (lf 24740957921293)) (node (lf 4228259887) (lf 125351036878888) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 1035947767908483136) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204310257855) (lf 1071957875511640072) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 139647037456448) (lf 972886382572257322) (lf 10403094675)) (node (lf 135802505322663) (lf 1117021358502264872) (lf 135802505322663) (lf 135802505322663)) (node (lf 140202833862815) (lf 128657491050586) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326241) (lf 6493992581253686394892) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 8191291226307494019142) (lf 18143888236557)) (node (lf 125908377182403) (lf 1117015860944044076) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 738665113934135304) (lf 15504007335) (lf 15504007335)) (node (lf 3195211) (lf 7674593213570546450452) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 3473791) (lf 972885281986871322) (lf 872488965)) (node (lf 30239724216359) (lf 1053958868151468060) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966989007) (lf 136351656640566) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 972862191034384392) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 5771722763) (lf 7305793448880598712356) (lf 647215)) (node (lf 16040452263) (lf 126450682822696) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 128656283091016) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 8781541966586139164680) (lf 3449251) (lf 3449251))) (node (node (lf 10182981046450943836164) (lf 1053952273028038728) (lf 972886382974910512) (lf 10182981046450943836164)) (node (lf 12819259563) (lf 954863182198259756) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401323032608) (lf 139653681234026) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309867) (lf 972874285930905612) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 128649974317084) (lf 4228112411) (lf 4228112411)) (node (lf 56630687948871) (lf 1035927976698888244) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999689) (lf 891802894427799588) (lf 16711999689) (lf 16711999689)) (node (lf 3539285) (lf 7674737328758622568468) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 3489890315) (lf 8191102054232423186464) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1053965465221333020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206735) (lf 8486484158687564480566) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 828752500516749320) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 5771788299) (lf 972874287675736102) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 15301640232) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244874) (lf 8486484168583169130568) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162383) (lf 7231790286609372577804) (lf 3162383) (lf 3162383))) (node (node (lf 12416376981) (lf 15435874315) (lf 118760544862278) (lf 12416376981)) (node (lf 17114325175) (lf 1035937872303685676) (lf 17114325175) (lf 17114325175)) (node (lf 15504023779) (lf 1035947767908483158) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 8191291194421656813580) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 426012) (lf 1318945) (lf 1318945)) (node (lf 1477220814650114056) (lf 1035937872303685684) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 130857656139946) (lf 118760007491646) (lf 130857656139946) (lf 130857656139946)) (node (lf 3514795) (lf 8191075027137100775446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061023700435124228) (lf 9328492584) (lf 972885282389524512) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 5771722792) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1144024264971190336) (lf 14295916691) (lf 14295916691)) (node (lf 16711884985) (lf 7231889363602151653384) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805715081) (lf 1008906381149601846) (lf 7674737338654227218470) (lf 10805715081)) (node (lf 11437260579116744491030) (lf 139646433148968) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690001951) (lf 123159530176596) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 6125012663782550487052) (lf 3162395) (lf 3162395))) (node (node (lf 14564139169) (lf 125351037157387) (lf 8781541996272953114686) (lf 14564139169)) (node (lf 13356277955) (lf 1035944469373550636) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382180388) (lf 9150612001129799385178) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506497) (lf 6125039689778361270292) (lf 3506497) (lf 3506497))) (node (node (lf 3422871587) (lf 1035927976698888220) (lf 3422871587) (lf 3422871587)) (node (lf 14564270277) (lf 119852807929908) (lf 14564270277) (lf 14564270277)) (node (lf 110621361574202983892762670) (lf 7674476113383164837896) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3162479) (lf 7305703369191469744150) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 936849887629803542) (lf 155653)) (node (lf 15235063971) (lf 524316) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 1035947767908483124) (lf 14027399305) (lf 14027399305)) (node (lf 17114718439) (lf 6051198663690790535176) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490069641) (lf 109960223064104) (lf 972886381901168672) (lf 13490069641)) (node (lf 59926672416805) (lf 128649974349864) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995625029) (lf 15301640256) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007725) (lf 7231916385199915925512) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 1116992772475125814) (lf 8191291208715307974694) (lf 14027202705)) (node (lf 101717107957927) (lf 1144034160575987752) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451407) (lf 139652204838996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 7453178237092054122508) (lf 3375389) (lf 3375389))) (node (node (lf 972878684649324680) (lf 139646433148939) (lf 8191246189211708604484) (lf 972878684649324680)) (node (lf 14161600707) (lf 123151745466412) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 9372063002007264231514) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 7674566191972782178324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 3375485) (lf 7231844337501482516506) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 14630469660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 8265042165009354391606) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 7231799291609604079624) (lf 1007715) (lf 1007715))) (node (node (lf 79174300680324) (lf 136347495235595) (lf 972874287541518372) (lf 79174300680324)) (node (lf 4228243495) (lf 954863182198259752) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1144039658134208576) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203706269886) (lf 8191210127429340741640) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161207443) (lf 954873081225707592) (lf 909828291610361904) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 109955995041836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621479582) (lf 128657893703776) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227943) (lf 828753600296828940) (lf 3227943) (lf 3227943))) (node (node (lf 10477894764999764770828) (lf 3489988636) (lf 999917878088810570) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 1144039658134208556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 101164466003980) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 7231916391796985692180) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 9060122635) (lf 6493992592248802672672) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 125351037157404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 9150539923744552026166) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 828750301493461000) (lf 958549) (lf 958549))) (node (node (lf 1433745) (lf 136348770959404) (lf 972886382169604132) (lf 1433745)) (node (lf 35737416622125) (lf 954873077803057192) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 8486457146985404858440) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 999917873659625480) (lf 3211529) (lf 3211529))) (node (node (lf 47830836371475) (lf 1117002668079775816) (lf 999917876343980080) (lf 47830836371475)) (node (lf 1564735) (lf 1144014369366392876) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 1117009263874195540) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457325) (lf 118759604977676) (lf 3457325) (lf 3457325))) (node (node (lf 86441664369572614550798358) (lf 4295327772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 927851487757353094) (lf 5771886644) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 855775196920397862) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 999917874464931860) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 229387) (lf 7674638256163890004000) (lf 1105927)) (node (lf 1333091880732508196) (lf 1144039658134208540) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728595) (lf 9371972910223507357750) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 6272640657369000624136) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957261) (lf 126452897726516) (lf 936849888703545382) (lf 5435957261)) (node (lf 12282388643) (lf 116554004594728) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 8634085142770878251080) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 8191020978444014092300) (lf 3326223) (lf 3326223))) (node (node (lf 12416376969) (lf 16644137080) (lf 999913478834339920) (lf 12416376969)) (node (lf 1144019320927797406) (lf 14630469676) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007363) (lf 1053965465221333078) (lf 15504007363) (lf 15504007363)) (node (lf 3473719) (lf 7674521155976508391444) (lf 3473719) (lf 3473719))) (node (node (lf 53330676293649) (lf 125351036878876) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512069) (lf 15033172020) (lf 13490512069) (lf 13490512069)) (node (lf 7315742765) (lf 130856380227694) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 7010501420816051503126) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 7305793441184017317910) (lf 155659)) (node (lf 12013887651) (lf 136347495432220) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 1026943867054456884) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203773485231) (lf 7010429355525432049672) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 352267) (lf 116557292929064) (lf 999917875270238240) (lf 352267)) (node (lf 11068532859376786292772) (lf 4295393320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726246480931749908) (lf 17046683712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711434936395595868) (lf 8781442887394336833544) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812111379) (lf 109960491499584) (lf 7305703380186586021930) (lf 1812111379)) (node (lf 135802505339063) (lf 1117015860944044072) (lf 135802505339063) (lf 135802505339063)) (node (lf 105785658228184424664121374) (lf 15435874390) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 6125039685380314759180) (lf 3490077) (lf 3490077))) (node (node (lf 10404098780955983101962) (lf 1035951068658057312) (lf 999917877686157380) (lf 10404098780955983101962)) (node (lf 8338874188302428700867) (lf 1008926169741606956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 9371999954911015813216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 6493992585651732906004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 3473789) (lf 6125057707475405668378) (lf 1335435)) (node (lf 125355399856260) (lf 15704342556) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 116560447045686) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 8191029983444245594120) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 3490021387) (lf 891813892295540772) (lf 253969)) (node (lf 11879702695) (lf 1035927976698888232) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 1144050653250650176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 972885280778911752) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 981894675969933323) (lf 972881984928333872) (lf 1220629)) (node (lf 16711622839) (lf 119852807651372) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 128658162139236) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 972868788372684812) (lf 3408169) (lf 3408169))) (node (node (lf 10478164982626875768844) (lf 327708) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 1144050653250650156) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 101165405528090) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 891813891221798932) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 9060401163) (lf 8191093047033168429088) (lf 4630814725)) (node (lf 100617059360931) (lf 1008926169741606940) (lf 100617059360931) (lf 100617059360931)) (node (lf 53331750412361) (lf 1026920777310191670) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 7674566185375712411656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 4295393291) (lf 972891879727824932) (lf 1695883)) (node (lf 35737416572945) (lf 1035937872303685672) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357961290) (lf 1026930672914841672) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 5903624713299868942348) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044682629126) (lf 704523) (lf 891820490707484740) (lf 10256777031044682629126)) (node (lf 69823350956079) (lf 5771886636) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709555343520) (lf 9371954912317672259668) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211569) (lf 7674701295563557027852) (lf 3211569) (lf 3211569))) (node (node (lf 14966595743) (lf 126450682658844) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 136347495432244) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 1071947979034574886) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277151) (lf 6125039690877872898070) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 9060401180) (lf 936849888300892192) (lf 581639)) (node (lf 10994466657705893576714) (lf 1144042956669141020) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 954873077803057216) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7231871349203642138632) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 100064618348598) (lf 972881984257245222) (lf 3288604689)) (node (lf 1387172460461703204) (lf 1117009263874179112) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321693) (lf 9150611991234194735176) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 6272568601973985820684) (lf 3277077) (lf 3277077))) (node (node (lf 12416458901) (lf 116557292945492) (lf 7305793463174249873470) (lf 12416458901)) (node (lf 175926222913568) (lf 15704342572) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 1117021358502264918) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277119) (lf 828747003763834900) (lf 3277119) (lf 3277119))) (node (node (lf 15100813471) (lf 900819985864507420) (lf 15100813471) (lf 15100813471)) (node (lf 114912455614601) (lf 16643981364) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833871) (lf 5903588682303826657288) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424615) (lf 828753600967917590) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 972886381230080022) (lf 548883)) (node (lf 55528894275619) (lf 109956934729756) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314768067) (lf 1144042956669141044) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040730801) (lf 972858892499451912) (lf 16040730801) (lf 16040730801))) (node (node (lf 1400971) (lf 123154362794024) (lf 7674593222366639472676) (lf 1400971)) (node (lf 1433647) (lf 5771788328) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 119852807929920) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 936849886690279432) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422740499) (lf 9060401216) (lf 972885283060613162) (lf 3422740499)) (node (lf 105015642841239) (lf 1144039658134208552) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862875) (lf 123159932829786) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 7305631306099873546252) (lf 3211553) (lf 3211553))) (node (node (lf 14698111123) (lf 1035953267681312868) (lf 8191264204709729747014) (lf 14698111123)) (node (lf 55531042054213) (lf 1144034160575987756) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012120989734) (lf 9372063010803357253738) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457353) (lf 828753600833699860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 3383707) (lf 972874286870429722) (lf 1597603)) (node (lf 1368103) (lf 981901273039798300) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 125356540198966) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 6493947543058389352456) (lf 2023635) (lf 2023635))) (node (node (lf 647179) (lf 1138732) (lf 1071957877390688292) (lf 647179)) (node (lf 12819226795) (lf 524328) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 123158724870216) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 7674737322161552801800) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 1026930675532202056) (lf 8191237171017337569328) (lf 46732801187861)) (node (lf 1466539) (lf 136347495333932) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348640) (lf 136354877866086) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162411) (lf 7231916387398939181068) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 123151745089564) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 100061329932340) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 118757994225696) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 7674728321559367811092) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 2684583947) (lf 7305658338692754096160) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1117012562409111580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513262256791076880) (lf 1144014369366655030) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8523800663) (lf 6125057697579801018376) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 116557292929076) (lf 828759099599880230) (lf 1433759)) (node (lf 11215908654132681310224) (lf 704552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066907) (lf 1144024264971305032) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 6493920523659648335884) (lf 3260685) (lf 3260685))) (node (node (lf 12282224791) (lf 15301640203) (lf 1071964475802632260) (lf 12282224791)) (node (lf 11732696719070564040734) (lf 954873077803057196) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 9150639019429028773972) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 7674737324360576057356) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 100059182432284) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 981894675969933364) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 114361558278224) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408225) (lf 7305631311597431685142) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1630343) (lf 139647037456412) (lf 7305766425083811184672) (lf 1630343)) (node (lf 15772016811) (lf 109955994976296) (lf 15772016811) (lf 15772016811)) (node (lf 102157552558725185994768402) (lf 1035937872303685696) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 25233924212) (lf 8191102041038283653128) (lf 25233924212) (lf 25233924212))) (node (node (lf 10805715085) (lf 954863185621057590) (lf 972885282792177702) (lf 10805715085)) (node (lf 1499191) (lf 125351037157416) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 9372062992111659581512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 7674521151578461880332) (lf 3277079) (lf 3277079))) (node (node (lf 14564139157) (lf 1144030862645379156) (lf 7674737351848366751806) (lf 14564139157)) (node (lf 5570601027) (lf 981901273039798316) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426148) (lf 8634085152666482901082) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408193) (lf 7674539170375017906196) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 981884780365135900) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 1035944469373550644) (lf 119311039013061) (lf 119311039013061)) (node (lf 13503516619794991923246) (lf 828739306377019400) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391851) (lf 6494019608349008805910) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 6051252716781923729434) (lf 1138821)) (node (lf 29140078338053) (lf 1053952271081603100) (lf 29140078338053) (lf 29140078338053)) (node (lf 1053962173196812426) (lf 1144014369366474806) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1007735) (lf 6051207670890045292552) (lf 1007735) (lf 1007735))) (node (node (lf 80999653353768227677749252) (lf 125351036780555) (lf 828759099465662500) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 136347495333928) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 1117012562409111616) (lf 117112082825364) (lf 117112082825364)) (node (lf 140203773386943) (lf 7231979435594699227144) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 13422362631) (lf 8781541985277836836906) (lf 12013707411)) (node (lf 135802505322647) (lf 1144042956669141032) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612367) (lf 136354072559706) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178789) (lf 828752500785184780) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 1144040758250029158) (lf 999917877820375110) (lf 15944730714125)) (node (lf 125908377215173) (lf 1144037459110920236) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 101164197568520) (lf 16577847527) (lf 16577847527)) (node (lf 3244363) (lf 972868788909555732) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 7674737332057157451802) (lf 1409359877)) (node (lf 56628003282983) (lf 1117009263874179100) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040730831) (lf 954863182332723254) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 6051252706886319079432) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 123151745122315) (lf 7674728330355460833316) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 128649974513704) (lf 16040583343) (lf 16040583343)) (node (lf 15101272265) (lf 136352864600136) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 972888579313844232) (lf 3514795) (lf 3514795))) (node (node (lf 14295408787) (lf 1053952273296474184) (lf 8191246178216592326704) (lf 14295408787)) (node (lf 12819259547) (lf 100061329932332) (lf 12819259547) (lf 12819259547)) (node (lf 123710025179345) (lf 139654620758136) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326251) (lf 855785093665898508) (lf 3326251) (lf 3326251))) (node (node (lf 6375596059) (lf 136347495235612) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1116992771199516724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040037) (lf 936838890701586468) (lf 2040037) (lf 2040037)) (node (lf 3359063) (lf 972886381095862292) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 100064618266652) (lf 7305676353091263610912) (lf 11074183301)) (node (lf 26940786663461) (lf 1117015860944044060) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206729) (lf 9150566945342316298294) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 7231862342004387381256) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 119852807651339) (lf 855785095410728998) (lf 1187857)) (node (lf 3557187619) (lf 15435874344) (lf 3557187619) (lf 3557187619)) (node (lf 122060489244826) (lf 8634058121173113978952) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211535) (lf 7305577262904345001996) (lf 3211535) (lf 3211535))) (node (node (lf 14563860629) (lf 15704612970) (lf 999907981276201030) (lf 14563860629)) (node (lf 17114325167) (lf 1053952271081603116) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 1053962166686400598) (lf 15772459235) (lf 15772459235)) (node (lf 3522869) (lf 8781587004781436207116) (lf 3522869) (lf 3522869))) (node (node (lf 35736342749213) (lf 116553870114844) (lf 35736342749213) (lf 35736342749213)) (node (lf 1477224663142154248) (lf 1117002666804314164) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 130857655943338) (lf 1071961172771455038) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539297) (lf 6125057705276382412822) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205138888510980100) (lf 9060122664) (lf 8191237162221244547104) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 119852807585832) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 14227767360) (lf 14698569923) (lf 14698569923)) (node (lf 136905708208312) (lf 7305676339897124077576) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11879456905) (lf 1008906378532012043) (lf 972886382303821862) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 1008926169741606952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 125358553464916) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 828747003226963980) (lf 3195163) (lf 3195163))) (node (node (lf 14564139145) (lf 126452897726550) (lf 972891881472655422) (lf 14564139145)) (node (lf 13624713411) (lf 1053958868151468076) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 9371972930014716657754) (lf 15369789637) (lf 15369789637)) (node (lf 3522881) (lf 828750302298767380) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 1053942375476805660) (lf 6644097059) (lf 6644097059)) (node (lf 119310502109321) (lf 125351037157428) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943847) (lf 972854494452875272) (lf 16040943847) (lf 16040943847)) (node (lf 3211631) (lf 7674638250666331865110) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 118759605059606) (lf 286725)) (node (lf 11476983971) (lf 125351036977180) (lf 11476983971) (lf 11476983971)) (node (lf 14564270217) (lf 1053962166686400564) (lf 14564270217) (lf 14564270217)) (node (lf 17114718415) (lf 6124985639985762959368) (lf 17114718415) (lf 17114718415))) (node (node (lf 900799099506311300) (lf 109960491499560) (lf 8191246169420499304480) (lf 900799099506311300)) (node (lf 59926672416781) (lf 136347495268392) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262509879364) (lf 15435874368) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007709) (lf 7305703361494888349704) (lf 1007709) (lf 1007709))) (node (node (lf 7674638256168252833928) (lf 1144014369970962486) (lf 999917875672891430) (lf 7674638256168252833928)) (node (lf 101717107957911) (lf 1026943867054456872) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418639) (lf 14630469718) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391773) (lf 7674539165976971395084) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320429704) (lf 1117012563684425818) (lf 8781541999571487998020) (lf 972878685320429704)) (node (lf 15235342531) (lf 125351037157420) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 8486529217773582450784) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 972865490374623252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 3391869) (lf 7305631313796454940698) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 15033171996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6376005711) (lf 8412616117599299239990) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 7305586267904576503816) (lf 1007699) (lf 1007699))) (node (node (lf 9664831626) (lf 136348770959400) (lf 8191147092427720228900) (lf 9664831626)) (node (lf 7449468967) (lf 100061329932328) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907479) (lf 1053968763756265536) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162371) (lf 8781505937789120135176) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 954873077803057163) (lf 936849889374634032) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 426028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9371954918371161129118) (lf 136354475212896) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 7231871351402665394188) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875818004) (lf 100059182333980) (lf 999917878491463760) (lf 10478164982626875818004)) (node (lf 8412670170696942895236) (lf 1144040757645852716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 738671711003901972) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 7305703368091958116372) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 100064618266635) (lf 7305649331493499338784) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 128649974693916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 9371900852629469298742) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 7010483398720960593928) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 100064618266676) (lf 8191246171619522560036) (lf 1695889)) (node (lf 35737416622121) (lf 981894675969933352) (lf 35737416622121) (lf 35737416622121)) (node (lf 52233044189267) (lf 8634031099575349706824) (lf 52233044189267) (lf 52233044189267)) (node (lf 3227913) (lf 1071975467697684488) (lf 3227913) (lf 3227913))) (node (node (lf 47832446984211) (lf 1144024265575612488) (lf 1071975470382039088) (lf 47832446984211)) (node (lf 35738356211759) (lf 109955995140140) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958062240) (lf 8265123246295321624660) (lf 123709958062240) (lf 123709958062240)) (node (lf 3506477) (lf 999900281742016524) (lf 3506477) (lf 3506477))) (node (node (lf 10805829787) (lf 109955994976284) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 119852807749684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084363) (lf 891803993939427366) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359067) (lf 5903651740395191353366) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1138716) (lf 972874287273082912) (lf 73735)) (node (lf 1333088032240467976) (lf 1117019159478976540) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5839167571) (lf 9371981917422762115126) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 6494001586253917896712) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214731785) (lf 136348502523956) (lf 118759605190694) (lf 2214731785)) (node (lf 12282388627) (lf 1026937269984591912) (lf 12282388627) (lf 12282388627)) (node (lf 6241869909) (lf 9150593976835685220424) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 8781316788803793485836) (lf 3178773) (lf 3178773))) (node (node (lf 14563860617) (lf 17046683655) (lf 122060287705182) (lf 14563860617)) (node (lf 35738356162593) (lf 15033172012) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1117018059967332438) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 972859992816402452) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808796176) (lf 126450682724380) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514274869385) (lf 15301640244) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693613) (lf 5460866824533992112136) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 7305649325995941199894) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 7674728322658879438870) (lf 286731)) (node (lf 8338730055520019054755) (lf 139646432968732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328513094792527882) (lf 1117018059967332404) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9372022478413690945710) (lf 7231790284410349322248) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 614411) (lf 116553870016523) (lf 1071975469308297248) (lf 614411)) (node (lf 11068532859376786292748) (lf 109955995041832) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308438262509764628) (lf 1026937269984591936) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2089087) (lf 882806691161735176) (lf 2089087) (lf 2089087))) (node (node (lf 3422724115) (lf 1105984) (lf 972874287944171562) (lf 3422724115)) (node (lf 101717107859607) (lf 1144037459110920232) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658228184424395685918) (lf 15704342614) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522845) (lf 828750301761896460) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 1053965467167572064) (lf 1071975471724216388) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1026940568519524396) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 9371981942711529554020) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 7305649324896429572116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 3506557) (lf 6493992588950267789338) (lf 1597579)) (node (lf 125355399856260) (lf 16643981340) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 12214517814) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 5903651732698609958920) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 100059182366731) (lf 909828290805055524) (lf 647185)) (node (lf 12819243183) (lf 1053942375476805672) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 116561655005256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260675) (lf 8191237149027105013768) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 981894679258415176) (lf 7305793455477668479024) (lf 29139004465171)) (node (lf 16644513974) (lf 123151745187884) (lf 16644513974) (lf 16644513974)) (node (lf 53332690051105) (lf 136354743648356) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424553) (lf 828755799320117260) (lf 3424553) (lf 3424553))) (node (node (lf 1302559) (lf 116553870016540) (lf 1302559) (lf 1302559)) (node (lf 47833655337027) (lf 100059853537332) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143297191) (lf 118757591572506) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277139) (lf 936849887495585812) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9463472261) (lf 123154362793995) (lf 6494001599448057430048) (lf 9463472261)) (node (lf 127005338427555) (lf 1026940568519524380) (lf 127005338427555) (lf 127005338427555)) (node (lf 53331750363153) (lf 1035927976699150390) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 972865489569316872) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 109960223064116) (lf 999917875538673700) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 1053952271081603112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825608357357961242) (lf 1035937872303800392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 6051198665889813790732) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044239291965446) (lf 14630871130) (lf 936856486981271620) (lf 10256777044239291965446)) (node (lf 69823350956063) (lf 125351036977196) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 8486529211176512684116) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 7305793435686459179020) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 128649974349852) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 139646432968756) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 118758665314346) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3318163) (lf 6493974572352735019030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 123154362794012) (lf 118759605141536) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 3490021416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 109956934729792) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161204) (lf 7305658325498614562824) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5436088337) (lf 900819990092513334) (lf 8191210143922015158310) (lf 5436088337)) (node (lf 1387172460461703188) (lf 1144030862041055272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820701) (lf 9150620998433449492552) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 6493929530858903093260) (lf 3162391) (lf 3162391))) (node (node (lf 14563942549) (lf 1026937272333533268) (lf 7674728344649111994430) (lf 14563942549)) (node (lf 1597507) (lf 16643981356) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1144042956669141078) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 7010456383720266088468) (lf 3309887) (lf 3309887))) (node (node (lf 15100813457) (lf 12214255644) (lf 15100813457) (lf 15100813457)) (node (lf 14564270279) (lf 17046683700) (lf 14564270279) (lf 14564270279)) (node (lf 61030076833839) (lf 6051162634893771505672) (lf 61030076833839) (lf 61030076833839)) (node (lf 3457383) (lf 7674593214670058078230) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 8191246163922941165590) (lf 548899)) (node (lf 29140078370853) (lf 981894675969933340) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982089117834) (lf 900819985864589366) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1712305) (lf 8191020976244990836744) (lf 1712305) (lf 1712305))) (node (node (lf 1663115) (lf 123151745089547) (lf 972868789983297572) (lf 1663115)) (node (lf 3288719403) (lf 119852807651368) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708356) (lf 136347495612480) (lf 118761551708356) (lf 118761551708356)) (node (lf 14093884496544902398014) (lf 118759604944904) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5570224147) (lf 119855827861568) (lf 7453376411968333201450) (lf 5570224147)) (node (lf 100617327796375) (lf 1117019159478976552) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195679) (lf 125358956118106) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 7674566187574735667212) (lf 3244321) (lf 3244321))) (node (node (lf 981871590588432522) (lf 1144039658738401380) (lf 8781560015069509140550) (lf 981871590588432522)) (node (lf 11953868501719538221060) (lf 1026943867054456876) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911075) (lf 666607519493423112) (lf 16040911075) (lf 16040911075)) (node (lf 3490121) (lf 7231871355800711905300) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 891813891624452122) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 1026937269984591900) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027448523) (lf 126456051843126) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 7231817306008113594376) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 116553870049291) (lf 7305766427282834440228) (lf 385055)) (node (lf 16040452267) (lf 116553870213160) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 125357748158536) (lf 15101272277) (lf 15101272277)) (node (lf 3326211) (lf 972886380290555912) (lf 3326211) (lf 3326211))) (node (node (lf 46732801122309) (lf 1035937874518523976) (lf 7453376415266868084784) (lf 46732801122309)) (node (lf 1466523) (lf 139646432870444) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600452128) (lf 139653412798566) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195179) (lf 7305703363693911605260) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 125351036780572) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 981884780365135924) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040039) (lf 1071944680097038368) (lf 2040039) (lf 2040039)) (node (lf 3473749) (lf 972885281584218132) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 9060057116) (lf 7674593220167616217120) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1026943867054456860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502259728) (lf 8265123229802647207990) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 6272631650169745866760) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 116553870114827) (lf 7305703377987562766374) (lf 1695903)) (node (lf 11879694480) (lf 14630469672) (lf 11879694480) (lf 11879694480)) (node (lf 122610245001371) (lf 8265123239698251857992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 828743704692031500) (lf 3293453) (lf 3293453))) (node (node (lf 100615985488019) (lf 15301959780) (lf 909835988728627270) (lf 100615985488019)) (node (lf 12819292335) (lf 1008916274136809516) (lf 12819292335) (lf 12819292335)) (node (lf 6913024067) (lf 9371999948313946046548) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 972886380558991372) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 4295393308) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 1008916274136809524) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 114361558327376) (lf 129207851638955) (lf 129207851638955)) (node (lf 3440993) (lf 7674566193072293806102) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 9060057128) (lf 7305793446681575456800) (lf 1122313)) (node (lf 15771984035) (lf 360488) (lf 15771984035) (lf 15771984035)) (node (lf 14698586323) (lf 1053952271081603136) (lf 14698586323) (lf 14698586323)) (node (lf 16712130777) (lf 6494019600652427411464) (lf 16712130777) (lf 16712130777))) (node (node (lf 11879456909) (lf 954863182198259723) (lf 8191237165519779430438) (lf 11879456909)) (node (lf 30239992635415) (lf 126450683002920) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001999) (lf 14227783764) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 972859992279531532) (lf 3293463) (lf 3293463))) (node (node (lf 12416458889) (lf 119855827861590) (lf 972886383914434622) (lf 12416458889)) (node (lf 5033746499) (lf 1008922871206674476) (lf 5033746499) (lf 5033746499)) (node (lf 13134604253569890156580) (lf 9150593986731289870426) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 972862191839690772) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 1008906378532012060) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 1117009263874179124) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538449985582) (lf 7231754255613330292744) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441003) (lf 828755799991205910) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 6125039693076896153626) (lf 1204357)) (node (lf 55528894341157) (lf 1117002666804314140) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478159274122) (lf 109963377180726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 6124994647185017716744) (lf 974947) (lf 974947))) (node (node (lf 9887580933094851559428) (lf 126452897726504) (lf 7231916400593078714404) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 139646432870440) (lf 3154468903) (lf 3154468903)) (node (lf 118761551593620) (lf 1117015860944044096) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204243271902) (lf 7305766411889671651336) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161191059) (lf 13422878792) (lf 855785096081817648) (lf 14161191059)) (node (lf 135801968320663) (lf 1144050653250650152) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202699612319) (lf 139652607492186) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 7305649320498383061004) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 1117021359777448042) (lf 1071975471858434118) (lf 18143888187405)) (node (lf 125908377182341) (lf 1035953265466703916) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 891787500862357512) (lf 16040911047) (lf 16040911047)) (node (lf 3293515) (lf 8191102047635353419796) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 972886381498515482) (lf 2483101701)) (node (lf 56628540153895) (lf 1144030862041055260) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 8412670160794827784246) (lf 13893198023) (lf 13893198023)) (node (lf 135255098540210) (lf 6125039683181291503624) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187979) (lf 125351036813319) (lf 972885282657959972) (lf 1187979)) (node (lf 8781505959783715651750) (lf 136347495432232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711950553) (lf 139651399532616) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 972891877848776712) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 1117002666804314119) (lf 8781541988576371720240) (lf 14295408773)) (node (lf 12819194011) (lf 981884780365135916) (lf 12819194011) (lf 12819194011)) (node (lf 123710025179297) (lf 981901273039814740) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 882806691430170636) (lf 3375405) (lf 3375405))) (node (node (lf 4228112407) (lf 139646432772124) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1144014369366392884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876169) (lf 118758262661156) (lf 1876169) (lf 1876169)) (node (lf 3408215) (lf 8191246162823429537812) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 9060220956) (lf 972870988738150432) (lf 13221666949)) (node (lf 22542605918217) (lf 1144037459110920220) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085524113) (lf 8412724203990356328502) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114800375) (lf 7305649318299359805448) (lf 17114800375) (lf 17114800375))) (node (node (lf 1140957193) (lf 123154362794036) (lf 882806693175001126) (lf 1140957193)) (node (lf 3557187603) (lf 15704342568) (lf 3557187603) (lf 3557187603)) (node (lf 122060489179290) (lf 9150566955237920948296) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244303) (lf 7453151215494289850380) (lf 3244303) (lf 3244303))) (node (node (lf 10805764233) (lf 16643981319) (lf 1071965575314260038) (lf 10805764233)) (node (lf 17114325151) (lf 1144024264971190316) (lf 17114325151) (lf 17114325151)) (node (lf 15369789635) (lf 1117012562409111638) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 999917873928060940) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293663) (lf 5771788316) (lf 53330676293663) (lf 53330676293663)) (node (lf 1477224663142137864) (lf 14227767348) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 129207784521898) (lf 118760410144836) (lf 129207784521898) (lf 129207784521898)) (node (lf 3375461) (lf 6272631657866327261206) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605864921497911300) (lf 3489988619) (lf 8781532972581023940640) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 123151745122344) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 704576) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 972870987127537672) (lf 1040507) (lf 1040507))) (node (node (lf 14026940553) (lf 1026920779659116598) (lf 8191246172719034187814) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 1026940568519524392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701855) (lf 126458065109076) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 7010456379322219577356) (lf 3244315) (lf 3244315))) (node (node (lf 828750302433935496) (lf 136348502523990) (lf 999917877283504190) (lf 828750302433935496)) (node (lf 14161584323) (lf 1117009263874179116) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 9150621008329054142554) (lf 15369789605) (lf 15369789605)) (node (lf 3547567) (lf 7010483405318030360596) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1116992771199516700) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 139646433148980) (lf 13490495625) (lf 13490495625)) (node (lf 17114718443) (lf 5534689829625983565832) (lf 17114718443) (lf 17114718443)) (node (lf 3244399) (lf 972874286601994262) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p36904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec30c40bd8dc202f2985c16506554c26082843901b54c1e08293058876036a981d25d01414c0629884548ddb200437652ff86ce079a97ec3d508a54bee2d08254a5f3023493f52f7a4a61b0a35ac067011e1ad496c52f58dfa1e1a20dc09708354b4603983eb25a14a9695281eaa58f0ddc9634d759b0635d427c8d5ca4bf497c05e523f853e48fa979c7a308ad4bc63c3879b90461e6a930c0950556036a36dc067017a1b6c41086c300fe001c95f4789817a49840a646df817a1b6c36f882110221b0c3c4807d00120ef220fc097083d4bbe03982ad01b54bb61eb8450a5cb06ec04592e4a59b019c96652eb86ce280a974c43b0a551ca617c8728a5cf112429552e582264b8e17c927e883710dc20d52d5a5aa107a970c03b01414b7e2c685f88dc702f437192dd8f9e200c2fc52d98846019c1bb92d8a5b7019c96cc3d5077d4b5e05e92230db54b4e96980bca5ab00a406d52d38dbe1b1c03f52d18b4e0f2a967c54308c54b36004807ca5970fa423146e58dca02f2964c06702994b1e2e58410a58b14c48e452c38d8e1e9a960c6db01794afe11982468edb1db405e480b9052202c31852bd8a5a115a95dc37b092a0e8a95cc06704be00fc03d474f8d8e1d3a95bc52d08c54ad6073826105321ca2959c36705a94ac62988456a4931a442fc472980ce49b43e78729048a004c0039248a4db019c36586f724d9497e92f82488edb1b84400876ca49b02f492681eaa4a3006405e92510d551cee3e7873a8f0720443c1478f8ee21e3a92ed25d01794abe02c92ad840208a236ec6dd0179472605e845723921b6a955c1ff0e014aa636386d2a54f044c0a5523780e648da136c08d04d94a563209294a41b0b241b6472fa41a1cba952c6f30e2d4a8e3d687710db10f1603a843906f60f1236bc73b0f9e1b5a950c0f705ad028e04880f701454a7e40b8776a53b0ab412946718ce24a6e34688151052209a94cc7590e63201c39846bd8d7a1ee291bc2ad246d4a5e8fc8534a52b192c3385293906e1f2641487c8a5231bcc39c48179032205a947c6e301794a3622e854ca5171f143ed883c8f6720a43d946978caa13e434b4833906a20cc9125289887a036a943c0f30d714a161378737817a494439b473590421cd2941c1f90b1a092a392c8110e494a0638b86c790221b1a93ec06b04c249f293fc069017a49840a85267812e106a368c6d124ce0b4293ec03d00f549ee41186d0a47b48f416851c18c621a348e088088d831b0434b52438c62490c3ef40a380b2028a93cc8230e6d497e92f8724a4e301ac938525d8db62084367472181c60a0c16846b98122013c05146b58f1e02f435c86e48d531c8439486a90d6a1b0c3c6925ca4ef1b7c05e525da4ba01fa93ac8110f1149ce39487cf0f1949c60fc8246a4df0ddc25283c2a4db01ec002814aa4d7014c8e952698da2499e411874ca4cb025c21b80daa4c7498405e46b18d6202f2379c8110de54986379925f90221b7a358c6b10dc11d4635a8750a4bb00241df525b8bd62cca377c8210ddd4966034803f01ce48ee03d80bd24761b0a380c2b900e60c2412946f590021c02358c6b10dea052a052c091014949169228720a4af06e40a5525590421c8237ec8230df9494e4108784a4a3208c36e524f8e2607a2926d23b0e25492e06182d68e4f1bd44008726a493052c03d92478dde491641086c28dd3208c3745243906a2022920c6b50e511fd641487f484671ca405e86b50dc508ae1158021046548fe0fc8244a47b02f43a5923b90421b6a91cc073057248de0ff8252a46b01cc15c81ff04a948ce3258695237346e4337523180ea0dec1e44825804600d411443f980aa0fe2360c8330d822094346522f888a14aa8ddc64b23751d9e30286a08d7f1afc3b3522d8412082c31f522b847e3fc235ec6bd103948a6326866ea44f04b40c052258c96483a3aac8290ea91aee40b86bb0eee0da2911c6a90f46114a910c10303e1487e32c83b709554876196867ca43703642945219840a00da90bc6570d2d48561b582ff0ee71dcc3afc8350ebd484e3d988290fa948460f1836aa41f19fc34b47578eae0dac906c6bb0eed482e41988350ea5482616d9207847e0bf2406c80d0c611ed640c87b4a40b197c35047c7906a1f1a901c10105ad480625587b10f7b20d43de51ff90321d5a8fec2b304f147ee337853323f3205c40c87d6a3ef195c1a582fca3eb19142338486a3e7007c01983a2a3e33d441419132a38b0e0c8e251ef8186031c291476990421da28f6c075078947ae3c591e990021bd28f3c3c723cb16642d1863ea3c703340698036a3c31a343f188191055081610182050c7d477e03a843f0789477622480daa3b710ec8ecc1cd0a45475e2118454a3ab030406781f0a3a701bc2028086a3a3197c33e51cf81aa07c28e6c06f01fa021a8e5c06f07fe021a8e4c8210f45471604b843f082d149604b837d2389148629280d70a410fe603780ff07f2021a8e3c06f08720fb41e351c5886e105a8e1c68d06d2209c4148774a38320d441251bf8c8219c42ba91bd902a1f8641487e088b3116422f80daa37719c434a91b9902646de41a8832a36b04a40cb46758c8219d2339c6410ca219ca8d9c47908f600da8d8c2070566096a8d7c4e50d0613cc23684cca35b08fc132466f8c8219ba8d5c3b707b1) (ReplayFast.packedGroup 6 0x10c03480e12792208c9e5c6ef0d9d4f260cf809ca78f0a6c1b38350a78b158c2ec53c385360d9c947876f06a14f06071804724dd4efe02083d3077e4ef697b807ca77744ec9dcc3d322654ede04985190a2a036c0128196a76b13548da53b3897a152a9d8c0fd239701548e553af837e0be40a553ad8b020e941d483fb09314eae072804701414ea60298407010d4cb62b5932ca74f131429153a5887614a28d1c58b101516b62d68427086246422d6d1a3084a46522d4c5a90b5a18fa9d1c68f0a550e1e1c383850c7d4e869228246a73f0dfc1d1539d88720f1a9cdd29104e14e66303869ea72f0abc90146d58dea1b5404f539583ea4ae49228244a2c310a4212916122ae167c1f283c6a727109c3ed539180e2075406d538580760f5c9c2538f8d9a1eb422b538d8ee60da29c5c60b0d3d493e377924ea71317fc2ee538785620b5a989c07126254e169b1807ca70715442bc538181b2118a9bfc01b01494df602b80a4a6f70abc0ec9306a3bb07648ee537986e20ef29bbc60101b5046608c8158a6eb01841d1537383d2027c93d8714a6e30dfc1d3536f888a0f328eec2bd23b94db622283caa6d715742ef46eb8dd61b4a9b4d28103d14d9e22291eca6cb00ec03d46d781da067c02186d6a6c71b1493d809ea3a703fc8e946d784fa1b5a95dc05f25754d861f591eca6bf10e48f6535d85da1d543ba8368a6b70f948f653598e4e092a9abc14d26ab47a435753538872118a9a8c5bd04554d3e1bd91eca69b00d41d2534b894a05429a4c7db249d4d1e3e785f6a68b04ec37686aea6870dec1e65341804e08a299fc58507994cf61028230a6771b1c03f5339888e0dec1e353378d6e1d4a99ac371077d4cce21c83cca63b0dec1f283a6a6131a7415e8364a60716041d352fd879e118a976c7c50c614b9602c92daa5c3044c0d886cf0df6063296dc0f901491b5e04e86d704dd4b2634692c78efa0daa1bfc38106fe18fa960c1bd0fb54afe03d924724ad4ad617e92b38ebe1d4a958c80f0fb214ca941c10308c50c861908637065149ce93983be86ab070c1aa5249886a4922937c0892605497e03592bea4b301ac92f46c18cfe1b028f3c07523cd48ce07892fc8d6b10ac35a46a980da1aa290bc1b324b146ee07592ec906b109c958483185364aca417c08f258d20b615292e4905701b49414829885a49ba413c67f2375208e0d9931c904301d4984481983664b22408c1b32569203621292da90130224970480780ba08a2402c67f2465200e33f921680ff019c03f407b80ce01ea03ec06700f9020603380808ba31a042e845cf8d02173a2e6c6810b99133634184cc8aef190c2bb45798c8615e20c6c08b03190916035824481430224050426f811a09ba0c7c08b031d06460458190877f01b41df409d81120272207c08f081d0ef603683bc878701b41e143c180da0f02125c06b0495091e0358246849301ac124415180d205420a6c0690299053e034814e829701a40a5440d811e103204fc089013d0bc632382f085df191c17742f38c8e0bca245c6450915123e322848e891b191424644898c8a1222176c64705d909c604682708823023c20846938cfe1a4a268c68309a1133e34184ce890f191424346958cfe1a522bdc6430af515ce32185728aeb190c2ba4801903220323f6c8190fd91f0640c87c08f2720643c9476390321d8a3f1c8190fc51fee41488088e8320a43a0470790521c1a356c8110d591bae40886ea8fb7208496046a790421a9a3ccc8210ff51dfe41087988efb1dfc3be475d8efe1d723a4c77f0e911cce3bf87328e1f1dfc38741c58fb607123ecc7db0fb11f163ed87c48f731f6c3dc47978fb61e5a386c7db0e191fe640387f88fdf201c3f74795900e1e523f2c8070fc91ade41a86b68fe720d43f947e9906a1fa23b8c77110091f463b887d08f5b1dc43d647cf8f9e200a23ac80108e91f3640087cc8e33200438c46ab90461aaa3c0c8230f011c7e411871e8d1b20c4346480f905e1a32404c8270d191ebe416868c8e2320ac3464631901e18c235bc8090c6111d63d78474838b1c440e240198d6e0062359c6b300311abe35780188d5b1ab400c46ab8d560062353c6a700314cc60dd82a106a148fe035923ea4af044c0349256a65f06c499752d188724b4294ec07325391a5e33f8696a3fb02548fe4417812e105a054c0910151094e03982528833025c20c441d812e107212dc07304b5095e039825684ab01cc12a425980e6096213cc09504f10f1e03a83c682b301c40ac40a78122029a043c06f010d46d604991b4832f024c0cb43c980ea0f221e5c0750795477e1c191dea39b014c8e6526b81fe49aa8d8c07323610e362af838ca65f022c086819903194cb62b48036a6571d643a2c8070e8949f6074927ca6530a6c0768367059d4c9e12e82d0a54f06ec03582f9254d476e2a091da8edb1e8c22a43558eda49fc0a885050dee1dbc1aa476d8a0614043b68354879b01d41e653258de61daa991c53f039a14a2990c5ff0d491dbe3e7876ea63f13e45c147a18ee21e8237dc8210df508ce119824aa63b042c0a5531b8126074c9835319823600da98bc5c1065d4c560ff82bb25f701cc97d53138392036a988c1ff045d054e0a9812aa447030c063852a8f0b488c3c2530d80de4c32987c0d50a554c3602980868dc3)) (q (ReplayFast.packedGroup 6 0x260ca9480d1019e2454a98832d06ca23e41a5900aaa632454a9491052a5654be196889111f22364130825f05f254b617b935caa57260c06880cf00e60cb448a836511f2450e1a590eea20b01cc32f869f2286184488251439122197ca95869f04c2184c32f869f0c22450aa95c65f0d3e01bc3088ec0aa530ca48b3952781a6033c33e865f0a515496125872702a145ae038806f1c5a0be475243298cf60ca406980cf00e614a487483292a4a033c06985290cf601d48b2861122ba16348b555258cf60ca406980cf098212ec2948029003616dc2de893712e226541d3839522a5548e1a588032a430da4a8fc77d107d5446a3d95110fb554761db8890aa370d14902551980e601c41ad82e30655545e039806f1cd243541319090aa27098412f909caa1323bc11f89368653197c26084bb0cf60ca4a845511868e0bf244dc891076e2212194d5110cbe16dc2de889b2a1e00a400d83a700de545c194893712e226541ca8e8f04be42aa194c02900360e9c11f95130651545e03a806f1d22097c85655138b1a545a194c07300e2544c19488eeaa2f01d4039807100de52f41db869d065223e244dc02900360e9c03a8891110a223444f889b076e0e548a6551584c2448aa89c937047e0d6c477551180ea01cc0378029003643848728e690c2e16f486a83a721be543c1e9909104c62212a87c01b004e08ba3e1c7950f85543632c92ed243d542e2de822eaa131a7c3089164aa0f034c0608462aa0b1b243c583d5259a0ef29e3c1b5278d540e14c925e8d531aa41235215837206ec90a55018c7218f410754ff83ea53f61538246a9f7114499dd33b0f4d478e8f183c6a9f3111c1e354f78b4e51f2a7ac0c7018a1a7430754f386fa105aa78c6670d4153be14e80e324ed53b69168252a9d7103c2fa87cf0f3d53a62658190a9cf06e40898150a9cb01a40e0928ea9c7135c8e254e1853e092a092c12502b1537e0798086a9bb091ca6dc72b0ee217d2a4fd49f0be953661cf805d0b05535e9fd8674a9ab110c2e9838b0831534e3d787f90b9921f643e889b042e238243ec21f043221f2a68c07304aa00b406d54cf902a1f842b954cd8c0a199434f54cba9460bbaa64c395298f154c2b954958c42188ca4a542b89d650aaa62c5e704320b2414954c386960daaa60c4b7283952fe02d80a8a97b455474d83d322bd52ee73490df07a64382a5cc7e70e660992a5bd0d321c6172c87554b5897619f29d0d3a100fd14de2788536a96719042768670a9631ef425654af868a1d9e33287669e5f0a0c7975451a8a214d2a56c4bf0cf952ae9aa8822a95318c43dc84869edb3df47b6819b1dad529e7b782ee929f13a44a754a58aea528e3f28758a9430b6c177549f8f9e4a3aa4ecf7903363b3aa4dc5530ae9526604b80930a2a137a4aec097012a17942f3895ca92f11a42445489812e024ca4454958912524e17794918eba1eeaa44c47709c1408e00e802d0451165e2cb863e9eff1ebc3f2857292bb25749b589569e23025c04a93889dff3bfca448f7f033a3c4277fceff20453dbe3ae8f6ea91f00ec03e92a910113c1e0cf81991e0d5016a028710a91b508c243548b8bfe18627b7c81f0cdd3bfe7b7819f1dfd52260cc819b1db13c660ce8f18a90f0acc1038254a90b491c0a55483855a51f2a40c6470eaa1fec14482f2a8ff023414b928ea8fb07fc12a52f188560ddc1e192f1082151ee03581f50d4d51e621783770b1a0f0aa3bc1130f1151d6047842d0fb551ce07180ed1bd951c607b80a4a8df194c34a546d820251ae0e580daa8d30404a33c1cd01b5519622383ca906720cc40954638aa646fa8ded1bd0cdd51862a9857892a7247c1ca8952a77b4ef41de5293a526133aa2fc4170bc10c0e08180f51dc10bee17d86230605517601d809ea8b7132c206545984fa4f02a2bc1b902260632a2ac2af05ad514e9618452a8a31f64407544f8b9617daa26c095056a036aa25c10b02263b2aa24c6ab0d891e260348788a88f09f40fc826ca88b0184a21c581045d51060308036a87f07dc13f826ca87b1594334863e84df0a5c0fb827b04dd50ee06c80c704aa00840435439839e04840ac43ab887e0eaa931c1b324c6053aa1bd1ff0eed50d611f90dca86715442ba543188ce1222a17c7e90fbd50ae233942aa85b1f6441e542b8d2e12243da8838a85311dc24b5427896a50721d5c383078d0e861d080230755509616d875d05d9508e3dc880ea843076c2a3541f89ea139429a541d88ee12629f6c5e327d9506e3168572a83311dc24e541789f214d2a0ac39d093d504e16d834b05fd5046a048488a81f15742ec540d8f6613e43ea8532a8170e3c24b54098f72501e40e866ea80b1ed424454038ac2157c01b53e989da4fa2a00c47709b54f7e27393dea7ff182406d53fd8cde4fee94f836aa7f312dc2a253f7826a06aa9fac68d0c3a19ba9f9c34527e317fc35053ef840209e29f6c08f011a17429f5d3e30e114fa6045808927cf078c0d453e58f964f8e40b866ea7c310ec23080da8ba3154c2e853df88d213423c6c06b0f1a49d492093dda4ee003c12353db811e10bc3ed53d9812203d406d53d7803e08a29eac37b07c647b29e9c05b01494f4602e822ea79f49ec3c352f7877e4bdc03f53cd838e4ed2982c1cd02064c128f5c069094a20a48f58150a793) (q (ReplayFast.packedGroup 6 0x365e03a807321f9122eac083cf00ea01cc03780290036122c7cc8e111b2e3eeca938e17074a16047068f8e9c2f122c03a8d971f76366603a8fbd2a4e0f3c4c74d9780de01d42458fbf00e23664ac0848b00de01d470880731f32185c70c8fa68917122cac083cf1b2e541c70b4e1984c2225270bc3d307aa3ed470b95591f21385e0398f9b1c1b097c44a4d97879e122c1e983d52b02030403980710052006c6cb8e0d1eca3e6c7da8fc30a7e3e1407381b3096e4c0c1d38f910ade00fc0fa825f25721b14364871f0e3208940f480a51dc2066c13f8f7506723e8a706c07100de366629e85410301365e7e28fb9131f00a400d8971896e0e8a0fec1fd03f61ada413c66f0d6e204a245c06f1c16122c701817b1c29122e03780731c0e385c0388dff079e01d403280290036076c0d98181131e14f425f84b71c26549c21283d101de0e9c981857d1c0a07d44138e190b1a0a9c24585b30cca19a4a9b8e0d05f2211c119482780de01c40ed81810a7a384ca9384b7079e00a400d83a701de0f4421284bf1bfe209c1db85b50915209e2f4806f00e6381c0388dff1b2e0194426897f2a923834413869d1305122e4cc897112fa128c25494090915263e038806f1bfe06cc6cc80731c0e385c6cb9581079e034c067807500ca0b8442789790a52148c4c884c3076e128c25483b308ee263424e86652a0e384c077866f102a1f842a7863f0b660b6434e880b1c1a07f415282f90465153e1c7854f0afa158c4c5898f0bc615caac1c78b24ea47a493b800d029956062969556aaff08fc451557d8d1e14a2abdc4631d7d55e62a985e30ae91e5e3cb881caaef21cc0f18918aaeb05d474a55738f361c8a113c1f5053200fc073881100f60bdc36186c505de495438f8227048e55c62a88572aadf0a94394556d84be228aab5c58127a155a6ab4825f04c6440c30b90daaad3425c86682610c2e4292ab3c463233155963aa82f2aac74564ab0c3d3229d557e1309120a60700a400d9302aa2f544ca8b555d892a130aaadc13b0906130aaacc5812a1d4dfe060937e8cef067c33b555785c2258433a881d0fb2218c276853503c6243a781cf03204e067478a4f03833e06647815555874a1604862825f1111554e377814aaaa3192c349554985f20a94931554785c2130aaa1c491098554fe1bb840ca8ef06e4a3b553781a2033c1b253bf80e601bc73980651d8e550415386e291cb01cc0378e7300e238ac33386990cca1a6caa088e51d4538be40a8ded8eaa0bb2498c87d1c06379c0cd8e0090fb21f46f6819d1c5d21f60cf81991bd51bae10f85e70af519de04f86eb02750ca615382991d36184c74042e1865221f433d82e109760f3c03a806f0052006c33b95371d2119de1e7806f0052006c1ea83d1277d18c64808e9085c321f433b95430b8224a432e84bb124a119c32289310cf65524424832900ea01cc038806f00ca00a400d88850b6e16f4a9f8933074e08fc2a890e11cd23fb46e190df077203ac0a3863100820b84a24807c8cef1704038887d0cf619dc039832705b20c841a289091262233c25d8925125255243ad877b00e201bc177954706d5553e3d987d52a9b13ac29a554b802e001c97b554989d601c403787b90fb250c429a9547825a55160ed817eaa871304477553f898224daa9ec04100fa0e643c086c4aa77119c90f553787aa0f5c2de83a7229954d60d987daa77f4efc747552780ea549ca98c3d507ae3ecaa93c07500de542670883d11c1d24061ea83d72299239617c8900910301d40378ec507aa467243ec32900ea01bca849527065a21f444888810b7a23942e095371d6d23960758891112a210c03a807300e2019400d8027045e23942e08885089a0f5480a85b70292227c87e9529a5721b0c12187da91cb01d486283d52a6121f603a80730036009c472887d07aa43f42de825f045e431243ec07300de006c0138e730b7a08bc73185b710f923962de80730036009c11788e5212e1704467821b12655426194807500e601bc00d80271d8a441c8ce83d52a62097ca8590cea6bb0b6c9ae53bf8b7a0e9a882c371277d425603a807300de39bc4cad09304c6435a47fc07300de39c484a826321b123962db85c12a1121f643e821b11fe08fc4ca487d918e08fc4724329aa520cb488283290b8221f2884c25d04be3a2a44dd4a305d921f6039806f0036009c2de822f113639cc88190970c2e184401f887d21b6442413180e9053a54f403d489b8036009c2de822f0b6e01bc44d953b04be54d475f553b80de398c86682612a75226e03a8881113e090c8d486112a82185c44d953f2275550603a806f1d8e163475b553f8036009c117807501d2226c862887d257254f63a782d0a353033c03a80712032466417c858d22fa4c248d4553580e601bc739801b004e185ca9a553b8036009c30b85bd045e4292a9cc25d113d54d6745825d2a16398a882c32900ea4674039910700e2406c8d391052a5654a406880cf00ca0cb4a9a8843110205240a382f92a7245fc1b2865f0d3e18542dd83f7228a227c8c6829901d209041dd83b900824942a9cc32900ea467488295378b6e22141db889eaa6b0984a99c61722890e5e3c0839691f723ec4c6823f112954c62e08884aa5701bc7625105aa52034406791052a5654c4196836522d623e2a98c071220a) (ReplayFast.packedGroup 6 0x437ca9b88df8c2e448238fc43100e601c40328fb51ec23e5c0e086172aea3e9476d80892a8112a624583cf0052006c1d18495074a3664254822301a60304038806f0b0212dc0bd846311be37fc701871f1c25237e039807107aa3d947cd8f91094a237aa87c07100de06dc0e08e1a9b3312a4245822300ea543caae8fbb1b3214c40bd8f829b3301d40378e111f82109c0388f6300e63e641e78029003605ec7c183a51b3216044278f8f04be485a7e0c07300ea3e6414c82a71f4e184c7e0555d895254e60ba848aaa1f122c8c9c3cf131e49c2254c3cf0052006c25483a29efb1d7417944a989520f3c245849523263df4a1fc5432a0d464e038806f2a8912a6245807500de12a424a8e0b1f5a0f547d744a980de122c11183cf00e601c40329193086212a47d78e95200a43940e084a5260605bc858906d007e097c073807b0d86494c377814f1032003400a9529078512a6111919300de122c27883d51c1605bc72285310a9201bc03884a91c45464e03a955d1f5940ee1db90fc9c2b193c33748df84be2242245c22309e240d470a90332076464c245854502da237a8c9d033232601d46cb84f100e2009c8cc913b202a0f5c21382610532460cab590c50a8a05b48428531109e485a8c9c07300e20f5488190192a6e450270ac22309e201c4a9c92711c2a543c7b34e15844655ec25290351c2a54e49389581232650fc7d4558189e201cca878f9caaf7088ca9c927109e201d4a878fbcaa8303a413082990fb61e24361800500f554e670a8075206a088c039807122b6401c87391292a6f1294a1fc261112138560378e971c2a49c61e795069c2b088c70a919389e2543a81dc0751c2a3ef41ea8fc29c2b01bc70a503581a2030416b503380ea55048ad897987aa458a46fc07100de393c75f8e2b0e3f14c4254c4a512f1122e03a806f1d6d088e24584a911be54e411183d50e3e185c819471faa72088c1ea848b0952237c38f9033aaf6458a38fc48b0952237ca9c822307a601cc03891930a8e1c7c83d901121ea4ee407381b31022098414c872905ea45c4a9b869d06660cc48c7903b222a10cc2c6808b10ef07e492f471f8916237ca9c807300e2009c38f8fff1fe255ac1308feb26fe3bdc14188768e3f122c25488df2a72464cac08073004e1c7c86d90672ad6039c0d990a525721b0c36487350e3207a403990db26fe3cec0cd90350672443c14f943e8e3f122c25488df2a72464cac08073004e03a438f90592ad606cc84b803f04c601ec364871903d207ac1b390ed06664dfc819819b1e59464e2a0816d22cd1c7e46f95390446098414c871e8af7179c10f82f3294615ea38fc3cf0052006c1d286110b6a160444f8843076a1634847921721a1088e24584a911be088c03a957b22b5089e14f9270844754e446f8075095256142a0908501ce01cc87e95810446460c020822700f6098430b93ba844f01c403a90150a8242140d980e700e643f406980d1019e019401486c30d921c640f5861722760a64408836705ea45dc1b293090a2a467c9ed84172325088e46f807100ea4054254848b2a7256142a0908501ce01cc87e844b004e0e3cab583d9218a1e4401f825f03ea4ae43f087550d8a1c7c30b913b1022089ca5082850445562612f9394ab0f0b041309094ab0b01d48ce5533aa66469aa9cc8df0952122ca9c957b2a8120ce4199294aaf705b42a6554180de3a5aa9cc4a90916237ca9580d30a82033c03a807300e201bc03280291d6e38ac7398e4f036655d46fe808901c254e475683710c2e184474595411d8e0a6421986dd0dca4efc3cd87710d1e17d42e2852b083213142068ebcaa7301bc1e780731ce600a400d8027074a55ac30b86110b6a398c74595412a7155d600d92daaad30974a81555f9ede52821efc79507bd543e0b6854691bf12a4245806f11be543c29e81751d31543e24584a911be543caaf8175096e0f440378e8f2acf0f3c2a7476d8fb61db2aafc48b11be01bcaba495392a62522a87c8df2ace122aa4bc6672a3144d6273949691bf12a424588df07a60f5c1c780752a1e14f489a550f80ea05d4ab148df8952122c1e7807511be14f40ba84b70a9e543aaaec01b004a0502a87c901229d502683b83d520f144d60ba915c91bf0f3c25b88de9f7f185c89a48df8a9e05d48a9454f8052006c1d144a9ab02237c2549569131912a625482e109160f3caae95810916237c254854f00e601bc7df8e691d1e0f4474a86170b6a3a0444a825d2a1e396a7dfc4a902ea122a2a7c3cf0052006c2a784951c1b16d41d348e584be42c22a7c3d307aa01d4039889502ea558c86f86172abd12a646f9581091612a41ea8fbf1c1912a646f958105c2264406980cf00e201bc7628e2b281255a44c689790a5212a4472866f00ea01cc40a87e10a9e18142d95569876e25e2a04c3cf01a603040378ead07a255ea706c3d307aa01cc8c490f50c2e38649dc48dfaad2122ca048e0d2b020b844c8807500e601c40ba816f1202558c870900320d625e446f86170c9e448c3378fa3102155a624594092acf01d403781751d21502603a806f1d6e38341e780d3018201d48c183d72acd3836ac08e0d09153efe03980272ad655a444a4fb98c460bba7d1c8151c2f1d54a504e0d879e00a400d83a3092a365c03a806f004e3adcab58e0d2189)))) (q (q (ReplayFast.packedGroup 6 0x641ea8d97224e55d47994d978c2e237c06f801907aa030400d80a51e85237e00c83d500ea01cc6cb88df2ac6439495c95592161237e1118d9700320f4c0398da121be49f446f4da1844600f46cb807b0c2e5564a8b497192e2118a6cbc6c30dde00641ea822300e226344c59033200a042c8ea853f072245924c5c98d079e034c06092cf00de088c096850180e206121c8c1c1094a053200cc3cf01a6030403a8019072214044c58d9712024b3c8ac4d97931601d4280801900e643841c883cf0036009ca1f915901d6365c36192b9288642b26cbc5010032088c03880752006042c1e78391131650fc8ac80eb1b4214fc8ae81c1084e365c060801b0df60ccc81b80a528ae06747a04da1a3aa0e426cbc07100ea400c03990e100ca0c848a482a505f2211c358498b844601c4280806f025a0612280c5010722262c00c42398052006c11c85249317365c1e7802900360e942c0898b11110276141809c9b3f07040a545018722006411180750a0205ec6cf45019b2e01d41e7807300e201940bd93bb01d2405487e810b24fa0a6436186ef0df64ebc8bb95070a820ccc8ce903f037a022c3ed814d0a0206426cbc61702f60f3c03a80290036365caaa8d9fa3060f5c8cc4393837e55ba1c8c07507260e4481a90628723088c03a807107263f54085807320aa006493e82990d861cd437793af20ea0e449bf8f151e060cfca23905c872301d40388fd5021601cc82a927d0d861b14374927b01d200f41e780650276120c2a790770722027c47d8f1520ba4abc823884b28f52566296895890df06cc08580e7007a019436186c50d921bbc3ed86e90e32206409d81e9090614b427b954687270e4c00c83cf10de15346cf8dff07ae36826ffc07526fe3d526d0c0750052006c9bf89711e9d367e1c9886f0a9213c42a68223033e12dc25f886b10da21cc233864f112b12ac3e2940690df0e4c4378019044638146cf8959112a40d44c54d9f80ea01cc87d903d2186066412f885290df006403a807326fe21bc7aa8f2912b240d470c8f36931b088c096807100de05fa437c223033e01d443789590672215c4c69118932325640cf886e931b09f413f898c87270e4c0d9807100ea06dc80b822300de04b4938853d03010e4e1e780d301820e4c23142378de6042c41182370d59263603a8e05206a42824c5d58700ea425438fc25f21410e4e1c980190446039c01e87170d8e01ec03a90351c0a561c84a92b921410e4e29680190446039c06880c100ea07a40f5819f26fe3c0c1998f4b06ce0b5c79b401980ea01bc11180711d22389c08580190e3e392c0d9814d0de61c5c4c583931d6a2644070898c932314b4037807500e2389c0d981e9033e2636aba8df8872714b4037807500e2389c0d9810b029a1bcc38b80c1003603bc1c9498b80de01d40388e2704463a4400c871f1c9606cc085814d0de61c5c1e795071d6a03bc4ac81e9033e4dfc6fc49598a62555a427c19f109d23ee04681f90d55213e070809e8f2f1a3c1b2471f80ea01bc0bd8eb6803301bc03a80191d6d08e6a0e83a28033088c03780751d22006425b817b00de01d411c8e4a8cef067c9b9423980de01d40388e27021601cc73783cf00ca00a400d83a31d52012c70485b5109625644a4888904720e4411f94aa894f010c0708676872707a40cf80a51bf100661e780d30182118c03780751d223adc33d806f00ea3ad41118e9100e2389c75b817b1c961c7c29884270942129c07781b3021601cc7378da11b3e2644254804b0cde204c0fe884f00ca00644c585b5131a23ec44a82f5047a1ac200cc39308aa1eb400c471f80ea01bc75b8223025a0f3c06980cf1d720b84aab85230986264423b864f093a0e3c254c66f0f2e0f6a111c3cf01a6030411184630e3e12a403a806f1bfe3a4474783d11d2937fe254871f1bfd381e03a806f1c07392472683d11c9537fea9c8dfe91730f44738448b9bf60f446fb43299d0a0f4474442238e3e12a4245807500de088c19488b91c9605b470848b980de22e4707816d1c9122e603788b90a8605d470148b987a201bc6ff816d1c990ca6111871f0952122c03a806f1d223a3c72283d10a863a52111ce070e3e12a4111807500de06dc45c8e911d1e10c41e883711d2a3e6c19495751be90ca603780650112038419486e49f3701bc03a8e9100e2388c25284310f1e0f0c2c686111d3522e638f848b00ea01bc45c81751c213d8e038806f1c4a3d861e88e289c130f3c4a948b98e3e122c45c82229bff01bca938e12917301c403788b902ea37fa45cc8b91c0b006c9a048b9894a13c40ed854900364b6c0ed85491172185c03781751c1122e645c806f1f6238141418de69c0f1c7c245807300de39a40ba8e068e3f122c03a80730e3e3d8487081751f313d867b080410e3e122c11180751f363e942a18fb3036e3d8c7d68fb1804a006c25b81409ec714b40ba80750182006c0528edd00e23d8c7e080e70c2e3e9c1308f910e52066c7d883331ee53ece03a8f8302ea41aa7d2c0d31f36030497e4f9b9ec20f5c38f848b00ea45640ba8fba9f2f0be44084f91a6d201ea7b2c28301413d8638f84a9091601d48a681751f65366628587d10df11c7e111848b09520f4c1ea871f02ea366238fc0711ec2129438f4d9987aa0f4c254822300ea01cc03895632002) (ReplayFast.packedGroup 6 0xa400d83a3096e00644a8894b094a555a11bc4d7032d04e609c823911be088c00c884d065205ec425823700364b6c245423782160f3c037806511220dc411b80bb017202bc2198881113e22e443e86111ca522e603786111d19227e03786111d4d21f606980c106ce21f2448c10b079e034c060807300de01947368e491d0a3a7414c81b301da0d9c4484237821601cc0378065009608dc71f8e431c8e0a640df93af05f21ac437894730d5623ec0fa8e41255e38f211bc04b021601cc0378065036608dc7418e67275e0be415286f10d621aac47d80e103ea39dc6f992af1cb108de0d9804b02160f3c06980c100e601bc03280ed046e39ac1b3829b1123220443ed2b703d508de07681b30216034c0678065053249dc358886f046e1ab412084a522d614f42948767113d21be0d980ed0f11122e199848a90c708a42c1448b80de21f443143b181160224046806f2aea37ac19c8df0865304e400c806f065202249bf848a8653006409c83b100de213419482990472237c0bd8e0701da06cc111810b00ca21bc448806f00ca3aac1b8804b0d5607d47028e6090df1bc443786dc9123006409c83b100de213419482990472237c0bd8e0701da06cc111810b0182006c1e8895911720d9c74e889103d2067c052848a91730a6407681b300de01940f5871711021bcc046808b275e39ec71b833f1d3922460d9810b00de0194440808d011639ec19f8e3691031c5c38986f30fb621be1d9814c909b006403781390446237c11c86170c2621bc21983b10b1a05ec70381b30216006c4268eab01de220404494711bed220615380d1019e01bc03286b10dca0bd417c87711d3a1e5e3cb85f8909b0064037813911be08e430b861310de0ec433d817b1c0e0b041e88881109a2222440c06f00360224a388dfa909b088c00c813900ca21344b0486f9d860f44758484d854e1634219810b06e2012c11b87ff0bf24a5440d873104d207d435791e907224ebc41943b180e601bc45c8e6c82730ec409c801907a608e446f817b079e01cc426886f20a5213609c8617027208e48c9884c90df034c0608029003625c2426c3b100320f4c111823911be05ec08590610cf649f413082990d861bbc3cc88a307224ebc419907d20e622a434e907f08664b7a1d8c13900320f4c1118239079e034c0608065109a0ec423180e70052006c296853d096e4dfc1d181b3021621bc379871703d2067c30b8f3490df0e447df484d81ce04e400c83d304720f3ca8384b72aea08e429e852d0366088c085801900e6559c79390f7033e493c1c841398032088c11c88df02f62134440937f02710ec60d980e7021649f413082990d861b1c377925510320edc1d993dc82733814085813901ce0f5406980cf00e63cac790825f25721b0c3779255072220649d78f5b076e3d3429494ff0d3a3d7209cc67b01ce0f3c1ea803d0216067c09c83b100f61b14374955a876340d447f413981ce0f3c1ea803d021601941d8813924fa40d48514139833e02240d980e7007a042c03286c30d8a1b2443786ef0dd21c6414c82a5104604e4a9681e6876302241d8488187a60f5401e810b00ea01cc032940920ae4dfc78b808901be556482483b183ea0ec495c83af28910ec60fa825f0112037c95c86c30dde4954a3d814d076202dc123484d896e14b41e783d307aa05ec4269035007a0304039801b20ca44c486c80e703664c0c851825f1f22067c0528f38909b12dc1ea83d3079e2134160807304c223fc98190f2909b03a401e807b0d8612dc1ea83d302f601cc032884d2ab2210c44890f320f20ecc14c9534909b03a401e807b0d864954377810b00e6559c1ea83d321e641e485e8299103207d41db82468a9f120431f42398446042c00c812d00e601c4037854f07a60f5411c910323120604426914101d249f413082990d861bbc92a9559219a4e540fa82f5048e0e448d491a6909b03449014239844604b4038806f047206021aac19f03323c2211cc239110215042a7801907a601cc87a918d0c2e54dc9dc4239844604b4440854103b614b41e780190a9e042c46f8065047255d46cb81c1086212941c8898d109a245437c87d10cea142c287881f0efa0dac1b6834b069a03a41aa4d9780320f54111803d00e6441c7af91a52a6602241bb927d0d8651ecaac90ce931b03440678073038210c4252839112fe245437c832d0fa223e4287868f06960d94a9790ec9103088c096807100de47540c0454f844604b4038806f03020064111806f131a3afc2128d971bfe22046d081bf0a9e3a8a6d0c10b00de0194358808926fe37f2440c06f01e240d4745454f91be36841869519079e01bc00c898d1d7e0f447568223025a034c06781c11102153ca0e852a9b4337fc0378019131a3afc8ea842501a2033c060884706ca40d43478545276e3a2c9848e3b037236826ffc06f0032263475f91d5084a01cc73980d1019e030417a82f91d460d94347854526124edc71d808b206a06e47458da181e24efa6cbc07300de39cc14c82a71d16184c763498d8032088c1e780d30182118c08580cf018201bc012801b0a5a150476281c1086212941c886f90fa221b428584c5032e38ec0ce80a51bf9262e31a863d0655237e03788df079e262c8198e9500320f44747898d0052006c1d184b723a9237e46f80e901be)) (q (ReplayFast.packedGroup 6 0x54be69685e716d954b62f28b68aa4f0b5c81e486387160df4431551d840254662c185bf0745545e00c88eeaa1f543c51084ed19f5543e27584ef144d51b616d946caa0f078c96452df83c64b7aa82c34b259153fe21b8544a9fb04d47d28d38a9f704d47d254958bc632127d2d4951f4953be2f18be6a8e72f0c09a9473191953ae1a591a6a9d3178c69754e1a9be19147b154df8bc628a2a69cbe717d217ac9ca54c986d617a41a286a4a8e7192c7d2546d84220bb2a30c1e31fb940f621b903ca8af11fc0ca84dca867086ca195447886e1062a1fc75b0eba1ee434686270919329e1118ca6a8470d6ca03c6670d453e6e7cd848ca7f7191c33853e589f2553c74653e385c650f29eec4f928a14efe1c1843f08314b1e963883ea773178c3fd53b78bd24e529dac32f02fd4eb634085530bc64e9e8f085749c5f0b6c71753958d02154c2f194d2a70b184434f537f83c642329b9d0790cdd4da609e8152a683035c1b251f98a6a47e43375319812e125c24c837d26314ca61be84bb092d4c263208643181d4c0e00c8946a5fb00644a049098032242296fc34b1fa524ee00c893aa59f190432388e6a573193c33852b781fe021a957c12d05dd49f61a2920e8ba3178c2e852718cae0d2c34a52638d0215543268826a49f19942d9523385b64cdca5051fd869a49ba8f5c1cf0242065a7d2c66f102a1d543d98fa4a383524424451b9868a3fe67fc866ea35338bc33a51a78eae52828d2c3452421464e40a8674a2d71fec388881523fe3ee67dc866ea233140c6b250f783c606b2876d4230919436633d8e44a12b140c84a50a386b20c9284ac3b7234141fe3a982eca0fb13d427c8d3ea0f3559440a5073890e12ac1e88532a0cb197c9cc4a53826a294a830c3451065414ea50943706d9412607892d69fbb3f741b64fef88ce3fba81fc023045d40f622186189c0f381c0c35037876e163a81ac2010b0540ce34b942d2a9940ae09a8e8ca0230e548fa500181a200da7fec14309593fbe09a8fee9ff34a7c9084fef8c9e50427f4c75d05dd3f769f187769f473e8c3394fd78f761d74a504fd3a7f619ca3fbc2db10021fda5fbc6410c8a2fda7e7c1c701b53f360349262919f00644674fc98c9646fa7e3c48f29220bca492c0191249069e0f181a69f83021c0bf4fbf8cbe1a8a7d9c11b02813ec60e381f09f4b12247cdc62f05dd3e4633f8f658c9619c27b1d29b0ce9305633f868118293d7607594fa9eb710bca754f5580c24eb27a6c1d702b119de07086769e9703aca824f39811253ba16ac0f105a93cde0e091ea8daf0a5c36b4f35885248ca35ac0eb0d6936863278da0808b01147b248fb80d623ea795c1bd29d13c9e2f194c89e43039404f4f19855e51b278ac0e527093c26150826c906b03bc41a483181da20c2417c42b105d20ae151882a905301b44144e1b8412386a77ac061045925c62118970913f074c44f4ef383a608da774c0f727a5213e021884e9d87178ca304eb181d251ca755c34b10053a9e0ec93089d1b13aca18482380d2208a404c0df101121f62cd887c809f013ca6f4e8383a64ed273dd267083211dc1be849c9ccf16343544e53818a031c13c8035083139262248e47856e036a720c44527a90a4610f82909c7704b41794e3789661512715c1ff04a538a617183229c434f948d74e1f8432179ca194e1d855a096236fc6df000600449de4e1b860a095a70cc1ff04ad383e31e83269c13491c03e4e0782320622702c0f9014d37fe13d93288d53552c35445278892076434e85269bd707e4a704de980ba05026cbc4e71b2d368623384ae9b2f13bc512435586aa3c648154d938cb2193c32a8d9293832f646618135143526561ca8ac2932307d41528244845b1604100822c931f11dc26e498d8ace00da368c64b0da125c61b9840c92b3167ca7c48df840e47f238fc99504c21c7a44fc44109ae149a448c891113e270410d89ca913f085c10c89e49123268c4db821f134922060ea836490fb18cc31c922d07630ab412a42238c9a1544a67866e82730b6c8e0409d8b1a53f200cc09d02720064111807100e60ec47f883d3202255647f581f507aa406430b8fff0532098493e88910d850ec6038806f1c55027646f83b102f601c403781390032088c1e780d30182027470d887d08c638a243ec06f027201c443e937f1bd121f64c88222813b05ec0388073007a0f54938887d1fde55647f48fd701ce4ae4362927b013a40d47fe409d80e202749bf8ef4813b067c04e43b1827200641118881076214f42a18071113e25640d881b5036e3f24199900a92b301c47ed81bd03863f1c1998fd2913f00f429e854300e201cc032889f1f9a3f6caba861708623ba47e7808901be23fe1308299247522e6361807a913f0f4c1e7889f00e2006c96d898f1de5227e073803d0a5a01c4039819f03d21c5c363807b206a381444f826104c63f7244fc3d3079e01c44c78ff887632204038806f027255d41d88de900e201bc09c88810032150c29e8e2d2a1e10c470d8223008603840cf806f00e201cc70f80650c2e388414c86dd24f602747028e1c91234954a8e824691030f3c00c8139131e21f60388f6307a60f54807484d87a23b02425c4e708d2121a368d1b90d2519de0218676891707d4ab443298da23d9211cc53d274d04e609c8239079e) (q (ReplayFast.packedGroup 6 0x13b4323867f101e1c3471d81a6941713b43238cab1756364410f8e3b1416069a71dc12d09765072653ce3b2839282e384870f23fe1a3431482f0850f359c5f586891ace0a1caa38d391a4a28b4a9794cd08ee13740c58a0b025a39ec24e844327320e3c35286492372329a143cd67050e34e2505c4ed1416069c6444a0b8c8e1c2438791ff0d1a18a417742878d12359c23b84dd03163494143954f14150a1e23b84dd03160a1c644554f945a0a1e27682871a75329e6518b510bce329a0d3c4ed034d414e0f182c920a547f62f382229187179cae142878c96078caa7866f102a207c383877d27ce0db414388c323f94ca623684cc9acf571c3448d67083a0e2499455c78d12359c2de85c1097656aaae2c34b0d2d29fe10f821b14fd570e10f9424ab8319a4adfc5670c7d56f607b86189803087c10d8a8693c756f44f184e9180156f627284ed13c145ae320916aab7734a42728d1eab73086c54155b58c9656d2adbc21f14f956d63278d60ab6713944d955b18c8219c26b3cd672ab156be09681aaab5711dc24b941d2b530df4a64c05f0749359eaa38d66993f327c2768a0ca72b192c8d4c64d1a6d359e344847709ba46a46b395a529d1359e8d48a2f2352322c344847709ba5694ad491a917da102c69385e30c8e1a046b381e30ff64e543ba94c8ab5334bc8d4c6892b5246a4ad553b78aaa4edaad6c217160d46a623b84dd2b4a56b4ace85530d1646a44e455adab3a154c34584ed16ce46a610f91bf0c4646a2ad5c68908ee1374ad29598a3fb078c325866f102a207440f87070fb21df40d393e70a6a14ec9088133084e13fc07291fcab5354b4ad3c6410d023d8aad2d5a5083200d40148023096e4c62ad2c43727f1568e1c7812d09395686a5282f2a9d328bc2768d269acf53a434086470ff61dd440787d903c614d469e84f91ace4e54348836aab3f03b4245559d9a4213b45144c83990613b4502559b83c6530aacccbe509da276aacbc4772b2b018402e849ca84b191ca1251c38696470aac9c5e319f9564617186630c7d40d681a8278ab1f085c14646bb85821aec337558d8bd2562e1608618ab0f0b8c1a1535d86964d728dec5e3237a531aac2c46d1a8956062338d5eaaf7087c10d8a72aaeb031c06c82d6a3c34784a6350358ac240d2ab5c395090d55a63f18776aacf139c68f55638bd6194c349482785b6209aaaed03d24cd556e0f194ea8d131a24aacd52724cd555e76e84a51dc9419632f8fbf20ca1a7c20c94d50712137419e863ea76711749d95493a926123aaaac21b1511534e27c8692a76f0edc9db548d83260d7c26e86350d454ede337881b0fde163a92dc2db0cb61ada8e0c23f076e435a81bc5550bd640da85cd4a305e541ce3ec87c50f72195423384f920e53f5e7eb8e8ca16f119c819d1c129413f9627c90329f931914a464ec38aa61a0432282db0cae53f43ac87530fca1adc2428ec29c5f38bc3394da783160d0a696c63d06851fe692d8b368fef197c34f46898d12551c3fb8d2d1a0254b4a11840b1b4e33f42a98b61185a1fe46814da7aa5a533467e855316c233fc616821f0cb646fa696d54717be1fde34487f713b628b42059423299a34b4a968a290aa627244f78a2f0ff3087c16d865f0ff20bb2696ca291a5a534c3268a2a9a5b54b434086450e2247fcaaa89c88fef1a24a1187f71f9204d427786451a5a54bc61c8b6d2942087ca93875d08321a3401a8033004608c40a08da69f931a243fb942308163d947e447f98ff21d627e4d52d0d0204d427786450d1a1d747e493950bd21a7c32f94a118753f2609a94a118693d9609a84ef1f491fde5f594cd08161fdc27786451ec91fe63fc869f0bd217327b2cbed17ce197c9db869e8fef54b434084ef0c8a1fec40a922917d11a26aa38f650d1234145ef8b611a024efc67e821f0fee340c63e9527083200d40118389071608c426e8cf706660cdc31f8663185a50e41a58fe52172129485b47f799fa087c2a9868b1f911a2627789db2a8e13bc5188a2d0d0e1a2c344840b1452154caac8a2f2a4e10641c4838b09ba288c19b84670caa18fc331866113de1fdcaab555989de28a432594d389de272410f85530d1646fa7b2d4d31eca3402aa7c6471f213d96a69840b0d023d942da85bd1a0a553c3238b610bca1fec3d788150ff254dc94a8d50aa9f1a04a9a8bf517ee553a7b2d4d31ec9538602c80a89ecb3d945ef8d050c8e102ca9686810f5e1fe4a9b8cff0b6e340a7b2cd052a5a1a043208f64a9a7534c516954729c1555e518953714555386a6994e10c8a1a04a6f87af0ff2102c5178a312a6e16dc5155555945227bcaa5c21f29fb0b6c17654e18d025382a69d4d317d6552c2de94fcaa97534c5f581350c8a2db4a978d2d1a76087c33f8f7d9efa1a32a69d4d32a9616f42da8645081653ec3408b6f1a7a34d42f2954f8f5e1fe4a9b554ba9a653ecaaa81350c8a1a04a9687af0ff21a343ae840b2a9e54dcaa58d2f0b6e34aaaa7c6812a5a1a343ae954eaaab1914340952d0f5e1fe42058b7116de54dc2db8b6aaa9f34c4aa5c21f05e554b62f1952ca9a7534caa3c8632a73549c20c4863806a008c431552781b2031ca9355378aaa17ac2e655358bca2c9aa99c10505ad534e34094ef17ce102c3228bef29a61c443f185b91e4e2f42a12d4250d19) (ReplayFast.packedGroup 6 0x59048fb56b180ea01cc87096af894a43a2b56c07300e25aae31d8633064d5aa6734858d1d2150bea178592ad4f512403f56a58bfe503ab51c5af2a810b5614e82d4acdb13c4b3645cd8bc617322e7c5e30b9d531e2f194c6808b038c02253098c8e4c22ac1c663065a52b209cc647027154a60359528a4930aa4924554980d65522358c0690d6148560d89214a78706d49e1516188464582939c0692b0502762c6927301394ef60d996709e970f5c020807c90333d2c1ea91e91032005400293bca85b14cca16920ea513040c94456a1896e12629ffc60727fd5a7e28c9398ad3b0ac4a34569b8a2a1522b4cc1e309da14d2b4bc093012e1382a06c4eb28195a568b384a522b55a4e186863e9adf35bc6c684f31b055a4663a85eb18ed40060659000ad1f18ec3198324ad1b1bf4362568b89e2151ab44ccaf09d632d2b43c5612ce55a1630195f90c315086278942106d55a0e1cd847909395a062fe85daacff13d45b3567d8bca3222b3bd5272b494636aba8618a21f46348b84f2fa2163cbc84c509b812e59da798cf31221e3cec13f90a49e63426c13d82831e61426e791827d2135463e05f80cb05ad46368c68691231d218e4318418abf30aac15885daa23f030cafc50a9a1663d1414191289e7b447c79e828321515746ae89066a4970354925567b8c26503a790c0471e4159e606280d92c914f5e01893d6acef0df401b567586fa40f420b441d883a157c1be8582ace7008401a9518ace3042c0a6566f90c6105ab36c42d0b5959ae1c48416acc7598c19747578eae0bb2b34d51315a1599e74b912904c2439a5fbc64717ed5996191966382d20caab30c2b904a951de15e860ea827195ca09517f894a51da8a2c415281d44e6846917f06ce4512744ce8922620f4c89c5585abd61382ac0d5852b02352a959d4fd2566504a605cc0b17c9597e334964f0c7d597601e807cac873d340bf5513ac86396ca899090acb70b241455659842e0992b2bd6470c3159562618188aca712dc2a646718c825754338564f85ca593a96dc05b25b559460eb8186ac8f0314063860ea4c719049314b9d973a2e542798b8aac87591cb21564f85ce00dab26c43b08c5550615d8254a0fb01acaa04d41a0fa3502b25d0e72166097c74b564988c61862b23c26304ba39a24c9c993131213cc4c14d4788da140c90f4d419a82140c6a3564589f213d45785643a1aa544c74046df80da1b7ab20c763107158fe08e811f0c7d58f61968322a417482c938563b847e47daad0c66b0c7d3626586823f1b1146a633792952351559eab38d048053006c014806f00ea0ea4204500f88fa1062806c21f2b4138968078e2507aa4032b1cc0c501860d92865d09b2196172c86845cd8aa61732b1bc4e7186158d61578364ac670d6c3b3563186b653c2b17c67f0d02355ab16c34b06d158ae9518454a3e347c485f562988b61532b13c65525161a4ab03d60705254b1e1a592c724e1589670f960729894cde3219336ac470e5465e562186ba1824350558588d25612b0fc6412571282e3ae881f0ce5263650585748acb15944c6561d8a062e12945d28b095915e62f385788e371eb438d4f918bc6190c7c854b1a962204a2bcc643043e1c443f191ff05e60bb4096862d0af2127299bc21f05b64cdaa31c5e328c53b0e7619424ac374a8c228561981e2114ab0bc77f0d9d5856078829d2479209e3288826ac2710bc2065611a9221232b07c39519691cce3f387332359583605e87cd0a154a4e32a846d0a064a4c90753378cba4cdca7e52d5812e4b52aaac21f2aa956de10d95b6aaab555459b4579871e15e298fc4f5263d582e755920ba41653f22e7c5530b9d582610d949aa3c31a048f056078e921f9aa4dd4fd2946526ab02c21f1137226ca4d5603847e1642b00c4410a4557fe16d821f294a0bb2afec217159554be1ca8bd0aa5b54b4a9755fb870e0f329d6c643275957e606b8462aa3717a4a8d55f78c823e42afac44124cd5036a0691f4abe71a0c3408d1a858b0b2c16280bcabe30b24a9155ef818e14a2af6c7fb106e1a4a6cac67f0d023652af5c441083157a610095c2abcf13c435155e58c6e1a82af1c5e51671578668085e516c154d6a9a8beaabbf008401a83a29c771a0471d55dda7ea1d7417686290c4619c2aedc4f12ac5576669285e516cd247e00c891e9a931a0c3408d48abaf0b241b455d58c9619443268c66980f1a0c3408c06aba719443278bb49817574c60584f317fd574e27c84f517f53d8e3208f62aba314c48a042eb85d20bac01b55cf8ac2083aae6c2a52b11572e8258367214957261a286a2ab8f1a0c3408d80a7eb207c9fa55c3855609e2ad2c37d0831554617485610c7d553e69d85e516e1548669c85e516dd4196232862f20c9502ea908694a55f085c17651b98a0655428c5c12d294d45ae27c86d0a0cb4abc24e4ec1840a08a273dc6471acd38ee33f86831b05364610b94fc9acf1fec3ba836c995713b451647cb89561f043e54baba2d6187431494a696a346fc40a862d1bd9282e311889a901f462c8cd83d31d811a2609690790ce90a1e143955885e31a0cad842878d120a1c23b95a509b90a1e344828720ca359caa38beb08ee13740c5952f1a4a28b42768647141619fc38891ff0fc6203c23b8ca31c762d4410f82f10c5a15e425d940a901f))))) (q (q (q (ReplayFast.packedGroup 6 0x21062e089a086a3260c096895100e601c443a83511342193ca538e1505b20b6c40f89070efa0cac8d2891a86a300642e08946834f009400d81a7028107162758fa4834f04dc0d3897705c20d4446c81c512fd1c16b6390e88ab3385c41b41c5838a23e4325918a838b01cc03881c486a3069c4bb80d3019e14a41a880d3019e14a48b382e101a6033c294895102da55dc846435186a254ac32a812d019e01d40398071004a4674883901b094652c40cb904124ae1bdc920883326e6097c4c8435190b21c144a841a792a2034c06785290ab2069c1a888590e0b47549bf88ca86a304dc4a883510d270b844b043518caa11dc26e818b025a01d40398071233a441c80d84a329621c1434994a710660b7c15281bf275e4c941a8470580e601c442e81c585c6418419541a785c2254409b897f10da192c23b88d909ba062c096807300e224540f181a729d6071438288f905b246dc93e832a8d274fac0d3455992a213e44a541c585de21b43ad870d034d04de06780c1038a214c17092cf11ce215c09b869303e20b843248951108219944cc866725fa240c16d885f12e60ee41e7885100e601bc032957708ce13ac16d954d0faa1f5c3ee87550f661f043be94fd05de47d425686ed06da0dac02682f91b6238fc405826301d2156242fc2e112a201cc03884b929d255dc8ea8fd90a6a41646da84a323461f52349c1c510a60b8497e885f038a214c17088e7026e199c48182db10ae2544324807100de25cc275846709561efc3e087550fae0bbcb6c8534826f215c0e2884110a60b8442889510c9201944d08861026e21ac4b984c309d6119c1e784ab0f8a1f0441e87d7241e1a4c29a8533069a0d3c21481e525ad231e25c92fc826f0714429886105c24bf425c885710a60b840e2884101a6033c294813710e619a44cc83bb05ea01cc0388ff310c22684473885112a201bc4b988c7068a0d341a7832102f605d482d8f9f03ca04c435848c79fca50ac87781db025a0c340bf487393420344067807312060d948a1413781a6215c067852910a60b840e289a11082239c42892cf12a21924068807100de21ac4b984eb026e240c1b2834b2a46582c752900b1fca50b413082990b17109490b413788ce13ac33f88510c92019417a866913320ee42c6858b0d26589c41b883d0f66202c3ec8e8d2da20b7429a8137295521ae0e2885305c24bf425c886181a6033c29482e113422544420807500e601c48ce91072036264c41e87d92d3221ca42bc1c510a60b844bf4853838a21044a880d1019e214c4bf865f0cc60d94b5b898306960064b5e84c10cf2452a429c853038a2544b5c86670cca266419788568ab31564b53485f92a201d425c957723aa421242bc90312a201d442b957723aa41aa42bc07300e21294abf8fec90a7254427c865f0cc6198448380192d7a130427c899d00e601c4b5f922a9083254448c82e10cbe246c27c8914838b210446581c512a21924429891509f2246c33388ed12120b6ca53812d10ae5b344894857826a217a429c951122e13cc48a484989d647d4b61853a908325440e288d30c9221040f1884905b6529c09682f503b619b4038806f276921264a8885310d921060e28951108213b4424886d12a20714429c4f911e6199c43a4849838a254442084ed09d6006417a886b10c2234c32496dc908319244a8866f103e1df41b6881d0fb214ec078806506d60a6c0e18427102a1c1c420801925ad21069f488408dcf18d426e41c592a2034c06781c50cce14a448786490cde1b9c40e87d92d320344060801b004e214c42b82c9042e0b5c11490a68dcf1924337881d0fb25a6442c41c58c9219bc40991b7244e071433286e711d23aac46346e792a21924337881d0fb2489cb4c885d244e071433289510c9219bc40e87d92d32204c8db80190cda01c40378eab05b6251ca5396dd025a5b6c4ba41c592a21924337881d0fb2489cb4c894b10261ef43af88150eaa0064336807100de252446788ef126e212416d94fd294e04b437681c50a721b9c241954d0986076c0c04539903e1df440e87d903ca14e4078836c838b077c0a48349242a0712376c10b08e212b2373c049003201d4039806f00ca04ec37386ed0d9201f4a8884ab1cde11bca3d551187760ee4a88494992a21924337881d0fb2489cb4c894910b15b7e121859092932544324894b244e19bc40e87d92d325b74b6f812d0cda01c403796db12a21924913866f103a1f64b4c96dd12912236a89888cadbf19bc40a87b31d1a529c16d88f4adbb01c403784b923aa21740c0918b85b6462a913c94b12a21924038806f119623b448482db2dba244c25c91d5244e529ab6ec66d0cde20543d9807100de3a348fc96d9825a5b62b6dd54d2db3076c9da409d886607d404e56d788161762b6ac07300e2441c17c901a8833175420c56d3826a5282b68c11702161222b67c135025a25b4b66c4b928395b2e23384aaad93163436854b190660be4a588e14ad8f01c417c9008a503039c0f3928100f95b167a58e74ad870e3c225840893271924907869305f216344818669133125de4a8899309f213d44bb56c180325af2915d22b11515afe03a807309f212944ce88a9047e43f2b5ec92909f2251ab5dc4b921cd5ae64d084f912fd5ade47c84f9120d47e627591f8ad6b13bc24756b3a4e2) (ReplayFast.packedGroup 6 0x24c1ad9586a5eb025c04a85de9cef066c0f44e5790524bd47954df19be2395c1418e76a0f3086c83c9294a5a7178cb0452cf8cca56fa7f4d4c7237a1f9c3118fe8a567193c8de52a58d16410294cc095012e4daa945c2df025e0bba93ed48710fa176a921c4ed0ff548ae09a89a69bdb54bc5f34b979bda18b42bb4b2f89ae47620fdc1f503f60bb21cbc3970d892a6654c8c0d04322cba53fca7f2b5a2e5a913c62d05d92ca610c8b289153179c4545215a48615ca900c1f50532091a8f0d27b109d475666081351431469609a8beca34703ac7a5518b8bc647828b3c1d90a8d450e230914288bf117c8a1c1ef0a99441e3cd840ca1df196cb0150a7a5325962830c2db0cb608fc95785910fd21d4a1c4c38909a6107a454c21f1151416e010934ca083086c454503d88925a7281cc0672071393607480ed01e2393281cc06900da389a812c06701d20a5c05e42cf931a098c167502188ee0b8c0ca9368a0171fdc9bd92048d2f119c32a869709f24a2a804c4b7093d3fce02f84969ef747d423392009c2f158cb404dd99ef6376470b4fdb8bfa4f127cfc095056e4a227c4c1b1036e06d481c4f7b833e385a77dc19f03323bea733c4331ccd3dde06f807e9ee710e41e54f6baa3e530a789c5450206151a780c64509de1fea77ecefd033a06647894efd9e02067c8124e2d9c5a3b7270dce1b1da13a9601180869ceb3b8c7bb819b1f0d39467b8819b1f0138b67c1819b1ee5386e7b5819b1ef5385e78781991df937660ce9020950f2c4c54e821f150d303e10b8219181d2d066ec8bb9042e2d026ecc21b04322c826dac0531d81263601f898c984300fc03e4b5184b20954188922c93331104a794993898a065a3a7c38107490b3e3a782ce93230a6c926498d84c601ea1f0c3e1078926261bb842b077d260e01d807c92ef19443278c2092eb10dcad249738816136a4a4c1b3254a052a4a3c3f90a9924a687082f92291246e4fb89b5047e296248cc2070566094a48bc43f07060f3248ac011002e497a489c87d2906160a484c06900d60c02483c6f30d5a11bcb3848ed8a2a1372465c2bb04b1231e28994ff09b522a6454861f131922a65a8866e8d7b1af470a48278c8e209a43ac42308a521ce2769450871718e426e84e1071657aa436c441082d21ae81e86010bb121863f7883a90bf195c959485d8e761e7a42cc06725a5215e916825690a7169c9a14851807a04340cc80e7031e5a3403e48499c360f34afd80350622095a423c0950566036a422c42b06ee0ef2420c10d0362063a3e0c1c126951e4642793cb10451c1620180ff0d2714f4b26458b8aba176a29cc5ff0bb514d625d91d0895b1ecc3c84351a1ce0be48a541fda9223a320d3c3452bcd04c6074807e80cb254406980cf0a52069c098894b03fa23a470a8813236e1a5c27c86d10552233c422881d0fb21ef440a87b30c9e01cc03780650972235427584671d1a47d48fc8533095a12ac37681b301de109493b86b10d8e52c4b6241fd826e069c098894b03fa254400c83511c2a204c8db866d00e61a5c1a28859065d0d464a384b912ea13aca7d8874846719b419741fd92a23854409864f0c82034c067852900ea01cc038806506a214d4b5b8847120e23b46ec86d1106640248ae90e90a720aa4219834f09465b240fe82328a6b254470a8813236e20543aa864f00e601c403782db0a6a246ca7e94a7042204b40bf81db1fba0b04a8988a88a6b01cc27c87050d2d0d4603980710fa504c6098869312fd04c60d380d3019e14a409b895100e601c4098817506a20b8496785350fa6240a29ac175025a21244d084eb0a6a50ac42b82f92d610d460d3895106a25ae2098c1a701a6033c294813712a2214c00c813105c21304b5e4131803205ec06880cf00ea01cc038806f00ca4b3c4d096b910a2239c97e8655097225cc275884110ae06cc48c81e502621f0417a834b2c16548c1b2942d04ba0a648bc858b1d491f0648c92fd097225cc23384eb0caa214448188a310ba1a5ca168837107220fc3d987c10efa0da416396d109561094358485d80e60d1442cc2e32cc504c648c807300de21cc73a8f9f05ea00f403e81312909215e233865500ea01cc038806f095a589c7168ff3202e1efc219858d01ce1ecc88291f4908339447c4905b210e3f6c01e81311081214e0d380d3019e14a44a8807100de05fc0ed8693259e5ae429a8849918e25ca3e9c2e3064d14d64d0865510a201cc038806509d6119c29a87d50fae1f4c3d987c1236e47d474684ad09561a5c02586ed068a2464420832110e51a4e0d3895105c20d4626096c0834f069c06980cf0a52254403a807300e20d4433f86930c82192c94a8813236e212427c8697233a441c80d8fc52daa0a9425196c9021606fc0a581fd26b12126349835112a2069c06980cf0a5223644248977283a25b4275801912523e94b67886c9093006403a807300e24674883901b1f8a1b4441996c908660f0408581bf0f1647a40a6469392a20d4442484f90d25212600c89290b8225fa420c4a30caa13e433f84eb0a6a1f543e987b3236e07f48fa869706e24d549d743518032069c038806f128e06040ed88410032251c4c1895100ea01bc3278e15102a20743d987d906a225dca0e884912e90d4629a91f909ca25d4a0e8988834f04dc0d3835111d1)) (q (ReplayFast.packedGroup 6 0x44166f380e701aa07fca7b947d1dba16142d08ee708664414a228edaa4bf263476748b99232023476947878c2a3b522b3c2f504a50e2692f87db000e22e2128c5a71db905161038ed3011a07fc7678ec92e020ae42528ee503b207cc2c28077257a3b9c219878704a23b7c0a28ee1060604147668ed504c6485a128c0c704a2081c10482b903b2159c01a8389259e0d921c4c4d328be0e223c3cecf1d923b8c2528ee503e600b401380db087611047708edf028a1aaea978de6828b0ddc036803f25b21ad43c381450d554af62d082071da607fc7678035005a009ca0a8edd094a3b94771844923ba1a740ec92bd26465b1c0835701840e3b4c0ff8ecf006a00b401382a31dce5bfc8ee8ee5094a3b742d79414adff0a8c77382971daa168495e56fd83aa0562b39d6731da55bee14d82a91daa3b9c082843d25dd5be648c8ed2adef052c77181b302f63b32b7ac2ad29060964b618ecea627040498951c788460dcc2074ea585325bc21f6c3ed1d4a471ab78c6131da951fe2c296f11dc20acc769808d055a3b5415d8ee700d20a54a3f87db0f9e1c4c2fc80d901aa1a3c3488ee50a5214b42a08ecd2de70d9c0f556f185663b4c04682ad1daa0aec7738069052a036406a80f108521b9436e87710dfa17d42fc85cb0d1e1a4476f8ee50a56131426b8ecb28960642a92c1bf00d20be4a92927724fe1c94009824aaa4b00340079524a9cf0ae4ad68ed08e4f092c39394e6addf09ec1318a74addb4a3c3b782f5278d0c660d981b51d920c6476c56e98a5a07aa95ec1051dc25bac06e80fd1bce041477081011d9a5ba476880c5257a3b74b768254a57b040476680fd1bce06cc0468067020a3b8406e80c701860f5440c84a518423b9436186cd0d8e1f6c3d696cf05463b64773869d257a14a2b76c035018e0f32b75c423084a3b7c48b8edcadd302340d9829f04be562490b956f05ea109c2148ed91dca3a9c77356e7852e09ec13656e5894a5a9a0afc1c1036e3b24766815f29d6379ab71c085020d4b1621392c4adc30fac77056dd9dae4aac76756db8c2e3b52b6cc06f01fa036ab6ac3d51dc214f477156d1836a0a6c3ed56cf811a0a8493b56cd884a5b2621184291dba3b7c773859f122d5b1e21e869d0a7a14a2b62c3eb26bd4916122924501015b0e12f8ed7061e3b42a20c37f28815b06039898d00f63b3c01c81ff008200dc1bf8edaad7f3b5c1878ec8ad6f184c7734fe19fc23b22a75d32700da3b540788263007e01fc36192552d6e3b4414c81f529ba091477382f50892110c7728edf28ea07040de94eb1d915ade9938ed501e2098c01f807f0d9a1eb436587510d86494cb5b858505a23b9c22484431dca3b7c42284a51d925af60b18ee285a33b5413180f1053a521c16896b984f63b4ab5bc42101e24b6476f84431dce005e00b8456ad6303ec1818de7264e098c01f969cad4f056476456a3a3da031c043569d81d601faa8fc0f108ad4c9e1ea9279abf6379a3ccc27b264d1d36ad68ed103fe03c43cc87a30ffe49d43e7843300da0f5422b80170b0a521ca3e8ed3057251fc76c81bf1d92095c39ec30f1dad005e1ea8433101a4b641e0951f1dbe13ec00b8ee485a7172c14b808d04de09ec39e92790ee21d3436e93cb069e0b4ab40c441071159ce48c966386123b5ab13d2571d950f9e1f3934c90ef023443b56099da6580e19f8ecaa77f01840d781b7036a06cc0d88ee51db23b24765843b0a7a01c404981210a52148ca1c869b09aa0c5410293bea4b3092492c9255000622e2afdc1771dad579e12e82611d9e379cadfd5ad24d63b82ad6d4dd2b4b55dc6f3557f82fa3b8aabbcee32a5f05f476b54dd81e20a9c13093a187aa399a4ccc29924be07e41988ed2913f070c0dd8ee509ae3b2a440c003001e4e82394c7291d91005e21288810ffe49d41df836f002e0dc44cc8eda91030a7407884250bea17e42e2868f29ba0efc93a87a708ae14b444f8ecb037606e476c8ec905720c6444054dd86de57aa4ccc29d084a2664af584d709a617147658f55037606e47678ed91d9254bc768858d04ba5372a97c3192a5753fc76b551f80220a74078842500da4b5aa88d4871da5541e76b81691dc553fe0b08ecd036253aea1c8ecaa77f0dfc01b4fe182ca3b5a2cec58d06e210cc1e145978b3a165a7b6c3e512b13afeaeb9437255d1b8606d93ff0dc24e62756cebf1d5a0f548c44ebf87a20f4c75f4eef8bce2dc26eccdd91ed93bae2a885929923324413f827b1ddd3246775827d1fc12f366488a0d026a2f3299dc0eb267621d21d4c035041659cc1d445fda77e0e0c2fe83cc88a7109422954b1888e5a8c2d78035079952ae08586b09ef302347bc549d886a1f6a02bc0570281523e22987a50f36103aa28c05f0281513ea29807ca82b111c1e653eba546114a9e5c2a3289d4ed600a83bca6ff07b42a35369951a55ec55c53598876447c294535581fa4d3602a8086a51b008401a83a69f7313bc67f4e75826a3ee24a7c4f909550d561aa8e7490cf253c43344b389664a327c6c4b32829359e3208d669ed73dac7554f7985421ac27b4c27f04fa3e32786c4ed2a0d3c2ea4e8f689e073c2c80e819d1ef1396606f948e9c5b06747864df39e0638b26f8c6f5032137be6f88e591bde09ec6f94e5984fa09fc72c534b9fc60be484852fd812a) (q (ReplayFast.packedGroup 6 0x49c2d582548b5f49e477385af04a94cfe15680310acd4cc6392933f1bd53c2617a82568e071c0c3b7873b0dfe1c940fc82f91e1209141649330a9ff08f493954b18e7a163424595bf1d9d4bee04083cf23d9491e76f8585122d0f0611e8ee10782491c6f343c1847a3b84afd83c11d9916c6012802b00f2037411e80db087a3b822d5c5ab0b6218fa128d485052a00c4129948525f63b9c1548250a93b0f54ad252fba90a0a5401892fa91bf237c1a154859da2505614f8ed3054a0cc476c53af838653fc1858ed8a6f3019c213823d24ee4d6e3638f4aa59b00d496683c8a58b06dc96252cd87de3b8a95ec68f0bf11c9e15384a50b1a1c9a93cc429086610bc7708edd1dbe025c410525f8d1e3b340d982f501ba02fc76a82bb00f201dc0838ed706123b64b7d836706a61dac2d086c724af51f492f4ea5837e1b1c034823d2d9e3b4c361800d0fb60a9476885a1290d00560df8069047a3f8488286c30d8e494c377814b001a00547528ee729623b74212880d2d9e1614a885105847a3d2c76d837f00fa0f3c1ea8edd0b4e0f227f0c1bf00d208f40018009000a00fc0a58ecf0df21bcca41878f0b0a203476e85af1dce3a9621482a924ed382676c81bf1d9206d40b08ecc931b16341df413184c204c236dc6db105b07040db8ec92d7a3b3236dc3d5047a10cc03682a3011a02f43ed86e523d21b0c3c7882d0db6163476894831c3a3b3c17a803f00fe5bd476484a5276a1f0236dc08d054610cc036823d0dca1e3c3ed86c307aa1b6a416c06d047a1b943c787db0d860f542c286dba59a20321e2c08d04f648f2121d2411bd501e6ad28079078a3b844168edd01ae0f5c12143179e963b6a03cc3c51dc201e441696c880f33b8c03c86aa829b0fc47714079878a3b8411e80791da205340458003001a3b2c0e781d11d923b6470493ae829b01e476883171dce3a9418b8ee7078a3b8411e814d00f23b440d786db04c25bc218bc3c51dc208f44168edd00f23b4403581af01ae0a9c93b86c71e96090e76d837b26b508f607580ef062d05362c2882d1dba05346f383f3105a3b7406b83ca829b263403c8ed1054a090c11e8ed9220a05324c6c585105a3b7406b898d26863b6a4c6c3c51dc201e4768806b035e01047a5898d0d8608fc37787db01160034765814b039e3b22416c3c51dc201e4768806b035e20b476481d5039e075c0e48ed91d963b9476682a5011603bc7f08de707aa4b127f0c82d1fc149261e89378905b0f14770842500f23b440d7882d1d9a03bc92484a51dca07640e98ed91d96512c15282f9282949261e28ee1105a3b3421280ef10325692416c3c51dc2109403c8ed12bf6071c0e681cb1bce3b2c7728ed901d6129441643f78862495c76e43c5ab4a01e4768806b035e492476c81cb03aa07440ec8ecd1d923b2ca258ee501ce022c1fb92791dba495c30b83c51daa3b6c14c8261008248ea92bc435085a3b9c92b8edea4f3492476c81d11d96022c0ec8ee503aa3b2403c8ed1035e10c4252907d2db50fde1e783f707d63b6c76e80411c120e42924d2492db5495e1c18958a493492476481c91d9a039c0e78ecb0116075c77280791da2098403c8ed1054a01ac0d7861110623b9ca4e874aa49301e4768924904c25b6a924c0791da206bcab7924781d25b6a882d2470101263603c8ed100d606bc91d808b1d96073c0e8898c9bff1b0c040498d8e523b62424c3e91ee51cf607680e9062f49e4766415781d226320a6c1d503a2589c7644079ab4a055c0a681c91d9a039c03381d71dca075476c8079035e035403d86cb0d8e1d4418b8253123207fc7698ecf1bfe5b3c76a8435084e3b9c30a8ee0862f1cf40a64157829a035406780c9007e01047678edb03fe09541298669062e055ca20414daaee0532128d6631db105367648251029a3b8a128cecd03963b640e68ee5038e3b2c06a825104aa094cb63858505ea3b9c92b86f70f9e4922128cecd0396071c1048207068505366f3807901ce094477396c703fe081c7678ed3007e01ec36186cb0dde1d440a68ed91bfe5bc20a6c1af03a24af4a25814c84a3379ca978251007e4414767425180f2094407381af109201ec00694849093019c03c81af01ce094495f923b1d960aa40e88ed880f355dc03c43c181da5b6a03cc1af01aa379c03c947d290e0964767957f1da60bd413196c31dce02341518ed51d923b5c184861710923b8476696eb01d6071ca2586b080f3379c03381af0b0a16842d38ee71dba10cc03c8ec903aa073c0eb81c91db23b2c7728ecd05521a4404580e70dc501e62d08ee70b4e3b742198de72ce601e477281d9039a0f02b39ced70b6e0cba1e0c8491d9901e676e84a51dce16140d782f5029e1be43c783c1078601e400880150d620aa415196731db15b1e06a92faaaff3b3c13196f0aa5f10cc214842f1dba3b8476f921787d2477a1e0c4a50781094617a89191da60a8c04680d504a607fc76782591dae55fc6f3921708660942424cde701ce3b640d780d500ce212417a8e2b123209647678ed30b4e16841318edd1dce3b5421996cf0d8e30841ea92738c2e3b82424cde701ce3b6406b91051d9e098c76a8ed70c263b9c9398edd0b4e2122939c1af055210cc93984a51dca074c765944b282b022c3585273a4e63f3404692cf80223b4c1e18585290d) (ReplayFast.packedGroup 6 0x1c0e2208b2e8b6311042b3c4d7082d0b9e012802b00f2037411e80db08763b82008c0310b623b4400882b90ace16c476880110572541c76481c102623b74252814d1d96094408482e724fe023418b42e780620b9a008c5b11da200c476c870300221cf476a82ad05cf0b9c2c2825480233b643c681311dba0424a838ec90e061f0437c878f0de616c476881c1094a0534765812700d20944018927f2d9e004476983c305661614393825b1dce0c94333869113091e360988edd0212541c76487030f821be43c786f30b623b440e084a500d209443c6927f2d9e4b3a3c6c14d1d9604a439e8ed5055a2d442c282e68e0716c4768933f1daa1cf417a95071d920704018825728fe094a2d8c1311dba16c4773858d2a0e3b24252814d1d960944381808d01563b4ca92833f1db11c0e3c68ed529fe1c0a2d8c78d1daa541c76481c102623b74252825102120ac42d887890e4f053476580330e4d1e36a838ec9038204c476e84a504a2042439e878d1bce57ec7668789011a20ac76949158b1a579c2d7482b829a3b2c0988edd2a0e3b24084833f1db20be43e09325278d1e3639e95071d9207040988edd094a05347658251006609842d7858d1dce1c0c393c08d011e3b4c76f84430baa065420f4703aa0e3b2412881c102623b7425281090f1116be3c68915078505360988edd2a0e3b24128808b0e4e3b5439e814d1dca08e6218917e829b08e477381311dba053421283b18c223b820a6c2391dce053476c869d00561c9c76a83b1004a01e439e870301b6541c76481b9011601a412881090dba1bf40c884c5244505363938ed5029a3b44a838ec905f216ba393c2391dce053476895071d9206e404581311dba09440848025005601e415885b10e06036c0828ee1084a45fc3588ee505ea0be4391cea71db11c0e11c8ee72a0e3b240dc808b02623b7403482510842110c224843d0dca3b7c7728ee10f1e0ddc252949d077916be1d8873d029a3b442d781311dba541c7648025005601e4210842501b63b8407f83031bce3e5c76643b18e7a08e4773814d1da2541c76481b902623b741288109006601e406c82bd056e3b6476982f90e0616bc0c88431085613147728edf083e18342954239829a3b44a838ec90372022c0988edd04a2163421983b104723b5439e94b11332379c17c93311db108e61d880d902623b740a68ed12a0e3b240dc810900f20aac1578ed31db207e417c8727105626647728ee30e4608f437e8ee1047206421d8c1311dba0534768858d2a0e3b240848025005601e41d880dd047a036c770843b086e3b9472b8ede8763541c764814d1da2266417c8ed902623b7421981b904a2022c034928f0f9e0ec42c680790f2d266609889991db90ec60988edd08660534768858d2a0e3b240dc808b04a2042417a86b105cf04c476e95071d920424012802b00f2037411e80db1dc210ec21b8ee51e6e3b7a0a6c031029a0b9c39e83b11da90b9e0c5814d05ce00c478485aea3cf10ec29e852285cf04c476e95071d920094015803100f210842198431084a3b9c7728ee105764a24983825b01b60b9c07f812b1bce11fc92f92229e57598c12943c18d3a488a0a6c3c10b0a166c2d0814d02623b747738999886616bea838ec9011606e41f9c10904a21ac20a6c1311dba3b9c21995071d9206e4045806904a20424019803100f20bd499f8ed50e7a094c48c86dd251e036476986fd0f9e0644262945f083e3b7c2e58f2b0bf64e8c772413187e6379c0a685850262541c76482510066009401591e71da20be476c85af015a07040d981b91dca3b347658445067e3c647698ed503f2098412392550d864bea2d7d5071d9204c48f38ed105f23b641f98de70b5e05342c282f500d20944019801f004a00ac03c933113323b544108ee106ca08f4347866505d616642cf863f1dce04a4765808b0dc52666128873d0b5e05342c283f31bce098443b8ed32a0e3b2409882f91db226640459602a6630abc15a8ed51da61cf41308876a3cf169c0a643f387e600cc00f96a28b5f05342d78ee10852167c77345af806610849b045abaa0e3b24012802b00f216aa0a6c033029a0f322d5d37b020a3b6497782f91da116a6020933b29c63b7a18bc33f1da5053621c8ee1047a541c76480690842111477281c104a210fc76f808f0fb61b0c01983c91dc60f8c1f88edb1e96379a098c131088a3b94a838ec90842070421c8ee1047a0424128843f1dbe023c3584131806647b42d491e90d9205346f381311da20c5c76a83eb1dc21cf47a588531db50c5e018807923ce0ab42d74131829a379c2d491e90d921bdc92083cf04a204c418b8ed5015e479a18bc3eb07ca0c5c770407f8b5601fa098c261026216ae00382448b530f3ca838ec926623b649e680ad017207040d981b923ce3b947668ecb1daa57ec09381291bce16ac76882612dc209440198079079a16142d482491dce1cac3d6877108ae17e4296957c8b570ae42d553cdaa0e3b24084814aa663541c7648109037e052a8f3d5071d9201a4128803323ce0ab415782ab1da23b6476981bf011a4cc493b823d26c23b828f3d5071d9209440848033004a00ac03c80db2db203740808de71d9a06cc0a586b123d2022c00186c91d9601f40938129079e479a2d5d5071d9200c40e081b303723b947668ecb279a)))) (q (q (ReplayFast.packedGroup 6 0x159c76986db1dca08ac412858b2bd516beabb8de7047a4e822d5c3d52d3916761eb933a87ef49cc1fb856785560b5a20fc1b703823b340b18ec887ef08f43098ee707ee3b442c68edd0b0a107c1d58edf2aee379c769856724623b6a2b3c42f0acd107e1fb8ed10c263b9c15383eb07ca3b8476d841f00f201d49308ed30b0a245c7708429047a55dc6f38edf0acf0dcc2e5840f26b61e7220fc445087e3b9476f808f07ca3b6cabb8de7105a4de21fbc58500f20ab4aba94d087e748b412a43edad7e5b921e2c0ff07d90c6614e9276861310941e8933480ff3b74768807f1d9e0c24ad68ee680ff0a64036823d0842031c00880792b5a3b9c22184491dbe3b940478377293a20b494787db24ee49043619275077a5b9417a8ee300fe4ea46f3430985320b042218edf08923b94a4e808f047a1084abb8de7007e53ac42c81b71d99057e1608ee708923b94036823d084207fc1038ecf1da60a5c0af83c4802b3b5c1848ed5055a0a84046831901ce0bd40398079061e00547648ee107e63f347bc944b01264c6c410955687e704141568079084249e497781291dcd0c26150826b011a0c6407382f500e6019c00882c10612098c76796ed03fe10841fb856700fa0fcc76d8061083d159e2108073002200e40208edb083f426c4298edf08563b721fbc6c30ed24f1a1f9c3cf07a60fdc76e8ee50b4e4db2184ced52cc63b6418480932b0d0c2618c82f50e7a004417193c70ed61dbc363926d2d820c7c76442e79c3a041477082cf9dae005617a830f06120c441828ec9002a3b6215ac2610e7a1b1c04042519d9206fc39442438aba160a0a8c37b1ed905361568f2a8263169c9668254821306dca3a40af9d9a379c05781090f0d02be0948079015e0ac49834129802200b400e802f012e3b7c2158edd0b3e0fac8f1410980e63b444088f9705ea1c8a057cecd1bce3b54084842100f2036c0948ed1026202bc92f93e1084201e429440af9db20d9c6f38109015e02ec7158ecf0b420b3c8d896b882633b346f3842100f2042434e852900f24f82094c10900f23e5c76c93e10d3a1084294410985760af47688f971db1004601981311dba05347658011084210c4215841f1dc900460a68ecb2a0e3b241288109004a00ac03c80111dca0fcc0a882431dce1c9c22480db02523b84181931b1d9a21bc76a412982520ad47664129825205440088ee505ce04c476e95fb264e379c2b3878f0d9a02022b3c1311dba4c9c1218ee700223b941f98449029a3b2c0198845083f159c76f412984863b9c0948ed100223b94012802b056a3b34afd903d1bce098476a42b582a2090c773872700223b9417383f32a0e3b24128810903661e22121c0111dca054417383f3029a3b2c0988edd2a0e3b241288109004a00ac03c82431daa4c6c77082b51d9a06cc40c8de72db2110476f808f0f110ad60a880111dca00941218ed5005655d4a34424382623b740948ed10b1a0044772815105ce0fcca838ec904a2009401595e70b5e06cc76695fb260a379ca6e8ee082a30fcc0948ed102623b74a838ec904a2107c0a885d71dce1634a928ed9055e0ad476a8ed32bce539c1138ee10e561e3ca3c859d1dbe149476d415181b20fcc0948ed100223b940988edd2a0e3b2408480ad047a1cf47708ed50b560ac415581511dce3b4c37b858d0485175e1f981291da2541c764825102120af415b8ed91da606fc17c92f8883f0fcc0948ed100223b940a68ecb2a0e3b24128810909ae3b7c047841f0bae3b9c15e8ed9037e4b8a2ebc41f029a3b2c0088ee509ae3b7c26283f302523b440988edd2a0e3b24128858d2a4a4bc476c85cb056a3b4a20fc0d907e6004477295071d920424056823d0e7a3b8476a85ab05620aac0a88ee71da61bc43cd882a87e704a476880111dca04c476e80791dc60fcc11e873d05ce3b8476a80d90a7a16ac15882ab0a463b9c769858d1bd655cc41543f382623b74a838ec91dc604a476880111dca05347658109004a00ac1f981b3037e05247668ed92bf614fc3c68de70e063b9c76f858d06ee107c9828ee1101a1e2c8f496f71dad107e29f80c51f610fce0948ed102623b742eb8ed907e60abc15a82bd1daa3b4c773808d03f21634af3950287e70fcc393841f1dcd0fcea838ec902523b441f982f50bae3b640988edd1dc60044772806904a201e493b86e50d8e1dc43558ea70f2e3b9a355c23f076e020435543f3aa0e3b24128810907e5175ea838ec902523b44128810905f20fce1f98ee70e4e1ac21f9c3f32a0e3b2412881090d62107e0988edd02523b442c685e900223b940a68ecb006600940158079011a023c4ad8ed31dbe110426b841f01b6488c2eb924e87e704a476880111dca053476581311dba00cc03c80d907e602340478ed31dbe0adc26b841f1dce14ac2eb858d249e256a1f9d50707e63b22094c0111dca04a41598ed305763b9c0468251055a3b5439e95071d9201a415c8ed9037e1b943d0882b0fb61c4c06c80790f823b341b381bf2dd2148a415c14d1d9604c476e84c509ae20bc76f47c182520acc769808d04a20ab476a873d2a0e3b2403482b91db206fc37287a105763b9c06c80111dca053476581311dba3b8c29f870323b23b7c262882e8253053476581290066007c012802b0062094c12a859b2cbd1e36224869d2645) (q (ReplayFast.packedGroup 6 0x1d4a268ed305321cf412886c30d9649543a882270f3216147678825079904a60948ee1002e3b7411e80151da20a64abb8de704c2004403c815905ea09443619255048a09240038585122e4d0c76f859d1db509460948ee1002e3b74abb8de7047a005476882610e7a04c40408edb079e4d3a03fc1291dc201fc00b8edd047a005476882992aee379c130873d04a23b6c02083d710b22204047924684a301fc00b8edd047a005476882992aee379c130873d00ce0dec1289277011e3b7c158858511020ace1e791de8563005c76e808f1dbe10fc9a14251802e3b7412891ed04a2005c76e843f1dbe023c1e4858505610946abb8de7047a005476883cf056904c602083d72d3904a63088131002e3b7415981291dbe3b9c00b8edd087201e403a813105a20944a268ed30b960054768807f047a0a64abb8de704c2536c11342d182523b7c04782b1002e3b7409882b38b0a3dca158c07f047a005476882992aee379c130873d00ce0e22128ced9087201e40e181b51dca3b349b685410ece14a2098c017026104a600b80b982523b7203fc07f01723b8203fc07f1dca08f400a8ed105321cf4abb8de704c2541c1288ed9002e3b7403a842908463b9c76f809723b902e600b8edd01723b9c2178edf02530fac8ef40b980fe3b9411e80151da20a6439e95771bce0984a8382511db2005c76e80750252477203fc23d002a3b4414c873d2aee379c130950704a23b6400b8edd00ea01e42138435085a3b847738edf057a499200bc0170172541c03f4017802201e400b82f52d4e0ac41684017802a3b4400b8ee1056655dc6f3823d04c20a64124872b0ee20b4439e86111dce1aa41e98edb1dc6562476793bf1d9a058c76481c11dca10ec95e932285a3005476880171dc20acc11e82992aee379c130873d002201e403f815905ea4962159c58d049d01fe00b8ee100fe093e3088ee680ff01fc2c295771bce08f400a8ed11d92005c770829904c21cf403c8e670866245400c8877094a3b8c7698ee50a7a10ec294944d0ecd01fe11e80151da20a64abb8de704c21cf4033807f1dce1634219895b071101fe1d88017875a08f400a8ed1053255dc6f382610e7a01e4a6e807f07aa109477380171da6025415b80db00e23b241588843049d0ac60df82b31db1005e00a8ed12aee379c11e82610532109439e83d50d521614a6e8ee7075a01fc0fc80171db20af415882b31d924e440498ecb037a3b9434e9477056a171439c8270856706e41998eca85630054768808d084a55dc6f383d5047a0a64130873d049f019c1274017802a3b440fc808d084a55dc6f383d5047a0a64130873d00ce005c127c7db1bfd005eabb8de707aa08f400a8ed10532098439e9245037e1aaa00ac23d002e0aecac5801508023b8a098c3eb1db9005600a92d11db9005600b82b31da6023415c8ed905763b9c14a823d0e7a55dc6f38067086600540988edf12ea0df429285c50b160e9444f8061251e3b3c39d826e8263005c1598ed305763b9c00a843305723b6411e873d2aee379c033813105a63b3a098c1ff28890056abb8de71db60f4c098801705663b4c11e80151c325bbc7674015aaee379c00b82b31da60ae476c80151d9a057e76b817b1dc504c600b82bb1dce10cc1598ed3011a0ae476c8295047a1cf4abb8de70b0a166c127815f1dbe0ac476d804106e20f4c09892f68563385c4ba415f9dce3b4c04695771bce102c2e583770bc204c456783d31db65114767827b150904c62c284330e7a55dc6f3806704c63b3c76b94451db60f4c1df8ee324ea05a493b81bf1d91005e039823d0e7a55dc6f3806700f2005c77092651dbe023c0af8edd026210ac1bb82630c223b3c76b8ee728fa4aac715830f060a0c4414e85850b363b64764863f037e49dc93a83bf10520f3c1e98ee51dc63b6cb6a867b2a85057e00b8ee100e601e421c80db005e169c9994131802e3b840398079081604c4772843b108e036c76986111dce172c30885dd114104c600b8ee1047a18447718ee7083e0a741bb842b011e1cf4abb8de700ce004403c927724ea04c441483ed078504c614e873d2aee379c03393db0d86161492b4017847a55dc6f3807902623b74212815f0b0a16842d2859b1dce0a7400b82b104c63b3c76b874d255638ac18785f90bea3b641828ec90b8a1a4431f81bf1dca1ad476f844109a64b52158d5771bce16ac01c8041007e3b6c76785812621005e21295771bce0f5439e86c30d9a494c3d6801682bf04c476e823d058255dc6f3807928fa3b3c01f82630b561b2c3a882d104aa057ca68423d9daa16bc11e8ed1055a04c211ed6db1dc23b542d7807500f21bdc11e842908463b9c76f82b1012e036a11eced52d6e3b541fb85671da60a7cb6d8ee1047a55dc6f380670e46023493b87251bd60bd437b85af00ea004403c86db1dbe025c06d82af0bae3b6236dced507ee159c769829f2db63b8411e95771bce019c36d87239dae3b54a2a8e088def159c769829f2aee379c76b96db1dc208f476a85af07ee019c2108445087e111c7728edf1dce1b6c9d781c11d911b6e2e5808d293d159e2b38ed48b5f185c76e83f72aee379c770823d07aa10942d78edf0f0a4b62355c2f52a563b222ebc2f92d4d16beaba8079012e4bbc7688edd2aee379c3098ee71dc20a9c2d7825f1d9e) (ReplayFast.packedGroup 6 0x150c94140998132324477645afa7ae37a22d4c277041d169621490488b430c9419382b907e5096e15c825a8b3b1914a02459b8ee60bf22b9c6512b61159e10d83ec883f1fb487743ed8c8e1ebc34687e50eba0fb21fbc5e7043e1f843aa83eda44e15d21f5d32d0bbd0f361fe83a0876306cc0f443898b42232a18bc31715b5026604c8c911fbe0a0c7fa4387813209f47974319870e47b218bc99515a50c2607a80a6860710dc20b42e7885a516a169c06711fd0b4638886250ae50b3e08d8196857b0e1c1e442b5888653ca158c21b044e0bca129c2530562390c12f904e8563098c12e8e3e84a7411471e82612085094602380e103361b540c7424fac0e15d2124c52103b21d9a0aac15505c6428a123c60326ed091631291be840f56d4103864f0ca23124324823d86b61a82113d4a30aed082602e80530309081eada864f0c9a18146ad41f7812e1104a33415f83a658020a6c6350c7a0c920a2d5410bb504c61db859481773b1476386911d4502e675683d71d6d02dea07874f0bb102beb4f914301b501fe145932b05d901e61a595d6802f076429440158c7618cc1914011884e070c3ed400f857a51aa006c0ed063100260779392800f016c84d4005800e0bd40048ed12a0e3b240028015001a48dc76796ff2df10036abb815f000a003400a4007aaee057c0028015000e003676a8107053a093a003c0091da20014a838ec9002a003476c80071da65bfc76781ff0299001e0068ed900123b4400395071d9255dc6f3801501ba081c19f8ecb257e00e401f82291d9d003600a81051dc2002476880072a0e3b24abb8de7000a02ec05b80dd05523f84773807b0d863a94aa94009a82a0012003c005290a001405d8015017e55dc6f38079000e3b6414d96fb1daa3b841678130800f001405d8008800b005400280072d9a0c0a003c0052aee003c00a8107000e3b7c00680b8800f541c7649577085e10b4003400f800a003476e8015018e031403c810524f23b842118ee70bfa3b7a006d5071d920054abb8425086610c47708303000f3b9c0578ee4800b00340038ed1000a0026b3195071d92005406e80c52aee379c129825924723b3c1318ed5020a04042d38ee11d9a3b740a28818800b001411e86c30e6a541c76481b91d9600340038ed1044e003c76a833f1da65b740fb96e6800b00340038ed1044e541c764801501ba55dc6f380672476001401f86b11d9e0bd403f4007aaee379c0088ecf03ea005406e800d0012001c3619255048a1cd400b8ed52dce3b4c12395071d92089c19f952903723b2a003c009002a0374abb8de700f608f400180068023005c76a8009001a541c76480152aee379c1138007037207040d98ecb1dca3b34181823d0d8649540088edd29ba3b9c75382f5247e0c5a008c0152a0e3b240d98ecd0606070477281b91d96002406380c1017e55dc6f38011041209242d48eda849301841bd803703e6091c2c2934284130054a838ec903663b3418181c11dca55dc6f383d704123b6a11ec0152a0e3b240d98ecd0606070477280dd2aee379c7a580811db64c9c76e82099c823b8a003c0171daa0024a838ec9002a037406395771bce019c3ed9277247641f43618725000e020412383cf076e16141e58edc802f00240068227001f541c764801502023b340d981051dc2037406395771bce019c3ed923b0d86010400b808080130034a838ec9002a037406395771bce019c1308ed5020a04047708ecd0366089c3ed92770d8649d47a582091db6002400286b1047e20340074227811a022cb044209802a037406395771bce3d2c03e80179db60f54007cee327aa3b72006d5071d92005406e80c72aee379c0338ed9037e003c76a81051dc2005c76882f92b1200347674017801e3b5400b8ed9026355dc6f392371d9e00fc00a82e72a0e3b240828ee1037e0374033929d1232082476985a52d9e1b1c882400f802e55dc6f3800f04c609841138ecf03fe3b42007c01501ba55dc6f395071d923b640df800f2ade3b42007c0172aee379c007803f1d9e01fe0ff8015018a094a007d5071d923b640df95771bce019c00a80dd2476005c76c95071d920054062808d0006003c769807f1d9e080411381310d86495411e8e2b1da108f617c8244844f005406295771bce09841298ed08263005406e957700f6379a03fc0172a0e3b2476c95771bce098c03f8ed105f2220a03fc8b9002f3b6400b807f1da104a629f870280ff01fc0458ecb011e3b7c0468ed3002a031ca438ed70b3619a4182863f09b259aa03fc2f52a0e3b240df801501ba0314abb8de700ce1f6c93b86c324ea089c03f81291daa3b6c09882631d9e53dca3e8edd0b0a0c22113c01501ba55dc6f380671dc20c0c0828ecd27863b52094d5071d9206fcabb8de700ce005406e87db0d86031c06080bf0022112c03f8ed5020e3b5c182831102523b3cb5888531db904a60ff944080ff55dc1678de6802f0bd4a838ec91db206fc00a80dd018e55dc6f380672ade56241308ecf1daa0414770800d801a1f6c93b86b10d861c9400280131e9601f41258edb07aa16149a18edc801b00540828ee12a0e3b2406e95771bce02340068ed302963bd48f48edb0d923d2a00ac0171dba01fc00a8445105a3b9200ac0171dba55dc6f3823d002a3b44130807f02523b240df8ed900f2))) (q (ReplayFast.packedGroup 6 0x7c40c341379296234c068864f00de01c448f84bd030e076c280812d00e613ac190864f026d13ae487834527f904deaaf88f281a303444b0402581a204dc47384eb12a2120c48f84bd004913ae275813711b113ae23384eb1c2a20543d98489025a14b406780c100e201bc49d4137923e0344487807100de249409690a312a204dc0bf81db00ca228c278890312a623e4337881f0efa57241b5495380e601c4190834529ad240e48f892521460194a4b890f01a2247c49290a300de01c4096895102fe076c451897f12a613c403281371206197416d86a3068a166cab68756914701cc038806f2a9a1f543ee87550efa0dac1b6834505820c84882890329fa0844a8988a2a20b23e48fc50a3825a12f42804e2381ce03a47ee495380ea01c40378e23094a3a42492c0d1123e2494241802580e20092492c9251f4a13ac25e8950924b25fc25e895100ca3a343dd875d292e5284481435186a2401a3c6c4b7092d0346039807101a21e34b56959085c3428c85640d1921e034406785c105c20d9449285b712a60d2c9814953803201cc49b9435110924962e0951685c347442e080cf018201c403785bd097612fc4a882e109e21fdc2ff8925127707c40bf4925825a254c49284eb091e1edc3f280191276531c49950eda15a4244851c58d216939ce1318e72a0fb11dc8da5073868218fa47cc64f0ca223e2280c06f0a01413e84e867b21493e1642c82ef0c5218bc8764f0b81f605e49a6849e95330d6c9f84a7f94fe2a6277ccef91e153c5e78b819d03363e1278bc00503323c5a7e7c5cb22493c0e0498fce9df33c0c0cf81991df1412613d8f1ca07b40f489f82a3221940f614b829d22393c16044808f1e09134e26984412cd5409617184429dcb14c47724ff58846114495180a08473022c11c4fe18c7e3f7e23f847d006d3f6e350852a9f6328845178a231b2e22e27c8c06900da3fea7bec4250852108c8cb4f798852115a08fc11f1bd13dde2a681cd0a891b6e35185470db615127b6cde928a2160a7b4c32d0cc652d27a5c1ef020d3cde23086189e572104b468ecc9e13191c27781351ef9110e0cb83428833110c20c4eed832a11fc0954985930a4f3c9d54e49812a3922773c08b25813b9621180ef02124bca771ccb919fe0e546954ee18aa2086c2bb4cd589ea13cc66a4edf8ad215ac09e4edd850e500276dc67f28493b66aaa8a9f0432086c59b4ed79a0613bc5174ed588921862769cf6900093b46b2796929d9f1a8481e86a29d9b00f4073807a9d97023414b9276849f179c1648219049d12b669785e716dd0f668fa84ad07b13b2618c85b29d8b11b4279950c8b37166c1b54ec3a92244d275bc64323153ab60c0808701fa03fc8a04ea785361c8602292690e413a9635187d909e25a6273bc0fb2619395e859912904ba439a723c55d0c7d390e2aa90ee9c7f110c20b45598ab23aaa71ec36b253e4a52707c03300460502012c01b004a01bc707414d829a0ae43c64e2b80c2160498e4e0f82820612704d1f328a137fe06f93649bd7076cb454de781c202822d0c63b0b41226e10d889a90e7078c4394d998c8a191c5494d8d8b06090c1c54d8398fa2f0c7b28a049afb30344f281e3179135960f18135234d358615282a121a51f16a6a84da875b048cb7e42e985d20eb2255c46d0a0612aa1d6c4b923be0f247ed8d61096e12e425d8d9907920eb46b287c51afa225468984e50b6a3e446854d7d875a343c44ac64f08da13cc44a47c59a2213cc69e846d0caa12ac64587c5107a3aac1718c3a9acb349c1d68d7d1b1a3594281864b08da22526bec3c91a12190434182d9075a193c2368d290a0612ac3df880b0aa616d46904d619b3212e48f691df088a12dc6b094011a29358625c91df23da1114a0080750976033409e83c91ac235f4a0082e3252a204c8db8d07186257146404d7da80234726b0cd611b0a18f47ed8d83093a0e3c95985b51af9366625c91ed088a53341e4413d827a04fc01b47c183621f0236dc1030db51646329859090a306c44284d5b885e4f2a648c4eb2ad5312632a94d2981302348124b2f88525862567c4ef27ed266627693e6932b10aca9f482987d220a24c2c4252491260e06f898292eb00ec7bb48418332210248ac67f2a0923fe33f8ec29173191495c48a18c8a52a244dc5e31135227e32395dc910310a4b0a48778c824fd242cc645287d214e07693c2908f10848b048438bca5812416c5e329350a462f382909057147ca4642e585ca5702414c4390bad20866cc9670888f17642ef84471c8d206607a93d2902319043238c0882bf135c0af480d80ba48623e0c0e11ced1e6603481bf251d1e5e02d837d07490ade15b85d527dd1e3631a8e0e8dc7070c34886e281733ab405c91828c6318c48ac4787896a15123c2c6330c760af23b9c2b904b11dbe33a88150fc2205c3208bab2b460b423b5c4f928591da63b182fc8e9f13e439a474da52e385239ec4eb20e51cd60f18f6a8e57387cab4920c8e5318b417e4727ab060562092c4b52b060466092811909311c8ea14897528011c0e2a890ee8def0d14a0346db887a003a36ac7cf0be91ad6a9a95b08d5715442c740b981724662354c1352d6919a62a683f903010a061408289213116462aa85eb0b2118160db81b5106517f632186451985178604692848baf) (q (ReplayFast.packedGroup 6 0x14546728a1d03e22faa069c681046231dc1a280d319ca28740998cc706b630a46b28bea81a7027432f81370a2a08cc00c8681046224f404e865f01a508c604e865f026604dc31485ff27e208cc3fb85bd068a0d6c2788bd10462096c6368a1319862b140f1821b0ead096e50881f118d508c61188cc083e31a1c313813503e108c6343868519c22864612960f23aa2164b69409d8d0202740998cc717d60ef409a8a1c813b02742ae81330d0e1a0430e867f046217fc2da8539281e130c8ef8de51bc210cca438dcb054e16342fd8cef199e33143ff866f24ea20544c687b306e247d2118c09d0aba12ca04ec1330ba6130c04e812d0742377c11886290c3a529c5e842319992588c676409d8ba604cc35e84c31b5602740ddc7670662385a04ec5ff1bca3c4409b851f0a3a04cc340867f26da3784219809d004200e40dd93891b9e14e426b82a30c760e841a18daf0bee377c1ad825b021a1ff41b888fb1b9506ee00c843300da1a0c13a83390662036c6d78ddb01ba022c0dd810d055237c405e409d826627042ff8de50ede18ec319856b26e24fc41188ddf06b6096c6df8bd11b96086c04e476f803217fc6f2843300da04cc4e08f110a7209dc13a833906620e8411880db1b5e376c6ef8dbf01ba022c0dd810d0552012c5e88371042a494235ec1370c4b17fc352869f0c6a0ccc26e45d3826e12cc29bc5150c7218cc26d85d3046512ce09b85150bfe1a941988538826704dc259941d097632f409986870d0a14dc306cb5917b257f444f4537826e14dc23b84b3093a0e3c306862517b6158c35e46258d0a1894a6792288d7b183409b84b308ee12741c786850c4a199431f82e31762533c339460d826e11dc34386850edd04ce00c8537096604dc23b96a1283a12ec24e94890aba5a0c1cf82eb0c7e199c306813319ce19cc61241338c1a18743378019026e5224259941d097614dcb418477093a0e7c2ae82eb0c7e199c1978665246231e44a1893f19a633bc50f8bdd1ba636a40f183b9026604bc6d9816302f220647768d9d1b4a00dc4c181f32891183635e860d18dd1af609b84b308ee5a8465a881f0efa20743ec85370c1a285435dd2112d32186e1a284f12641183600c88130f7a04dca448477096612741cf968305d614dc313861d0c1a09dc01b94571dda13c47fe460d8a6e16762ae85388a6f12cc09b84772d42507425d868118ee33cc6688ce51c2a20743ec8a1d2d3213c476e44b3826e11dc340812d096612ec24b838f09d62fac34386810c521a1430d82ef0eb247fc3f282d10b7a33aa275c0190cbe12ec23b813f29123b7c29b863f09d6138229bc01908ee125ca44837d05d6391cad543538cbe12d41a9450180324cb2244c01908ee145425b88ed06a650042a293190c66122439144b3803204dca44812d077a3b7c23b84b309c20ce42ef44b3803204dca44812d077a3b7c25944eb867a4fc2259c415027a122613b8538877b1a1c340868517d62eac679435380321454a4c86db0467145434f41f18912484cb4c41378d061a0466e81f1026e335c6388687077a1ddc3eb8353058218642258233068a0d9c29b932084670ef43bb8683026e335c638823306d50ef634181f10c52187440b87630cde337c90285b7068a0d6c5638cdb240e308a1a9c683026e335c638836d0467078c50b41f18d061a042ff8cdc826f1a0c3408cdd0bfe07c431986370d061a0466e813701aa03641ae827528be00cc2214137803208cc341892f026e1a9428d80db01ba07c433283cb0d0233743198cdb0cce308c2968c71125a24ac29c93e11e6e285c8d89469158e08fc6e68dc71b6237146e4843303ba0aa43b64137803208cc34181f118e2197c66f892f0c3a04da119c6830d0233740f88633018e0b5c43541f18d061a0466e823303e214649c5423386ba183435041f180321a0c0f88cdf18e21a0466e892f0c5218742ff93f10b6e2b1c1a2835b06be336c61180db047e3cdc17e82c1271907c600c868318e21a0466e892f0c3a17fc9f88137868a0d7c06d86bb1e6d034e25f86da819f12944c240c187a643ca04ec371013901d630e8627282101ce233859c80e3456c873858d22d101be09a8fd680cb4c941a9402987a6420a00dc1130035009e21283bc804b131420b401b898a063a00cc01b123e006425e806480372224037802500320cb44bf801b0c9a00a40138070803701bc00d897c80df0064037806480e30064032d49700c901be014802500320cb40678659004e525c4d04027923e01d4037845d08120e3c0128019018205b40ed8027121e48a440a881f0fc21df41b5834500e2265c77088e880e348a440a807300e2199c9f8832b0c7a0b6424c80d311c246f45f540d38eaa1f8477082ef10e204d44b740cf80360064a4b899c8053247c012868f00ca1174060816d0052034c067941d0a5638da060c4b30051009e2df891e803716e448f4019826e0064060894111de233c00d80272a16009433d8019110a01cc2de85b7126624dc10d823f212d02b6056807c805312f422e85bf005104de98b802481a31af427791f4818308cc012c025121e034409b80c112da385440a875500e201bc0f8817f025a235403294a1292e23d20f8c1db11aa25b470a881f0efa01cc037836d0582254c47a8e2f04222232060c91f019e0304038806f0972) (ReplayFast.packedGroup 6 0x531a64cc9db152f13a45f147d78c6a1f5a03acf6300ea3522476c63d152e23b263bc395185912163208553237a121435b4c75940e13a464c4c73945a13a468d4c7199563492637c6271451308e6cb8c2318db13a467c4c4f989e26b2634c4e5144d313e2748ad698533ee45154c2793b613bc5ef4c25945a13bc6804c238d0e3ec2067d07120da3c3c834906b019e3f4260fd37317d52f761a58a8a97b7064c2704bd9850e137a5ebce1b1df638b480f4b5996b233f25eac51b0d492b163268ac497a727bc2768c32976328c42778d0496bb31f42778a0496b72b6427689ac96b313bc51446e3886a1b8a536c67f14d92bde33f868118d129b63408a6c929f119c4a74acd985a13bc4f74acb95a613bc4d64ac98bca2b7a563c1e324192b163278651189d1f1631987c495432d4c2f28cba952f145419e86a2889b19cc40f877d103a1f64328921103c613b41a383491fba14ec227844d24792a3e2748c308c4f13a468b43bd8c4e0ef253ac7530ebe47da313c627090d28762f28a2c92470d843338923096e02ba3e2c6390a2a1f14119460b8b164dac305841686c30d8430494f092e754dc27889729437251c0c44a198c9a2e9a50bc7ff142b04f4b5049c188924fe24d5c5170a9126862748d18828b521c0a2499d9a461a2ca598a2a932f447c910498d89e6362a4c2d40d15ed25fe27c96989247199c1b18922834f5a640d392108d2f50ac34b8fe5025a050caa2497d806a40fa4bbc183030e014495b496fab6e2a5a4b6c0c32bdd258644884ed14fd254e23b863e92a306041858188928744646ba4323a6160c8a4a0c6a9152924fe1ab835901b524f61bd8958927753bc5f54231846232da49ccff3093124de901854c926b10e418c492f83b2036a007c1ef001d11662a685470a2e1162487c4ef1fdd23c60f188d189f21d32461d2712b1a58b23fec1a3052518864978a108a6f14dc657460da59237ac36045fd896e151a2d9c4150bb115ee27a8f6a8a3b16cc9e243538a3a17f47b4835289d70b8c0eb81d311be0caa1a9c51d0bfa18341a984770976507409684eb16a618842bd823111861ff44878bc08c4331cc5658c27143633848298bd88c1b14742db809d11a2188447886430462230c3fe860d121f13b4321809d03c61a343be875d06da243c16485671649243e5508a8f2a9629d2478c8d10a3a188404e8c7316b22b2c49f8a1b19c233ac5ec82c903c6179473d48d18a3a17f425d865f0ba63c4449a88d111e224f496988868c1b31bc6388bc11566305c3068c7491872b246128ce525a62f5a3fec9ab13da27649698a1c8c1b11b412d451d997a147463545d39296254228ec51d0af3174c65b451d8af214743208941121e183482087fd09da2b223fed0410c8202743fe8f0d068a1d9c56647fd813a2d5c46187fc921f027432694b3121d183604e8bd712862f6a28ec579013a338428e8a1a8af317f4306848912a641044d5893b125e15e43b3835b126d15e625b894b013a2d6c49c85790c6a254249dc09d0c9a24ecad84953813a2f4c5ea89d90c9e13a4ad8460d8bfa122466c8a1b09d218324a8d621015d252e28d937e928752bc786494193b241044d5451d89da14723f9c7df0fe6173a49fc5fd143613b42748ce106a6336249dc489125d24de04e89772b611226a60813f091124ce3ff8498925f13a4659492d942213b465a492b818a473a492cef11fc609fc7fb49238a361a8a48fc38f20ca209a2bdc499092e04b45a9838f0af51b6e32f86db0fed243e5eb88a916ad1f8e46783268faf18e431e8ec88bfb17f465747338432387c16487328dc3078c39546218cbe58842ff8f1127e21fdc1af86e08bfb1f5c3f18cb72d1217f404e86208dc3148c06395750dc1006600c8e489207006478148fb80323f8247cc0191fbd1b6e00c86da901b006440648f580323b3a09ec019027923ce00c8ed0888f006422343eb80320faa0fbc01903ed159600c8564815f006405742478032091a477c01924c9001e00c8006801f006400746e180321b82474c0192cbd239e00c940291c3006480548d980323e7a46ac01927fd234e00c909a919f0064b2742eb80320baa451c01924c1223600c946891130064a26488580323c62438c01927b1216600c93e0903300648ee40db8032036a22cc01908b100de00c80368fff00648d947fd984a58cc67147e38fae17f4b448cb7197a28442e987e28faf1f5c2db95830ffa17f43ff85151032119c2348cca903302745e88c1f1586096c65c47ff803212fc3fb8fbf0c220d7c2a581ef12464ffa3fec7d70cbe17f404e8a1b17b22704ac185b7184e2b2c6668ce905b65b4c32e8467047e1d4c919875f0aaa0bf49f98cea8faf32f465b85fd0fad1f8e04e87fb0e2220548ff8e7511722f4a3ebc09d0a6e174c3fd8711102a47fc5088e7517a11af62f386bc8edf1454a1146bd843e3c22314c51511da403c26f46218b6e174c5a987110fc632e470f83172ae117ee70295bd014d16ce8ef85b28ba7179c5a9453789de284228ed61f199912ce2ff8515046614dc99086350a720cfc47643bd9f921884ad8425b8436154416d925b20fd08c62f385e316b907c619691d0826f18d4b3584d32715027604e867f197d04ce1cf94d90939034e05494bf00b2090a04ec681026e04cc04e823118ee331c0698fbf09e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa43d844e789de139c52a485592020f4474748439d2e0f4c8ad48178e5a09a2359d0d91c9d1ab631086b310861ab440b903709d228c2356c6ad1a0d210e4d08a2a904f1a2c63486af09d2345240bcd1f196640dc68c47fd991a31fc6359037190d1ce66368a208e3b27242748b648d67193c10386ad89d2288a2f6c68b241a0b2410b87fc8ba311dc66e837d09c1173e2748a268acb26d42748afc891b50f42b288e8890b193c9db447184c6330a09fd429025a0e3ca0d94a68093012461c813f009227bc5d98c2f121e30b209fc485091a0124238866d096e04fc5474573988e13bc500447188e2012461a4475ac6e30b2238c471091a012423a88150fc2531c1c78acd096e50a4547453b93ee13a462b448d80922f4c242c0490d02578c7b14471809211c4ad344758cde193c66595d288e3178c61a444d939e04d45be43759b2226ea024c04917d6194433788150eaa2db46c8804915bd0b463378815102e1f8416843498c5612321a3c04f1cd10bfe2f28f6285ef15542f590ee844b1a2c611412f97023644577404d9d263a6c2e58e788093012402682250b7e04ba112c049009a16d42df82251eca194433788130f7a206c3f78a1114560bdc51142258ca219bc40d87ef19fe32bc67b82250aaa334a136ca3314720edc509422599fe08fc569412f8b6a194433788130f7a206c3f78bdf17c22f4417b8be88093013409785bf00921944337881b0fde1a0433695352b622f4413685b5152e0892136c4b7027f5224a608477285204fc1cd8a172aa212242da866a844b277c4f38cd7134904be0248651025e19bc40e87d913b62f945f0969909e213cc76e8be280930134328866f102a1d5433694a1025a01247c6832f04490126328812f0cde013434085bf0b6a09b4496899d0aaa331c1c78049144613b468440498ca219bc40d87ef199a155471788150eaa528402482db10261d7c3ca870702920edc2f6859307b608fc7118cc310aa4fa444b426d825e38bc02685b50b7e194433788150eaa204c3af82db1212207c3be881d0fb2206c3f7868127f617941368a231a1a34244a68cb125163334b4c94612422078c22683490a760b3412e84270f120c02136c6810ca204bc9fd804d0b6a16fc33782db1026190413682ff068e348c68a855508da32aa1a3c5e50ca219bc409875f05b62424717881d0fb2206c3f788150e0e5a64a3093e909e632cc68c844d0aaa0edc12e859285ff1a045088a27145628942aa8ec484db1a04328812f27f61794337881d0fb23b7427889c92d325762026c573025e01345f38c271351013617f804d0ca21a045ac93fa809b194433788150eaa5284717804910261d7c16d89090fea1a042f18553237a4fb40268843042a12149fd8827251613a40d0837508de535c35683470e721e7413685cf2c26174217fd5931eca537a026c65128c646f4026866f102a1fd49f685530bc6204c3af87550d020b6ca50821527f6209c242890908ea11bc238934482930d240a482fe8ae719b419786510cde20543aa8573123e1acc25b871c8ae71944097866f103a1f6440a86810c8215cc4b08e2f1276303492189e492c329fc44881fb2d322e1c27884f31dba2e3a2b9c6810ca2178ca3189610ae51ace09686b28e3b1c7424f83ff0449247e25b86510d02178c8de891f0ae60e3ca148c9893531a042f1857291db23b431f44c98fde164a112c4b7093e1c747858a1a825f1a04328866f102a1d5409782250bca31f478089d71b2226a2112cb23138a5b4c5a5412f825e0894328866f102a1d54340866d0c8212dc2df8bc718d611dc23c84c90ff60cbc55a8c75178a36445a64c758b6a0f248ad83b7141213a464d4bc78eaa5a840968cde844b0894328866f102a1d545e38bc9140e5b4c6474bc78bc61a045ae85728e3b12dc24c8189030a11ec0f68158844b04bc328866f102a12dc3208225025a530424f838f237a31d467442258ca219bc40a87550d02190466d94a10bc646f44eb87fb071e13a4a148bc683f71a04667412f99ca33845e1856f0ca219bc40d87ef102a1d54409868129fa16d40978c832b6104bea5080490d021794635891118fe321c5028555076e32ac097859308de08fca3d81fb0e3a0892674c681292a1fea672c5bf19c1338e34086412771338664186810ca232142f195b099bf52845e14cdd88ee56144c74cdba9422f2266cc21b29f9335e2aa823f19a70edc2c94cd19c3a232c30c473b9c3a096446596788d6752845f346af89da3d8a339d57b26d2086459145cd871e47f2264c5e5169112162f1867310261a0432882db090a4fea23ad54b06eb01349f685530d02194416d94a1042a209c484837502221acc357873b08ea13242e685d1054609b217bc4670ca2155493183b70b260bdc6d04a8f951e27ba667c5e5248517b62aa85ed0776163a666c5550bde5b7a665cc4d11522cf2663c8150eaa204c8328caa98d331a45124cc587920e1424b44eb86b213aa078c0f11ef112ae32a84aa848b187412243a983fe0ea2476c63711d90eb60458f04862b0c541d64907822e241a168c64305a1330e033923a91ff178c47f42d381d20b4a2d2c29d0b4909163428244870f0b041c34cc181da5b42004c1b700110ea601083a899770a9c7334cab8c8e496a421c2db1085247e33a88150eaa1f843408553123e) (ReplayFast.packedGroup 6 0x24de1fc8c9291a70edc5f048c3826a5844b69484b959229da338d0b31d2e098c8944601813a368c6f083d51bc511a604e892d1ec504ae2da812a839307b40f782468287185cafc8936825719b4024832f0b7e090c1c7812b2d0e38248f981c92baa19bc40a881f0f661df40a186010c4a11a4a8783bd2bee17ea234c32f04864a641f5805508d1189656583bd143518060a1866d0092090c197812b2d0e16fc70481c92baa19bc40a87b323e60e3c300854f0c4a16cc02a84c31c4918960248243071e19b4095832f2d0e16fc70481c92baa19bc40a87b30a9e1804345881f0efa204c8db881b0fde17a43088625090e18ac338884b145643bc4f7484b9eca360c4618bb28ce328c47b28bee8c4b17ec63e88c31859153e345854e8c031a2c0a1866d0092090c197812b2d0e16fc70481c92baa19bc40a87b323e60e3c94c83eb00aa11a42a7cad323ea25044d8446998ae1574a8986172bf2480c69243eb87d6234c47c833909c109b63098e2282870124121866d065e04acb4385bf1c1207248f9855d04da153c16c8acd2ace050a136c0490aba04acb4382431c461804a79936b0c2619b419785bf1c120724aea866f102a1ecc8f994bf18ae0e3c345854f06821894a898077269a03ec6ec8a11095209b423484868c4b2b4c4258ad6839316fc8f985ff281e388c46984b31c9201540c2c189030a07240ac45398cd6254a095c04904860e7c1cd929905d604aa0a1c6712bee1a0c68f412b8cda01240958243073e157494c8d4d0ffe5682095c04904860e7c1cd94bf0aba16fc6ba8c570cda0cbc1c792990a7217fc71184c508ee12cc5628625067219bc278827705d6204c3de813d283a04ac0a1816302ce37646de8d8b1b3a37242588a229b3b36e46e18da91b5a36cc6ce825f1e5536f65628a2b142236f42258bd3135a08fc4f74e4987f6130a723c2831ead04ae13b8339025600da6a6cc570b51153e335854e99274ec4b2b934c8bf7324c5c08a3f158e3532053c0a72c8e17ea39cd295102646dc32595f70e72309461495db09b5391655080b90c2e2e3c7988e37846a2db4716c59116d52e6e5cd95e110962d92663c68b090e5782636cbb12a9e56c2144cb4d050a0a246638c6d2bf24a82711d40f1c461864aba94f29c4b3a5c859825f04c6439c894861324f9388e3088525281d386e4e995d7141d38562f38b389c27179c53b4acda52a57dc4098c2915962b345ae875f2c7520860e088209c0707b49bf81d70cd137ee30880b89be302445c78df091f7239c47d4df7896e3c4a6f8cf3110f537ae82c904b04ba184c83345638c26158a184c3091c0a15324a3c177128d287650e89c89bcb1c7c737825d1d0d377e78087ea8ac7184408388d48a3b17fc33285b90ac614726e8c9c92bae28126e5cdd11b4609846e547f38fe655e26edca7b286229e26e9c58b1b9f09d406d4a358cb608fca178e1e946728bc2748d1c88d311a4519846d1469373610c8ce088d311a42338a4089c7056428f84e29b9356c44ce8dc7876e288a6dec66f10361e543458a11145647ec8d58a429aa305640c04ccf8ffe5a825cdd5e10bca212c68d491f9d12333c48f497393a213b45cd445f92e6558a22cc4bd08be11626a2cd451aa20edc664460b8c160df49b545dd9dfa394400245698bb617742b484169b2f1ce43268c288e7356c46cb87388b5700fc2d54dbb9da63e2a6cdcdbb013a36f41ea8d9a8a9f0dfc2a74dc5aa1e56c26d8c2470bb52f167778d3087d700dc20a83ea8b672f1404a85010b6600da22cc0db03da11626d0d4891b4136be30f8ce09b57179c5b34d858cfe1a0c6c24da58bce2d226d0c50112a532ee7279067211e4164842907b1d620f4c65d4d8b813a24b4ad840299c0650241eb80289aeb0eac99c85d898db31b46fe445f897a117a66fccdf22e13596b288e069a4b590c2a44ce99c8a33a48344d19820e036a3b4c0d926811a5632b86950ed220e2676c1ef030d33ae33f95ec92bb33f42f38b6089cf139c6a584e9147922d64ae88b499d30f4c8354ce589da3452670c643274d337e75183d322ed013602694b699bb16042e14cdb87a6430a636cc6d1eb10e4e8968fff0726436a63bcc77126131d666d8c7507a60f5c8ba4cdba2de3a741ea916c999737cc49883d31dfa0014665819b1ee1335e1d594f9281d334ea988fb507a63eea667c3d707aa44ba666d5091c25332e7c083d31f05331e745914107aa44ea647c3952819320e2b0858298ef3be412f8bd698eb3a7c1e88ea098db0f547ab4c5792320e242c54bd397a639a242ace2510aa3d847134c2f8486234c9b54239853208e2611d0fd21ea0f448814c0d9c2e162c2e14979a2b625e474b4bd3a1c20f54872484d9d5e213475c4bc798ee30d25e2c5db0bba025c2804b8f971e4424731826121492e3e86d8e73212d2d3673190cd07aa43124c2cb0915d2261458c4b4ba15a0f5485849c581c24932026c9c504c201324e2d10b1f9e44aa060c0c113892b7e2d18318952f4eec13090f507a643f250dd5f715dd284e72f8e6107a239724e2ce711cda0f4473740c181820f5c1ea90f08183030487d49a9807a00ec00249619bee37ec1e88df8929b39fc76385cb1d79247e74283d11d0d240607381ea90ab0f5c1e990128c6318c442a95611d2923a69b694650fed210e42191508fd3)) (q (ReplayFast.packedGroup 6 0x15740d340998256005406881530aba4a64121839b073e233c9ca866f01a60e742e282f502b606248108953006e07cc2d48277046a0c7c18d858b0bd2184c0a781312152026479e8f2f092a06fc76982a1021609c4948814a829f04ac17a8b6301323cf479781bf029e0a849cd415ba532285c25b82770b1618440e4854c81a3054c095855d002a4a64121839b073e056c06881898312064cadd8bef17ae2b8a0c9c67f104e57da0c4c71d128257dc3418b9482a704ac00a93950cde062494c824307360e7c467855d02a6205438380d30aba4a64121839b073e233c1ce8d752042254c01b85a904ee08d4126831f0636177c2c5958708263bcc2f4818b0326036c6fb822502620a044928f41094a3d1a098c813236e206c3f7825318922e9c0988b5e84a72d5c0988b98844b31fc5118d0916c60a044cc41a78bbe0ad42c54189a5320054121839b02560e7c467855d02b6054e13696750bbe09dc19c815282b7233c23b895302b623cc18886032bf209d415f415b919e11dc8108b510b5200da068c8cf142e12dc01885a904ee050c18885df10d63684a7940838ede089203ad4fb145900562df8075002a020c33684c301a2543c09586670cea3d8c43b881d0d0236fc3be87d917d62db410b8b0b157a069c4dd40d1aa1e0c3203ac01502561dbc336822501060c3403a8f630d061a046038a531a9100562df801501064e540688583061e0ccc1c540d1810600541c79395068a0a24b3b80d10cde0ccc232881509be1ecc278830710662ec200ac18902565a1c2c1863b0c66056c00a83232876550412a8913018a59220adc1890b0618cc31d812b002a0c8c48996872a821864a438235010618e42af9539014e4e54041830f0cde206c26d87ef0a7a3cc45b686811c5a31b200ac12b0312160c04180a704a6018c1898015025a020c9ca80a7061e19bc6c6881510360ce43d987ef02b50c4e0ae81752d1d056e79889c90e6e0c4a00ac5830c6618ec43e801502b60caa189c5830f0a4e540418b6d1bb61a046368e452bed094e0c493952d0e020c129830f9c7619b41128c6d2bee0c36af0953529f62872129c5830c6618ec31c8d8d2d2e065447d418983120e3c0418675102a207c3aa87b30efa094c1a795e12a6a331c354862f255e27220c4c57d071e020c0959677272a0624337881510361ecc3f782e301a2119431a9665046a0c1c6128bb10b2230a2183ccc7090e57dcb178c6c81a3034434586870e722ec2068d3950cde20543d980d10d0a0ef4b1740d1a72a19bc40a87b301a10a2633788150f6619b471d8225173656c20c4c12b0106382449b9677272a06240ed830705c60a22183c38f272a19bc40a87b304a6577ca5f8083290e550412a82ad1e622db4865894d04c63f746c14289871e04ac0418e09126e4e5433788150f66094c0c481db2c9605841958635272a48c40419677126e0e3c33788150f66094c5c782c10c2e3f743008b5d01a331b439c80d105125782129c54f0c4906261c7812b03020624189830f060e19bc31f881508ca1ecc2a68cc70c2e2e3c31240838256094c1ad82530106090c1c783452a1e19d440a881f0f661df4068834f0a9e37441448c7d2bae48445bb4253825618142ae9687028a16fc33680832a1e090c1c784c3272a19bc40a881f0f661df4068834f0a9e0a2463e85fb04a609b42908d41171e395c0bb913884a7090c1c780830b7e19b4095855d2d0e051417193950cde20543d9881f0efa0d3c26191f304a64d349d883f900aa03ec4b6830d0b650d3ea8795f70c4a0ef42fd430d8bd2543c068854f1bd60a2463e85fb22722014ae58367042e57445bb4289a3ea3d94511425384860e3c04185bf0cda4e5433788150f660344261855d2d0e05146ba82531256265c901860116aa2e3c6e282891585094e9ca80830b7e19b433788150f66130c1218e090aba543c1c780d30256595412981810c260c4c2ec863f09b211941aa84871441020e2df8082826f04dc2ec4083869e020c30983310b15020e09582431c12577c171834f06ae0d641ad834523e6034c2ae929910d60b7c06d82531e6e020c2f48c2f273e201419f830d0cea376440f89bf0efa386a1a7c243076a4ec42ae95f9058204acaef8e090a5a0e3c06982f5028a480c16b861301ba162ca78826b06724e5450d866f102a207c3a087550f661df44e480d118ae153c5188ac91ba20d3c6c14c57ab1e1892564c54f159248346c1473789de2d821dac12b076a18162ff94f0876b157443582df0486577c8f9929904a64d341fc8055018615241f5852a85bf07b462b4253a72a090caef855d028a35d41c780d30b8a0b7c3458b5d1596309c29b8bb1185219bca898253171e205440f860502d21d043aa87b30efa40e45aa95d70592085c957834d1e36428414682dd04e2022407083b50e6d315e94c81c903de374a16fd3950cde20543d987550486577c2ae81451aea0e3c0688b5505be18945ebc217113d0b7e121838f01a6153c1298217255e360c179862f05be0b2424384a71e352d564e486a916aa2dcc5bd8a7915af0edc566c71f1bca397a068c9db17be03445f04ac9842e0bcc6c186772cb5168631c85a0958b58fc7b64a1b9df23bfc49895cd17ad00562c189130029054e09e80370ffe054a50cc529274a3b52234caa108d12506afb8a192b61) (q (ReplayFast.packedGroup 6 0x2b6a095c0150106321451480991a4230d496f8d310092078cace8d0b0e9a186c7e940998106005404c8b5918de04ac1118099002a020c6428be714524a5440f877d102a1d045b485ed15b504ae041801501322f9c0d68c34813300540418be70256005404180991a6228a44ab892329f633f2095c01501062f9c04c8015010628a45f38c351a620124685890f19fa3e8c09696a1298217fc09b4099802a020c6428a29048a30d4afb9295102a204c3aa87c9236e342c4878cfd2a5a2da404c82f3042e089204cc01512ae04b409596a11a2e119431c85032372026426642459f460d2c096813519fa342ca608d170a064a4c0cc8f6a844734c433385a8835b00540418c6f16b253040968fa2826f18e409b412b896e0b8c0958477204250a449c83eb20b611a4126845881c72814a398c7c8107038c12288a90446020c2b58b6709da0b445d5838f025a50640d642458446038c12995992bee2fbc333835b27e204fe5f58681027d088e00a952d0bce1a2c12980e3002a17342b58da51b56078c4688b62827f587c5f040e38106094c00a80e3027e54b412288a90446199c2d495f30e3a3d8a111ca3112d634ec3408f6309d2088c68f424597d62fbc34082f0827f038c0418253027e09140a98bee85e3199c2d48be11932587a122c8a9061e199c2d481ad96c6193c178413f84a600542e640e381060054071952d2bee04fc45481ac844712dc171847729824084a148939025a0e3c24682231fd234ca0d6d5f7254a29da09fc64b19322fac8de838f0619038e129864b0106038c0d684b7027d06b6254847729120b8c25b9021127212342b040e3810614b434585e70ad6157c6d284b70612038c0ee8015044a086c83c86771e45038e94a881f0efa204c8db88150eaa1c1c71e836d069a0b0407184b729825a8424f8b63048a2d92071c12d20f20bcc0d6822101c60ca2122c6392cea46e42f485d88107020ca878245060e0c4c34085e31ec50c4e2d98a2c860f276c5f58be50d02178c357408384a619b4183831301062ec2189c307048a094c33683130b9e28c4516876f0d02178c7d845cf8b9e178c2d9cd01121e343a189cbdf17d61a042f185b2860f0914183868b0626309a183d295102a1ecc3aa95f70bc62fac6808571145909161228c271152153a122c253002a0c1c2e6856b048a173e4548bab026a2d82122c245152115ae2b589da8b9b054c5e245b391722f82183c0152bee179c1128307164d15c609a82f30ae23e6a2d4c4770f8a23b2129c5a904a64a942d980492b3232645d986510cde207c3be85cd09662fba2e6c34b2bae2c9a129c5a904a6194433788150eaa3364122cb270abe0912129cbb304a641022d9c5a9183219445e18f6f19b1147670b89190a3916a654888a914ed0b4632082d10c3e18747bf42f191521c741788b648ad722a44e4413fa52a20543f084a9027e50722b0c4a928522c9c2e68be88abf179c593454f96c213bc4e444a9a52a57dc40a871d07ee3262242c551146911a62b585a8877b13942e743b58cfe18321cec64724650e2e3219214815f252c057435980d2241a1abc2a90dc50d3e07792c484b7191c12d416b82d63c2a18fc6550ed509460d88250848b0864122425384a6282c70a4313a0822b2cafb4245848a36bcad8430f91522dc2186c4b728510c1e4ae9079026a272215ad4a30dd50a8672d83d321590a260b8849e85030a743b642718e3620d2136c20b0bb5094e2f38e1519b22c9a112ce1315b5083e049809709bd065668b85e716c900562da80148327036c0f7818082b7085c84e41538cce2a62098c0e51fe904ae2898413280102662f496d6802b054c04c812b002a04c40ad4189873e0e6c2488667119e15f431f415b8cce0b8c97e835b284653c427584490a4611dc81089532aa223ec2af839f034d054e04c801502564bf449141318256026433380152532090c2ae839f0736233c31f89530ffe09dc3054099802a16fc04c813102a6344c0ad838f0b06320c2af8d291a6e32fc1db889512d6069c68f415ba72a19bc40e87d91a26207c3be881b0fde1e5440a86411a7634a469b8c8d12ce25a45188cbf03f615548d583b7090a5a6490894610b2612a40e182611101054e00a8131272a19bc40d87ef0b7e0264aa7815b02a638ec69d8bef0d5a4fea0adc5830c721e320a9c099002a0e6ca9c839f025616fca44819511ce00dc49b820e826302649ca866f103e1df440d87ef002a16fc0a98225026215842af818908d2056c1298193034f04f4a0c415b8cde204c3de881b0fde0e7c473815b032a064a0adc19502b506262af85610c72089450a415b9542069c0c44131813216fc9ca866f10361fbc40a81530cfe207c3be874102b611a412995f718e22d6cacc899d206e04c45b14253abb2212c0d38b6d158e28b20cac1950ba1056e2c180992cee00542df893707360e7c112815b142d0896a448867116a57da0adc015025602649ca866f10361fbc0ad820f0d5a31ca107c2e3096e11dc2e88953118e2f6c19c820f049a0c7c5a88ced29a1056e09582e3002a19bc40987bd10361fbcafb95351542069c516815b0311069e2f28b63206e2daa0c4cd331a36351c687415b8cfe206c3f788150e0e1744a60818b067204b40d5820f290238da0a9d3950ffa32220a7d67d169104c62f68a2281a3) (ReplayFast.packedGroup 6 0x2b2621990e50852149c1e780dd1c82477c86f90e307ae023c734817901fa03cc0b3905121aa3c947f68abd053a01a40d9925c8a4f10cc87280dd17a6438407e80f301f601b421290d51e4a41440448abd24f6149c875829d1615149e07e90d500da10cc872842501f641440798f2501122af43678cc121ba1b643d6877f24f6037456490e91626438c4ca84c50a4e14b48eb4b1381fa435407d905101e63c940448cc121ba03742cb90d3052e2c2e36e81b3160b059c7f64ac981e63c9421990e501f6414455e86d90f5a109406e93008b2f175419d96810b2e53d255ec84f156705cc7ca443388662a6630890ea846f066c818811b046d2a1e15b90d2946b15bc1a94a0d9102282e0ae8fec886703fc73480f91e4a00ec06e8a0b150e52ec03e8a8721c210cc50690e9020a435414e80ff1cd2019c07c8f250112040c82880dd0d8628d43ed81b120612a1e8738a0d21d214f408290d5053a031c06183e926da47b48f391df12da16141b784c521c61a3c217840d0f3f4b743cf4a0d820641440db80f91e4a03fc734843501ba041486a829d1416019c79c86c714ce52ec50688252d89299e4c18e68946b1b1493d86c3020a435407f8e6900ce03e4792803b0112040c82880dd146a330486e8a53814209f419f90d2946b10cc21790e129c6438a505d0e707c24384219810521aa0a7407f80f91e4a03741fa8a0b141a286e030858112fa0e9250bc495133928360448e690076544c6614a0b820641440db81b5036206cc87490dd20623fb429e943906b625b24ffd5691c3d27d6a5c8e1e93d3198cb1e47b9911200647ed46458c8a3e121afc35f17a90d263dc834893a30a5c1a749c18cfe470a4ddc0e7269126a632085bf0b6a1f0c4cfcaa1253526762c083a092df16f465b496b93fe04d46224969969a259e5708bed042e2dba4aec37305ce585c04f492f887624ba002c0051b75255e26285208c3b187459a4953a16a44ac1418f48929b2a1c4a68c0f18022cd24a6cb13181e2e8a401c65705fa5904401494b847e25066c882c9214d15c62778570926b03ec8e542438b7a16fc1218925802a32f2121c5bf04862f4248cc2f717d5090e2df85bd197a08042da85bf0f86205450885bf0eaa160410882f3025a04d41219419195d1f0e33792950f85245e47d871b1419243e31888fb98ea02e448f817b11f5241e64e8cad18f2325c28186ea91f70d9c01447c38c9a33c2121c243104a549c20b441d8c6232f2121c41d0486549ca7944b18216367a187c9a900f907e621381f885570bac1a1420989ae0c3c2a44201aa8e167415585bf27e2197c990866704024f5c412822910da565c28f85150986056419782088557551c2ae85ff11da16fc9f8865f0b3a1d9c33391b12642110448b8583002a53cc26b851f0a2a12c445182ab25420cbc0808ae11aca130c24a88fa89630e3c9f8865f0ece199c8d8932109e21924a45844b065e544c58b8ad115622be41db91ab12521f0c25848fb98ee27fc4e889e91492287c5338217076e08fc84948f3971e2b82476c5bf11da160c1fc93b10c3123b693591cd0c31239e6778cf50bd633ca470c06d011e10ac93b48958f5a225222cc45926d22f2410b8b4e91a335fc62e823f1605231e10f93829173167ca3248b58cce14aa450c423237522561e8845291031bbc92984a508624ed41c8487d808201f48d180e720ad21de0e581cd1f7d1c7687e825d21890c6618c89350e39213673f911b07a64452425d07b210a0f4c727483d8c2a2382413d1ef2c9917ee2fd8ab8901f03149c047ff8cae0ed23fecf57218a0a0c89d47e38ee6232c90246f792621bdc1ea8df28f8b3d046fa83d31e7d1dae033806d1d211d3621a843322b91cf69b694650d3d1ce61e4915a85430a8485547379f5e3eac1e88fac809b025c04a88a7009a267a38ec4450a910a7e7b983cb28ca46320fcc1f9053e178238dc5dd1be60f4437bcf1720523c5c7838f7480c7018c2c146eb8dd6203a09bc4f5026d1bae42683d507ae4612371c4b7142e1ffc1cd84968d5f492c356d5750a551aae83e82cf2d410ea648983a904a91aa69b6891707920e1426d468788ee565c7604447887e111a339c73d107907fe0ff81448ca3014c0b387e28c4b191c54d406380c6239a1d3c1ff074d187e58684ed137918765bf813513a1186e10d8b288c1b0d4c63d460b84364eb2302d5b9166517ee55b8395156517464b795b704322cb2002c0051da60a0c7d045cf8cfe4f722e6ccd3199911a61ca84688b6717ac67545a9872a15822b5c5e70ad511a61db865923ea3dec3db84f10fde11a434f456b843e33822b2c4670cb222822b0c653076e13e47bd455f88ce13e490f453ba17642f41ea8a128627199c18944e58ade3b8a254c45b13821862246cd11076e34d21decc69077a3392234c5e90d5511662b78672874f5504a4186188653035406b860e86270d6c714430f8202240a186c055074d06161978184861314c453f43078bce3732111c4f50446133a178c38f0aed0b462a88caa84a7086c4dd42458a7613b4122424d8aca13b4ad9424589ca27d2111c199283d06b62b78098826f13e4520412b8cfe1a0c58240998456020e00a8083190a28a404c8d2103c6567409581371a62342c3a694d709e21bda09bc0150106321451480991a42192ca308b690592)))) (q (q (ReplayFast.packedGroup 6 0x1b1c76590d3041a0adc047808b21c640c40938006856f000403b822d20a23904870829701ee435403381231fda06cc21990e5084a037402d82d50d8e3b2c86982b70676437216ac077000210cc87285ab0406510a15bc077045a414472090e1052e03dc86a843321ca10940918fed0366019c293836719821b0c38985ab12020fec2c0852d06a625b2091c0010186048c1718158845b0adc86f80bf018e031444690d5018621c479280fb04590ade05f80c7018a223486a80c310e23c9407d8e69000218dc31e85270866439406e82b720623c5472c819d05063e54848811d00ba203499e836f0ade54f215bc0c3018a031c4388f25017e223486a80fb1cd2149c11b8e5884a313141284237800218ec31b863d04fa08da128c97121c508de83990d280030004873422d9cd2149c72c828304fa424477a90d2808b08dc7ca4009859e40c2000c001001243841168f25056e011486f84070866439407d905101fa4354293825121d60b54597425180da10cc872842505ce437412883c085cf03ec82880fd21aa0224293843321ca037414d81b525ad0946023843321ca0dc429384c504a240c426b90e312e21e743c182e7146a0e62128c0fb20a209440868ab2808b0adc07e90d5045a3c9421990e500124384212852701ba115c84893eb0089115e15b83fd045a3c9400490e10002149c173858106a50b9e07d905108664394212852701ba25b4296845105ab1e9493d8abc856f08b4792800921c239a421990e5084a149c06e945313050a5e7928e69007610cc87284250a4e037420c86d30f3a1e9c228852d23de131406e80c3109e027c4ca8ac8845b002487080010a4e10cc87280dd01e603dc734813121be08b42d5807d007a3e541fd8a16845b10cc87280010012438409890df084a149c06e86c30d961b343a887ad08ae14b402d80f520a203dc86a80f308664394212806d0a4e03741fd822d21ba0a5c87582b721c61e5c2c080150b7a59a215bc29d24a601b4205898927b602dc2c281df05aa5a4430685812a250a5e34e896c845b0d9c4858cc0826303cc73490e10a4e0374020807d0d861b3436387ad0866439407a905101ee4354212806d0a4e037443a845721c614b40af9031011606c4660800d1d964374875859721a5004644a86cc801300040638008801721d4871400987de2b7c9b64001818e0004873800921c20fbc45c83cb0fae4792004d0e90012438c06180c5018e10cc872853120a221c4792808901f639a4033810121aa109c293800b050609f484890d3056e4fbc87585c5053a169479a84ff268e1eaa005c0c3018a031c21990e50a6241444388f2501f639a4213852701ba4fac40440098866439429890510202435406180c5018e21c479280fb1cd2109c29383770012202436986cf24ea1dfc42284f30819002621990e50a4e0374062828304fa424486993ef0b8a523a000c43321ca43a42138527000243840048f250022414407d81011cd2435401d822d21c6002c09882c31eb908b607d8e690076040486a822d08664394213852701ba11447ae87a52a2649ec404827d150d0046044806d08664394293834f045a10cc8728427162639a407e90d505360a5c86e90d300221e943cd927b0baa438c1bb82e714a5175606285d5008a4fbc84844198a4e1062116d0eb045a435407e8e6902024144293843321ca20d43d384198d8e260a116c08900da10cc8728527053a03c41a787a720a21b1c07d8a6680130004870806d21d2149c21990e501ee03d486a90510832438c047800921d60a741a74009a1c60ddc07a905101ee43540798e6900da10cc87290e90a4e17a4116800921bd08b6213804111423d743d387a51dca098c3c1879b052e0e643f991c68013438c04780f520a203dc86a806d08664394293800913a2434a004c05b01ee03cc21990e5001208b42d5ce692a2616ac84840098d9a1eb4004441988664394213852701ba106422b40098a4e10cc87284270011106607a905101e639a421990e50a4e037400180f721aa0a7414b90eb21a617547294001a1d2000458590e307062c5c79280f708312c5e87480011616438c1c18b131cd203f420cd0d5053a0a5c875841921a52c4e21990e5084e149c06e938f0a4e260a585c43321ca109c29380110f4e1e94363879b1616435407b80fd14ce3c92585c43321ca0a6c14e829721ba43ac8698b0b02a2437a585c9710996294e19f90308023149c21990e500130374228400188664394874842700023c9407980f701ea43540088e6920a210cc872852701ba000e03387a70f461b1c004800300f9004629384332a3e4392000c43321ca43a4213852701ba02240008fed00d207048e44001811210cc87290e9084e037406380c5017e000482880fb262639a40338b0b1dce004481890dd1cd200ec86a852701ba260c362927b14a5002e734803b00ce4354044843321ca109c29380dd0262114413e87a321a63b9c0089031067e4372000c0890866439487484270a4e0314585877f0012019c000800b1cd203f486a8b1321c604c4207828304fa171484893ef21a52c4e0338e69010a477a585c5270866439406e92f28a4f149c8734ac99f2a08dc87145278a4e0f3c45c8527018e43ac56493d521bd2b2656490e90866439421480dd07ae39a407980fb1e4a414455e85312c55) (ReplayFast.packedGroup 6 0x1f4363820c826340c421b80010806118c098822d8d723c92106c00b1f2a1bfc99741d1898a14920cdc0ed25fd05be296816f20a2150c873416f811210c4036800b1f2a00040db80e1033e4d240f482950e2e23bc37981cf1fda1294b38413180163e5429690e70a8641443e087150dfa4cba078c4a5160a439a03dc00101e20f9c87280f106f60f948ef90e323da1114874808f12b243ac91885851cd203ac0058f95007a019c2968e2b06ae475c86e87a70f4a1b1c93d807b2a2604c4792805b1c1904c60058f95109e4e5c828412780163e540eb81cd03a63fb4828903103320ec2078d0e721be14b487281270a7e43a421380f102f239a2093d0e721be14b48729051024e39a408d90e3097a477a093cb050a5a002c7ca81b30cee048e9438f248237468c96188a081bf125c7074085823637a2005d0e70262049c00592bb21bd002e00581731cd205bc792803b01be0224033852d010a43942a1853d20a243a40db812321c610b41b9818d2062083448081d10f3a1e8436386d903361b920e8d0e3081a103c26282cf03a243741b390d50c2a0ce4a5b420d81be00ec0db80670e2e1c5438986c724f651d40cdcdff1bce0b0c0cbc61721a906360cd895c824704c409391de810b049c09881731cd2048c211808482df00049be413182e639a4870813121ca2f4c212812321be03ac005852d00024f4c792938f130504c6093813121be125470441318016150c828853d21d205cc73480e721c20f4c020807d141a1b0a093c4bd0015048e005852d01e10476875829d21a904064c180df26c5011630b951280170114005840121cd011602290e6810339a4001c835036e03bc3d387a900061b1c38c8983010230844808f25058e424405190d481e3468c36687ad23750116005804507de4382022c00b07f6011202bc001001a0a6c875881921b901160b7905121ca05cc73480ef00160f3c86f91a30d9a1eb4229400ba1ce002c0b7905080170004873817301e20114707815d1fda002c9af90e1297632c4252964d21d1002e87381731cd203c486f90e500ae437c87291a30d9a1eb4073845321c2477c00540f785b629d4a5040f181e2439a07ac1d712ed03c602284c3014316f41d04045808a439a042d1df21c5015e1eb81731cd1011625c849521be0114872848300ae43840b991df1cd2438c1eb804123460dcc1cb4057892a437c02290e509060f441b881731cd201041cb91a2808b000402296bb26a6593487090e921ce05cca5d8cb1094a282a022c49521cd006e1f090e0801303949f5809e800f058c7f6400180123c940798e6901ee435400390e9008a414421990e50a4e006c00090d28037019c04689d08003002479280f31cd2019c07b90d5000e43a40229051036e10cc8728531084e000431d86370c7a0374839833b2062437404583671321002600390e9008a41440db843321ca14c4213852701ba11443d4871903d2015c7ca804520a2006c061819b0011015e21990e5000e43a402290510a62109c29380dd0086067cb0d809e808b001c87480c70186031443881011e4a43540228f9500ae1bfc0428237206206f40ce810d0319021602b86d30186031406388711e4a03ec4048e6880af030c06280c710e23c9407d84191cd10116000804500ae080c11440578186031406388711e4a03ec734803b0202435429380dd2a2642444ba82830d8a49ec05040458202435406180c5018e21c479280fb1cd2149c21990e500ba017ca89909121be25d414192a92755006e00380010c7a137421990e5000e43a42138001067a43741a081c321a6006c79280f301ee03d473490d520a2302429883670e32240200dc001067a43741a090d3000e43a40e1843321ca109c06e801b21aa03f4734806708325b3a00dc0010682434c19e90dd1ac2001c87481c30866439406e827d008a39a407d90510a62006cb7940458866439400390e9084e0374033803b24dd006e00390e9086643942938270800f0004293843321ca03741169051030e001c86f801b1cd221f402086c30d8a1b2437d927b0e32021481880451e424a040f48f250a5a03dc8f790d5098a0d9c0c790dd0226048a022c00721be149c219822d003639a443e86cd0f5a1b2438c800120a2061c87280dd008a3c9407b90d500ae47bc29680f103d643ac1b383c121b9015e0228f25045a4144042903103323e54000811d000e437c00d81310a4e10cc734887d0d861dfc87284c512e2438c1c1805705d250a2042c00721be149c219822d003639a443e86c30efe000487280c3024e065c7798250808b001c86f8527086608b400d8e6910fa1b0c3bf905100024394061819b008a40c48718127032e13144b8401b800e08b48288001018603cc792801b0336067c8188f95024e065c028814102e650a200dc00721be10cc87280f31e4a03f486a8001045a41440c385271e421b3c36c86fb0f5a2cbc8758085062a0cf41e08fed003640c2042c0fd045a149c0428296800f08b482880071cd201540798f2521ce08341fe80fd0002149c14b8315067a3fb481892e115790a5e86a905125d64372106c19b033e40c47ca84951f65061e0da81b321ba048e18a8fec800f08b403b8123000e061a022c19f0089001e116905102463fb40d9807700ce000421990e501ba39048708425052e03dc02d90d505aa)) (q (ReplayFast.packedGroup 6 0x3c92025c3cf0096437c1fd90e68097000c8718377000e0044872853101de10b408d84511cd21e9c02d9275004d004600381b70006438c0058f950022437c025801b21ce02041e7840307d239a487080e700fa1b1c4704081a1ce006c00381b70006438c0058f95014a020479280e1109e19dc36986cf09e61bcc08493bd012d0206873801b0022001c0db800321c6002c7ca80f121c20404470810d0de60204a5d410d8036002c7ca801121be012c00381b70006438c08088e124ea1b1c08e40a58006438c00890df06e6002c7ca8007085a043479280f121c2441c052411d80fa211402d8e6881e30004078410d86e6213cb0b840c81e307dc9af40a58036000c8718007085a06dc047806d02021b72040c16701e204c202dc0f1000d015e0b390e68037185c308811c8023076c005801107f205fa008c3f900ae40c400884c523d5004600d83f91cd2015c81880e700ce004400190e3000e10b40db808f07c2438404083b700b626ec94784f90f9e18442fc90ea81030fe402b903100b6000c871837707f239a40738067000e10b40db808f11c21b7437292750f361f441e184110a2217ac54c405b839e024c000829501b610f4875829d032d015e73480e700163e5403380110006438c003842d036e023c2658f2b10821bd437d80bd0e26079c16381968037004487380572062024c00d81cf0102000c8718007085a06dc0058f950002019c01e80e700fa1b0c36492530efe042438c829503d2036c21e843921d643841bb8845131213cc2f784108037001c0058f951fda016c734803d01ce01f436188810035016e87383f503b6063c6584057a1ce001c00190e300163e5408684cb10a2210473486ff0de6059c7f68391003500460058f95033e4b6c7924007a1ce43a4003801100ae0294004805b17a5043e4188cc10e950296874801100021a4a02dc04f1e49015e874801100021a4c0058f9521d2048c734803d01ce01f436186c7014a001c87080091e4a016c0878fed0366015a087d0e9014a0024792805b01220044658800721c2000c871842b06ee002c7ca81231cd200f4073807d0d86494c1df86590d8e01b404780011b82370c02b81b1030e06d481890dd024250e440c831d21d60dfc2c3803703e61a9c087811125da1bb202bc0910006438c215806d011e1f6c02b947121a9048e052801100024d32004c00b1f2a067c004410181c2039c1a38f24814b0004052843b0022040423140a58006438c00390e106ee004486f8101014a1e9487280ef10e9040686f800321c6001c870842b00163e54296853d21ca03bc08d84511cd21e9493d884f024502960058f950096000c8718001008a593487240458f021e6c4b88399098a15bc1a9852080230fec20090df000e438487280ef080e39a400891a2800f076c00190e30002390486f800721ca03bc02283cf07e239a48d1807b8d9a1eb443a40458002002c0038e41088a47b41c28045093a01ea022d36d0b6e11148f680230002002c0038e410986506429180a503a63c946ec8008800f111429e92ca8007002c7ca90e7000e41440018f25033e002490b80031e4a001c828800b1f2a067c004804521cd025e0338fed0103059c7344003800e414408090df02524394001843f0882438487483d10a624a1c0404003800604a4872800720a2439c0058f950372025c87091c523be538c26283f1206221447344097812e4a1c73440978252439408090df0006001c828800b1f2a468c36186fb012e14b40af932f2061025e09490e50202437c8d186c90e3210940368003000e4144077809700163e54000812701b60a540cc90310b6207de01180a48333022c0d881991375000e00390510252439408090df21d214c49438e6907ae000a0dcc10121be0f3c1e891df21c104a6003905121ce485c0224007a1ce083487390e50252439c003842521ce08dc08090df045a39a48d186c30dde1b1c075806700020e44874853f02be07dc8188295011606e493b423780163e540858006845b05e48734129a1c20fbc8ef4101a1ce002c7ca809f1e4a0944870810121ca0024072819f033a414481881791cd22f4c18786c302c63fb4440812921d104068738251086e0fd4116409f80b60004052404389ae3bcc019886c8013439c08090e501ca002c7ca8043001243841f891df21c6108c04f86cf0db21dfc3d68455046e05e472090510a6243a211bc52d07e2477c87190e521be25c4262823721d214c40bc9050846f4db422282490a450026872800b1f2a010c212823721be0f440044237820200041fe934c8203002c7ca80431cd208dc080425187c6477a11bd0e51cd23c5486f80e5079e2f4c159837b108e517436c87ad08aa14b491885a30b3216dc1bd84c309220ba431f422d808a175c828420d886e10042eb418f9fda002c1f0818321c21c14b57416fa77a47843784131a77a3fb2022d0e1086e000409880451cd2100c382846321d205bc11640458262002c7ca80e7008a1b2438c818f033e3814792418f886e00040c7840108c5063e296853d03d206dc874404581ce002c7ca803d00ee3b3403e94bb06fa149426c8f55008904c60058f95206204340cc81b1026239a401e80e7041a1c5c38a86c70dfa01f40c781d1297508360988e6901ce002c7ca803d206206c40cc8437000207a42968463079e) (q (ReplayFast.packedGroup 6 0x373a005c55d002604a4011886b2532105ca0781c90aba004c03d8061004604a44358417281e184409885bd022616d4029805d00b208442df83cb0a92184408385e9253215bc278800b10321b440a18cb100b62d7a0a1c91f00521c6c63a8367141d04c62ae801300f601842de8113025216d4029805d00b2008c2df886b07964a6406881310c22041c12389ab197a18c4197893f0286002c48b41438b7e241c4878cbc8263034400985bd025216d42ae807b00c2014c02e80590b7e21ac1e5858b197a28bc19c8cca822716742ff940f06620802068c55d025221ac16f407b825216fc2da855d10d60f2c00985bd002a00840a2858300aa2b845668043891a32f2009c013025216fc04380fb23a6594ca45855d11da4a1c2da886b0796034403d80150b0200542f492ad0b5e4dac2a4804309e21b4438d8a3081a71c6c517407b825216fc009855d010e03ec2da91d32916057c911854d02fa594c2de81271eda34d4068928710d60f2c57080d30b024ab439b936b0c3a2f3402182c91bb201ec89140d3802616fc04380fb23a6594c2ae92990b065a1c1f540d18b7e16f465e85bd025216d400991d3291616fc658808701f6157447685e90ade0054108858101a2016e6c98ac300b62842068cb5f0da213c42a4405b8f86207c3be881b0fde1cc448e8c6b197e248465c82c92bae4834368805b04d20d340f0834f2a7a44c2009c0130b7a16fc2ae80d10486177c956892481a304a406880d30c324a640bf8f4b1031034600986110b16503c19882428027050c0af853d0a7e034409485bf0b6a157443583cb0b02247c0ff80c1053201ac72680290b7a522c30c85e909e24a6429680d3020e20641238c75035e074c0eb836710aa3e5c17c8961011227140f58949191a1c5c00981130da21c941258e390776325a068c5bd0252050c0af853d0c3214fc2da855d253200542c1813101a6041c123851701a2521c0c3d51315c104c60a1815f0a7e14f4b2996870aba160c09485bf23e630bc0ba85bd09e216d443583cb01a60cd419c939f0dee1924098415fa532057c308817f839215220afc1290aba21aca07966f0b164ab40a1855d228a12dca8c414382be04a42ae886b253205fc78985450c22162c0c389030286451426e898f2a3a23e20c3c17f0a8a184413a858a82ff057c09492990a82072430c415f82521534308858b281e11842a385bf0aba21ac94c8143082a145c06d827302be1b8c1d1415f8aba4ab42c141438c2259bca0741339d7210b475941298b7e59ec2ae95f90252185c099858306fa0e8c90196528267184c956858a825359ec8ef81290b7a007c2ae95f90a5a16d430b861324fa162c47680d3240655d416b966f01ba08240a1854906620cd427884d3048618fc09986490cd63db417a86f7026216043188c75018200a40b481b503d2215438b86f3254e208c6698e00826300542c18d351dae292451e838f00f63dea094d67b096655d4b374127803e00cc9eb9518824734d457c83b715a1048649f9586823b097c170411b96822a2c538821f1555043676c8b15174a085c6084101abca0d0a078c89114fe078c22c40bb86360fca056c4d92369029633995c4813f078ca6b8675068a3a9440e409786b64092040c23f000501ee52483b7143d016e1dc85570b1d015e66f80bb221e0f4c8ce8691233d012e74d826122550116b548e9a807b0f949184027952a0864595401b9c6240b4130902e8023096433294ec8017074c2d88247281d000e8738007079e0044734801b0006438c1f483e321ca012c86f40078016439400d800720a220a4873400b8006438c01390df06e6002c7ca80111cd200f407583d72346046ca9e86c30d8a14b42b7877f008a0d4c4b88cd521d1009e873801b06f647b44ac9231000e41440b1801b088a43a40088e6907c2439407590eb08421614033800321c6023c7f6802706ae0cc486e4027802239a407590eb0006438c04790d3296e0a8c36a94e48037001c828801b02c6439a00dc0010023001c11690508013112434e947680033fb4870800321c6002c7ca8e69007a006c00080111089000600d800b1f2a39a401e8fed0216000c87190e106ee10ac036808f079e2f4c30890eb000243a40e0839126ae1bc437c81f30f361e3c20783c30b8a52dc2f7878901d2570c86a4001800e41440008008803739a47f6800321c64384215800720a2129487490e7039a14fc0138bd3076e476c9d284c50d1e184400d89950f3e43aa013c00b1f2a00f400190e321c210ac01390e501d6513a025d1a301d601ea013c00720a20004200800880231e2c3c791e90d9a02b4b3840098a825932003c01100123c94025800700ce0d1a003c0070022439429880ef0006438c21681b7011e1db400880091e4a020486f804b012e3fb404f8027127a43ac14e8ee921a9009e00890e1004e015c5e940278006438c1bb86c724ea004487280ef00163e54013805b2cba39a204fc011000e439429880ef0006438c3d391d6812f025c86a808121be00440048ee91e49025e0058f950216020486f804b000e0044872853101de000c871842d036e023c14090eb08aa1e9c3798391127a4382040c04b00220024792800721ca14c400190e302360d1a025c00700224394298800321c6012c870808121be046c73483f121cd02060088009013e) (ReplayFast.packedGroup 6 0x545f68c8b15c22dbc164815a8193000400c85488127000400c93b280b742241b3917a800f118446a40018b7a016c00384f10126146c64580010c121a7442c8d1d0b6a34d40058d110cb25484ae3801908da2b845f68d3916de259c3238555059228cc51780c905e604d4b298d0281931d643a987450f8e1adc14684cf05b209ac6d3400180b63444000805b012616d469a80c90aaa2b845f68b6f20c258c461d40c9812616d42df936d0016000402d8d3519e60edc8af9631065d024e005805b2a42000427880190d5e28cc2da8ae11a6a04a404981d90652186429e914719160b240648bad1bba0ed2064c367059236dc6758bac81274b9c974861880b7002c2da805b0d5e032404986188193002c02d9223002a0124003845b25d203540e993ef0241016e00580490b6a005400385190a36016c1b080db27de0324a7a81450c3103269eb902481270ca497340078b7e16f42da801d005a463c11480ee800316f400380cb005a0334064852b0b6a095401785e90b7e47b405f801d010e00ac04a80930016040497e96fd065e01244828001133608fc45340ef819600b412a802f019a47b405f801d010e00544cd8981114e2b5c4a24007823a17a400381450b7a061c2da8d350b7e002cafa801926da065c2a680ef0b1a000c4898cd1055a06241d440ef8bd216d469a8019001614b48ac906b22ae3df4645808f01de34e44af8a2f0bde07743b641978d5e001a08ec5e9000e05142de832f0b6a34d4160800b032e0d141ad811c832f001c2f485bd065e53c4357418f855a0ea20c3c617000d051600595750092492c45a823d0a5503d694a88150eaa0bcc64c95352bed001e2f486190a7a116c2da85bd1e6e16fc00595f50032051419780491a6a03d428d8f73030e001c2c6912320d6455c64583672292222488885cb163608fc61c41878b6a095c01080871ac903d62f485bd028a0cbc30c845b0b7e0064295853d01e905fe1c98e8a828b17a430c805b08b64c3c2f48f370b7a16fc30c805b0a7a116c2da800b01b624bc0e99587002640d49f78937002a23ca02dc51b06c2216202bcc4115d22fd46c88b7a809b25ac5de401980b6184430b85410a86118422d80190b7e39dc2c085b50b7a08440ed800b104a4e740268145108605b424f8bf700ae548469a8ed715c2322c0948d950ff61dd43f5920d175a2ea481b8b8880af4e54337881f0efa057c0c393fd02fe0d1402b8ae2830f053cafb8c8c82ff19bc40f877d241a4ff41a280572a9e227c59b415f96ba153c9068aca828b16fc04e8cbd026226a43918620809b0d7c352835b246a0d741978049009a036a02dc01900b618642df8e770b0216f40058145104a2564304860703b607bc0f681431206235404e8887154224344588629128a219c1648d66828b016c30c80190b7e39dc2c085bd001620944ac8143013a32f409889a9096e50a431041439bf605ec31841318b7e04c202dc0190b7e39dc2c085b50b7a002c48993972aea016c2a2817b02c60c841e580490839016e00c800b0c264e5c0a1814500b61a820a2c6af028714fc00c800b0b0216fc73b85b50b7a1454354942901720274098c537135232f203dc06b0ed9016e31b95e924964e5c9eb8442803316f403d801900b6151208ecd391a7a322c2f586532815016e03d805b0b7e18642da817902f6005469a9203053e2b841568045023a000a02dc01900f607bc2a2817902f612dc02d40d19cf2442c131909880b74e1cb4380150b6a55040c3401981a207b40f785b5001614fc0a1805b0892002400c80db0576005469a952110c617a427892e7025204c474183372b9e05145fb8ed719d634f20a1c0150b6a34d403d85bf0c3214fc27880d103da07bc005936d0d5a144c4519203272e463c156952110c604c474183370286573c0a2d429073628520a1c12917ee3b5c69e8143028a239c6754145876e467c2f58d38828704a42d98d6c826334b427041298ca619646b840d180f607b40f785b50016034429f81310b7e4db409486a129e218cc0248cd1065e23b469a89790006011408e8ad0825301ec0f781ed01a204c430c851902522212098c8d5025300544b240d1802a0344351869f2732259400740d1802a01ec0f681ef0b6a18cc333858319a20cbc49a80d10c262354a8988a681a31864a2a86a480f716d42a0801500f64e1431986670b06185c308832f126a1a943b9818680f7002c00a85b51a6a15042a1845b03da07bc0ed807b01a204c43918bf71a7a185c3088c8b1dae002c6ca833906662b84a9082bf046a04a2098c0d1001607bc0f6845b002a16d469a807b1b2a076c51986ab06720ccc5fb95210c2e184415f8c8b15c208d469e81298e221fec3f687750b2248345d440d1801600542da80d10a822f62068c45b08ba34f469c81ef03da150469a807b0196322c2f581db1a3a03449638c3a81a332f47b98d11212a2364090407b92ca036a02ed12b216a098c74d405b81960334307401384b2521cac3400b8aba4a64094886b002601ec02c80530016034402d96851356346202dc0d1001604a42da855d002601ec03085bd03fe014c02e80590b7e21ac1e592990a5a1184308858b281e0cc4121805b0a7a04c40b4832f06720cd4373832a82630ce467494bb0ed652f43e28ccb1f120a9c3a6808901c24d2202dc5470a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x17e09a8cfa80b7084404140479f5e19ec7e1403b8cf63a0200cc21b05920fdc40b400f8ebe1f7a005c75519b1001e415800b001e5a6ca4c8006801f002c00c94990c0e003a005c4b30a2a002c119401989661454351800b8c6a0a1c26d4005817250a491740018016006400080052d36145422d86110c520ccc3524005807616f42df8cbd007616f42da848d007616f469e800b007616f469c85b5007616f469a81290aaa17ac2c787ef10761fac3fa8001000a002ca90845e800b000401d85bd000a18e423b80470b06002ca90838f1dae11946ca811c808f000423b811f29c2000401d85bd0b7e32f42c0847d00b618f400c8635063211dc2da804700be3a0c2a4861724d628bc24680631f4e3e640428e1080c74694681405f89be14f406940478b0218f400c85bf0c6a0c6401d85bd0a8e1534741926b020232f2002c019000211dc23f86390b6a00ec2de800b000a151c74180a71eda03ba002c0010b6a11dc0c7807d0c3214f410785bd0c7223b4a43847d08fe002c01d80192a42029c0339519000a017c2c140059dae2b84031838f008e00145178bcd0592259c822819f1e35019e005803b0b7a54840008477046a3b5c6ca821117ee2b845b787af0e6209941648c8a808f2cd45bf861d0c8900ee2da804700761a04005866d000201243b7813100ce4e5400a85b50d020844320866f102a206c40f87410fde1df403a8bb10ff501d634095b11596153c5ae815f18520b2414990370346288a033c00b008e00ec2f295e113923d94a9a405b8032002caf594470a91011e00084770f1a01062c080148077000401d8489000200ec0058477002a08442da8581272a12740968c1e8077002c00a8211184a2fac44f80752bc100060058145008200ec0008015042228b45f58c73008e53ec6ab4047abee03d409a95e08077010401d81450b6a024c00080470d02019c33a88130f7a016ca7d8d0519fe33e46578d4719ed019e3458d9680030104000800b2846012202dcbd111a62fa2023c03b0b6a024c5088dc71455010e2f582f710c249c2020c03b0b6a16f4049804280770064000803b0082185c2a440418082024c2da8f730c31010604988b880770004005803b0842499c02086110b5a59b4211919a807716f42da803b1a6a051406580930002006402386130c2201ec2a5805b011e32f45708067123e01f43758631018204240b4817504c20a6411f8e272956384203ec5b5262a5a1caa040678b02577caa08acc80b7006406580470c2601ec005955d0c2200ec2da85bd000214b489b8eb3210246548c88109014601f48c090f90b02098414c90c1114a00fc6614047800200642a485bd0b6a00ec69a80cb0126000400c800b0836185c03d804700ce016c89b913d227e023c65e8ae102120324a4390d70e3e08fc1538581224649dc9dd81690de605d47fd84b11f4d032689f910d0b9634e202dc04700ce0064065861700f6002c20d803b0b6a16f4000805b2102421c844808f15c2042414e826304c24a3c82390550f9e48d4a43907520ba1a446ad405b808e00ec2da85bd0002016c570826304c2431c87f923522f20d9c645405b808e0064065861700f6002c20d81450b7a00ec2da852d0212016c03e90f9010b0984570407d80ce521c88b8c091d961c64363890102ae0d9c860923522e5016e0338d350a5a023c570826304c2016c14e807d251e26ec6c087cf0109016e8649101246a016c645407d811e019cae3829d0bd64a3c05e89bb0f9e1f34064807d0a1d03266c085eb0a190216ae38d1100fb196428185f70b92171c2c98ddf1a05011e00c80cb0c2e01ec005841b007605142da85bd000214b47258eb91d763acc69c8ae10b9639f4a438acd0b02011c754407b80fa392c0768e868077000400c807b010a03243088617008200ec03ec0e901ce418a020c041085a10d48cb4041a32a10bc8d0403b802a021406481210c2e01ec03385b500020064296803b01ca421c87f913d246a45e40da836719821c4c480403b802a0214064812100f614b400c80010b02184430b803b0082002c03e8109210e06d40d9915d22f2405c18580488243022404792e51ea501f6169807d054e44fa084c019036e06f40e0902723d63f5203ec0670fb60b4c361807d22464eec0ba816900923e9c7fd82f5295503962968019000200542c0807b010a03243088617007615fc06585b500160394a43947d1c3248d481e80d525ca048418283110c7e46d446f40e58082019c87c905521ae440404781b7053a4f6c661871312024b9416493c11e5100ee0339181230a44bc83b9187011e10b407681b7053a4f6c389890125ca0d9c7a7916d229a00ec95582d321e1028e8d183d7271d0216000800b050d01ee00595590032032c72580011d7206dc00a85b5001614b47598133011e021430b86132bd2028ca418eb51d7639f46fc8e6f01ca0a8c03d40858002032c0998eb3002a3ae400c8e4b0a5a3a1c07680851d6a186498a84551cde1e8c03582990211021600a80cb1d66006472580ed00023ae42c08ea9028a14b4023c1b725ca37e40238677031a38440428e38828b000400c85fc82433d048ab876b20d645748889123229a10b40db9458823b3f246814101999628ba065c0010032032c9358548819716f406480010c2e0064065817d0a8d03be1aa8a2e8197) (ReplayFast.packedGroup 6 0x1fc00642a180fe583214bc07f06b10a5603f9250852701fc162429180fe122a147c07f10dd0a3603f9548850f01fca72428180fe1ac213fc07f1f9909f603f878884eb01fc429427380fe1b9205ec07f017909c603f86dc84db01fc91e4251817e4d32124d00104a9091e28c87b8848716143b9808a847b1da400b423389ea140c62542078bce0fb2033c56f045616dc2e882070d1e463c41e924b2aea02d432f8233047a036c07e8066847b20f432f867b01b603f45a642338d1e02d41e788e8840f1a3c05a83cf0b6e1744103823311d215bc115904f048608f486242438ade1a3c11585d1209e02d41e785b7040e08cc474867b215a08f61db8af105923252119c68f040e02d432f823303e219eca5685352a1e2dd42348b82846729f42e8856f0456081c2db87e3167e020411f867b212d081e2db8c050ade326c5c8821f04562c04164904e83fb179caff41ab90ee146c33d854a8353097489141a585e61a2c3ac87e5286502d668f80b5034a0d4c2e08d1c834b16fc65940b5996616fc04c40b3826a0bcc1038f6e807700ec74540b19e5e0e1c13f909c8157199c31a943909c5021669a88d1010a13cc045408f83fa0bca046c6671875022e629808115f10226a43826d04ad01fe03f8089102a19bc326895b0b6a022c03f8089102a19bc327897b1152236a045c07f01122054337864f11750226047808b116608443a089110112023414582c91115023e4aa87411222022404688b30522531443f408b802a01fe488807f115a01fc43c886500fe022c45e93e90e121ed44b1808f115e3da445b902b1175023e03f8865011622f49f4870923fe258c66c85bd1181022e03f8963015602d405880b300022304ac188af0b6e0b6c43c895b19b2086c11f865b0aa21d643a987e50e621fbc3af94331dc2099c2c983010d0a0f4c36f84a304b501fe4328089011a08cc03f808f03b6078c44b808b0e161d14000889d052221fa045c88310ca022c04481a5111e2b3c43f41a592c612fc432808b0112151c278887f034a224c11e84e92b5d0696a138007025a1564455408f80fe21944b1808b0112023c9f481a9034a225c27484ef025a224ca13888e811f1c248ff807f0466220c4b1887f2a9616f444e407f90ca022c044808d059201fc0d5828f0d1606a4386877b241901fe03f821710ca078c5f2807f042e086400088e280ff0b24119886501160224046828b0e861d1c8ff870d27d206ac0ed808f159e01fc17988fd11ee04b4a60823c83571d143bc920c811f21941648089011a0a2c3a3870d27d21d143bc873f0f8e08cc045808f03b62f94464807911d6001c46e824927be06ac12388d68467258c2de82330486087c10b889c84670944044808d10fe0b24121828b0ade1d1c3868232848721fc044824312b65894471425184a208ac4b18865011e02247b4832d0b6e17046dc90af1e3a0eac3cb92870542249c35e8cb684a316f44b1407f85b6022404682c9042e01fa125c4f3235e11b432c83b70f95092646e84e910b5091e096823c8467233411988e300022f92121c5b712c508f6b2984b720125a8496d85250a8e3a0c1d640f5a52a13e440987bd22d620cc15484ab01ea351c11bc3af1eb508ce9f4885a845b28bc64581e31a4d083e1978d3515c2020461d420dab2a08ba104c53b14260f5c66d42018bb638fc2ef41f7957e26f40f18b0c83e7279c04f8bca83d7154418341e9893e015449941e7a6ce16ec9b741e1856a552a0eec395025106e610d821716d1009e0dc802717f906e610d81b883b335ac6338d5314d2119c277903283af29a409a8d5280bf017c52c41cf977204d44fc41cd910a23d20e4c6430c4906f6000822a8373085c5c341b1877a19040dc9295102a06c40de95f70bca250a0ded61d171906e671d8b9d05fe35ba0d8c13709f213d498f81fb1ab9036e46a80db0d420abc30c419b803638d412e8e328333167c9b387f6832f030c9a6418f91ca3a520c6c72f235906261ef87b6830f0b6cb05834b2a4609744014175aaf22faa0afd3bb1d15056e16d92b52941055e2a8856a8293154466c821b29490516164821913e904ce4ff95d6826325f41e44129826a048610d82f305620d243ad41158fc2086c5cb40ef8d063c22075d0b901dd00fe5698663243a00fc5838b0f0982195433f889708ce543c17a8ac320220e542db87b70f622c243ca87ef0f7a0edc2a8856523560f6c2c9858f2a7612bc21480eb054e142408a86b0807f16f4a8785b709822b0c0948121026222ac5778b1908ce32441ca86590aa20edc3db8f7b07b21f943ca87ef09ee13ec227857707b6164c2c7803f054e330a098cac30cc6543c569846915b904862de950f02422b9c4db811d153504a62608ac30b6e04a42608ac30b6e2b4c1ca856115b90486331950f0b6e1304090412996222b9c18b856082432b0c55b85fb15722aec23485611581047e0eb81812396127a08ec1e3026a3a343dd877d0e1e1d741b6836b21ee3a9c17941099d865282080c1b5033503d63278e2081df179c46340e78c661682072d2f51b61034e01f8470819702546f840c989de230a053c65d0291007e25f95830a9a151c6b2840523a625dc00f8f4c81471844413869e8127000465b40859b12318203ed50f29f633ea03dcbeb00eb1a049dc40679696396a031c6892831)) (q (ReplayFast.packedGroup 6 0x6b465b4011809a543c03d8675102a1d543d9801100ea01bc04b8beb026a15c45d54097809a004433a88152a1e338a037c04d002201eca8780970d0201bc1298bea812f0134008807b0cea2054a8786410ff6178c5164075802201ec33a8815009a543c320809700ea28ea008c07b0022027e0158048802301ec33a8815009a543c3208137009a004409180aa812f0134008809f19f501ee03d804d0022044c0d6809719f631f451b8d4f03c619349f993fc812f044c0d6809700f6054c7b289f914c2281c4db823f1282272a04bc11300f601340088be50bfe1a7c27881f30c9a06b45f28bf31afa47e203dc5b5009a543c3208011012e19d440a807b0156048c09bca630d02537c3fd4123809a004403e8f65013f027c63e40ab97ca279404f8bc880f7025c33a8815009a543c320807b012e013400880ab19f631f404f804d2a1e28ec30589ae8157025c33a88150f661f8402685b906a6543c8088f651e4e291a04bc04d0b720d4ca878675102a1f843d9809702460e5405584868247013433a881f0efa20743ec8cfb18fa1aec51040ab8c56016c2bb40978cea207c3be881d0fb20134055809717ca279435d8bc88157013467d8c7d0d7628da04bc04d2a1e3e9409a8a28811b19d440a950f011719043fd806f8d0a1a0444f8bea809b06f4041401180220004037804d035a2f9a026c04d00df01bc0458667012e02347178c34811b199c00880070116025c7178e150119025e02d808a811b227c717847481170044000808c81031d4ca7e406f8002004600880810c9219bc40a87550cce022c0d6806f187e016ca7e408b8022020433381ad0092044c5f94081802206b40408667009219245f28113179219bc40e881f0fb21df435d89e48103004433381ad0c923d9433788150eaa01bc041946d13f101be008866702260122008c011009b197c5f64011811a0044089865f0cca34d43338c4515da08fc3248d5516fe15546c885bf0eb2351426440118cce197c0088b431562318462982170099004632f8ae1011a197c3198127002201bc04b4011811a18cc7b6865f0b7e130c08995470156197c3328d350cce18d41978081030624ac008406f8cbe199469a8bf72b0216fc0378a490116357a04bca5d011635da037c2db00de295450f868309e6543404b855508165a94535408d811a197c697408d811a197c570865f0cca34d4047812308ce340a091c65f1a21023e12d86850291023632f808c809b3114026808e81633cbc05890491e6504765f585e514de04265f580951c862c8205ecab100022c344de80bd163e187c54e800915da047457c40bd817a1cd2080c2c9031a01e2039c0731825036e5138137146102fe7e2908d1ebe4f2480d40bd89f22be2051c27518e9025e52a824b149102565f58b330bca04fc0008be509da279a048d2711d5610d41a582db0efa1d7435f836906d653f48fb80ed036e0a42045c135021102166c89437241901ce0eb81d880cb087c103400b8aa2196c00587610fd64824a8d90ee80b306d414d81010e3202f2015c0010cce044c97e942306b613aca7888d50c0e47bc2da8009022600042df85bd0e7a130c015846301b6147c351836303aa012419790071a6a5a54121402b8b7a16d408980c5005615fc2c093d728fa4fbc02c80652a422b8400485bf000216f42618bf70e7a2b14039835b030901ce35086a30c2637ec2788dcb18f2339c4398a1e80cb044c02482e328460d6c31f84d52b0d0166412805300ca233c1ad83228057030c06280090b7e00042de84c30b6a1cf40899687002a095413c8ae100564a1cb6c8f3116dd00aea9084c32a1e2e3cb2581cd0c2e184c19786010d420c2c0c0812d12d233240398cb0801316fc09185bd010a044c00085b5053e551c01582bf01224f5c34380a30c320e9c304903501160164102800901724c34061809700c900268118493001205f432880658092083a004c5cd0c62247c060814302d20cbc7268299005221544c582f503660acc004966d0dd50166811868f0452201c02c80531bf61734318891f018205ec0b4832f0532158c42a82f5035e0d8c085814b18ea23ec032408b877a022a048c5b5053e044caa3802b057e048c2de8085000200542c18c83012202fc0518095197902fea4481a6812b1864aa0809502ce05f4b55820e812b082448f8143018200a412e81f6812318e424d8965027900ae2da829f0b7a048c1cf839b19ba005401582c3297e16d414f8cdd002a32f469a8b6f1a220edc3fe402b9a6a337401680950056024405f8945114e23144c0824923960edc38f8dee858702142be84910c7e0e6c1cf82ea8247021408980010c26551caba924b0d421a7c291847706661382045ccb1013a2a84b0f8cbc810b19942df829f0226199c024865f0c6a0004aa3808509c25004a1c869b0e760cbc69a808b00060b0c09183b7047e30aa161d003125230ea042c1130cca18cc2df829f0cce197c197804900020b0c332865f1a6a199c34c88cb197a022c00183b7010a4572161c5bf053e0cbc02488ed0586386410742c39a6a344465e8ae1076e42b4748825f04c6000c70e9122857f11e41c642bb939e3d945be42b78b6a0262087c18710be128412d407f80fe043a15ac07f26ad0ace03f94aa81a701fc06942b180fe4d22157c07f2b3d0a8e03f8798801b) (q (ReplayFast.packedGroup 6 0x37f2065d1f107a6391c86240b9805a1c040654057803a47440d58545015a14640f388b9005e00cc90280570e4e0d740c9401da3a205dc32f854d23a603fc00e8611240a1fdcb10892e815b02e4204805a812b001c28d824680fb0dfca6440578fee146447481990b4e4d3c3eb80de8083087c07540118042008c2b640098132000400480112a1e012433a881b0fde01042ad805717d630547b185e50239015e008867510361fbc40a87552a1e01f404a8f6500ae58bc57582ff14f102560088a6d1ec602544fe8375057502562f28127134501f6008867510361fbc03e8a5b136a297c52c82f713ed010604c85b501320124004801100021904aea866f102a206c3f780410b0608440568be517d60254097813903f61fe4084413993d60bdc4ea412f94de07ec4d240ad8022575433788150eaa190409780ad29fa04e4557412f80225754337881b0fde04bc15d812700fa015e7b28056825f0044aea866f102a1d54a8786411b2202b41798af7025e3d8c09a85e513f901060208098824f274c4e682f7138504765f587f90239015e40d87ef102a1d54008864100ae04bc093891917f104be62189f103f62cea093c81b0fde20543aa8011047e04bc7d18d910b221132056cbe529fa01f44fb40498132002400a899d013200542ae866d00b616d44128cd7028a02642da80150aba00244128cd7024e19b42d780010986012433680990b6a0024008866b0002130c00a882519ae4a6402d86031bf6014c0438db5255a030c9b580ad06ca0aaa024c05b181a503c956841300a602e488f92831aa1002604c866d00b600242da80490aba00544128cd70292536440392ad040614e410041498b0220942ae9419028b0804956805302860cbc31841438c220c0ca07413d807e13a426684d11816062c1798ccb033a05ec3e2413994e207ec4d34137967227bc5638c32825710d415840b581da09b2059c63100b50246033954a80eb0b6c1a5875680cf0d2c3a98755236e1dd4a108eaa807f00fc00080b300ce35ec57f9583097e04e42db8d79047e01d468f80b50cbe1f8cb4f83cf079640ec09b4075807e000405980671af6560c09c84bf0b6e35e432d8aff047e300c16d8647149e320409e834b01ee166c0d083b480cf2f8c01f8c81027a02cc0488b032b06019c55485b71a3e04ac5808c4f00e9024609e80b3043602440a18d350292154462e8145016a19fc5198ce08287050c0a285b900b5051604880b3130e04f401f8145124636145198566828b02cc52a84e703ba352a0a1c0910436190c0598c5d19b247fc0598c5d027a050c76d87111a3e1474ae34143816628ca048c643190204f401f958300ce16dc68f867f0286316c52889a10121050e0338d1f0cfe00fcac1813d02922a3c2b3413d832a16f4059803f1726179c09e413f847e03da094c39500b502ce5128be30252020c10880b319f104a601f81290cea2054041821117c61d543f0956505da04b431682f1201104a601f813f007e04a401f80010106189c1088195113d04fe0008c02827b00046bd41298002293a01fc13d0b7a00fc601806702522edc68f8c8117ca27843a78bfa825304f42de803f1806019c68f89e317ca3da42db85c117e230145fd85a900b500fe09e803f0b7a345a01fc13d00ce347c33f813f1ed216dc2e0950f00b6019401f814316ea04f40338d1f072a04a4526856114a1050e69f81dd148100fe2de803f15e104fe09e80671a3e19fc3238c8102861d643a9875d0eaa1f948db875f0eea05143468245049a0b6c75591f701b608fc09f85b71ae505160a187550eea1d4c3af91b7027a019c68f867f1902178c2f38c3105b60d2c32b8eab24e2504c8fb836b06d2242421a81c1054e03b4055826d00f617d20a1cc31027a019c68f8c8119b226cc57e96450e6904fe0338d1f2b362aa42db943318b504f66408d151a3a026409e81131a3e4a5440e87d9077a28940f194171a0d04f65128d1b0cea205440881fb16c904e62de8c58826f16f46ac41238b2a164c3488728821f20146468a311ff234a2055c7710f9e09cc143806b05f5029e07681b704d9027614c8720812f073c61f4093a84a2ac2037c34b0ec21dd441b91f7014e0da47559271054e03b428382b080b701bc2db805a81231fec3468837012101be65c805b0b7a01bc04e8cb7158607ac592806f196e027456185790acd01ee10d8653011e08fc16d834b00f6217c9ae810f0b3617cc2f88117051d01ee1a582db0ca61544321946f241620dc41c883f044208543aa880b0ec61fb43be858f29420444a09836b06f2128c0d982b480eb190c346875d0ff620dc3b086530aa204e493894a10696504c75592c9138204442f985f109420a3a037cb5300de016c2de8cb70aa22b0c03a8bc10e56093c0d189d880eb2b0c02d85bd196e387c3f3875d255e0b643a4877d00ea01ec5018133028a0d1411a89e880f717b46354075982e17b44f6406f9586016c4b7868b02921ccc5e0405b997a01bc03a805b0126190404e856f0cea205411887fa80b732f40378097196e19d440a87e100f6016c0ba407b997a025c03d8cb6812f000403ac92d197a01bc320809d133e19d2037ccbd00ea01ba03dd2a5158501d665e8675103e1df403a80011586284465a8ac718d501d60898001197a2d5c5af89c709da2d1c4788cb080df) (ReplayFast.packedGroup 6 0x18e2de800b00c6318c0578d4f1b1e02946504063aa1e018c5bd8d53188233ec10c934b063d018e80883950311017e12b805b0b7a002c001805f00c62c645888ae9191e2c22031c05b21da0edc8918f4122be0a74390405f9a1a29ec5728af512a60e542c6914c809331fc57d834b154d00ae02f8be48023474c33185b7065a19f40b380e7002205340244011865a198c33e8167004209543e9400b801600ac00880c100b2018c040c0a30b7a2f9a031c0630b7a049405c894b017d018e6958b69129630d202cc0990b7a3212005c05900560044060856f0b86024c0408063190e002c60c408196d6002c59c4063805603040088093043602041fb82c90e5a1dd43ea826500c608fc9698d2314561aec699409397862fa45d98733164d016600880c1010216fc2e080e30456049406d8009023a0cbc2a88db919c100ae55a8a91002200ac05e80110056020406d80e3023a0cbc1158db9012500ae01580110b7a2a8c56d855103fa29da015c0c115b90046008802b0182170ca1182e306b600440a9802b06c2199c060812f0cf60c4c46f8e8307e500460a9802b018202042e0812500b2002408e801129e24eb41a2810901ea04cc08940118056170408e800902a601641b08667018217a430886130fe609ac97e835b05c6508cac384eb1d0623541f9804906260cac008816101525b8a097c667243a170a077d06b0cf64212065c5c120b503062da85b70376038c9848767068a020402c8681025d0206003803f003a030404f846d0172028c06580010012020402c85530d064cdc49180be818300740008009014602e410f80810116007400380c1014601642f180ef007d02062ff8007007e007400080090146027c0a980b908da02fc10f80812d3e4fc419885688103001c01f8683003a199409282d1010104be06d8099024e4b22095c3a122a100260048d2e8127002404940bd801202f2093c009045904960048d34823b00244a641138012187a087c00914650426004897281eb002464f40eb80123b5a071c0090959036e00494e8819700244b240c18012340a05fc009187502e60048b6e814700245f6409f8012344204cc009191502360048d26811700245174083801234f2030c00915c101660048d38809b11dc01f404985c618fa014c0ed053a04aa00ac0ed00b1002604c8015009a0adc2df805b0012044c00091a910261ef45f28bef00522fa45ef855f17c100a6004800117ca16fc02d804d0b8a00a401f80f517c100a6004800117ca0134acb92ad0b1617a48b58be0801302640758049042e19d440d873100120004a878083104a19b40268113056e03ac07182c904d201dc08e8001079e335c9ba84c302be185c05640098106209402480eb042e19d440a875505e604b400484771eaa5062004c083104a013415b85bf19ae016c2ae800903fe53840898001009203ac10b8675102a1d54179812d05da18bc3e4874105ea0804290826b255a018402981430c6202b406086eb02d205ec03580db10aa1c6c014813d0f220cfc21680a3051501260008083042238bc02682b7022646a440a881b0eaa1cc417682f30c460b7404585bf025a020c412804d056e19b402d804926ea335c2618b49011a4ab402980ad101e54cc4cb815f12a2212c1b38cde811b2d2433684c3009a020c4129375056e335c02d812d022615740ff821129c21714075858b0bd218443098dfb18462a5c73b930d00d609a406e896d011a059405f809f27fa417c84581c303f1027e1b3810e811b444c7a286d720dd022e10882b7009a044c8d488150eaa0bcc09688250b7e335c09285bf00b6044c412855d040202e429092ad073e014c0a186ea80c704dc60c40098b7e0022026c063009a022ca9a95d9038a04d450e408b8132018c33a809f009a053caa795e10b7e016c084954f2bb21a2c40e87d9036200fcb4c80cb1445018e0268099002a0844046808b077a018cacc408b8cea022c40a41098132000404c801504220424031c58100c50426325867f2b321ad2065c813236e20543e480cb0a064ca42e391b8813f027c04c40eb821204bc04f80eb025e049c3208b1d151226fc0fd9192825f049c57181130211049e4d6864b021203ac2768015042219d440a881d0eaa1f2454887d91eca4dcc1768ad30c5e049c111803e824f042400a8211025a2094092c4771eaa018a08ec5bf00b503ae0758109835a2b6a075c00115b1037e26d803e8197204c3de91b7102a1f248dc850301960aa491240cb88da12ac90f8237265102e601f967f173902be2de8d86812b0d2c3ff400580b6007425f87872ca63ddc0b5800480af2cdc54f8bbf179e1ccc609401d897e0074017865f0ba50076057854d00ae02bc2a2801d03e247440d583890c264d4432f817703de2e3c9e980951e6221ec46a40af8c22015e2e0801d014216f400e81f10b6e1f8c02d94c9003a47444a387f70a360494902834500ae4d44003803f0d0619a40ed8541272e2d345c784590392089462792c880af00740a8837b03ce1fda00ec5c100ae00743089204803b007432f85b70e79007602b91d10c2e4d4400e80b90cbe02bc02d801d00ae474430b93510172032c15c8b8f14ed032e00e815f26a2197c06580f90db6025406f884d04f642fa06fc0df07a6213413d90c481bf398c13d8e7e8197057c0658e630506)))) (q (q (ReplayFast.packedGroup 6 0x1984000418d8cf600020c5c67d000106262608000830b35a427a8d62808f011c000417d803a28da0bdc01d135d05ae00e89f082bf2f745464149803a2772097c04d025e03a2002c0051349043e00085c1000216f411580010b7a00048589163097e29fc0a48e9502d6043c54a8af5043e29ea087c00122c612fc25d950f1baa375c0bd84f10a664ac43ea815f0f6647d42db829f021d05ee8b2817589f205ce0058ae282d7000485881491d2a458c25f8a7f031e009c1318003224e0ab416b800b12da05ac08641498002458c25d816702e6013c0bc90051f5e41b408583cd0292453c7a184a7037237b20b5c4f922c9058e06590c48147007c4f5409d800219ec07786b301a641a204cc4bb0001021625f800080af48c4662401f800a002c5f740118002002c2de8c112b06015a002c083000a00042de8be517862a445f38be90dc22c9a002c00101060024347809d26da560c25a85bd003e001424b85410022013407a81390c2e03540508259045600fe01f8084803f00042de80830012560c25a905b04ae007c2a6816b013203a4026816d041a592c54840998002002425a801f0a9a3ddc041868f013a02f406c84492406186200fc00101061a3c00495830b7a416c12b809d09e212d40a785410022007c27481d101ea380ca6493d10702185c30880850132176449d86c1007f0d2c5d9401f80020024041809d0a82007c2de84b501d25324ad483810002013433c803f0c7d027600084b5013a03a402680df092e16f4ad4409d8002560c25a854702d61514274809d092e24e4b50838f03a205b42de86110c2e02dc82d8beb045e095ca898eb71535027600084e902d6076c31a863908f219f4051816d093e286c000838f0b7a184430b80af0bb2095c5f5893b0132021448a8eb7177102165c78a8c80b731fcacd8bb4803b33dc04e801d00b633ec63e874f12fe1f743be8aa518fa078c9068b3a80b7002c63e801d19f6078c04e8c4717f22bbc0428b80803b000400e805b15de000404e801d00b6311c63e85bd0b6e33f46a987331701016e5ef800119ee058c0bd81750b7a000463e818709e20b6c1a58655097e15140338547089653f40ed94c30b361ddc11f825f0ec61e4c6a794130b76129402d417b82c62b4c0008c7d19b212fc0334163985a0276000817b19ee31f404e8d99001616f4577958319f6078c0af85ce813b000404e958319f502760008cf718fa078c2968663065a19f40be96990fba1df4906836b06da0d1416082e302aa0c940b180010b7a02745bc861b045641320bec00b09f234120bdc0012b06543a0bac0010b7a2b9a0b4c0bf2d9505860038af482a342ac1c78e5b02a2030442490b0824304a4090415f94f2179c5734157802200020a9c5dd1be6034c4984151a15a42ac0698e5a829f194c32a8d0c829704a4a49414987420c5c8a74147845642ac834914f0612454a0a2c4f30a0634a2084c65509f204220a1ce0b01963eb2093c50309ea290a05cc25904ae03540188158814345c48bb80d31d45027e050800081332e3c0e4408da08a410c80e8fcb208e08e4826408b87da024c54840838b6e000201cc9b715722c1c5558b152ab62a6a004c5c10001001e2de80018132001c000800b010602e404f808d024e022c01c897e800f002c003800880cb3a5c8a880d322b50026032800881bf013406f413d81aa486a09cd16701e9003eab8800f2c7504de6868503131903ae0758faa82670b6c32b859a825f532424b4125838e264a08ec45914fe043408d80f10af5044e5408a7114de20b4542410f81a64562084c0bf1ef503d62a396290179033606b80c7019a111a02fc55100be055a075ce0b01a63eb201fc337007d03a60268498814710dc0124065814602e4041867f00c9016e1ee805a81c70ecc02d40db87a2016a069c3d300b5032e1ea805a81830f5c02d40bf876e016a05ec4c50a5502ee2628480807f138401f40af8b7a032a037c06f0ee502a612e9200814b01a415a409d80162862037c2b90175018607480d280a304d49f240398fba1df49068060800f036c0758051021e522423b800705ca00e450a4007814602fc16d8007021e03ac06d84b7298204b417780670131018e1a5877500de0daa02fc68b2019014606d800101b604940048551021e03ac34580b90146087c2ba87e70eba12dc653400781b6043c0038082807311f49f1401188960fe400885b7078a184430b840523a649ac010805100be127c22583f9002216dc1e286110c2e101493591d30042017c12b8039009e016c2de80a500c6027472b816502ee02a48278f9120ce44ec86d8f3b1ffe07d408d80e107660ebc11d81b3028e0a52054c0a9015e0b248f88395194102be5cf8605072a42fa054cc7d05922dea04ec3b70e3a0edc8e08b412141018e02d8063076e431487e913b013a3d5a031cb111506018c57440a595aa16f400885b70c2e0fe4202926b015231f40528b7b1a9e086416484e5213d02a62de80110b6e184430b844b07f20f14202926b23a60084028805f04ae013c02d8e5702ca05dc05480af047e34ac0318b6a815f2f1c5a090be81533cb482c8f9d02de3fc2052cd4316e61ccc61e4063872a47c202fc257009e016c2de80770cf6059c25d84bf00be000c0318d0d21da08fc12e8c3d189a0e5489040638006018c87683b70351) (q (ReplayFast.packedGroup 6 0x640c4801700560264019809f02a210ec21086170c222124225831715c626147479153224245348aa85f300c202fc27f8af28067000c00c8189032600cc17182bc806700640c480170166026404f4017805600640c480030326059c0bc804f01ce0b8c0aa819d057a0c9c192814d2876521cb3094d1002e03fc07e80b1021e006404c81892bbe033c003814701e2036c856402b800e08aa001c0190312000a010c1271495000e0418021003202e40b3815d010a02640198007000600f401581431c1603ac087825f04c2267430b81a8807b002c57180830042006405c8003010a0264a878167000e05ec02a804b00a604d45f28a9502be1a5a019c3c9079600cc06b8158806f04d400e40218032026400380372a1e020c023802100aa00f4005804118fa052400e817d10d228e451f867f00f5010602082db00a23f5c0a5804480a301440908d6880a331fc09f8d0c80832f94020814f00a204a424787b10f7646dc3de877d00ca016c4ef4065ab8a13e40b48bca80a327945e4874f17f901066098bff182208fc32d80bf1d1a1fa4775403d80aa543c0b5804117ca2ed44ea8baf03c6002c9f2803c80830484020800b18c901060908041008a313460d81e300a10156a87817b00162b8c01c8129091e1eec3ae80551f8e528408d405597ca2a540af942a8043011c04180372a1e04b40108003005605ec0258053026a2f9454a8a8d0e9e05ca029c9b1123626e44db865d017e04a40ba8f7a809748ac545402b8006543c005802b02d6025c094804b00a62f945da8109177d014e0948135022a246c4f98a010f7e02fc32a894e80972eec09a89fa805708fc686802b00e613e40258bcb0e9e279a025c1870115008601b825904ae031449580211f81011e0c48018808b317c85b8d62808329144fc8fd714ad00f60b58ae3177e31942b98120806f021400cc009008e00dc30b80831ee6012c01e8019017e001c0ab822b00ca416c12b8b8f15b9006600c8c7f006e185c0c5863501063dcc025800702ae08ac03292db00aa2a9c53d8a9501222bd201ec03701063dcc8ad40378106001c0878009007a011c0c58635006e42cc022804b00321164020831702550116023810f001200f401b90b300960064003811b08b20114af8818701262cc201bd30d204620949eb8053000200da022c4f10a8901062a28499092e1534278812d071e076c7b58a8b14e22ab40208aaa803300640c5818f00e1006600c818f031500660d1801919522b8c89482c9174d00660d18ae30032011406281a315c600240c5819304ae386401080870ce1011602282590097064c0c5404583462b8c00cc003047e011403b81a315c6001c0c58193177e319460e80191689011602280090c2200f4087404583462b8ca898045000e002409840458006012c022858d2a29015663f81a32a26521c03780b122962cf41a58b8a808f020c0d180070012062c0c980712252011c30888b90712043c8ad8425007a01b406d91512396015449a80012c7208bc837914b1cae01fa038c0090c2e043c01e80fd26aa021c8a8802301b61ce2023c009011a00f40878f7300ca062c0c9804703461cec407809f223e01c408c836506a22ab2046c1570c31011eb338e190ce100f60468047007a456a046d15101823a5a023c0cb1d2d00568be8ea3019645da000c035018a031c06e80fb005a03fc07e80f30016001c04183c7037658e412c80a902e20594056830d011a00540238000815b00b40548171015e127a054c007031618d4054905b092d02a607d8031018606ec0ac8183006200840a04047808e3d9c77b9015020a3ffa023c069008e436c7ce8f2d015a43f2023c2f9008e3d5c3c88fbc808f0be415281b501b6109408382a3051a0acc4ce9241017e3e4c0548fa8800300048338f871fb24164212829b037e042c17c8280802b00b407f80fb211600b407980ff1eb200b407f8047004203ec0cf811323323ab4071806d0029044e01680ff02de4062083d1891f6e460c899907b1ea2041603680ad884a067c00a408da2ee45f406d9170811731f409a8a08805b022c13b8021005a00c42808105018e00d404183c701f6001c2ef80f90c2202b43cb81068117022c08280c7006a020c1e380fb01ba030c06280310042044c0058007037254e4115852901be264c00983a50142069c0ac903902fe04745c7808d219e2b8c282807e8227022c00581a72c71022e063803501060f1c07d80310042002c003928d015a18440a080f901162544b1c40f9806200b4010850104ee176a045c007251a031c01a8083078e03ec056800b037206f40c580310042050411580c501f2543c082952d0226004c0a9889114da06645c7808b136d044e07d8083000e06f40c5822b018a0ce4089950103320962089c339018e00d404183c7000e4a3405680fb0c2206e40de818b045603e4082922d03322e3c65d8f3101e2044a0dec0c3032606547034105818e00d404183c7020a02b4003905a8377064c0cc818a837311842a6417f971e05fa0d5c1ab019600020d8c01f13ad03ee01a80c723da001c08180fb20b602b20d7c01d147106b614e806081df007c4d2400181de0002057c0af000106ae3598000807700ec00041a9a09e00020d3cf690001068e8e88000833b56440004199865a00020cac6790001064e3318000831f) (ReplayFast.packedGroup 6 0x20c005803112ae04748678145026e31fc0c2801109ea08cc57981011709004663f803115c631543998b8a801f001402080070456020c02b800b006203a424f801912ae04748678145026e003c0c0811901864f4c1aa8020801f0104041800b006224ac12c92030076003c30890d1000600da007c031171e012400a40058016010404180070062003c01e81ef03da03a4b509009003218e431e847920b6095c00884a9017a00949fc86110bb254b4009801f0146279c5f581b1000a010c4ea40138456002c3238037001a434408d8459112213a404a4011806258d4aba88a30685003e020800b000e08ac0418057006206e4b2985fd0c2e1844007812f027203d406a811f03a6004c09694c90142004401b822b001a434408d802d29410046018803f0145003eb2986110082001c30b80830062011401a802f004611e46678257092e04b41c795a900fa02dc16c952d008e004400f89e701de06c44f2800f13a9011e020800b000e08ac01882ef006e0034016811b21a100de5c78ae2805b08ac006806708b24342000c099009607a424f8001269900ae10d802b24150036041800d000634aa006c00315ba000c643800d00062fa4015c34b00060b6c66c821b030e1d4c03a935d086a1d7c0db829d01da02ac44d85f48037020c631400d8006020c61b40038012001c2f5800d006230e42c2800d0062000c00d85e901122a8c115804100ee2e3c30b811b02c6433200dc585001217ac00680310035000e00485850bd600340188003003700dc61c4003800e000c018800d0235000e0158031001a17ac2f885f30012010400d804b008e000c027802d017e412c7f58f2301c209fa016cf8f208e3f9c78f810b01c206cc140401b8b0a006c72f91b104ae096405f820b005a03540728c50806f0f2c3c280cc803739542c68e5e801b002400d800d000e2f245468b23090a02fc63f401b8012003400d8653000e010401b8a9b152a179c0298eab106e1f84ab88129000a2a4a029c00703920d2c27c8be5076a001456540378ca657c403c8733047e1ddc5fe87630fda02fc091401b801a006c0038b30803700345378551047e01041a5800d0ca62cac00480bf0b261fc43f7877d10760dac75595c503b65a2c5f2400d8be217cc329867f0c8e0b6c0068551003600dc1a5805300d608fc02a4037801a00dc047801b14e500de020800d05b6119401b8c7d0932125c096838f299615442b784590aed016e11394fc80ab0154a09806500b61dd440584a100b90146094855108ce1594345838a806f119c63f401b80a200362f585e9003600340038ca305b60bd42c280410456116455c82ed047e1d6439882672cb201dc16080f904ae2e3a006c0070696006c16d86470be217cc329867f006e01ac2c4824100c2504c03191ff100253f4a50821d001a548c1b487750e0e12840e08117052e59c413e80a50dfe1bc4235847303221ba409d882101362662006c01b0ca617cc2f8803700c647fca7e821d00d616241208061282619fc16d86471002045ca5082cb001a3dac0e084a104f900360d982970019018e32985f30be2006c035858904820184a09834b05b6191c33f877710720dac1b48eab036e0b2c0318711050a0bb43a986b70942045c13e4063836e0b6c323852f00c652843a986b70942131c150406383420ac2030c34b05b6191c33f87610d7e1d8c3aa880b107e1ddca7e94a102223aac1b58369043a06dc165828505260a543fd87cd08de11cc297850a806f0d2c16d8ebf0c8e19fc0ad91f70266200c3b08763036e1d543bb94fd06d20b2c14287fb034214bc44c82b080370b6c17a85eb0be217cc2c285e9006e08fc031834b030e58ec07b81330ec21d8c0db87550eee53f41b4821104260b34030800705822e8445f82710bc2186437e8157265e03e412b8e6b1cca0cfc00d4063800e2d3a01bc037000e2ae201bc03702c1016e1b5805b06d100de1a582db0c8e17c42f986530cfe001c44c805523ee504c2c4806509f2140c2508b0710160214031839d025a03a401b40659ed6016ca91405d8be231fc02885f300a608fc56a405b836602d202ac6bf0ec620fc3bb920f06d6029c1b440538aa20b6c1a5865302660bf440181b70ec21d943b187550fde1ddc66c859306d201b405a40518aa207f2001c1650005012e0b88002808f05dc0014045832a000a020c18d000500f60b680028037006c131819a8077072c1b240338356422a018c199000500a650289db05b626b401480752c1653f442f920b26ba077c0f2852f09fa1d4c034829d04e63b6c3af877129be58ec2fa402980ea582c42f920b26ba06dc0348028804f000c04c83ff051100660018099093211ec24f80e9033250e4092907d032e0602001c00b003202140014017825234c2001c083000e00640c48099013e00640c480170066185c3088849005602640a880270062000c081896d013a0c5c8a9912122aa10d40db81ac800700640c480330006118a018c0270032062400b8099062e3a3a013c02b002e00cc00c81890c2e05440208849008a000c231896d1d32043453f84f9004d000e00180190312005c01986170c22212401580990326036421b809f02a200f4a89805d290e09541f980d1006200d405d8041008a3a44749803b0b9620bc42e826e808b034c131912280833a3c1319120807b))) (q (ReplayFast.packedGroup 4 0x40be8015002200c4009800b00365b4c00f8753002e46dc00692708037000c00d401f80060044064846701063432009c03113f2004c00cc891005100160008003035e004457189b9155a04d400240158006020c643401380162992001c031000605cc0098011000e002c5d28ca512963192001c0130006001c56d4003800e000c00980311869000e001801300220b6c11f96b300b1004e000801518fa006401080130002007a010c001002a2b4a00fc03102d5006600a80010016341200ac0310022006409a801513dd00660088019003e0024090401f8436069200cc01500622a8a00ac009002204a40f080150032000c53d81150fd61c0a00cc1290aa2002c571821b00b5005632d801105b6119c028808f0cfe05ca008ca9100220202009c003047e0d2c9388695107218b420f401180162fbc018856f001a2f0c0418bb324e220e43f6870317d1003e000801d147d00161a594a101ee1d4c3aa91b70ebe1dd49388eab28260da41b58003086a0a740e080ed055e02ac47f85f480030104002802700960004128849e800b0024020800700620114005808300ae08ac002800f007a00440268497002608f49ac896d027a00cc00a82d701e206a46cd83670032215c5c74019825a00c401c80ef14e6017c55d4013ab52037a008c22b0082) (q (ReplayFast.packedGroup 1 0x1c0088015000600340058031001e020c0008013026a04840024013800600444dc89fb005629a2000c0011851003e0008031003a003c00c816a801b) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36904 : (runProg 6 (evenMask 217) (s36904,get4 s36904 0) p36904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h93 h94 h102 h107 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s36904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7249 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z4965 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1861 116),(R Z5390 u90 90),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2854 120),Z6732,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4130 u84 84),Z7468,(R Z166 u12 12)⟩,⟨Z1086,(R (R Z5067 u84 84) u86 86),Z1086,Z1086⟩,⟨(R Z2131 u107 107),(R (R (R Z5600 u38 38) u96 96) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4350,Z7617,(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z5167 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2412,(R (R Z5713 u38 38) u102 102),Z2412,Z2412⟩,⟨Z3446,Z6924,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z594 76),(R Z4616 u107 107),Z7797,(R u76 Z594 76)⟩,⟨(R u65 Z1695 65),(R Z5276 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z5833,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3633,Z7074,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7297 u28 28),(R u65 Z22 65)⟩,⟨Z884,(R (R (R Z5002 u38 38) u78 78) u102 102),Z884,Z884⟩,⟨Z1977,(R Z5445 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6753,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4176 u84 84),Z7515,(R Z270 u38 38)⟩,⟨(R u7 Z1143 7),(R Z5090 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,(R Z5638 u96 96),Z2202,Z2202⟩,⟨(R (R Z3259 u125 125) u128 128),Z6851,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4471 u38 38) u102 102),(R Z7689 u28 28),(R u65 Z424 65)⟩,⟨Z1388,(R (R Z5193 u86 86) u90 90),Z1388,Z1388⟩,⟨(R Z2448 u107 107),(R (R Z5732 u38 38) u102 102),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3498,Z6954,Z3498,Z3498⟩⟩,⟨⟨Z665,Z4730,Z7831,Z665⟩,⟨(R Z1759 u102 102),(R Z5299 u86 86),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2646 116),Z6003,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3670,Z7107,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3899 u78 78),(R Z7392 u44 44),(R u1 Z39 1)⟩,⟨Z932,(R (R Z5021 u78 78) u107 107),Z932,Z932⟩,⟨(R u71 Z2018 71),Z5468,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6781,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4231 u86 86),Z7546,(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5126 u84 84) u96 96),Z1182,Z1182⟩,⟨(R u76 Z2288 76),Z5665,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3341,Z6875,Z3341,Z3341⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4506,(R Z7723 u44 44),(R (R Z491 u78 78) u90 90)⟩,⟨(R u93 Z1490 93),(R Z5216 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2489,(R Z5754 u107 107),Z2489,Z2489⟩,⟨Z3528,(R Z6994 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R (R Z5340 u90 90) u96 96),Z1790,Z1790⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6409 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3719,Z7157,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4074 u78 78),Z7436,(R u65 Z71 65)⟩,⟨Z976,(R Z5042 u78 78),Z976,Z976⟩,⟨(R u120 Z2076 120),Z5492,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),Z6801,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4290 u90 90),(R Z7590 u28 28),(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5687,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3386,Z6896,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4546 u38 38) u102 102),(R Z7758 u28 28),(R u76 Z578 76)⟩,⟨Z1597,(R (R (R Z5258 u38 38) u86 86) u102 102),Z1597,Z1597⟩,⟨(R u121 Z2542 121),(R Z5795 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7045,Z3574,Z3574⟩⟩,⟨⟨Z772,(R (R Z4944 u78 78) u90 90),Z772,Z772⟩,⟨Z1845,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z1845,Z1845⟩,⟨(R Z2771 u125 125),(R Z6639 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3776,Z7204,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R Z7254 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z4986 u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1866,(R Z5395 u90 90),Z1866,Z1866⟩,⟨(R u120 Z2860 120),Z6737,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4146 u38 38) u84 84) u102 102),Z7473,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R (R Z5072 u84 84) u86 86),Z1095,Z1095⟩,⟨(R Z2159 u44 44),(R (R (R Z5604 u38 38) u96 96) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3189 62),Z6834,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z387,(R Z4422 u96 96),(R Z7629 u44 44),Z387⟩,⟨Z1372,(R Z5173 u84 84),Z1372,Z1372⟩,⟨Z2420,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2420,Z2420⟩,⟨Z3454,(R Z6928 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z598 76),Z4646,(R Z7808 u44 44),(R u76 Z598 76)⟩,⟨(R u65 Z1703 65),(R (R Z5283 u86 86) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,Z5845,Z2626,Z2626⟩,⟨Z3645,Z7079,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z7302,(R u65 Z27 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z5006 u38 38) u78 78) u102 102),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1987 7),Z5450,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z6759,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4186 u84 84),(R Z7522 u28 28),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u7 Z1149 7),(R Z5094 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,(R Z5646 u96 96),Z2209,Z2209⟩,⟨Z3318,Z6856,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R Z4478 u107 107),(R (R Z7693 u28 28) u44 44),(R u65 Z431 65)⟩,⟨Z1392,(R (R Z5198 u86 86) u90 90),Z1392,Z1392⟩,⟨(R Z2452 u107 107),(R (R Z5737 u38 38) u102 102),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3505,Z6964,Z3505,Z3505⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4908 u78 78) u84 84) u96 96),(R Z7845 u44 44),(R Z676 u30 30)⟩,⟨(R Z1763 u102 102),(R Z5308 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,(R Z6131 u28 28),Z2651,Z2651⟩,⟨Z3692,(R Z7124 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3927,Z7406,(R u1 Z43 1)⟩,⟨Z942,(R (R Z5027 u78 78) u107 107),Z942,Z942⟩,⟨(R u71 Z2023 71),(R Z5473 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6785,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R Z4255 u90 90),Z7551,(R u71 Z324 71)⟩,⟨Z1193,(R Z5131 u84 84),Z1193,Z1193⟩,⟨Z2300,Z5670,Z2300,Z2300⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨Z512,(R (R Z4514 u38 38) u102 102),(R Z7734 u28 28),Z512⟩,⟨Z1559,(R (R (R (R Z5236 u38 38) u86 86) u96 96) u102 102),Z1559,Z1559⟩,⟨(R (R Z2504 u110 110) u128 128),Z5764,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3534,(R Z7000 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4926 u38 38) u78 78) u86 86) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1815 u107 107),(R (R Z5346 u90 90) u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2731,Z6431,Z2731,Z2731⟩,⟨Z3735,Z7185,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4081 u78 78),(R Z7445 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5050 u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z5505,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z6808 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4310 u90 90),(R Z7594 u28 28),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5152 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 Z2358 62),Z5693,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3413,Z6902,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4551 u38 38) u102 102),(R (R Z7765 u28 28) u44 44),(R u76 Z582 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5262 u38 38) u86 86) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z5806 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3606,Z7054,Z3606,Z3606⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4950 u78 78) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1849,(R (R (R Z5368 u38 38) u90 90) u102 102),Z1849,Z1849⟩,⟨Z2825,Z6714,Z2825,Z2825⟩,⟨Z3784,Z7210,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R Z7268 u44 44),(R u1 Z14 1)⟩,⟨Z864,(R (R (R Z4991 u38 38) u78 78) u102 102),Z864,Z864⟩,⟨Z1897,(R Z5407 u90 90),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6741,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4154 u84 84) u107 107),(R Z7491 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2164,(R Z5615 u96 96),Z2164,Z2164⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4427 u38 38) u96 96) u102 102),(R Z7645 u28 28),(R u1 Z396 1)⟩,⟨Z1376,(R Z5178 u84 84),Z1376,Z1376⟩,⟨Z2427,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2427,Z2427⟩,⟨Z3465,Z6937,Z3465,Z3465⟩⟩,⟨⟨(R Z625 u29 29),Z4666,Z7818,(R Z625 u29 29)⟩,⟨Z1714,(R Z5287 u86 86),Z1714,Z1714⟩,⟨(R Z2635 u52 52),Z5859,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3653,Z7090,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7322 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5011 u38 38) u78 78) u102 102),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5456 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z6765,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4208 u86 86),(R Z7526 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R Z5100 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2214 u44 44),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3324,Z6862,Z3324,Z3324⟩⟩,⟨⟨Z450,Z4486,Z7707,Z450⟩,⟨(R u94 (R u93 Z1475 93) 94),(R (R Z5202 u86 86) u90 90),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨Z2463,(R (R Z5742 u38 38) u102 102),Z2463,Z2463⟩,⟨Z3512,(R Z6978 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4912 u78 78) u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,(R Z5315 u90 90),Z1768,Z1768⟩,⟨Z2659,Z6299,Z2659,Z2659⟩,⟨Z3707,Z7138,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R Z7413 u28 28),(R u65 Z63 65)⟩,⟨Z958,(R Z5031 u78 78),Z958,Z958⟩,⟨(R Z2052 u38 38),(R Z5477 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3022 57),Z6790,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4268 u90 90),(R Z7563 u44 44),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R Z5136 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2320,(R Z5676 u107 107),Z2320,Z2320⟩,⟨Z3373,Z6888,Z3373,Z3373⟩⟩,⟨⟨Z519,(R (R Z4526 u38 38) u102 102),(R (R Z7744 u28 28) u44 44),Z519⟩,⟨(R Z1574 u29 29),(R (R Z5243 u86 86) u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2509 57),Z5781,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7012 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4935 u78 78) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R (R (R Z5352 u38 38) u90 90) u102 102),Z1819,Z1819⟩,⟨Z2744,(R Z6519 u44 44),Z2744,Z2744⟩,⟨Z3757,(R Z7192 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4098 u78 78),(R Z7450 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5058 u84 84) u86 86),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2099 57),(R Z5590 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6813,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4324,Z7605,(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R (R Z5157 u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2401,Z5701,Z2401,Z2401⟩,⟨Z3424,(R Z6907 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z586 76),Z4570,(R Z7772 u44 44),(R u76 Z586 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5267 u38 38) u86 86) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,(R Z5816 u107 107),Z2579,Z2579⟩,⟨Z3613,Z7060,Z3613,Z3613⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4956 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1853,(R Z5374 u90 90),Z1853,Z1853⟩,⟨Z2842,Z6719,Z2842,Z2842⟩,⟨Z3792,(R Z7223 u44 44),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7283 u44 44),(R u1 Z18 1)⟩,⟨Z877,(R Z4995 u78 78),Z877,Z877⟩,⟨(R Z1920 u102 102),(R (R (R Z5432 u38 38) u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6747,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z247,(R Z4165 u84 84),(R Z7502 u28 28),Z247⟩,⟨(R u7 Z1135 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5626 u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3254,(R Z6845 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R Z4462 u96 96),Z7668,(R u65 Z415 65)⟩,⟨Z1384,(R Z5186 u84 84),Z1384,Z1384⟩,⟨Z2435,(R (R Z5727 u38 38) u102 102),Z2435,Z2435⟩,⟨Z3472,(R Z6942 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z653,Z4702,(R Z7823 u44 44),Z653⟩,⟨(R Z1735 u38 38),(R Z5293 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2642 116),Z5959,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3661,Z7100,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z7367,Z35⟩,⟨Z921,(R Z5016 u78 78),Z921,Z921⟩,⟨(R u71 Z2010 71),(R (R Z5460 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z6772,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4218 u86 86) u107 107),Z7536,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R Z5121 u84 84) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2283 76),(R (R Z5658 u38 38) u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3328,Z6866,Z3328,Z3328⟩⟩,⟨⟨(R Z461 u12 12),Z4496,Z7713,(R Z461 u12 12)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R (R (R Z5211 u38 38) u86 86) u102 102),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5748 u38 38) u102 102),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3521,Z6987,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4916 u78 78) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,(R Z5321 u90 90),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6363 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3713,Z7149,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4058 u78 78) u90 90),(R Z7419 u44 44),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z5037 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2061,Z5482,Z2061,Z2061⟩,⟨(R u57 Z3032 57),Z6795,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4278 u90 90) u107 107),Z7583,(R u71 Z332 71)⟩,⟨Z1235,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1235,Z1235⟩,⟨Z2339,Z5681,Z2339,Z2339⟩,⟨Z3380,Z6892,Z3380,Z3380⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4534 u38 38) u102 102),(R Z7749 u28 28),(R Z545 u107 107)⟩,⟨(R u93 Z1591 93),(R Z5252 u86 86),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2522 57),(R Z5790 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3568,(R Z7027 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4940 u78 78) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5357 u90 90),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6559 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3762,(R Z7198 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4123 u84 84) u86 86),Z7463,Z160⟩,⟨(R Z1072 u86 86),(R (R Z5063 u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2117 121),(R Z5596 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3106 116),(R Z6819 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4334 u107 107),Z7612,(R u71 Z364 71)⟩,⟨Z1358,(R (R Z5163 u84 84) u107 107),Z1358,Z1358⟩,⟨Z2407,(R (R Z5709 u38 38) u102 102),Z2407,Z2407⟩,⟨Z3430,Z6918,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z590 76),(R Z4594 u107 107),Z7779,(R u76 Z590 76)⟩,⟨(R u1 Z1674 1),(R Z5271 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2585,Z5823,Z2585,Z2585⟩,⟨Z3617,Z7068,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z823 1),(R Z4960 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,(R Z5381 u90 90),Z1857,Z1857⟩,⟨(R Z2850 u56 56),Z6724,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3806,Z7240,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R Z7250 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z4979 u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1862,(R Z5391 u90 90),Z1862,Z1862⟩,⟨(R u120 Z2855 120),Z6733,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4131 u84 84),Z7469,(R u76 Z178 76)⟩,⟨Z1088,(R (R Z5068 u84 84) u86 86),Z1088,Z1088⟩,⟨Z2136,(R (R (R Z5601 u38 38) u96 96) u102 102),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6830,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4362,(R Z7623 u44 44),(R u71 Z369 71)⟩,⟨(R Z1366 u28 28),(R Z5170 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2413,(R (R Z5715 u38 38) u102 102),Z2413,Z2413⟩,⟨Z3447,Z6925,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z595 76),(R Z4618 u107 107),(R Z7799 u44 44),(R u76 Z595 76)⟩,⟨(R u65 Z1698 65),(R (R Z5277 u86 86) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5834,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3635,Z7075,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,Z7298,(R u65 Z23 65)⟩,⟨Z885,(R (R (R (R Z5003 u38 38) u78 78) u102 102) u107 107),Z885,Z885⟩,⟨(R u7 Z1981 7),Z5446,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z6754 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4182 u84 84),Z7517,(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1145 7),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,(R Z5639 u96 96),Z2204,Z2204⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6852 u44 44),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4472 u38 38) u102 102),(R Z7690 u28 28),(R u65 Z427 65)⟩,⟨Z1389,(R (R (R Z5195 u86 86) u90 90) u96 96),Z1389,Z1389⟩,⟨(R Z2449 u107 107),(R (R Z5733 u38 38) u102 102),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3500,(R Z6955 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z667,(R (R (R Z4904 u78 78) u84 84) u86 86),Z7834,Z667⟩,⟨(R Z1760 u102 102),(R Z5301 u86 86),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2647 116),(R Z6015 u44 44),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3689,Z7113,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),Z7398,(R u1 Z40 1)⟩,⟨Z935,(R (R Z5022 u78 78) u107 107),Z935,Z935⟩,⟨(R u71 Z2019 71),Z5469,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6782,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4237 u86 86),Z7547,(R u71 Z320 71)⟩,⟨Z1183,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1183,Z1183⟩,⟨(R Z2289 u107 107),Z5666,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3351,Z6877,Z3351,Z3351⟩⟩,⟨⟨Z493,Z4507,Z7724,Z493⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5220 u86 86),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2498,(R Z5755 u107 107),Z2498,Z2498⟩,⟨Z3530,(R Z6996 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4922 u78 78) u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R (R (R (R Z5341 u38 38) u90 90) u96 96) u102 102),Z1791,Z1791⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6411 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3721,(R Z7163 u44 44),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4078 u38 38) u78 78) u102 102),Z7437,Z87⟩,⟨Z982,(R Z5043 u78 78),Z982,Z982⟩,⟨(R Z2078 u102 102),Z5494,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3048 121),(R Z6802 u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4291 u90 90),(R Z7591 u28 28),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2347 u125 125),Z5688,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,(R Z6897 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4547 u38 38) u102 102),(R (R Z7759 u28 28) u44 44),(R u76 Z579 76)⟩,⟨Z1598,(R (R (R (R Z5259 u38 38) u86 86) u102 102) u107 107),Z1598,Z1598⟩,⟨(R u121 Z2544 121),(R Z5796 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z7046,Z3575,Z3575⟩⟩,⟨⟨Z774,(R (R Z4945 u78 78) u90 90),Z774,Z774⟩,⟨Z1846,(R (R (R Z5365 u38 38) u90 90) u102 102),Z1846,Z1846⟩,⟨(R u62 Z2777 62),(R Z6675 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,(R Z7205 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,Z7262,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R Z4987 u78 78) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5396 u90 90),Z1871,Z1871⟩,⟨Z2865,(R Z6738 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7479 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5073 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2160 u44 44),(R (R (R Z5606 u38 38) u96 96) u102 102),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3191 62),(R Z6835 u44 44),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4423 u96 96),(R Z7633 u28 28),(R u1 Z389 1)⟩,⟨Z1373,(R Z5174 u84 84),Z1373,Z1373⟩,⟨Z2423,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2423,Z2423⟩,⟨Z3455,Z6932,Z3455,Z3455⟩⟩,⟨⟨Z599,Z4650,Z7809,Z599⟩,⟨(R u65 Z1704 65),(R (R Z5284 u86 86) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z5846,Z2629,Z2629⟩,⟨Z3647,Z7083,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7303 u44 44),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z5007 u38 38) u78 78) u102 102),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1990 7),Z5452,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6760 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4187 u84 84),(R Z7523 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R Z5096 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2210 u44 44),(R Z5649 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩,⟨⟨Z436,Z4481,(R Z7696 u28 28),Z436⟩,⟨Z1393,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1393,Z1393⟩,⟨(R Z2453 u107 107),(R (R Z5738 u38 38) u102 102),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3506,Z6966,Z3506,Z3506⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4909 u78 78) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1764 u102 102),(R Z5309 u86 86),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2655,(R Z6155 u44 44),Z2655,Z2655⟩,⟨Z3694,(R Z7129 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3931 u38 38) u102 102),(R Z7407 u44 44),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5028 u78 78) u107 107),Z943,Z943⟩,⟨Z2030,(R Z5474 u107 107),Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z6786,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4262 u90 90) u96 96),(R Z7553 u44 44),(R u71 Z325 71)⟩,⟨Z1196,(R Z5132 u84 84),Z1196,Z1196⟩,⟨Z2310,(R Z5672 u107 107),Z2310,Z2310⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4518 u38 38) u102 102) u107 107),(R (R Z7737 u28 28) u44 44),(R Z514 u12 12)⟩,⟨Z1560,(R (R Z5237 u86 86) u96 96),Z1560,Z1560⟩,⟨(R Z2505 u128 128),Z5766,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3545,Z7002,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4931 u78 78) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1816 u107 107),(R (R Z5347 u90 90) u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,(R Z6435 u44 44),Z2735,Z2735⟩,⟨Z3737,Z7188,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4082 u78 78),(R Z7446 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5052 u78 78),Z1023,Z1023⟩,⟨(R u57 Z2091 57),(R (R (R Z5587 u38 38) u96 96) u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3069 u107 107),Z6809,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4311 u90 90),(R Z7596 u28 28),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5153 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 Z2360 62),Z5694,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,Z6903,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4552 u38 38) u102 102),(R Z7767 u28 28),(R u76 Z583 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5263 u38 38) u86 86) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z5810 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,Z7055,Z3609,Z3609⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4951 u78 78) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u116 Z1850 116),(R (R (R Z5369 u38 38) u90 90) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2836,Z6715,Z2836,Z2836⟩,⟨Z3786,(R Z7211 u44 44),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7273,(R u1 Z15 1)⟩,⟨Z866,(R Z4992 u78 78),Z866,Z866⟩,⟨Z1911,(R Z5411 u90 90),Z1911,Z1911⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6743,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4159 u84 84),Z7494,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5078 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2166,(R Z5616 u96 96),Z2166,Z2166⟩,⟨(R Z3232 u64 64),(R Z6842 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4430 u96 96),(R (R Z7648 u28 28) u44 44),(R u1 Z398 1)⟩,⟨Z1377,(R Z5181 u84 84),Z1377,Z1377⟩,⟨Z2429,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2429,Z2429⟩,⟨Z3469,Z6938,Z3469,Z3469⟩⟩,⟨⟨(R u93 Z641 93),Z4670,(R Z7819 u44 44),(R u93 Z641 93)⟩,⟨Z1715,(R Z5290 u86 86),Z1715,Z1715⟩,⟨(R Z2637 u52 52),Z5868,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3654,(R Z7091 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7328 u44 44),(R u65 Z32 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5012 u78 78) u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5457 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6766,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4211 u38 38) u86 86) u102 102),(R (R Z7527 u28 28) u44 44),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R (R Z5115 u84 84) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2279,(R (R Z5655 u38 38) u102 102),Z2279,Z2279⟩,⟨Z3325,Z6863,Z3325,Z3325⟩⟩,⟨⟨Z457,Z4490,(R Z7708 u44 44),Z457⟩,⟨(R u94 (R u93 Z1476 93) 94),(R (R Z5203 u86 86) u90 90),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5743 u38 38) u102 102),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3515,(R Z6982 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4913 u78 78) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,(R (R (R Z5316 u38 38) u90 90) u102 102),Z1770,Z1770⟩,⟨Z2665,(R Z6311 u28 28),Z2665,Z2665⟩,⟨Z3708,Z7145,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4050 u78 78) u84 84),Z7415,(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z5032 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5479 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3029 57),Z6792,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4270 u38 38) u90 90) u102 102),(R Z7568 u28 28),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2332,(R Z5678 u107 107),Z2332,Z2332⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4530 u38 38) u102 102),(R Z7745 u28 28),(R u76 Z522 76)⟩,⟨Z1578,(R (R (R Z5247 u38 38) u86 86) u102 102),Z1578,Z1578⟩,⟨(R u57 Z2512 57),Z5782,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,Z7016,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4936 u78 78) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R (R Z5354 u90 90) u107 107),Z1822,Z1822⟩,⟨Z2757,(R Z6543 u28 28),Z2757,Z2757⟩,⟨Z3758,Z7193,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4114 u78 78),Z7453,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1062,(R (R (R Z5060 u84 84) u86 86) u96 96),Z1062,Z1062⟩,⟨(R u57 Z2100 57),(R Z5592 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6814 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4326 u38 38) u102 102),Z7607,(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5158 u84 84) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2402,Z5703,Z2402,Z2402⟩,⟨Z3425,Z6909,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z587 76),Z4582,Z7776,(R u76 Z587 76)⟩,⟨(R u1 Z1666 1),(R (R Z5268 u86 86) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),Z5818,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3614,Z7061,Z3614,Z3614⟩⟩,⟨⟨Z811,(R (R Z4957 u78 78) u107 107),Z811,Z811⟩,⟨(R u116 Z1854 116),(R Z5376 u90 90),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2843,Z6720,Z2843,Z2843⟩,⟨Z3801,Z7224,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z7287 u44 44),(R u65 Z19 65)⟩,⟨Z879,(R Z4996 u78 78),Z879,Z879⟩,⟨(R Z1921 u102 102),(R Z5437 u96 96),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2934 57),Z6749,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z261,(R Z4166 u84 84),(R Z7508 u44 44),Z261⟩,⟨(R u7 Z1137 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),(R Z5627 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3256,(R Z6847 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),(R Z4466 u96 96),(R Z7669 u44 44),(R u65 Z418 65)⟩,⟨Z1385,(R Z5188 u84 84),Z1385,Z1385⟩,⟨Z2437,(R (R Z5728 u38 38) u102 102),Z2437,Z2437⟩,⟨Z3475,Z6948,Z3475,Z3475⟩⟩,⟨⟨Z654,Z4704,Z7824,Z654⟩,⟨Z1746,(R Z5296 u86 86),Z1746,Z1746⟩,⟨(R u116 Z2643 116),Z5975,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3663,Z7102,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R Z7373 u44 44),(R u1 Z36 1)⟩,⟨Z922,(R Z5017 u78 78),Z922,Z922⟩,⟨(R u71 Z2012 71),(R (R Z5462 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z6775 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4219 u86 86) u107 107),Z7539,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5122 u84 84) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2284 76),(R (R Z5659 u38 38) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3333,Z6868,Z3333,Z3333⟩⟩,⟨⟨(R Z462 u12 12),Z4498,(R Z7714 u44 44),(R Z462 u12 12)⟩,⟨(R u93 Z1484 93),(R Z5212 u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z5749 u38 38) u102 102),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3524,(R Z6988 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4917 u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1782,(R Z5322 u90 90),Z1782,Z1782⟩,⟨(R u116 Z2700 116),Z6375,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3715,Z7153,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4059 u78 78) u90 90),Z7420,(R u65 Z68 65)⟩,⟨Z969,(R Z5038 u78 78),Z969,Z969⟩,⟨(R u120 Z2064 120),Z5483,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3033 57),(R Z6796 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4279 u90 90) u107 107),(R Z7584 u44 44),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5682,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3382,Z6893,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4535 u38 38) u102 102),(R (R Z7750 u28 28) u44 44),(R u76 Z575 76)⟩,⟨(R u93 Z1592 93),(R Z5253 u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2535 121),(R Z5791 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,Z7028,Z3569,Z3569⟩⟩,⟨⟨Z758,(R (R (R (R Z4941 u38 38) u78 78) u90 90) u102 102),Z758,Z758⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5358 u90 90),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6587 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3763,Z7199,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4124 u84 84) u86 86),(R Z7464 u44 44),(R Z162 u12 12)⟩,⟨Z1077,(R (R (R Z5064 u84 84) u86 86) u107 107),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z5597 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3117 116),Z6821,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4342,Z7613,(R u71 Z365 71)⟩,⟨(R Z1362 u28 28),(R (R Z5164 u84 84) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2408,(R (R Z5710 u38 38) u102 102),Z2408,Z2408⟩,⟨Z3441,Z6919,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z591 76),(R Z4599 u107 107),Z7781,(R u76 Z591 76)⟩,⟨(R u65 Z1689 65),(R Z5272 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u52 52),Z5826,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3618,Z7069,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z825 1),(R Z4961 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1858 116),(R (R Z5382 u90 90) u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2851,Z6726,Z2851,Z2851⟩,⟨Z3818,Z7241,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R Z7252 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z4980 u38 38) u78 78) u96 96) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1863 116),(R Z5392 u90 90),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2856 120),Z6734,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4142 u84 84),(R Z7470 u44 44),(R u76 Z185 76)⟩,⟨Z1089,(R (R Z5069 u84 84) u86 86),Z1089,Z1089⟩,⟨Z2141,(R (R (R Z5602 u38 38) u96 96) u102 102),Z2141,Z2141⟩,⟨(R u62 Z3181 62),Z6831,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4364,Z7624,(R u71 Z370 71)⟩,⟨Z1369,(R Z5171 u84 84),Z1369,Z1369⟩,⟨Z2415,(R (R Z5716 u38 38) u102 102),Z2415,Z2415⟩,⟨Z3451,Z6926,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z596 76),(R Z4619 u107 107),Z7800,(R u76 Z596 76)⟩,⟨(R u65 Z1700 65),(R (R Z5278 u86 86) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z5837,Z2613,Z2613⟩,⟨Z3642,Z7077,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,Z7299,(R u65 Z25 65)⟩,⟨Z887,(R (R (R Z5004 u38 38) u78 78) u102 102),Z887,Z887⟩,⟨(R u7 Z1984 7),Z5447,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z6756,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4183 u84 84),(R Z7518 u44 44),(R (R Z295 u78 78) u102 102)⟩,⟨(R u7 Z1146 7),(R Z5092 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R Z5642 u96 96),Z2207,Z2207⟩,⟨(R (R Z3261 u125 125) u128 128),Z6853,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4474,(R Z7691 u28 28),(R u65 Z428 65)⟩,⟨Z1390,(R (R Z5196 u86 86) u90 90),Z1390,Z1390⟩,⟨(R Z2450 u107 107),(R (R Z5734 u38 38) u102 102),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3501,(R Z6961 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z7837 u44 44),(R Z673 u30 30)⟩,⟨(R Z1761 u102 102),(R Z5302 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2648 116),(R Z6063 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3690,Z7120,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3911 u90 90),Z7400,(R u1 Z41 1)⟩,⟨Z938,(R (R Z5023 u78 78) u107 107),Z938,Z938⟩,⟨(R u71 Z2021 71),Z5471,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6783 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4248 u86 86),(R Z7548 u44 44),(R u71 Z321 71)⟩,⟨Z1184,(R Z5128 u84 84),Z1184,Z1184⟩,⟨Z2295,Z5667,Z2295,Z2295⟩,⟨Z3352,(R Z6878 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z506,Z4508,(R Z7727 u44 44),Z506⟩,⟨Z1553,(R Z5221 u86 86),Z1553,Z1553⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5759 u107 107),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3531,(R (R Z6997 u28 28) u44 44),Z3531,Z3531⟩⟩,⟨⟨Z728,(R (R (R Z4924 u78 78) u86 86) u96 96),Z728,Z728⟩,⟨(R Z1813 u107 107),(R (R (R Z5343 u90 90) u96 96) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,Z6415,Z2719,Z2719⟩,⟨Z3722,(R Z7167 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4079 u38 38) u78 78) u102 102),Z7439,Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5046 u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2083,Z5498,Z2083,Z2083⟩,⟨(R u121 Z3055 121),Z6806,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4294 u90 90),(R Z7592 u28 28),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5148 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),Z5689,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,Z6898,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4548 u38 38) u102 102),(R Z7760 u28 28),(R u76 Z580 76)⟩,⟨(R Z1604 u96 96),(R (R (R Z5260 u38 38) u86 86) u102 102),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2547 121),(R Z5798 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3577,Z7048,Z3577,Z3577⟩⟩,⟨⟨Z778,(R (R Z4946 u78 78) u90 90),Z778,Z778⟩,⟨(R u116 Z1847 116),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2781 62),(R Z6699 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,Z7206,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7265,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z4989 u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u38 38),(R Z5397 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2866,Z6739,Z2866,Z2866⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4150 u84 84),(R Z7483 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2161,(R (R (R Z5607 u38 38) u96 96) u102 102),Z2161,Z2161⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6838,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4424 u96 96),Z7636,(R u1 Z392 1)⟩,⟨Z1374,(R Z5176 u84 84),Z1374,Z1374⟩,⟨Z2425,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2425,Z2425⟩,⟨Z3456,Z6933,Z3456,Z3456⟩⟩,⟨⟨(R Z620 u29 29),Z4654,(R Z7812 u44 44),(R Z620 u29 29)⟩,⟨Z1706,(R Z5285 u86 86),Z1706,Z1706⟩,⟨Z2632,Z5849,Z2632,Z2632⟩,⟨Z3649,Z7084,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,Z7307,(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5008 u38 38) u78 78) u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1992 7),(R (R Z5454 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6761,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4191 u86 86) u90 90),(R Z7524 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5097 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2212 u44 44),(R Z5652 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,(R Z6859 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z440,Z4483,(R Z7701 u44 44),Z440⟩,⟨(R u76 Z1430 76),(R (R Z5200 u86 86) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,(R (R Z5739 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3509,(R Z6967 u44 44),Z3509,Z3509⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R (R Z4910 u38 38) u78 78) u84 84) u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1765,(R Z5312 u86 86),Z1765,Z1765⟩,⟨Z2656,(R Z6255 u28 28),Z2656,Z2656⟩,⟨Z3696,(R Z7130 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3939 u107 107),Z7408,(R u1 Z45 1)⟩,⟨Z954,(R Z5029 u78 78),Z954,Z954⟩,⟨Z2035,(R Z5475 u107 107),Z2035,Z2035⟩,⟨(R u57 Z3020 57),Z6788,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4263 u90 90) u96 96),(R Z7557 u44 44),(R u71 Z326 71)⟩,⟨Z1199,(R Z5133 u84 84),Z1199,Z1199⟩,⟨Z2316,(R Z5674 u107 107),Z2316,Z2316⟩,⟨Z3359,Z6886,Z3359,Z3359⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4519 u38 38) u102 102) u107 107),(R Z7741 u28 28),(R Z515 u12 12)⟩,⟨Z1562,(R (R (R Z5238 u86 86) u96 96) u107 107),Z1562,Z1562⟩,⟨(R (R Z2506 u110 110) u128 128),Z5773,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3546,Z7004,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4932 u78 78) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1817 u107 107),(R (R Z5350 u90 90) u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2740,Z6447,Z2740,Z2740⟩,⟨Z3754,Z7189,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4086 u78 78) u107 107),(R Z7448 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5053 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),(R Z5588 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6810,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4318 u96 96),(R Z7601 u44 44),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5155 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z5696,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3417,Z6905,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z584 76),(R Z4554 u107 107),Z7769,(R u76 Z584 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5264 u38 38) u86 86) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z5812 u107 107),Z2556,Z2556⟩,⟨Z3610,(R Z7058 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z791 76),(R Z4954 u78 78),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1851,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1851,Z1851⟩,⟨Z2837,Z6716,Z2837,Z2837⟩,⟨Z3787,(R Z7217 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7274 u44 44),(R u1 Z16 1)⟩,⟨Z873,(R (R Z4993 u78 78) u107 107),Z873,Z873⟩,⟨Z1914,(R Z5414 u90 90),Z1914,Z1914⟩,⟨(R u120 Z2914 120),(R Z6744 u44 44),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),Z7496,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1129,Z1129⟩,⟨Z2177,(R (R Z5617 u96 96) u107 107),Z2177,Z2177⟩,⟨(R Z3233 u64 64),(R Z6843 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4434 u96 96) u107 107),(R Z7663 u44 44),(R u1 Z401 1)⟩,⟨Z1379,(R Z5182 u84 84),Z1379,Z1379⟩,⟨Z2430,(R (R Z5725 u38 38) u102 102),Z2430,Z2430⟩,⟨Z3470,Z6939,Z3470,Z3470⟩⟩,⟨⟨(R u93 Z644 93),Z4674,Z7820,(R u93 Z644 93)⟩,⟨Z1726,(R Z5291 u86 86),Z1726,Z1726⟩,⟨(R Z2638 u52 52),Z5871,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3656,(R Z7097 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7349 u44 44),(R u65 Z33 65)⟩,⟨Z917,(R Z5013 u78 78),Z917,Z917⟩,⟨(R u7 Z1997 7),(R (R Z5458 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6768,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4212 u38 38) u86 86) u102 102),(R Z7530 u28 28),(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5116 u38 38) u84 84) u96 96) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2280,(R (R Z5656 u38 38) u102 102),Z2280,Z2280⟩,⟨Z3326,Z6864,Z3326,Z3326⟩⟩,⟨⟨Z459,Z4492,Z7709,Z459⟩,⟨(R u94 (R u93 Z1478 93) 94),(R (R Z5206 u86 86) u90 90),(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5745 u38 38) u102 102),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3517,Z6984,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4914 u78 78) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,(R (R Z5318 u90 90) u107 107),Z1771,Z1771⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6335 u44 44),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3710,Z7147,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4051 u78 78) u84 84),Z7416,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z5034 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5480 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3030 57),Z6793,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4274 u90 90),(R Z7578 u28 28),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2334,(R Z5679 u107 107),Z2334,Z2334⟩,⟨Z3376,Z6890,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4531 u38 38) u102 102),(R Z7747 u28 28),(R u76 Z525 76)⟩,⟨(R Z1579 u29 29),(R Z5248 u86 86),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2518 57),Z5784,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z7017,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4937 u78 78) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z5355 u90 90),Z1825,Z1825⟩,⟨Z2761,(R Z6549 u28 28),Z2761,Z2761⟩,⟨Z3759,Z7195,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4118 u78 78),Z7454,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z5061 u84 84) u86 86),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2105,(R Z5593 u96 96),Z2105,Z2105⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6815,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4330,(R Z7608 u44 44),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5159 u84 84) u107 107),Z1341,Z1341⟩,⟨Z2404,Z5707,Z2404,Z2404⟩,⟨Z3427,Z6912,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z588 76),Z4586,Z7777,(R u76 Z588 76)⟩,⟨(R u1 Z1668 1),(R Z5269 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2582 u52 52),Z5819,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3615,Z7063,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R Z4958 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,(R Z5377 u90 90),Z1855,Z1855⟩,⟨(R Z2848 u56 56),(R Z6721 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3803,Z7227,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7293,(R u65 Z20 65)⟩,⟨Z881,(R Z4998 u78 78),Z881,Z881⟩,⟨(R Z1922 u102 102),(R Z5442 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2938 57),Z6750,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z268,(R Z4167 u84 84),(R Z7512 u28 28),Z268⟩,⟨(R u7 Z1139 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5630 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3257,Z6848,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4469 u38 38) u102 102),Z7672,(R u65 Z421 65)⟩,⟨Z1386,(R Z5189 u84 84),Z1386,Z1386⟩,⟨Z2441,(R (R Z5730 u38 38) u102 102),Z2441,Z2441⟩,⟨Z3488,(R Z6949 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z657,Z4706,(R Z7827 u44 44),Z657⟩,⟨Z1752,(R Z5297 u86 86),Z1752,Z1752⟩,⟨(R u116 Z2644 116),(R Z5991 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3665,(R Z7103 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7378,(R u1 Z37 1)⟩,⟨Z924,(R Z5019 u78 78),Z924,Z924⟩,⟨(R u71 Z2013 71),(R Z5464 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6779,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4227 u86 86),Z7541,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5123 u84 84) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2286 76),(R (R Z5661 u38 38) u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3337,(R Z6870 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z470 76),Z4500,Z7715,(R u76 Z470 76)⟩,⟨(R u93 Z1485 93),(R (R Z5213 u86 86) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2485,(R (R Z5752 u38 38) u102 102),Z2485,Z2485⟩,⟨Z3525,(R Z6992 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4919 u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z5325 u90 90),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6383,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3716,(R Z7154 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4062 u78 78),Z7427,(R u65 Z69 65)⟩,⟨Z971,(R Z5040 u78 78),Z971,Z971⟩,⟨(R u120 Z2073 120),Z5486,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3034 57),Z6798,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R Z4283 u90 90),(R Z7588 u28 28),Z334⟩,⟨(R u57 Z1244 57),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5683,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3384,Z6894,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4540 u38 38) u102 102),(R Z7751 u28 28),(R u76 Z576 76)⟩,⟨(R u93 Z1594 93),(R Z5254 u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2538 121),(R Z5792 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3570,Z7030,Z3570,Z3570⟩⟩,⟨⟨Z761,(R (R Z4942 u78 78) u90 90),Z761,Z761⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5361 u90 90),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6597,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3764,Z7202,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4126 u84 84) u90 90),Z7465,(R Z163 u12 12)⟩,⟨Z1079,(R (R Z5065 u84 84) u86 86),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R (R (R Z5598 u38 38) u96 96) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6822,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4343,(R Z7614 u44 44),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z5165 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,(R (R Z5711 u38 38) u102 102),Z2409,Z2409⟩,⟨Z3443,(R Z6922 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z592 76),(R Z4602 u107 107),(R Z7787 u44 44),(R u76 Z592 76)⟩,⟨(R u65 Z1692 65),(R Z5273 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),Z5827,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3619,(R Z7072 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),(R Z4962 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1859,(R (R Z5384 u90 90) u107 107),Z1859,Z1859⟩,⟨(R u120 Z2852 120),(R Z6727 u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3820,Z7243,Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R (R Z7253 u28 28) u44 44),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z4985 u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1864 116),(R Z5393 u90 90),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 Z2859 120),Z6735,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4144 u84 84),Z7471,(R Z190 u84 84)⟩,⟨Z1092,(R (R Z5071 u84 84) u86 86),Z1092,Z1092⟩,⟨(R Z2157 u44 44),(R (R (R Z5603 u38 38) u96 96) u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3182 62),Z6832,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z386,Z4366,(R Z7627 u44 44),Z386⟩,⟨Z1370,(R Z5172 u84 84),Z1370,Z1370⟩,⟨Z2418,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2418,Z2418⟩,⟨Z3452,Z6927,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z597 76),Z4644,Z7802,(R u76 Z597 76)⟩,⟨(R u65 Z1701 65),(R (R Z5279 u86 86) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z5838,Z2625,Z2625⟩,⟨Z3644,(R Z7078 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,Z7300,(R u65 Z26 65)⟩,⟨Z888,(R (R (R Z5005 u38 38) u78 78) u102 102),Z888,Z888⟩,⟨(R u7 Z1986 7),Z5448,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6757,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4184 u84 84),Z7519,(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z5093 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2208,(R Z5643 u96 96),Z2208,Z2208⟩,⟨Z3317,Z6855,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),Z4475,(R Z7692 u28 28),(R u65 Z430 65)⟩,⟨Z1391,(R (R (R (R Z5197 u38 38) u86 86) u90 90) u102 102),Z1391,Z1391⟩,⟨Z2451,(R (R Z5736 u38 38) u102 102),Z2451,Z2451⟩,⟨Z3503,Z6963,Z3503,Z3503⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4906 u78 78) u84 84),(R Z7843 u44 44),(R Z675 u30 30)⟩,⟨Z1762,(R Z5306 u86 86),Z1762,Z1762⟩,⟨(R u116 Z2649 116),Z6115,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3691,Z7121,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,Z7404,(R u1 Z42 1)⟩,⟨Z940,(R (R Z5025 u78 78) u107 107),Z940,Z940⟩,⟨(R u71 Z2022 71),Z5472,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6784,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4254 u90 90),Z7549,(R u71 Z322 71)⟩,⟨Z1187,(R Z5130 u84 84),Z1187,Z1187⟩,⟨Z2296,Z5668,Z2296,Z2296⟩,⟨Z3353,(R Z6880 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z509,Z4510,(R Z7729 u44 44),Z509⟩,⟨Z1558,(R (R Z5235 u86 86) u96 96),Z1558,Z1558⟩,⟨(R (R Z2503 u110 110) u128 128),Z5761,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3533,(R Z6998 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4925 u78 78) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,(R (R Z5344 u90 90) u96 96),Z1814,Z1814⟩,⟨Z2722,Z6423,Z2722,Z2722⟩,⟨Z3733,Z7173,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4080 u38 38) u78 78) u102 102),(R Z7440 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5049 u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z5502,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3057 121),Z6807,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4306 u90 90),(R (R Z7593 u28 28) u44 44),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5151 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2354 62),Z5691,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3412,Z6900,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4549 u38 38) u102 102),(R (R Z7763 u28 28) u44 44),(R u76 Z581 76)⟩,⟨Z1614,(R (R (R Z5261 u38 38) u86 86) u102 102),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z5805 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7049 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4947 u78 78) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1848,(R (R (R Z5367 u38 38) u90 90) u102 102),Z1848,Z1848⟩,⟨(R u62 Z2790 62),Z6713,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,Z7208,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,Z7267,(R u1 Z13 1)⟩,⟨Z859,(R (R Z4990 u78 78) u96 96),Z859,Z859⟩,⟨(R Z1894 u38 38),(R Z5406 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2877,Z6740,Z2877,Z2877⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4151 u84 84),(R Z7485 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z5076 u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2162 u44 44),(R Z5611 u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3211,(R Z6840 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4426 u38 38) u96 96) u102 102),(R Z7639 u44 44),(R u1 Z395 1)⟩,⟨Z1375,(R Z5177 u84 84),Z1375,Z1375⟩,⟨Z2426,(R (R (R Z5721 u38 38) u102 102) u107 107),Z2426,Z2426⟩,⟨Z3458,(R Z6936 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z621,Z4658,(R Z7814 u44 44),Z621⟩,⟨Z1712,(R Z5286 u86 86),Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z5856,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,Z7088,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7309,(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5010 u38 38) u78 78) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6764,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4195 u86 86),(R Z7525 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z5098 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2213 u44 44),(R (R Z5653 u38 38) u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3323,Z6860,Z3323,Z3323⟩⟩,⟨⟨Z446,Z4484,Z7705,Z446⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5201 u86 86) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2458,(R (R Z5741 u38 38) u102 102),Z2458,Z2458⟩,⟨Z3510,(R Z6972 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z705,(R (R Z4911 u78 78) u84 84),Z705,Z705⟩,⟨Z1767,(R (R Z5314 u90 90) u96 96),Z1767,Z1767⟩,⟨Z2658,(R Z6279 u44 44),Z2658,Z2658⟩,⟨Z3703,(R Z7132 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,Z7412,(R u65 Z62 65)⟩,⟨Z956,(R Z5030 u78 78),Z956,Z956⟩,⟨Z2048,(R Z5476 u107 107),Z2048,Z2048⟩,⟨(R u57 Z3021 57),(R Z6789 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u90 90),(R Z7561 u44 44),(R u71 Z327 71)⟩,⟨Z1203,(R Z5134 u84 84),Z1203,Z1203⟩,⟨Z2318,(R Z5675 u107 107),Z2318,Z2318⟩,⟨Z3372,Z6887,Z3372,Z3372⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4524 u38 38) u102 102),(R Z7743 u28 28),(R Z518 u12 12)⟩,⟨Z1563,(R (R Z5241 u86 86) u96 96),Z1563,Z1563⟩,⟨Z2507,Z5774,Z2507,Z2507⟩,⟨Z3547,Z7009,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4933 u78 78) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R (R Z5351 u90 90) u96 96),Z1818,Z1818⟩,⟨Z2741,(R Z6479 u44 44),Z2741,Z2741⟩,⟨Z3756,Z7191,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4094 u78 78),(R (R Z7449 u28 28) u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R (R (R Z5057 u84 84) u86 86) u90 90),Z1046,Z1046⟩,⟨(R u57 Z2097 57),(R (R Z5589 u96 96) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6811,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4322,Z7602,(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5156 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),Z5700,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z6906,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z585 76),Z4566,Z7771,(R u76 Z585 76)⟩,⟨Z1659,(R (R (R Z5266 u38 38) u86 86) u102 102),Z1659,Z1659⟩,⟨Z2560,(R Z5813 u107 107),Z2560,Z2560⟩,⟨Z3611,Z7059,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z4955 u38 38) u78 78) u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u116 Z1852 116),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2838,Z6717,Z2838,Z2838⟩,⟨Z3789,Z7222,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,Z7275,(R u1 Z17 1)⟩,⟨Z875,(R Z4994 u78 78),Z875,Z875⟩,⟨(R Z1919 u102 102),(R Z5431 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6745,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4163 u84 84),(R Z7497 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5623 u96 96) u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z3234 u64 64),(R (R Z6844 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4438 u96 96),Z7667,(R u1 Z402 1)⟩,⟨Z1381,(R Z5185 u84 84),Z1381,Z1381⟩,⟨Z2431,(R (R Z5726 u38 38) u102 102),Z2431,Z2431⟩,⟨Z3471,Z6941,Z3471,Z3471⟩⟩,⟨⟨(R Z647 u78 78),Z4690,Z7822,(R Z647 u78 78)⟩,⟨(R Z1734 u38 38),(R Z5292 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2640 116),Z5957,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3658,Z7099,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7355 u28 28),(R u65 Z34 65)⟩,⟨Z919,(R Z5015 u78 78),Z919,Z919⟩,⟨(R u71 Z2007 71),(R (R Z5459 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z6771,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4215 u86 86),Z7532,(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z5117 u84 84) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2281 76),(R (R Z5657 u38 38) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3327,(R Z6865 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z460,Z4494,Z7712,Z460⟩,⟨(R u94 (R u93 Z1479 93) 94),(R (R Z5207 u86 86) u90 90),(R u94 (R u93 Z1479 93) 94),(R u94 (R u93 Z1479 93) 94)⟩,⟨(R Z2478 u64 64),(R (R Z5746 u38 38) u102 102),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3519,Z6985,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4915 u78 78) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R Z5319 u90 90),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6345,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3712,(R Z7148 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4054 u78 78) u86 86),Z7418,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z5036 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2055 u56 56),Z5481,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),Z6794,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4275 u90 90),Z7581,(R u71 Z331 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z5140 u38 38) u84 84) u102 102),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2336,Z5680,Z2336,Z2336⟩,⟨Z3378,(R Z6891 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z531,(R (R Z4532 u38 38) u102 102),(R Z7748 u28 28),Z531⟩,⟨(R u93 Z1590 93),(R Z5251 u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2521 57),Z5785,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,(R Z7018 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4939 u78 78) u90 90) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,(R Z5356 u90 90),Z1831,Z1831⟩,⟨Z2764,(R Z6551 u28 28),Z2764,Z2764⟩,⟨Z3760,Z7197,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4122 u84 84) u86 86),Z7461,Z141⟩,⟨(R u93 Z1067 93),(R (R (R (R Z5062 u38 38) u84 84) u86 86) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2115 121),(R Z5594 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3105 116),Z6818,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4331,Z7609,(R u71 Z363 71)⟩,⟨Z1355,(R (R Z5160 u84 84) u107 107),Z1355,Z1355⟩,⟨Z2406,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2406,Z2406⟩,⟨Z3428,(R Z6913 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z589 76),(R Z4590 u107 107),(R Z7778 u44 44),(R u76 Z589 76)⟩,⟨(R u1 Z1672 1),(R Z5270 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u52 52),Z5821,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3616,(R Z7064 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),(R Z4959 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1856 116),(R Z5380 u90 90),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2849 u56 56),Z6723,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3805,(R Z7228 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7294,(R u65 Z21 65)⟩,⟨Z882,(R Z5000 u78 78),Z882,Z882⟩,⟨Z1923,(R (R Z5443 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z6751,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4170 u84 84),Z7514,(R Z269 u38 38)⟩,⟨(R u7 Z1141 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5636 u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6849,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4470 u38 38) u102 102),(R Z7688 u28 28),(R u65 Z422 65)⟩,⟨Z1387,(R Z5192 u84 84),Z1387,Z1387⟩,⟨Z2443,(R (R Z5731 u38 38) u102 102),Z2443,Z2443⟩,⟨Z3489,Z6952,Z3489,Z3489⟩⟩,⟨⟨Z663,Z4716,(R Z7829 u44 44),Z663⟩,⟨Z1758,(R Z5298 u86 86),Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z6001,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3668,Z7104,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z7379 u44 44),(R u1 Z38 1)⟩,⟨Z926,(R Z5020 u78 78),Z926,Z926⟩,⟨(R u71 Z2016 71),Z5467,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6780,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4229 u86 86),(R Z7542 u44 44),(R u71 Z318 71)⟩,⟨Z1177,(R (R Z5125 u84 84) u96 96),Z1177,Z1177⟩,⟨(R u76 Z2287 76),(R (R Z5662 u38 38) u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3339,(R Z6874 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z481 76),Z4505,Z7717,(R u76 Z481 76)⟩,⟨(R u93 Z1487 93),(R Z5214 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2487,(R Z5753 u107 107),Z2487,Z2487⟩,⟨Z3527,(R Z6993 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4920 u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z5326 u90 90),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6387 u44 44),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3718,Z7155,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4070 u78 78) u96 96),(R Z7430 u44 44),(R u65 Z70 65)⟩,⟨Z973,(R Z5041 u78 78),Z973,Z973⟩,⟨Z2074,Z5488,Z2074,Z2074⟩,⟨(R u121 Z3045 121),Z6799,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4286 u90 90),(R Z7589 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5685,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3385,Z6895,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4545 u38 38) u102 102),(R Z7753 u28 28),(R u76 Z577 76)⟩,⟨(R u93 Z1595 93),(R Z5257 u86 86),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2541 121),(R Z5794 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R Z7031 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z768,(R (R (R Z4943 u78 78) u90 90) u107 107),Z768,Z768⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z5363 u38 38) u90 90) u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6615 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3775,Z7203,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4127 u84 84) u90 90),Z7467,Z164⟩,⟨Z1082,(R (R Z5066 u84 84) u86 86),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R (R (R (R Z5599 u38 38) u96 96) u102 102) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6825 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4346,Z7615,(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R Z5166 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2411,(R (R Z5712 u38 38) u102 102),Z2411,Z2411⟩,⟨Z3445,Z6923,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z593 76),(R Z4614 u107 107),(R Z7791 u44 44),(R u76 Z593 76)⟩,⟨(R u65 Z1694 65),(R Z5275 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z5830,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3620,Z7073,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R Z4964 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1860 116),(R (R Z5389 u90 90) u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 Z2853 120),Z6731,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3821,(R Z7244 u44 44),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36904 ok36904)
