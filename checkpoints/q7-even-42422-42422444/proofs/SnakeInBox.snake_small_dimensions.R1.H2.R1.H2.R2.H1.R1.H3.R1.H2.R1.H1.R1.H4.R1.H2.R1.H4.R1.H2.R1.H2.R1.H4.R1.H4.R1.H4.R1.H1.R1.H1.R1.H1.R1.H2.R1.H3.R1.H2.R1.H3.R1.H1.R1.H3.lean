import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s35529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 327691) (lf 8191264177221939052564) (lf 90117)) (node (lf 29139809902597) (lf 123158187999296) (lf 29139809902597) (lf 29139809902597)) (node (lf 1695823) (lf 981890277923356730) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 138001058676774) (lf 17114800375) (lf 17114800375))) (node (node (lf 79791760533807327459983364) (lf 94567328989228) (lf 891813892027105312) (lf 79791760533807327459983364)) (node (lf 103365704237220) (lf 1144008871808172072) (lf 103365704237220) (lf 103365704237220)) (node (lf 16711852185) (lf 1026932872340865100) (lf 16711852185) (lf 16711852185)) (node (lf 3293449) (lf 1130525565817438282) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 1144008871808237612) (lf 136352328261784) (lf 136352328261784)) (node (lf 193520556818464) (lf 1103490769484300296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473719) (lf 6272640657369000624136) (lf 3473719) (lf 3473719))) (node (node (lf 2214846491) (lf 475176) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 1144019866924613684) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076604459) (lf 134703328296982) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 747674507178983436) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335429) (lf 13691314252) (lf 999889283538255894) (lf 1335429)) (node (lf 30239321546787) (lf 119860458373196) (lf 30239321546787) (lf 30239321546787)) (node (lf 1843405) (lf 1144030862041055290) (lf 1843405) (lf 1843405)) (node (lf 2056315) (lf 1130511270018580522) (lf 2056315) (lf 2056315))) (node (node (lf 1155085) (lf 1144014369366392843) (lf 882795691481890852) (lf 1155085)) (node (lf 1466419) (lf 123151745237032) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1026940568922259546) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7453115184498247565320) (lf 3162391) (lf 3162391))) (node (node (lf 10182981044251920580612) (lf 8412490000317058220056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705591) (lf 9371810775139363586092) (lf 69823216705591) (lf 69823216705591)) (node (lf 106993846205060452603936802) (lf 1130494775330652172) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3440961) (lf 855785093397463048) (lf 3440961) (lf 3440961))) (node (node (lf 999903581619609754) (lf 112161729380396) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1026937276964839618) (lf 1117009263874179124) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438291535) (lf 1130507970409906202) (lf 69826438291535) (lf 69826438291535)) (node (lf 3482023) (lf 101165002047508) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 15301640203) (lf 108863999754262) (lf 4630585349)) (node (lf 22542605918217) (lf 126458467762266) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728659) (lf 8486457142587358347328) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 16442572848) (lf 2089087) (lf 2089087))) (node (node (lf 647199) (lf 112159246352456) (lf 101166210727974) (lf 647199)) (node (lf 34638307680295) (lf 1026932871938015272) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853205) (lf 137998105485324) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 720650709317632008) (lf 3195173) (lf 3195173))) (node (node (lf 10256632915856673923078) (lf 7822284261949826400280) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1144019871287591070) (lf 1008900881645305900) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789637) (lf 1130488178797658132) (lf 15369789637) (lf 15369789637)) (node (lf 3244363) (lf 5903624713299868942348) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454617) (lf 15033172020) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035941177349128326) (lf 918834384642457654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023669) (lf 138001058627616) (lf 2023669) (lf 2023669)) (node (lf 3416479) (lf 738671705970737172) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 9060122664) (lf 6125057710773940551712) (lf 13221798021)) (node (lf 95668988559498) (lf 16643981418) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002017000365523092) (lf 1117012562409111624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 104461859930174) (lf 3252619) (lf 3252619))) (node (node (lf 7600842271574581133446) (lf 1117015862219309152) (lf 891817192172601406) (lf 7600842271574581133446)) (node (lf 105015642841255) (lf 1144037459110920232) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862875) (lf 1103466580228128776) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 6272613635771236352008) (lf 3457325) (lf 3457325))) (node (node (lf 10805780617) (lf 9371900836136794882072) (lf 10805780617) (lf 10805780617)) (node (lf 4765294659) (lf 119852807700532) (lf 4765294659) (lf 4765294659)) (node (lf 16577781959) (lf 137998642298900) (lf 16577781959) (lf 16577781959)) (node (lf 3342685) (lf 76969035350028) (lf 3342685) (lf 3342685))) (node (node (lf 6644129827) (lf 136351656640566) (lf 6644129827) (lf 6644129827)) (node (lf 927853687049044106) (lf 8412634131997808754742) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007157) (lf 137999715532836) (lf 2007157) (lf 2007157)) (node (lf 10201653272) (lf 891794094777827348) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 286727) (lf 425991) (lf 891797393312530454) (lf 286727)) (node (lf 55528894275589) (lf 136352327729216) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989319) (lf 105560230330426) (lf 6375989319) (lf 6375989319)) (node (lf 2089207) (lf 1103490771497566246) (lf 2089207) (lf 2089207))) (node (node (lf 79174032212100) (lf 105562444922932) (lf 7305793446681575456800) (lf 79174032212100)) (node (lf 103365704188044) (lf 112155286732840) (lf 103365704188044) (lf 103365704188044)) (node (lf 52233044189211) (lf 1117004865827848268) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 138003608354910) (lf 3244301) (lf 3244301))) (node (node (lf 5570256915) (lf 10201415704) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 819749697295401004) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321377) (lf 1130525561388253192) (lf 15101321377) (lf 15101321377)) (node (lf 3391803) (lf 7305658325498614562824) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 14227767336) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 7114129460) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288167125515646877738) (lf 134703730999318) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 7453232280287582666764) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 14228185172) (lf 891803990382395414) (lf 1597575)) (node (lf 10847144904496058220550) (lf 13691076684) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728595) (lf 1026943867054456890) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 138000118693930) (lf 1007675) (lf 1007675))) (node (node (lf 112711552868493) (lf 119856096297018) (lf 891813892295540772) (lf 112711552868493)) (node (lf 3557187603) (lf 136347495383080) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029609626) (lf 9371981937213971415130) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 5682263782215928414216) (lf 3293463) (lf 3293463))) (node (node (lf 117108257235077) (lf 1035911484024455192) (lf 117108257235077) (lf 117108257235077)) (node (lf 11732696719620923899934) (lf 8043699245025388494892) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15504007363) (lf 137998104920076) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 999900281473581064) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293663) (lf 125355869110316) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172895966150788) (lf 119853881704500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 958515) (lf 1103492969715548186) (lf 958515) (lf 958515)) (node (lf 3252619) (lf 999880487445118996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 999903577189629974) (lf 2483200005)) (node (lf 1333091880732508168) (lf 125359358771296) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 51132995625029) (lf 9150611986836148224064) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902529086) (lf 134703329247300) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302673) (lf 981896878281670732) (lf 882796793812254758) (lf 1302673)) (node (lf 65425170161703) (lf 1026937269984591912) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832804045) (lf 137999850315814) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 74770012094472) (lf 3309863) (lf 3309863))) (node (node (lf 13745439023113) (lf 918817891968155672) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 9150620983040286703660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099004218327990436) (lf 1130493676355878932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 666609713886167052) (lf 3391821) (lf 3391821))) (node (node (lf 1008911880453079184) (lf 16643981364) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 180324806459400) (lf 1026920777309962294) (lf 180324806459400) (lf 180324806459400)) (node (lf 2007219) (lf 1103490771094913056) (lf 2007219) (lf 2007219)) (node (lf 3539325) (lf 747678905225494548) (lf 3539325) (lf 3539325)))) (node (node (node (lf 188423) (lf 116557561364520) (lf 7305649331493499338784) (lf 188423)) (node (lf 59926672416811) (lf 819749693805658152) (lf 59926672416811) (lf 59926672416811)) (node (lf 2023647) (lf 136347495776328) (lf 2023647) (lf 2023647)) (node (lf 3318163) (lf 1130514570298343492) (lf 3318163) (lf 3318163))) (node (node (lf 3288473613) (lf 136348770959466) (lf 909835988728627270) (lf 3288473613)) (node (lf 1107986675685277862) (lf 136347495776296) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140202833862815) (lf 1103472077786349576) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244337) (lf 7231844327605877866504) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 1008889886529028120) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 7114014772) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 90168208162838) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342687) (lf 909804095509020684) (lf 3342687) (lf 3342687))) (node (node (lf 15235063971) (lf 13690830906) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 8486457137089800208438) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 1103489671851704356) (lf 958517) (lf 958517)) (node (lf 954846692946640920) (lf 882806691967041556) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548875) (lf 12214255627) (lf 882793492458504214) (lf 548875)) (node (lf 125905692565637) (lf 14630469704) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695947) (lf 7114129466) (lf 1695947) (lf 1695947)) (node (lf 2023607) (lf 1103503965637296166) (lf 2023607) (lf 2023607))) (node (node (lf 106507) (lf 136348770959412) (lf 7453376406470775062560) (lf 106507)) (node (lf 104465350082726) (lf 139646432870440) (lf 104465350082726) (lf 104465350082726)) (node (lf 52232909905995) (lf 8412724220483030745172) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 5903588682303826657288) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 83566373699608) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 918828887084318764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843361) (lf 1130484879725854732) (lf 1843361) (lf 1843361)) (node (lf 3522875) (lf 7305676339897124077576) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 868392) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 1008918473160097844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742765) (lf 16442572822) (lf 7315742765) (lf 7315742765)) (node (lf 3539307) (lf 891789696731316236) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335443) (lf 14630838362) (lf 882798990016725014) (lf 1335443)) (node (lf 127005875298467) (lf 123159530176596) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107586579) (lf 1144039658134208570) (lf 6107586579) (lf 6107586579)) (node (lf 893021) (lf 134703328297008) (lf 893021) (lf 893021))) (node (node (lf 7527046280383705464964) (lf 139647037456442) (lf 101166210220070) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1026926274868150312) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 9371972933313251541088) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 666607514862911496) (lf 3522841) (lf 3522841))) (node (node (lf 954846693886673028) (lf 7084369463003828371480) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117047) (lf 9371864818334892130348) (lf 140200686117047) (lf 140200686117047)) (node (lf 59930162520101) (lf 1103490769752735756) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227975) (lf 855758703373565960) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293649) (lf 139649520484396) (lf 53330676293649) (lf 53330676293649)) (node (lf 56629748359235) (lf 1144037459110920244) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 1130493677161185312) (lf 974899) (lf 974899)) (node (lf 3449251) (lf 6272613642368306118676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 16643981319) (lf 107759522054166) (lf 10000343173)) (node (lf 10994520700901422022666) (lf 139653010145376) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12544308438262509879316) (lf 1144019866924957760) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204511772894) (lf 138003608961118) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1433739) (lf 1008922873824018516) (lf 104465953177648) (lf 1433739)) (node (lf 11437512784544503578646) (lf 1008926169741606952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 134703328747588) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 909801896485765128) (lf 3162411) (lf 3162411))) (node (node (lf 1261025489527685128) (lf 1026904284635660312) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115691421881) (lf 9372062976718496792620) (lf 106115691421881) (lf 106115691421881)) (node (lf 65428391780391) (lf 134700106907668) (lf 65428391780391) (lf 65428391780391)) (node (lf 3277139) (lf 7305577262904345001996) (lf 3277139) (lf 3277139))) (node (node (lf 2617548835) (lf 12214403126) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1144014369366425654) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 1130525562998865952) (lf 2023603) (lf 2023603)) (node (lf 3441023) (lf 7453232284685629177876) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1368199) (lf 9329000488) (lf 7305658338692754096160) (lf 1368199)) (node (lf 11068262641749675245580) (lf 918828887084204072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 135254830104774) (lf 8412670172889455689804) (lf 135254830104774) (lf 135254830104774)) (node (lf 3482023) (lf 138001863524420) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 864785690750517292) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612367) (lf 1130496974085505032) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391797) (lf 720650714552205320) (lf 3391797) (lf 3391797))) (node (node (lf 10404368998033136959498) (lf 9150611964845915668504) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 918839882200645684) (lf 13624729795) (lf 13624729795)) (node (lf 2040037) (lf 93466743095318) (lf 2040037) (lf 2040037)) (node (lf 3514795) (lf 6125039685380314759180) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 15301640250) (lf 12013887651) (lf 12013887651)) (node (lf 13758980293) (lf 1008906379203444790) (lf 13758980293) (lf 13758980293)) (node (lf 2023543) (lf 137999716040740) (lf 2023543) (lf 2023543)) (node (lf 1035911486239457304) (lf 101165002768404) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426183) (lf 765702099425329174) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 868424) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 112157300195386) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161204) (lf 134701583302698) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1155211) (lf 100064618692662) (lf 7305658340891777351716) (lf 1155211)) (node (lf 11215908654132547092496) (lf 1144014369366392872) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 104576584825608357357961290) (lf 8412724223781565628506) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 630578717843881992) (lf 3326223) (lf 3326223))) (node (node (lf 46732801122323) (lf 83569997578264) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356244535) (lf 1116987273641410604) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 1130491476795719692) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 882780298319101960) (lf 3309887) (lf 3309887))) (node (node (lf 14966595743) (lf 100067101294636) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1144026463994478644) (lf 125908377247941) (lf 125908377247941)) (node (lf 13429720636300764741676) (lf 1130494776270176282) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3260783) (lf 7305766414088694906892) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1089541) (lf 15033171979) (lf 122052099309590) (lf 1089541)) (node (lf 1035927981061849222) (lf 136353669906516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 139646433312826) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 134703730999344) (lf 2007261) (lf 2007261))) (node (node (lf 253969) (lf 1035933476740448320) (lf 882806693175001126) (lf 253969)) (node (lf 1387172460461703188) (lf 125351037042728) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321741) (lf 9372063005305799114848) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 7453151213295266594824) (lf 3178785) (lf 3178785))) (node (node (lf 30238650343447) (lf 1026904284635545624) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200551833759) (lf 8412697176895033917484) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134604257418382426148) (lf 1130525561656688652) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457353) (lf 7453376393276635529224) (lf 3457353) (lf 3457353))) (node (node (lf 87046201075363972919787536) (lf 589876) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106405347334) (lf 136347495776308) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 811091) (lf 134700912214048) (lf 811091) (lf 811091)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 17046683659) (lf 828752501724708890) (lf 11074117765)) (node (lf 783720904639398026) (lf 139653278580836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916741) (lf 1117004865827602504) (lf 14295916741) (lf 14295916741)) (node (lf 3187075) (lf 1103490773108179006) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 119856096428122) (lf 12348932144) (lf 1695879)) (node (lf 101717107957927) (lf 1144034160575987752) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913153249393756454942) (lf 1103463281693196296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 828747002958528520) (lf 3309867) (lf 3309867))) (node (node (lf 101715094446217) (lf 8486421091800106762264) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624304800) (lf 100062672109620) (lf 106115624304800) (lf 106115624304800)) (node (lf 13208364209366475784230) (lf 1103489670777962516) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3490133) (lf 720652908340887564) (lf 3490133) (lf 3490133))) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 8486367065097252634678) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 1130494776941264932) (lf 1859795) (lf 1859795)) (node (lf 1105931) (lf 828755799856988180) (lf 1105931) (lf 1105931)))) (node (node (node (lf 40133852274697) (lf 94561892663303) (lf 882793492458635296) (lf 40133852274697)) (node (lf 103915460059301) (lf 1026915279751708712) (lf 103915460059301) (lf 103915460059301)) (node (lf 2040033) (lf 981896876067078220) (lf 2040033) (lf 2040033)) (node (lf 3178761) (lf 1130525565549002822) (lf 3178761) (lf 3178761))) (node (node (lf 1187977) (lf 105563317338136) (lf 1187977) (lf 1187977)) (node (lf 136352328261814) (lf 1026915279751774252) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 138001058430984) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 828752500516749320) (lf 3522869) (lf 3522869))) (node (node (lf 119857371897994) (lf 1143997876692402200) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235375299) (lf 1026926274868150324) (lf 15235375299) (lf 15235375299)) (node (lf 59930565173291) (lf 16844718102) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424613) (lf 7453205258689818394636) (lf 3424613) (lf 3424613))) (node (node (lf 29140078338083) (lf 17046683706) (lf 29140078338083) (lf 29140078338083)) (node (lf 14832738501) (lf 9371981917422762115126) (lf 14832738501) (lf 14832738501)) (node (lf 8523800679) (lf 137999849750566) (lf 8523800679) (lf 8523800679)) (node (lf 83572212711448) (lf 882786898207604756) (lf 83572212711448) (lf 83572212711448)))))) (node (node (node (node (node (lf 155653) (lf 1138728) (lf 909808495971876884) (lf 155653)) (node (lf 55528894308389) (lf 125357211287616) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214727) (lf 1008911876090232890) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 1130507971215212582) (lf 2040055) (lf 2040055))) (node (node (lf 79791760605864921497911300) (lf 1116987274648551468) (lf 909828290536620064) (lf 79791760605864921497911300)) (node (lf 95119165653132) (lf 100059182432296) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711950489) (lf 9150611993433217990732) (lf 16711950489) (lf 16711950489)) (node (lf 3326217) (lf 134703731294282) (lf 3326217) (lf 3326217))) (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (node (lf 34638576115755) (lf 7527091331768779194412) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556802080) (lf 1130512367248523272) (lf 193520556802080) (lf 193520556802080)) (node (lf 3506487) (lf 747672308155727880) (lf 3506487) (lf 3506487))) (node (node (lf 2214846487) (lf 12885426216) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 112155286896692) (lf 46734412128323) (lf 46734412128323)) (node (lf 109412288176133265261609034) (lf 138001863180310) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408231) (lf 828753600296828940) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597573) (lf 13690830859) (lf 91262686642198) (lf 1597573)) (node (lf 56628540153895) (lf 123158993305676) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679505) (lf 1035947767908483130) (lf 1679505) (lf 1679505)) (node (lf 1040507) (lf 1130512369530224682) (lf 1040507) (lf 1040507))) (node (node (lf 9887652990688889487364) (lf 105557411708939) (lf 891802890870849572) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 125351036928040) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 9371972930014716657754) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 8190984947447971807240) (lf 3211543) (lf 3211543))) (node (node (lf 10182981059645284720658) (lf 774702705905336344) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 69823216705567) (lf 918828887084433452) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023779) (lf 1103475376589717516) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 882806691161735176) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 1144030862041055284) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1648378493627318350) (lf 1103489671180615706) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3359091) (lf 882786895388655636) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 15301959780) (lf 111063023042582) (lf 1409392645)) (node (lf 26940786663433) (lf 14630600794) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569923) (lf 9371927879724791709760) (lf 14698569923) (lf 14698569923)) (node (lf 69826975227967) (lf 8255291440) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 9961593097067841011718) (lf 125353386082376) (lf 7305766428382346068006) (lf 9961593097067841011718)) (node (lf 34638307680279) (lf 112157300195368) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853197) (lf 137999045009434) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 738665108095549448) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856606773254) (lf 8412580072309605793816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9371810785588483047582) (lf 1026915280154820652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789605) (lf 1103469879568367636) (lf 15369789605) (lf 15369789605)) (node (lf 3260747) (lf 6051198665889813790732) (lf 3260747) (lf 3260747))) (node (node (lf 864779649745617040) (lf 15301640244) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 40136939708425) (lf 954863182198292534) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 1130507970812559392) (lf 2056437) (lf 2056437)) (node (lf 3441021) (lf 828752501322055700) (lf 3441021) (lf 3441021)))) (node (node (node (lf 7231862348606289805445) (lf 100059182333963) (lf 738678303040503840) (lf 7231862348606289805445)) (node (lf 1417261) (lf 17046683754) (lf 1417261) (lf 1417261)) (node (lf 1827027) (lf 1144034160575987784) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 138001460871230) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 1117018061242564708) (lf 999903583229689918) (lf 1187857)) (node (lf 855785096552530086) (lf 1117018059967332392) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 17114603743) (lf 1130488177992351752) (lf 17114603743) (lf 17114603743)) (node (lf 3522861) (lf 720650710391455752) (lf 3522861) (lf 3522861))) (node (node (lf 12416458905) (lf 981868288764755992) (lf 12416458905) (lf 12416458905)) (node (lf 5033730115) (lf 123151745237044) (lf 5033730115) (lf 5033730115)) (node (lf 15503777959) (lf 137999044263958) (lf 15503777959) (lf 15503777959)) (node (lf 3244383) (lf 101164465176588) (lf 3244383) (lf 3244383))) (node (node (lf 11208532131) (lf 139650191573046) (lf 11208532131) (lf 11208532131)) (node (lf 981897982156300426) (lf 918834386655871030) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991349) (lf 134702523777060) (lf 991349) (lf 991349)) (node (lf 10200743947) (lf 909808493555744788) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 548871) (lf 1105972) (lf 738678302235164694) (lf 548871)) (node (lf 88255274378863047984037892) (lf 139650862661696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731143) (lf 1116998268757737530) (lf 7449731143) (lf 7449731143)) (node (lf 17114783927) (lf 1130512369261789222) (lf 17114783927) (lf 17114783927))) (node (node (lf 83572078723204) (lf 9060286516) (lf 7453367399271520305184) (lf 83572078723204)) (node (lf 11745452199) (lf 119852807651368) (lf 11745452199) (lf 11745452199)) (node (lf 51133398278219) (lf 1144026463994724428) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260685) (lf 5460866824533992112136) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 9150404810258172526636) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843421) (lf 134699302109192) (lf 1843421) (lf 1843421)) (node (lf 3440955) (lf 7453232278088559411208) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 14630469672) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 139646433034292) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176132714901618730) (lf 138002265882646) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391851) (lf 828755799320117260) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 14227767307) (lf 999890383049900054) (lf 1204363)) (node (lf 10847144912192706764806) (lf 136353133035596) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107603027) (lf 123152416636986) (lf 6107603027) (lf 6107603027)) (node (lf 2089211) (lf 16443179056) (lf 2089211) (lf 2089211))) (node (node (lf 112711552835717) (lf 125351036928011) (lf 909828290805055524) (lf 112711552835717)) (node (lf 3959873587) (lf 139646432919592) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 1117012562409242714) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 5903624711100845686792) (lf 3326231) (lf 3326231))) (node (node (lf 83572884127876) (lf 83569997676568) (lf 83572884127876) (lf 83572884127876)) (node (lf 11732696719070832541726) (lf 8412634126500250615852) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15504007331) (lf 138001058463756) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 101164197462024) (lf 3195205) (lf 3195205))) (node (node (lf 35736342700049) (lf 126455380754476) (lf 35736342700049) (lf 35736342700049)) (node (lf 1026937276964839556) (lf 1144034160575987764) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1007735) (lf 1130514567479771162) (lf 1007735) (lf 1007735)) (node (lf 3375481) (lf 81371242610708) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 15436177510) (lf 891820483057057814) (lf 4630683653)) (node (lf 1333091880732491784) (lf 126458870415456) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 51132995624981) (lf 9371972915721065496640) (lf 51132995624981) (lf 51132995624981)) (node (lf 14093884496544902398014) (lf 134703463465030) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433745) (lf 1008918476045942860) (lf 909818391576526886) (lf 1433745)) (node (lf 65425170161687) (lf 1035944469373550632) (lf 65425170161687) (lf 65425170161687)) (node (lf 1008927827197329612) (lf 138000118751274) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326247) (lf 101164196741128) (lf 3326247) (lf 3326247))) (node (node (lf 18143619768329) (lf 954846689523990552) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028272) (lf 9371981911925203976236) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 1103473178103300116) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 828743704692031500) (lf 3457357) (lf 3457357))) (node (node (lf 8265006124671624741008) (lf 17046683700) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1663051) (lf 1035927976698921014) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130512368859136032) (lf 2056439) (lf 2056439)) (node (lf 3359103) (lf 828753600833699860) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 119855827861544) (lf 747685502295261216) (lf 319495)) (node (lf 24741897609229) (lf 94561892663336) (lf 24741897609229) (lf 24741897609229)) (node (lf 2023623) (lf 139646433312840) (lf 2023623) (lf 2023623)) (node (lf 3326211) (lf 1103503967650562116) (lf 3326211) (lf 3326211))) (node (node (lf 2214731785) (lf 139646433312779) (lf 108864000081990) (lf 2214731785)) (node (lf 1107989974287311014) (lf 139646433312808) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070927) (lf 1130493675550572552) (lf 14967070927) (lf 14967070927)) (node (lf 3260721) (lf 7305631303900850290696) (lf 3260721) (lf 3260721))) (node (node (lf 50031738740763) (lf 9150593950447406153752) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 136347495383092) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 137999715434518) (lf 1892581) (lf 1892581)) (node (lf 3408225) (lf 999876089398607884) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 14227767354) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 8265123229802647207990) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 1103490771363348516) (lf 2040053) (lf 2040053)) (node (lf 981868290710913048) (lf 891813891221798932) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 286739) (lf 475143) (lf 891800691847462934) (lf 286739)) (node (lf 94569074278532) (lf 15033172040) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695943) (lf 954875276826345530) (lf 1695943) (lf 1695943)) (node (lf 2039929) (lf 1130525563401519142) (lf 2039929) (lf 2039929))) (node (node (lf 221195) (lf 139646432870411) (lf 6272640672762163413028) (lf 221195)) (node (lf 35737416605737) (lf 100059450884136) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909905947) (lf 1026937270387376212) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 6051162634893771505672) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 83567715876888) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 981879282807029804) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 134699569823756) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 7453250292487068925960) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 16643981352) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1026932871938015284) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315693645) (lf 16845226006) (lf 7315693645) (lf 7315693645)) (node (lf 3244397) (lf 855785093665898508) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1597587) (lf 14630469643) (lf 12348424214) (lf 1597587)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470404363979179180050) (lf 126450951569466) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1711434936395595868) (lf 138001863180336) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 918828891648401546) (lf 139647305891898) (lf 882796790993518630) (lf 918828891648401546)) (node (lf 100067571941522) (lf 105560230330408) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869909) (lf 1035951066711900256) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 828743704423596040) (lf 3195163) (lf 3195163))) (node (node (lf 116558232961156) (lf 819738702179123224) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117039) (lf 8486457131592242069548) (lf 140200686117039) (lf 140200686117039)) (node (lf 55531981545509) (lf 1130512367516958732) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260743) (lf 7305793433487435923464) (lf 3260743) (lf 3260743))) (node (node (lf 10625612834976808763408) (lf 12214255668) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56630151028807) (lf 1117018059967332404) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007715) (lf 1103473178908606496) (lf 1007715) (lf 1007715)) (node (lf 3473785) (lf 720657307461222420) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 16644104312) (lf 6125039693076896153626) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 126459138850916) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12544308434414017740820) (lf 9372062987713613070400) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204511772862) (lf 16443179118) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1695883) (lf 1026937272333533268) (lf 107764488110128) (lf 1695883)) (node (lf 11437512780695877238806) (lf 1035947767908483112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701903) (lf 138002266234954) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 999873890375352328) (lf 3195179) (lf 3195179))) (node (node (lf 1261025489527668744) (lf 1116976278525247512) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115691421857) (lf 100059450884148) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 134702523645972) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 7453151215494289850380) (lf 3391829) (lf 3391829))) (node (node (lf 2885984291) (lf 112162400469046) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 8043645207327418089526) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 134700912721952) (lf 2056419) (lf 2056419)) (node (lf 3506559) (lf 8191102047635353419796) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1630343) (lf 136348502523944) (lf 828755800662294560) (lf 1630343)) (node (lf 11068532859376786292772) (lf 954857684640038952) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1843413) (lf 954875278302806092) (lf 1843413) (lf 1843413)) (node (lf 3514795) (lf 1103492972668338246) (lf 3514795) (lf 3514795))) (node (node (lf 10805715085) (lf 10200973336) (lf 10805715085) (lf 10805715085)) (node (lf 136901614297241) (lf 94562832252972) (lf 136901614297241) (lf 136901614297241)) (node (lf 17114587343) (lf 134699301601288) (lf 17114587343) (lf 17114587343)) (node (lf 3424565) (lf 6125057697579801018376) (lf 3424565) (lf 3424565))) (node (node (lf 10404369013426501148682) (lf 9371972893730832941080) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161600707) (lf 954868679756480564) (lf 14161600707) (lf 14161600707)) (node (lf 16644882660) (lf 138000118136854) (lf 16644882660) (lf 16644882660)) (node (lf 3539297) (lf 720652909414711308) (lf 3539297) (lf 3539297))) (node (node (lf 15235113123) (lf 15435874362) (lf 15235113123) (lf 15235113123)) (node (lf 14832738507) (lf 9371954895824997842998) (lf 14832738507) (lf 14832738507)) (node (lf 8523817079) (lf 1103475378334548006) (lf 8523817079) (lf 8523817079)) (node (lf 83569997447175) (lf 7305793440084505690132) (lf 83569997447175) (lf 83569997447175))))) (node (node (node (node (lf 1106053) (lf 12885426187) (lf 90163174998038) (lf 1106053)) (node (lf 1026915284114751620) (lf 16643981384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 1117004865827602490) (lf 14966972615) (lf 14966972615)) (node (lf 25233924212) (lf 138000118186026) (lf 25233924212) (lf 25233924212))) (node (node (lf 1269899) (lf 100062672109579) (lf 765702099828031524) (lf 1269899)) (node (lf 1369121227708629008) (lf 105557411708968) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 104576584825608357357961242) (lf 8486511200076538052698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 828739306377019400) (lf 3178773) (lf 3178773))) (node (node (lf 46732801155093) (lf 1143997876691861528) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956091) (lf 1144008871808286764) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 1103472078054785036) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 891787497708060680) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 11543199788) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 981901273039798324) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 1130496975293464602) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 7305793435686459179020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 15033524320) (lf 7382368278) (lf 872488965)) (node (lf 1035927981531652230) (lf 139652204838996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916691) (lf 1144050653250650170) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 138002265882672) (lf 2007229) (lf 2007229))) (node (node (lf 647185) (lf 105560230330379) (lf 891813892429758502) (lf 647185)) (node (lf 11363716796102272647188) (lf 7114129448) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241820749) (lf 1117018059967381604) (lf 6241820749) (lf 6241820749)) (node (lf 3211553) (lf 8191020976244990836744) (lf 3211553) (lf 3211553))) (node (node (lf 84022336846697872777953286) (lf 83569997725720) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864796144030826654) (lf 8486484153190006341676) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13134604253569890156580) (lf 137998105427980) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490121) (lf 909801898902110216) (lf 3490121) (lf 3490121))) (node (node (lf 106113677910169) (lf 13690830900) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736546106338197510) (lf 139646433312820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811059) (lf 137999447097376) (lf 811059) (lf 811059)) (node (lf 3219847) (lf 7453205263087864905748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 17046790270) (lf 828753601236353050) (lf 13221601413)) (node (lf 783720904639398026) (lf 15435907174) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832804037) (lf 1026937269984591944) (lf 14832804037) (lf 14832804037)) (node (lf 3195139) (lf 1130512370872401982) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 1144034160575987719) (lf 909834881834975280) (lf 1433759)) (node (lf 105015777091751) (lf 1026943867054456872) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357932668928030) (lf 1130484879457419272) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326251) (lf 7453178234893030866952) (lf 3326251) (lf 3326251))) (node (node (lf 10268876937) (lf 918817893981454360) (lf 10268876937) (lf 10268876937)) (node (lf 106115624272032) (lf 1116992771199516724) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012120989734) (lf 1130512368053829652) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539285) (lf 738667307118805004) (lf 3539285) (lf 3539285))) (node (node (lf 3422871587) (lf 125356540198966) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 864791191127326774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1103475378200330276) (lf 1859763) (lf 1859763)) (node (lf 9060024331) (lf 7231889370199221420052) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 40134926016521) (lf 918828891312324652) (lf 891800691847594016) (lf 40134926016521)) (node (lf 95119232770189) (lf 1035922479140667432) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843353) (lf 9150566957436944203852) (lf 1843353) (lf 1843353)) (node (lf 3211529) (lf 134703462858822) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 10201137176) (lf 1319057) (lf 1319057)) (node (lf 1116998273120780440) (lf 1035922479140732972) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332690051105) (lf 1130507969201946632) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359031) (lf 7231862342004387381256) (lf 3359031) (lf 3359031))) (node (node (lf 119857170497674) (lf 11543085096) (lf 119857170497674) (lf 119857170497674)) (node (lf 8338874188302428700867) (lf 1035933474257109044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930564976683) (lf 16443179030) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457381) (lf 6125057699778824273932) (lf 3457381) (lf 3457381))) (node (node (lf 55528894275619) (lf 112163071557696) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931085) (lf 1116992771199942710) (lf 13758931085) (lf 13758931085)) (node (lf 8523800631) (lf 101166210785318) (lf 8523800631) (lf 8523800631)) (node (lf 1116976279532273688) (lf 7453376399873705295892) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 286725) (lf 11543085067) (lf 720660604922314774) (lf 286725)) (node (lf 29140078338053) (lf 126456722931776) (lf 29140078338053) (lf 29140078338053)) (node (lf 6375989323) (lf 1026926274868150330) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 1103489671985922086) (lf 16712130743) (lf 16712130743))) (node (node (lf 684626317392527492) (lf 1116987274916986924) (lf 999900283084193824) (lf 684626317392527492)) (node (lf 103365704237196) (lf 3892740136) (lf 103365704237196) (lf 103365704237196)) (node (lf 136354475966616) (lf 9371972922318135263308) (lf 136354475966616) (lf 136354475966616)) (node (lf 3178765) (lf 138002266177610) (lf 3178765) (lf 3178765))) (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (node (lf 34638576115739) (lf 8043600165833586163756) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843423) (lf 1130514566271811592) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 828753600028393480) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 589864) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 119852807815220) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261609002) (lf 134703462531094) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424615) (lf 7231871351402665394188) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 13691347020) (lf 101166210138134) (lf 1204359)) (node (lf 56628540137507) (lf 125358016593996) (lf 56628540137507) (lf 56628540137507)) (node (lf 1843345) (lf 119853881704506) (lf 1843345) (lf 1843345)) (node (lf 1007723) (lf 1130514568553513002) (lf 1007723) (lf 1007723))) (node (node (lf 9887797105876965343236) (lf 105562444922938) (lf 855785095276511268) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 126450682773544) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 1035947768177016922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 630578722004631560) (lf 3227927) (lf 3227927))) (node (node (lf 10182981059645284720644) (lf 954846689523826712) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11732417495893935570974) (lf 1144008871808401452) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 891813890416492552) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749209) (lf 119858310889516) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026932878448541828) (lf 1008926169741606964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1648386740300103758) (lf 1130511268944838682) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3391859) (lf 891794094777614356) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 15435874311) (lf 122058139484182) (lf 2483134469)) (node (lf 26940786647049) (lf 136354072559706) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569875) (lf 8412724209487914467392) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 16845226032) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 136348502523976) (lf 7453367402570055188518) (lf 1187979)) (node (lf 30239992635415) (lf 1117004865827602472) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 137999447662624) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 747672307484508168) (lf 3227943) (lf 3227943))) (node (node (lf 1253401) (lf 864774698452910104) (lf 1253401) (lf 1253401)) (node (lf 1144019320927797406) (lf 9150611975841031946284) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 125909316706469) (lf 1130491477332590612) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 6124985642184786214924) (lf 3293515) (lf 3293515))) (node (node (lf 1008894837821472912) (lf 15435874356) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 180324806475844) (lf 981884780365168694) (lf 180324806475844) (lf 180324806475844)) (node (lf 2007267) (lf 1103489671583268896) (lf 2007267) (lf 2007267)) (node (lf 3473789) (lf 8191093040436098662420) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1105927) (lf 9328607272) (lf 828752502127362080) (lf 1105927)) (node (lf 26941055131685) (lf 139654620758136) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728711) (lf 1035951066443415624) (lf 1728711) (lf 1728711)) (node (lf 3285391) (lf 1103490773510832196) (lf 3285391) (lf 3285391))) (node (node (lf 1140957193) (lf 1144039658134208523) (lf 891820490707484740) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1144039658134208552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 1103469878763061256) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 828750301493461000) (lf 3178801) (lf 3178801))) (node (node (lf 12416393353) (lf 9150566928849641881624) (lf 12416393353) (lf 12416393353)) (node (lf 5570601027) (lf 125351036928052) (lf 5570601027) (lf 5570601027)) (node (lf 127008828350631) (lf 134700912082966) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 882782497342144524) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 12885426234) (lf 11476967587) (lf 11476967587)) (node (lf 981896882577490058) (lf 9150503894947532996662) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958565) (lf 138001058660388) (lf 958565) (lf 958565)) (node (lf 10201686040) (lf 81371242823700) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 155659) (lf 425995) (lf 87964151709718) (lf 155659)) (node (lf 88255274414891845003001860) (lf 13690830920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7449862223) (lf 1144019866924613690) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 1103492970520854566) (lf 2023655) (lf 2023655))) (node (node (lf 83572548509830) (lf 123154362794036) (lf 8191237162221244547104) (lf 83572548509830)) (node (lf 12819226795) (lf 123151745187880) (lf 12819226795) (lf 12819226795)) (node (lf 51133398278171) (lf 9372062994310682837068) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293453) (lf 630578716099051528) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 9371765739143089799212) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304993) (lf 137997836992520) (lf 15101304993) (lf 15101304993)) (node (lf 3473723) (lf 765686706665242632) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 15033172008) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 954875276826345524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742821) (lf 134705073340438) (lf 7315742821) (lf 7315742821)) (node (lf 3441003) (lf 101164465389580) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 14228217940) (lf 93461709930518) (lf 1335435)) (node (lf 10847144912192639614982) (lf 139651667968076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5704933443) (lf 1144037459110920250) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 16845832240) (lf 2056411) (lf 2056411))) (node (node (lf 774698310208405636) (lf 7114014731) (lf 101166076510244) (lf 774698310208405636)) (node (lf 3959840787) (lf 954868679756480552) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956382669815962) (lf 1144034160576118874) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424537) (lf 6051198663690790535176) (lf 3424537) (lf 3424537))) (node (node (lf 954846693886673028) (lf 1143997876691959832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691372719) (lf 918828889097732140) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 1130507969470382092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 7231979435594699227144) (lf 3162439) (lf 3162439))) (node (node (lf 53328528744465) (lf 11543593004) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 1026943867054456884) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 1130525562596212762) (lf 974947) (lf 974947)) (node (lf 3408249) (lf 693635709696950292) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 868363) (lf 909834881834975254) (lf 4630814725)) (node (lf 1400875) (lf 15033253984) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 9371981922920320254016) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544365527102) (lf 138002266783818) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695889) (lf 1026932874287022156) (lf 101166478655530) (lf 1695889)) (node (lf 11437260579116744491030) (lf 1117009263874179112) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 16845283376) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 882780298318888968) (lf 3457321) (lf 3457321))) (node (node (lf 18143619751945) (lf 981868287690866712) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 1116987273641803820) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365607) (lf 1130494775867523092) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490125) (lf 7010429357724455305228) (lf 3490125) (lf 3490125))) (node (node (lf 1008911880453030032) (lf 12214288438) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 58829979623499) (lf 100062672142390) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 1130514567882424352) (lf 2023651) (lf 2023651)) (node (lf 3383707) (lf 7231871355800711905300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 123154362794024) (lf 828753601639006240) (lf 581639)) (node (lf 26941055082509) (lf 864785690750451752) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967005383) (lf 1144050653250650184) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 1130525565414785092) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 1144050654123114616) (lf 999910180299456586) (lf 3288473609)) (node (lf 1107989974220161190) (lf 819749693805723692) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587355) (lf 1103473177297993736) (lf 17114587355) (lf 17114587355)) (node (lf 3309873) (lf 7453205256490795139080) (lf 3309873) (lf 3309873))) (node (node (lf 50031738707987) (lf 9371954879332323426328) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 139646432919604) (lf 14161584323) (lf 14161584323)) (node (lf 16711999717) (lf 134701314785302) (lf 16711999717) (lf 16711999717)) (node (lf 3440993) (lf 76973196099596) (lf 3440993) (lf 3440993))) (node (node (lf 12013854883) (lf 14630469690) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285601153092) (lf 981884781439172662) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007269) (lf 1130514568150859812) (lf 2007269) (lf 2007269)) (node (lf 1008889888475185176) (lf 909828289731313684) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 548883) (lf 475147) (lf 999887084514967574) (lf 548883)) (node (lf 125355869642914) (lf 15301640264) (lf 125355869642914) (lf 125355869642914)) (node (lf 1827023) (lf 981896874993221690) (lf 1827023) (lf 1827023)) (node (lf 206716307161204) (lf 134701315375142) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 352267) (lf 864791188308672523) (lf 828753601907441700) (lf 352267)) (node (lf 26941055115281) (lf 1026920777309929512) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232909840411) (lf 9150611997831264501844) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 6124949611188743929864) (lf 3260687) (lf 3260687))) (node (node (lf 945853788618653843) (lf 954846689523728408) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12886450348) (lf 1026915279751823404) (lf 12886450348) (lf 12886450348)) (node (lf 6913040483) (lf 137998104707084) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 101164196954120) (lf 3244351) (lf 3244351))) (node (node (lf 10805829787) (lf 17046683688) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 112157300195380) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693613) (lf 1130491477735243802) (lf 7315693613) (lf 7315693613)) (node (lf 3342701) (lf 882806691430170636) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1597603) (lf 14630871130) (lf 107756703318038) (lf 1597603)) (node (lf 819750800901554310) (lf 126458065109076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1745107) (lf 1144040757645852730) (lf 1745107) (lf 1745107)) (node (lf 2056413) (lf 134703462531120) (lf 2056413) (lf 2056413))) (node (node (lf 918828891447050372) (lf 105562176553024) (lf 891803990382477350) (lf 918828891447050372)) (node (lf 29140480991253) (lf 112155286896680) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 9150621011627589025888) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 7231790284410349322248) (lf 3244315) (lf 3244315))) (node (node (lf 116558434312324) (lf 9371765728147973521432) (lf 116558434312324) (lf 116558434312324)) (node (lf 140200686117023) (lf 954857686116761644) (lf 140200686117023) (lf 140200686117023)) (node (lf 59930162274341) (lf 1130514566540247052) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293511) (lf 7453367386077380771848) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164884619280) (lf 475188) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027628456416746422278) (lf 126450951569460) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1007699) (lf 1130494776672829472) (lf 1007699) (lf 1007699)) (node (lf 3506553) (lf 828750302298767380) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221568645) (lf 16643981323) (lf 828750302701420570) (lf 13221568645)) (node (lf 10994736881380184383498) (lf 15301689444) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 102762974726246480931749908) (lf 1035940071326974024) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1148555360443547838) (lf 16845832302) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1302663) (lf 1035944471856726100) (lf 108863999754288) (lf 1302663)) (node (lf 11437512784544503480342) (lf 119853881704488) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451407) (lf 138003608412254) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 74774172844040) (lf 3244331) (lf 3244331))) (node (node (lf 101715631349909) (lf 1143997876692123672) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691389089) (lf 1008906378532012084) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219142) (lf 138001058529300) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 8191020978444014092300) (lf 3424597) (lf 3424597))) (node (node (lf 3422855203) (lf 116560447045686) (lf 3422855203) (lf 3422855203)) (node (lf 99739700883462732043010058) (lf 8265006136212335362102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 137999447605280) (lf 2056403) (lf 2056403)) (node (lf 3539327) (lf 747678909386244116) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122313) (lf 136348770959400) (lf 7305676353091263610912) (lf 1122313)) (node (lf 11068532857727317475340) (lf 981879282806915112) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 2040021) (lf 9150539935839179931724) (lf 2040021) (lf 2040021)) (node (lf 3547567) (lf 1130514570432561222) (lf 3547567) (lf 3547567))) (node (node (lf 1187981) (lf 100065759117336) (lf 1187981) (lf 1187981)) (node (lf 136902151184537) (lf 918828887084269612) (lf 136902151184537) (lf 136902151184537)) (node (lf 17114587295) (lf 137997836484616) (lf 17114587295) (lf 17114587295)) (node (lf 3473717) (lf 6272631650169745866760) (lf 3473717) (lf 3473717))) (node (node (lf 85232590957989897410068490) (lf 1035911484293300248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 981890277923356724) (lf 15235342531) (lf 15235342531)) (node (lf 61030211084363) (lf 16442064918) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162467) (lf 828750301761896460) (lf 3162467) (lf 3162467))) (node (node (lf 1351717) (lf 868410) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 1026920777712959542) (lf 13758980237) (lf 13758980237)) (node (lf 8121147495) (lf 1130496976098770982) (lf 8121147495) (lf 8121147495)) (node (lf 83571944275992) (lf 7453367392674450538516) (lf 83571944275992) (lf 83571944275992))))) (node (node (node (node (lf 1138821) (lf 12886040640) (lf 101166075904022) (lf 1138821)) (node (lf 125355869642884) (lf 17046683720) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695949) (lf 1008922871206674490) (lf 1695949) (lf 1695949)) (node (lf 2040055) (lf 138001058709546) (lf 2040055) (lf 2040055))) (node (node (lf 1400971) (lf 100064887128118) (lf 828755800930730020) (lf 1400971)) (node (lf 1369129474381414416) (lf 112155286781992) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 104576584816600607743361050) (lf 9150593986731289870426) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 7231754255613330292744) (lf 3195157) (lf 3195157))) (node (node (lf 46732801122309) (lf 774702702281457688) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823350956087) (lf 8412580083304722071596) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 1130493675819008012) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 909801896485978120) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 105564659515436) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 1008922871206674484) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833871) (lf 137999044444186) (lf 61030076833871) (lf 61030076833871)) (node (lf 3309935) (lf 747678904554274836) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409359877) (lf 15301640199) (lf 104465953177622) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 123159932829786) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1794259) (lf 8412634137495366893632) (lf 1794259) (lf 1794259)) (node (lf 1810621) (lf 134705073340464) (lf 1810621) (lf 1810621))) (node (node (lf 253963) (lf 1116998270033264704) (lf 909828290939273254) (lf 253963)) (node (lf 1387172460461588500) (lf 954875276826345512) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12839366271999406669900) (lf 1144039658134257764) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3244321) (lf 666607519023661064) (lf 3244321) (lf 3244321))) (node (node (lf 10256524826167014998022) (lf 1143997876692008984) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1144019871287656622) (lf 981879283881033772) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 107598678076771388835266596) (lf 134700106694676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 666609712141336588) (lf 3162443) (lf 3162443))) (node (node (lf 123705863954585) (lf 14227767348) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777987) (lf 864791188308705334) (lf 15503777987) (lf 15503777987)) (node (lf 679987) (lf 134702523744288) (lf 679987) (lf 679987)) (node (lf 3375485) (lf 8191075026037589147668) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074183301) (lf 94560953106439) (lf 909828290133966874) (lf 11074183301)) (node (lf 95669055742090) (lf 136354877866086) (lf 95669055742090) (lf 95669055742090)) (node (lf 14832803989) (lf 1117009263874179144) (lf 14832803989) (lf 14832803989)) (node (lf 3219847) (lf 1130514569895690302) (lf 3219847) (lf 3219847))) (node (node (lf 1695903) (lf 1035951068658057312) (lf 999906875724562480) (lf 1695903)) (node (lf 135802505339063) (lf 123152416636968) (lf 135802505339063) (lf 135802505339063)) (node (lf 12913288357382577569822) (lf 134699301388296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391789) (lf 6051252706886319079432) (lf 3391789) (lf 3391789))) (node (node (lf 12416393365) (lf 9150503878454858579992) (lf 12416393365) (lf 12416393365)) (node (lf 106115490054304) (lf 4832313396) (lf 106115490054304) (lf 106115490054304)) (node (lf 15504007367) (lf 1130514567077117972) (lf 15504007367) (lf 15504007367)) (node (lf 3391835) (lf 747674506507763724) (lf 3391835) (lf 3391835))) (node (node (lf 6644097059) (lf 126456051843126) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 9150449851752004452406) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 1130496975964553252) (lf 1728691) (lf 1728691)) (node (lf 112159246352395) (lf 101165002260500) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 40134926082057) (lf 954857688331354156) (lf 855785095008075808) (lf 40134926082057)) (node (lf 103915460059277) (lf 94565113888808) (lf 103915460059277) (lf 103915460059277)) (node (lf 2039961) (lf 8412724216084984234060) (lf 2039961) (lf 2039961)) (node (lf 3227913) (lf 138001997742150) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 136351858475160) (lf 94565113954348) (lf 136351858475160) (lf 136351858475160)) (node (lf 193520556818524) (lf 1103489669972656136) (lf 193520556818524) (lf 193520556818524)) (node (lf 3408183) (lf 7305649318299359805448) (lf 3408183) (lf 3408183))) (node (node (lf 981871590588432522) (lf 426024) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 105560230330420) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 16845832214) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506533) (lf 738667307924226060) (lf 3506533) (lf 3506533))) (node (node (lf 29140078370853) (lf 116561118134336) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738445) (lf 1144014369366818870) (lf 14832738445) (lf 14832738445)) (node (lf 7986798647) (lf 134702523793446) (lf 7986798647) (lf 7986798647)) (node (lf 1143997877296545816) (lf 8191246162823429537812) (lf 1143997877296545816) (lf 1143997877296545816)))))) (node (node (node (node (node (lf 548869) (lf 11543863340) (lf 882790193923571734) (lf 548869)) (node (lf 55528894341157) (lf 12885770304) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1035933474257109050) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 1130511269750145062) (lf 17114783975) (lf 17114783975))) (node (node (lf 684626317392527492) (lf 1144008872412823596) (lf 101165808074784) (lf 684626317392527492)) (node (lf 846771849111306380) (lf 105557411659816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1794139) (lf 9371981929517390020684) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 134705073471582) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 8412535047308448284716) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 1103503963624030216) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 7231871349203642138632) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 13690830888) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 125351037042740) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261412394) (lf 138001997414422) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457383) (lf 7305658327697637818380) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 14227767303) (lf 882796790993436694) (lf 1335431)) (node (lf 10846928731713944436742) (lf 126457528238156) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 123159128408208) (lf 1144034160575987770) (lf 123159128408208) (lf 123159128408208)) (node (lf 1007707) (lf 1130525563669954602) (lf 1007707) (lf 1007707))) (node (node (lf 81000834017446539126980612) (lf 112159246352442) (lf 882806693040783396) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 7114014760) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029675162) (lf 9150621008329054142554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 666607513118081032) (lf 3277079) (lf 3277079))) (node (node (lf 117108257235091) (lf 1026904284635496472) (lf 117108257235091) (lf 117108257235091)) (node (lf 11732696719620923932702) (lf 7822338316140471222316) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15369789603) (lf 134699570036748) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 909828288926007304) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793625) (lf 123156845821996) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026937276495052932) (lf 1026940568519524404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1648386740300070990) (lf 1130512368456482842) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3162487) (lf 909808493555531796) (lf 3162487) (lf 3162487)))) (node (node (node (lf 4630618117) (lf 15436144742) (lf 12348932118) (lf 4630618117)) (node (lf 1333091880732508196) (lf 139652607492186) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 138001461477438) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187975) (lf 954875280248963148) (lf 8191237165519779430438) (lf 1187975)) (node (lf 34638307581975) (lf 1008922871206674472) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 137999716098084) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 765686706262425608) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768341) (lf 9371810764144247308312) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 9371972904725949218860) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1103472078591655956) (lf 15369543845) (lf 15369543845)) (node (lf 3342667) (lf 6272559594774731063308) (lf 3342667) (lf 3342667))) (node (node (lf 1008911880453079192) (lf 868404) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 180324806475784) (lf 1008906378532044854) (lf 180324806475784) (lf 180324806475784)) (node (lf 2007251) (lf 1130511269347491872) (lf 2007251) (lf 2007251)) (node (lf 3506557) (lf 6272640663966070390804) (lf 3506557) (lf 3506557)))) (node (node (node (lf 73735) (lf 116557292929064) (lf 7231862355198526914592) (lf 73735)) (node (lf 26941055131661) (lf 94561490010152) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827015) (lf 1117018059967332424) (lf 1827015) (lf 1827015)) (node (lf 3293443) (lf 1103492972534120516) (lf 3293443) (lf 3293443))) (node (node (lf 2214731789) (lf 136348502524010) (lf 107764488454212) (lf 2214731789)) (node (lf 1107989974287311026) (lf 126450951569448) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 140202833862863) (lf 1130491476527284232) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 7010483398720960593928) (lf 3211569) (lf 3211569))) (node (node (lf 828750302635262088) (lf 8486511163792654336024) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 5033746499) (lf 126450682773556) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 137999446966294) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 891789696731103244) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 589882) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 9371864823832450269238) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958549) (lf 1130507971080994852) (lf 958549) (lf 958549)) (node (lf 83565568262155) (lf 855785094202769428) (lf 83565568262155) (lf 83565568262155))))) (node (node (node (node (lf 286731) (lf 1138740) (lf 101165807435798) (lf 286731)) (node (lf 125905692565667) (lf 14227767368) (lf 125905692565667) (lf 125905692565667)) (node (lf 12322920488879339946054) (lf 119852807815226) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577781943) (lf 1130514568285077542) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 125351036878859) (lf 882793495277371424) (lf 1138699)) (node (lf 12819226791) (lf 136347495333928) (lf 12819226791) (lf 12819226791)) (node (lf 51133398212635) (lf 9371927890719907987540) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 5682227753418909384712) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 774702701744554008) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 864785690750566444) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101304993) (lf 1103463281961631756) (lf 15101304993) (lf 15101304993)) (node (lf 3506491) (lf 828755799051681800) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 15301640232) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 981896874993221684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742797) (lf 138003608223766) (lf 7315742797) (lf 7315742797)) (node (lf 3457387) (lf 882782497342357516) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 14630469639) (lf 101166478606358) (lf 1597579)) (node (lf 127005338427555) (lf 119860995244116) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107586627) (lf 125351439925306) (lf 6107586627) (lf 6107586627)) (node (lf 1007725) (lf 138001460478000) (lf 1007725) (lf 1007725))) (node (node (lf 918813498284261508) (lf 136348770959418) (lf 828755801064947750) (lf 918813498284261508)) (node (lf 12282388643) (lf 981890277923356712) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 1026943867457142880) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 6124985639985762959368) (lf 3490073) (lf 3490073))) (node (node (lf 116558434312338) (lf 819738698957897752) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691372703) (lf 9150503889449974857772) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 1103489670241091596) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7453340364479616499720) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293657) (lf 136350985551916) (lf 53330676293657) (lf 53330676293657)) (node (lf 43435608825923) (lf 123152416636980) (lf 43435608825923) (lf 43435608825923)) (node (lf 974931) (lf 137999044952090) (lf 974931) (lf 974931)) (node (lf 3424633) (lf 8191048004439824875540) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 1138794) (lf 999906875724562454) (lf 9463472261)) (node (lf 58827831877675) (lf 136354475212896) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308438262509879364) (lf 1116998268758081600) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310257855) (lf 134705074077790) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1302667) (lf 112159515033676) (lf 882806693443436586) (lf 1302667)) (node (lf 11437512784544503578662) (lf 1144030862041055272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034767) (lf 138001460928574) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522857) (lf 891787497707847688) (lf 3522857) (lf 3522857))) (node (node (lf 1261025489527685140) (lf 1008889885857742872) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926222913568) (lf 1144008871808679980) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780423) (lf 1130496974890811412) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359055) (lf 7231790286609372577804) (lf 3359055) (lf 3359055))) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (node (lf 50033081278531) (lf 1116992771199549494) (lf 50033081278531) (lf 50033081278531)) (node (lf 2023635) (lf 1103503965234642976) (lf 2023635) (lf 2023635)) (node (lf 3408255) (lf 7305658332095684329492) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122439) (lf 126450682626059) (lf 7231871362397781671968) (lf 1122439)) (node (lf 59926672416805) (lf 94562832187432) (lf 59926672416805) (lf 59926672416805)) (node (lf 16577716423) (lf 8265096220299510841420) (lf 16577716423) (lf 16577716423)) (node (lf 3449251) (lf 134703328641092) (lf 3449251) (lf 3449251))) (node (node (lf 3288604689) (lf 10200875032) (lf 7305793463174249873470) (lf 3288604689)) (node (lf 106115288719513) (lf 94561892728876) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967070879) (lf 1130494775062216712) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 8191075019440519381000) (lf 3375413) (lf 3375413))) (node (node (lf 10404224882845061103626) (lf 1026904285038542872) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235326147) (lf 105557948629044) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 137999849668630) (lf 2040039) (lf 2040039)) (node (lf 3490145) (lf 6051252709085342334988) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 15033172026) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285601103884) (lf 9371927874227233570870) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007253) (lf 1130525563267301412) (lf 2007253) (lf 2007253)) (node (lf 1026904286984699928) (lf 999900282278887444) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 548899) (lf 1138746) (lf 747687700647411734) (lf 548899)) (node (lf 1026915284114751620) (lf 15435874376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 1026932871938015290) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 137999850258470) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 614411) (lf 1026920777309929483) (lf 7231871364596804927524) (lf 614411)) (node (lf 35737416572945) (lf 1035927976698888232) (lf 35737416572945) (lf 35737416572945)) (node (lf 50033349713947) (lf 9371981933915436531796) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 6272523563778688778248) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 1026904284635398168) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 94565114003500) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 855758700152225800) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 11543150636) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 1117004865827602484) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315497005) (lf 1130493676758532122) (lf 7315497005) (lf 7315497005)) (node (lf 3162479) (lf 891813890684928012) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 108856349163542) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 14227947604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 136347495776314) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 138001997414448) (lf 2056381) (lf 2056381))) (node (node (lf 139271) (lf 954868683447631936) (lf 855785095410728998) (lf 139271)) (node (lf 1387172460461703204) (lf 116553870278696) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321749) (lf 1117015860944126048) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 7305577260705321746440) (lf 3277083) (lf 3277083))) (node (node (lf 30238247673875) (lf 864774695634288664) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200551833775) (lf 9371900847131911159852) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134604257418382426180) (lf 1103503963892465676) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342663) (lf 8191237149027105013768) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207516225552) (lf 12885426228) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217785703672605851654) (lf 1144040757645852724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007667) (lf 1130496975696117792) (lf 1007667) (lf 1007667)) (node (lf 3539321) (lf 7231844334202947633172) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 7231844337501482516506) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 136354743648356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12544308438262509764628) (lf 112157300195400) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3162371) (lf 1130511271360757822) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 1008926172627337306) (lf 111063023042608) (lf 1433735)) (node (lf 105015777091763) (lf 1117012562409111592) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451359) (lf 1130480481410842632) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260715) (lf 5903651732698609958920) (lf 3260715) (lf 3260715))) (node (node (lf 10805780629) (lf 7822338305145354944536) (lf 10805780629) (lf 10805780629)) (node (lf 106115624304824) (lf 1026920777309929524) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012121219110) (lf 1130507970007253012) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 666609718046916620) (lf 3473749) (lf 3473749))) (node (node (lf 6644080675) (lf 119858981978166) (lf 6644080675) (lf 6644080675)) (node (lf 99740291179273090748661770) (lf 8412580088802280210486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1103473179177041956) (lf 2056371) (lf 2056371)) (node (lf 83571943604235) (lf 765693303735009300) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 40134925950981) (lf 139646432772107) (lf 101165807566880) (lf 40134925950981)) (node (lf 11068532859376786243596) (lf 1008900880973791272) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1745049) (lf 8265123241897275113548) (lf 1745049) (lf 1745049)) (node (lf 3383707) (lf 1103503967784779846) (lf 3383707) (lf 3383707))) (node (node (lf 10805715081) (lf 10201022488) (lf 10805715081) (lf 10805715081)) (node (lf 105565532897432) (lf 1008900880973856812) (lf 105565532897432) (lf 105565532897432)) (node (lf 9371954918371161129118) (lf 134702523547656) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506485) (lf 738665108900970504) (lf 3506485) (lf 3506485))) (node (node (lf 86871821664394) (lf 1116976278525526040) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 1008911876090232884) (lf 14161633475) (lf 14161633475)) (node (lf 61030211084331) (lf 8254783510) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 7305631306099873546252) (lf 3391845) (lf 3391845))) (node (node (lf 29139809902627) (lf 16643981370) (lf 29139809902627) (lf 29139809902627)) (node (lf 112713566560397) (lf 9371972910223507357750) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 134701314867238) (lf 8121147447) (lf 8121147447)) (node (lf 83569997447179) (lf 8191237155624174780436) (lf 83569997447179) (lf 83569997447179))))) (node (node (node (node (lf 1204357) (lf 1105992) (lf 882795691481792534) (lf 1204357)) (node (lf 1368103) (lf 116561923440716) (lf 1368103) (lf 1368103)) (node (lf 1843407) (lf 116555346772026) (lf 1843407) (lf 1843407)) (node (lf 2039993) (lf 1130507971483648042) (lf 2039993) (lf 2039993))) (node (node (lf 1663115) (lf 1116992772475125814) (lf 101166076002340) (lf 1663115)) (node (lf 1369129474381381648) (lf 119852807700520) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 122610379350171) (lf 9371954915616207143002) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 7305541231908302716936) (lf 3227925) (lf 3227925))) (node (node (lf 10182836929063844724740) (lf 8264916047727113371672) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823350956063) (lf 864785693569187884) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913024035) (lf 1103473177566429196) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 74774173057032) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 11543314476) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1035944469373550644) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 138001058578458) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342703) (lf 765693303332192276) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 15301927012) (lf 107764488110102) (lf 2483101701)) (node (lf 26940786663461) (lf 125358956118106) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 9150503900445091135552) (lf 1728707) (lf 1728707)) (node (lf 137455329837244) (lf 138003608223792) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 647175) (lf 1144019866924613643) (lf 999900283486847014) (lf 647175)) (node (lf 1499191) (lf 981896874993221672) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 1144050653250650218) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 693629111150755848) (lf 3277089) (lf 3277089))) (node (node (lf 10256632912558071889926) (lf 864774696171208728) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1144019871287656606) (lf 8412724198492798189612) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13134604257418382180388) (lf 137998641578004) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195211) (lf 5682263784414951669772) (lf 3195211) (lf 3195211))) (node (node (lf 106113677861009) (lf 14630469684) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503843527) (lf 100060390441014) (lf 15503843527) (lf 15503843527)) (node (lf 111830139851395718072385586) (lf 101165808181280) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3391869) (lf 720657311621971988) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221666949) (lf 94560953106443) (lf 7305793443383040573466) (lf 13221666949)) (node (lf 94569476931722) (lf 139653412798566) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295802005) (lf 119853881704520) (lf 14295802005) (lf 14295802005)) (node (lf 3227907) (lf 1130525565012131902) (lf 3227907) (lf 3227907))) (node (node (lf 1695919) (lf 1117015861950873696) (lf 882809992917844030) (lf 1695919)) (node (lf 135802102669479) (lf 1117015860944044072) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321435) (lf 137997836271624) (lf 15101321435) (lf 15101321435)) (node (lf 3440941) (lf 6125039683181291503624) (lf 3440941) (lf 3440941))) (node (node (lf 101715631349897) (lf 9371864807339775852568) (lf 101715631349897) (lf 101715631349897)) (node (lf 1597507) (lf 112155286782004) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 134700107415572) (lf 15504007335) (lf 15504007335)) (node (lf 3440987) (lf 765688905285681164) (lf 3440987) (lf 3440987))) (node (node (lf 3422904355) (lf 12214681654) (lf 3422904355) (lf 3422904355)) (node (lf 8043708269824413548682) (lf 9371810780636921724982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056518695862450) (lf 134701180649508) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 10200743943) (lf 882786895388868628) (lf 10200743943) (lf 10200743943)))) (node (node (node (lf 79790579942186610048679940) (lf 94567060553772) (lf 882806692772347936) (lf 79790579942186610048679940)) (node (lf 103915460010125) (lf 1116987273641295912) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101239449) (lf 9150593979034708475980) (lf 15101239449) (lf 15101239449)) (node (lf 3260681) (lf 1103503968053215306) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780440) (lf 1116987273641361452) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1585320401457348640) (lf 1130511267736879112) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3424567) (lf 7453223270889304653832) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 12214255656) (lf 1302559) (lf 1302559)) (node (lf 46734143692867) (lf 1116998268757737524) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076801067) (lf 138001460477974) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539301) (lf 828752500785184780) (lf 3539301) (lf 3539301))) (node (node (lf 55528357437477) (lf 119859653066816) (lf 55528357437477) (lf 55528357437477)) (node (lf 990904631520952460) (lf 9372062982216054931510) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13798732086666477748278) (lf 101166210834470) (lf 13798732086666477748278) (lf 13798732086666477748278)) (node (lf 1105960) (lf 891794097462362132) (lf 1105960) (lf 1105960)))))))
set_option maxRecDepth 524288 in
private def p35529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3840cf8e88a31301ac31580c323461a4c1a38661067a1b1415f8226867f47c48f3817904c618ac13d80591c52391404a918901aa05fc0cf819b032e3a246c98daf1baa465c03480ef01861a4c33086c5067e385c8de91a3234a0d1c15f833ca37b090c6868085028a47128ced19d0d850876316862b2346465c10e433f80e20a3c0f1833f0469462672291cb1a1a46f48c48243067e385a8c4d1bf028a46ac6d791bd057e472c6868067239219643508d93231247ee0c4813aa39346fc0a291bd02f239148e58d0d01da019c8e48dd504c618ac2eb85cb0cf21b9403f8299007a0d1c6b0834102aa47e614782e8a37f47246ea91e7038647248df51bda392375431591bd0679472e8e48dd523e201648938e54a393472c06b91c91a1a47e40b28e54a39b1964350813ca393472c1478e171c8a18ac8e4833d068e47328e4d1f102f23914121827b1c52076415f91c91b2547e68f8805923ce02128fbc2992286089a8fac7b90d85472e0d191f102f2391413d8e2900b2479c31b862b068a0d041ae82ef239634348f9c06f010947c68f58178a3df1eec35951ed892a05c28f5c63723d30a14144809d051a478a8f3c1790c6e031406580f5050a479614491e383ca09828f0c7b90e591d0e06186b30ccb1eec348400b82e21acc35b865d0cca1a443a180c300160f520bcc1791ca9476e35b879b0e85474635c81b4a38b041c03491da910f18dc3158886a34f030c8cf86b882f3474433781791c8919be315819706aa0d020bcd1ad1c5219bc1328df104ce34ec02c80990c5a37548d391d51a1a02b4064919302f20afc16d8daf1b26385c08381d92389472e03380ef234e02548e5819f03363a246c98daf232e052c8efc10723bb030c8edc69323b319848ebc6a50279472e315834506820b6c1a38d931c2e052c8e551d580b2026407880aca3a7066c8c051d18cde46b471480cb01a2391413282671be234ec8e7c059015947368e5814b1b25472e12180ef234e06cc35f86650dd60a7a8e4c06b044e1b0c32c867901da469c8e2814b000601fa8e3c15901094716035814b048604ec11391c38d4e1e6c36351c1827601fc8dbc6a1233b1ee433c469d8f761a72337ce551c8a46744bd866f0c5608546f8823f1c2e46dc16d8344a36f25ec337828f1c2e391411f82151be1467631685d50b96067c0cd8e89233a46da8dfcdd5237b0d5472a51ad813a46b28ddc3f507c5462607e8107231144b604f912ca37319a436451b79d0a46d68a48470a367057c0278084a3631f3c3c5c7c10f1546be36480c30cd21a5a8d6c28d04b908768888e88842b0854010821ca35718b48d4c09b02f1469e0c18d92a34b076411351a38532468606186e5233f1ee4347519d9b5e18b48cdc4951349466602b80aca32f18b420484051cfa452474251958f0a37c28c9c62b169303240658344964b01c4147878583c608d2338c45f026119be337861f1ca919be338862b16a22d343108317164a343453f856b1692146c2fc91930f0a19bc3e88648a327464c2ab4b25910619dc31b862b164919c63158621062e464433885f50ad62d2a592c08b011205940b080c9110f032c3c0c35d068119de2e985c300a601542a44671862e18848c8862b164a2d3c44386150f561ecc33b86710f021ce42b58a811696146c2ab91931a1a174c2e183c901f20df404480530a91464e1218e44a32317cc324918fa1fa18528c6c023006a084a8c5c055222546268c08daea30f19248c2c7cb0cee1ef63de8632a30703dc04251818c5a45fe04d817ca1ff17cc87f433f85b6395219ec33f01b60cf2382c0dd068119d633a8704a2fb0c348bdc7070cee1eac30b5165a2ca1c1a0f7c1ed03de177a339c6730f6945e62fa8614a2ef17cc8b4515ba2b61c1a8bac7ad22e71f0437851718f5e19bc390834aa2df079c01b471d8cee1c728b6c5fb0c9545ae0d7834c8df71f3437d51698c46192a379c6f3069a19bc39051678f9645963e686eea2c70ae40f4c63303d21bca8b0c4c30c7d457e1518223059d1d563d88754a2bb18ac30086528d5f19cc357515b8f9a1eaa8acc66f0dfe0b428aad1550bbd455e3d886f2a2ab00c4019852c84b30a3412c51538516096a8a8c4fd229f1ebc3d8876ca29b17ec18e82cea297007c01983a284f3079413c8258a23b0dc488e5149813e105c1b883e6a28f04ac0188218a28b0a6c8a1c6c30f721b92389c7b90e254506315913f862618fa89ec0cd01ba071289dc0730c1a0f0289cc733226f1e6c353513580e6105c2b0c3c10aba15842ef513381a6036401b51318c661de40f4c7b10f85079e0f381e90bbd44be04f8d09225b10641f3512b8c3e44a60b18484a24f03dc037815f0109449607b806f02c2021a891c1570909073606380d50391071e0e680c9038d44860378088a23f18ac61c511d813e105c1ef511b8a1e18fa88ccd05092a3422885c09f06d6442a88bc413222b01cc1b483c0a22701bc07c8088a2230664284841509ed443e037910d81f2021a885c3f108220f7a884c63306961efc3e0871ea20f1f343de51058bc6185c29c91038f5a1dde3e08776a20309cc31986e10f421f1224dc4b1093543fe30b864921fb1eac87dc7cd0f9543e62f1861aa1ef178c87ac5f70c3110ee21c843b006d43ce31482ab06320c2a878c1eb051608f230ac5e30c29) (ReplayFast.packedGroup 6 0x36646fa819b244546ce07180ef01da36d4677806f2365497e05b8d6f24be01a40bc926b0c56030c34986610d4a49bc6da8355067a49c615f9214a4df49bc0a2814b028e33bc6a6808b80de0144045526fa4be49b6034813ca4d718b4203840b24d3383c8a48e0aa42b01a490a51b381da03a467791b31a41497e07e810724bd499e15b9165061949963e68706a4c703ec28881caa4c303b407491bb19ad497e8e98d98a4bb03741a24d338c5a027c8a483e307ea34ca92dc0ef01da339a92cc5e924af0adc8ba8616a4ab46b407180ef01da03a46db8cf11a4a01bc8d9519b833646aa343d19b0d0d494e0c181891b29466e8cd829a9a3b099468e5251807a01fa927c6f1056d493631585d70b96065c337924b85d20d12924ce0f0aa639d2923c7bb0d0d46868d0829aa48b18b46cc8dab0aa645246d351078b7e18cc88387a2a30b46143255243812e01ac34886930cba198435986c50452004c0b852418f761b4a90ed21d0d8948fe0359228a28b383c682922901da451291ec1810186029491dc68f0f721a1291cc0e904da0a6a908c099242146ee20891baa46f101c2058e748cdb1cdc061866d0d31001e36186c90cb219a433c8735000d48d634980c2a467030c34786930cb2198433c8731000f001c04152318f521cc2917c6ed053548b6035806d1c1548ae0e78260a453076411452258aa648928ddc0990c5a46ea913c6370c56175c2e582e906ba0cf2912c3670775488e8c0828d0062098290cc62d080e102c904ce3b229238da695c09504ce03a4004433fa29239e205bc0b723d646b40bc833f1a563872902c62d0c5610348888e269abb03f408391d31b3534ae0bc80b7067e0a3c03886370c5602546ae8d2b06ba0cf41a082bf019205fc0cf819b1afa37049049219028a051c04280511aa934ae6ae8179016e0cfc8f5828f0c56065c1a282bf240a34aa910c07f000604ea909c053224148169028d7c90bb18ac53e8a8110ba167c8d1520580e247f40c4810700d203a41338095240a03ec07084012429481604f88810b0239328fed1ab1b3d47260518299238f1a1c8cdc7bb0dcd35760bc80b7067e38b2555c05101091e0604f841101c10cfe8f591ad051e01c4316862b05b619bc19e9193068a08d41a380cf01ba05fc0cf819b004200d40e781e307ce1e0419f8d9d1a52378470d8e3f1c76125413589a4867f01a48998aab067e47f413282671a390cfe0348ded1b9a36ac740833f01de10348e391df028e3572555c62d1a4a37746cd8e251c4e09b48cd4781819e46b45558d72816f0a3c03880b703c6481405b828f02f218dc3158781242605fc0cf819b032e0d7419e82bf2391487e90f80c2a42f485c061521b8f521a928e4c099239244cc716921b00b201c40428145241335f46e08d9f00d2041c077813b2412487e352921d8f521a4a90dd1331afa486667c806901da37046cf92090296041c90bc695226e04ea909c28f0f0202dc0f1809900e2038411b85632425485606186930cc21a940a152138baa172c20a8470a407030c34b829d0ddb19a43765201a3ce36b40c88d62a3cf06240c68d8e800f001c1db40098c5a0a648d186e5001201a403686591ae6361c368914904a616046c55133812602546cd4d4983c6016410940b7851e02648e480710c6e18ac2eb85d50502480405b8341068a0d1c16d878101c246ac6a49199022a479c6be8e2d1b3e06248994afb8b362bea899c093080202642ea85d300d2468c0768cf9009e104420980b122660fec1bd51f19b3606246b951e79c5a479c6f25199813246628f3c2651c39472e3dc86a09a9318ac147834505b647c402791e6816f480431b828f01324724140807102f203240bf819f0336065c90180951a9202dc11a82db2396484602780ac9a9301c46f08d6b1b2e36c46f780ef081a477c0a28147029635246758057010902de0bc828f013247249009203012a065c0cd819f02fe032431b82810c5a02dc6dd8d9d1af238fc206920d19ea013c05883f51c76160424a8ad4a3bf01a48ef520f828a0212906c069007e03ac0a5920b80fe467e061919f0cf102de0bc828f01324724900920303a6065c0cd819f02fe037431b828100e20994902920b013218b405b80ef23fa46ec6e6520b812a0a6c37286590d1e48266be8e5100d210340615207851e01c4902c2db0469480e1478071046a0b6c70e52018c6e0a3c04c91c9050200848f880c9015947fe3cd86b6a38f091413291fd1c9a471c68251fd812a18b42038581167a094c369865d0d22030c0778d95092a37428f8c637051e02648e482810c560d1416d87810159479e6f291cb9c5a091467c4aab8062474c01a862d01ba067c1f38d791ad6358c6c58d8f04ca160424a8b3c8f0318dc31580c901e61e02552c62b049e2aac2cd8aa4a37b18ac53e8a810b3629ea19fc0951c7637b46e68e8104ca03bc20691a282f318dc0bc91f101320cfc8de828f050247260f58260a38b152c1dd51bd867e37c48f891e71c2e46f41208d0d00de013c04451bd867e37c470b81d100d605e413186370c5646f405c817f1c8a0a041468345068246fe15f834723ed450e8a18298a37b391419f8df11c2e07448f8809902f2098c31b8281051a098401891d31b5e024c8de918901de37543378e54a37b0a348f8809904c2009c8f38401232e)) (q (ReplayFast.packedGroup 6 0x134423d8cb697eb18ac1a3833d05ee391a44dc62d0c5625e44b184d108f225a2156c62b068e0cf47238da1013635fc31682ad12660bfc44d8e5f033a05f400f810b1aae051c0a48dc3224e33ea44dc62d17da18ac5fe84d108f22fc2156c62b17fa226c4c88347067a35fc6678621028a2fd45fd85f322f60c3418781df055a4aa439087b10f5e1862954c06906960d341498183254f094c09d921b0da945ee3158bfd0be60d1c19e8ccf22f52fd63158347067a2644667862116b20a9418687070f9a1bbc15b82030ae22fd2952c7b10f5d4a8e34b80c28ea71f043a952a18bd24a7e15282b8a533098470f5293868e4a64949911e969f36bc316862b223e19148888dac963f18ac58b8b4f06362c7a94ed29918114a6e03591a5044e48ac6cd52998c564a6418c832118a14a663158bfd06362f6a94bc71d06194a568ea871d86961c743835293863a2f32948c14b19c54a2e15282b6a50f39742038e62a4eb026c93a527983360d1293ac25f04ba00c406d9180a4e706548d552698136495e3169252a4ab026c316803d1aae494e085817aa3ab0aac190830ca37b03cc8cc519b8f9a1f2c8bb465d8cba25ea8a2c5e3054a45f2443cd9b0b0236aa32ec0b70cba380411f82431bca33e490980c901ee221a88cd11919c5135e0b584d71b5935760348e271aba06440a1465d8cba023a897c409080a49a2573c10b23a51986315866090bf17a442f42f58c560bd4179833c8cc30d1417783408cbb19740bf866100de2c348c0801f228a19743308b0d02fe4604019809b0c5a44bc0bc91ad15ce16048cd841107cd466e6e681831b152c360bf8b0d02be49ca8a2c15f230544be330865d02fe18b459e8a7d162e08fc0b5912f1b2e014c8938b0ca25f2c5c18b8621230200c400f8213198e2bf442fc2a524cd198632e80bd02fe01ac8d6862d0c56198459e8a7d162e2d3c121927702d6135c6788ce303b246041298031003e00cc07e810b0daa085c8978cdb0f52151c682865f19fe0d8c02580188cc319740bf8179043e01ac8d6862d0ba6172c3308ae70b022c348c08031003e084c93b885e961b494c6b181811acd2b9e6db81831ae5198632e8179235a19bc06880df0cc2466c8f84661843e01ac31685d30b961604330824310bf46f42a5885d8ad245248a2466182fe18b466f8d0503120f9c6718033230119760bc806b235a02c40a28ae710ba217c121865d02be055466f8cf119b602540ec80ff02761a9c3cd86d723aa094c93092788cbb217c121823f02f246b4586925519e21974330525582ca02c2928c13b020e03fc6a051d580d61a5436380c30b4208b2586c0e324b603bc9098db090bf02c45738179043e01ac31685d30b9646f453e885f0ad2167c8a491a124f24954077815f23a921760588ae702f2087c31685d30b9618ac15f833d068e0d5458691bd14fa217c42e856924aa03bc8a491d58b023732586c62b057e0cf41aa8347232646b411f824304422c345a88cf1242637728c4c2531a3b030c33286d296a302540359203053a167c37282530da31ee43684b0d81d2496c0778d1923aa36c2573c179062e18ac5408b1b047e2b9c586833d05560bd45a88b010bc617dc92b4ae78c562d3c58d862105e62d4458085e3054a0adc37c86ef0e4e1f343bf87b70e0e185c18585ad0bea15dc5a585390ad62d1a48dd2751a3a3492058c65901611f9e07880848cd3014c887465980de03e404640b195ce05e4047865901621976203840b244502c60bc808f15ce1964077806b0fce33c404a80c3221a1a4434b865d0cd21b4c39f879d123619841338cd7013202c2330c06b02f2025406186930cc21b14348865d0da6076431582530b02488c2a9822d057e480c1a3833c816349dc04a8059237634142c085a30a96154c681807301ea104c05883c107d20d7c1eb491b83b2025413191eb04a616048dd8d048fcf0274146825d04c2098c8f5827b0062073c93b91d32312024c671465981de090c32c809d051a097413091eb004e00c401a91d312364a3c04987e70296358a48dc62d0802101c20683e71d0203d40cf80e08cb3090c077806b0c564a2c9438401080e102c94692510cb219e49488d8b0296246c2cf8918a52318b48a48d331b0e00ec0a5807ea51b18b471291491c454a2e04a87e7029635ca943c24301de01ac31580c30d1e1a4c32c86610cf21b148868d73029601fc48d8919000a166c114510d80d6030c34986610d8a1a3c32c86e525152b9e047806b02f202dc31685d30b964434943925b19ce090c9468dcd229215a46e5840b0aa621bc573928f1b6e2a948d0528d80d6025c20380c30d1e1a4c32c86610dca1b149468db7251f0274146825d04c2098c0e79188a51b01ac945c62b234a0afc19e9289868e0a7a943c1970cde0d5406581c2a50b00ec052528380d6469411585531c454a063d486c4a4ff041c90a527d9ae6353c6788149027549ee07680e919ad49e607692550b02341293bc23f048633aa93ac26d04ce3772886d10d032e49ce1aa80f703854436037910d009e014c8f58d191b6209b411f897aa4df1af492fc7a90cf94946035862b0d1e1b0c06184070816488c12192290b3a168457552238c5a34148a48d02a36701ac1219250811f02dc04791b30c5a18ac6b7925f030606446da91111c25023e0478093012a) (q (ReplayFast.packedGroup 6 0xbcc5dc461b848e0ab42d4832300ea2e2417982ef132218846278c3706361c722e1c991040607f40fb8245055a16a4191807517120bbc2f4824700ce026c2eb85cb0be62d442e187ab0f5e0a9415a87cd0f62302461787cb0e420d3c1a580eb062e06141768caf0e0e49a46a745c3932217a4156832300ea16a45c4824716a21ebc3d887210f561f343e587b30f421ce43d687c10e121bc42f9820303fa07dc12281f505de0514033809b057e170c31685d70ba6172c31082b9022e186c07586cd06960c5c0c2831b05da30944568c2f0a920df460887071176030c34987a90d4a32bc6b980ff24f922ee26a864708160f12383c8ad0c5a309431082530da61eec348856b018630cc26a85a10c8d1b3631088bb18120c441868253030a1b4c3dd86bb0365186e15682bf0c42359c1a780ff117630241888bf5254d091e15685a9064601d45c482f305de26443158c3918a22eec65f85e9054a091c36682b7048a0d3c30d87248d9b0ab419180750b522e243158bbb05e632fc2f486f90c371c9c3db861a848f18844c882ad064601d42d48b890c5630e41778c5117761c742eb85cb1a2e0bb410f82a50bd20d2438382b70dea1e8436682468e0f18844c882ad064601d42d48b890c5630e41778c5117760bcc65f871d054a18dc0fa81fd163e35143e68707062245ee12682809a8b17a43d5861a8e3b0a9442f830d048a1c7268bc621062e0b6c42f8245048237e25c4c5d70b96059c57382e68b530c8c04d862d0b522e240a6814b24a634fa667d2531a8916a61918cc3033a066c2d483470c5625e46678d171afe363c3228d929a2f0c8c04d862d1a2e43d607e817a9a2f0ab415f889a999f18ac4bc8dc31ba219146ea4cc3a3560c8a5fac191031e45dc1868bed8f9e24ae3e087089137019c0758183036604ec3fbd21b0d79192e3cd86d68c3305346b345a9864626445fa8bed128a16a41a582450fee24aa2d4c93b0c5625e4310871f0e421c943e087b10e4e1c243d787d5061a16a42d8864b113618644bb4bf5971205340a592691a7d2e266b38149169f49a46a24323855a264431b8d9d199e2d3c6ca832319c6090c6cf8d9905b636841ac8d6302962fb2191cccf0646022c6a04b4f999e0c8c6a08b4f19c601bc0289182969f26446cf8323199e330c315861f169e2e244bc807d18d52d3e4c882ad1b3e2fd45a78da097132e244bb807d18d12e265a887ad0f821bc494f892b00fa2e22667c3231a8205746cf4bfb8df21c9c3db8b5097db18ac3f9468d8ece1a32191c3231b3e058c5f64bf585b62fea5f6cbed1b3e0ab419182ef0c4218ac4e38a0714c627d4152831b252d2fb66ca82ad0646367c17789910c42271c50389f50692217c6d0823f05b636623fcd2a50e411fde310862b12f224ec4a2831b10bd1fce4bc893b06362512191c3231b3e187c1804323855a26446cf832319c61fcc49587f71b2e01bc31b87f88fe70c8c671806f1b3e0ab44c886370fe61fdc6cb87f99b3a08fc6cc82db06b203dc04647f78646338c6cf811717ea2fb23f9c32319c6367c310893b0fe636643fb8d9710be0c5c5f647f7932208fc6ce47f38fee1fe43f9832319c6367c1568117057e264416d8d631b42063c92886a70f361b5c5f68d9703ee07f41298d9b195f07ac145826097db18dc5f6912706b10c8e1568d9f05e2045c661862b195e25e449d87f7125625dc19187c10f5a2d42191c2a500ce330c15682bf132218843788709056e0c3418881f703fa0c8c12986d50f52358c3529250995f05246b14bfb9b322fc61218d9c97db045c31a85c30baa018423089c717b7242408d8a36976b0f0c6d246178c2e2ebe31987ad0f821efa5acc7a10d992c362b18470855b277c15689f5064218ac5314b098b9617542384aab803e05ea499d1a7036d22763cd86949133032406a8aaa8ce719cc3ac4677848a365a156c9f50c4219dc15681f510be2d62156cbaf0c560ab433b8bb51132066c1a2828d132218dc310828116b22c242f482a503fa499a44ccbdb06aa464c44e862b17fa26446ca8d9d11320a341478d9b11ce076411f8b0d1b2d22668c9862d17da18ac5fe8899068a358c0cf8dad09a22fc423d8933011a4a425dacbaf1b3e066c8fe4baf9c8e19dc5ac8ccf0cee18ac5fe8621054a0c3438387cd0f562d4430f8bfa96a317cc30b4b0d82f236546ce8d9b01de090c6718b0d00a62d441318267015a345a473c08f1bf11d763e0875c8cef2ed42fd82ab132218848be8baf0bd20c34383870b0e221f343d887270dde1bfc3ea82b7059e080c1208223195e239c65d864b22f60bf47238cf9232619dc0424caf8c4245b4657856d0c5a32942688479196532be3168ca109a211e46574baf976a45f45dc8621175e45b487a87ce975f18b45d484d108f22eba8bec5fb0c42178c30b87ad21eb1f0438491d4976b0aac310862b176a32fc2f185f722f92fd66a083551b2a051c6b14bb5855618ac5dd85e90c562644310830d0e0e1f34377861f1c8e367c0cd8345051e2eec7008e2d047e0ada156c9910c4218ac1a3833d199e0ab4155830d0e0e1c443e687270dde1eac3ea8bf521ea4aa45da8bbb056e080c2b88cbc976b1884155830d0e161ec437f87070f9a1bbc6678991252a453411f8223056e15bc5da52a98c4218ac65f916d22f718ac65f862d1956) (ReplayFast.packedGroup 6 0x175c2e585d51b3236d4926819905da380c70987af0dd6310e316862b24a60c6418e8c268f5f023c6da81991c2644bc06d85c31b32024c0bf80cf00ce1ebc6fa825d04c637e4076920297a718b43158bd318860c8460047af811e36d40cc8e13225e37e42e18d99012605fc06480cf00ce03b4901826304ce099469091cf1bb11bae24a91b51c1d023e375917d0f5e068c6fc808f244d1ebe0a580eb00ce1ebc35086a70f721e6c33c86e50d2a333c03f80390076010414f80c9019e34a490c8e32999f03ac2e1817f00ce090c6ce8093199d1ebe0bf814b252e18ac3d782bf067a18dc0d1835d0b86019c8e68d97027a03f407f8d4100ba4a660ae812aa52f052c07585c301b6033c0338241112a19e433e87b90f521a8437491cd1b3a0a64131826504ba366a8e6c17f020e04f23d7c5c302fe2d3c3d78d9c912b019c120803f00fd1bae37591cd11294a161838324a39b4734375c6eb1c0547f692f86e88dd7170c6cc917d029603ac0bf80db019e019c0d991d90d7e0c1c3cd8df50dd6098412e81e504c637e46ec824505314766083809323b145f6315834722fa0afc19e91fd239b0b1c94285c31b42041c0a580eb02fe019c94b8081239a19e294bc0c9019e00e401d80411a5a486472b529581b6033c0e781d925314a160d185c303424a1472b83c308ce396a942c5c31b42041c049814b01d605fc06e80c900ce04f435087b90d0a1ae40da84f9084e0fa41fd92851a5948661fd80aea3fb0d1c315917d057e0cf47018319063a47f28ecc16f23b21ad28fec62b13f145f60a580eb0b8605fc03388951b32024c36686a70f361a54061912f1c26067c70183491bf12d3e0a580eb0486470244ac14b01d605fc033889501261b34353879b0d2a2d3c121817f199f030c5f8d2191c892d3e0a580eb02fe470244ac14b01d605fc8e0861997e2170e06d80cf0c5a067444a86190b86384a30cc19d113a333c5a792550c312d3e31685cb0baa025404b8aaba36a389230cd1fd032a2aac30c814b169d2aae8be8aab23fa05fc06780670c5a05ec07e9216a4fb1a54061517d832a43d603a917c999f227455591fd032a06740bf80671ba2389c0758095199e030c34987a90d4a43d2667c19d01ba033c3168b0d199e3a02586c4071d112aae555819d057e2254709889d1c4e05a412380dd01b60354067862d046a00d41f38e890b023a02555c89501b6033c3168b0d0b872aac2e18df4955722548978aab02d2091c0bf8067012a030c34987a90e6249f4948ce0f0b02385a93ec895225e037406780670c5a45241f38e0b06be0dac1da83c31c0d44be316912ea4eb0d2414f5267913a1e146ee51c581ba036c06a80cf0c5a39748a483e71cb600d41af91c504792c3615f819d01b603542e585d5161a08ea3c2c0db01aa1e128cac2bf01b603548ca525781ba036c06a80cf00ce18b48a483e71b0e00d41af836b047a360c2a5924f87860eda915c6450b4d47f644a8d6f113a35cc0b4824701ba033c3168d930b02362c667c3e7006605ea451c0db019e4694113922b1ae522560cd8ccf1afe06546b380eb1146175c2e5821f05da019c31b83591af2090c1a4889523f9333e0ca8075199e45f6075925b1b75333e4518169048e06540ce817f01b6019c6678243048236ec661917d0f36493a667c8a3032a05fc067862d238218640a58ccea443036c06791a5044e48ac6db51c180ce48843b386c9044e004c00291c0a443019c34086a9244149562069196a43b487411552538c5a18ac5f7831b178949466e691491b95493e353817f2477019c0a58140a40f030c1948695234f1e6c38b50f582fe033c033862d029643d409d48a38336228c16391a7117f090c71748a3832a066c03386370c56359c6bf80eb06b2460c121834923fa228c19088bea3fb06546b3819b1afe0d240ce8d8f23a605fc8f1c0c30d1e1ee4372829ea3a718b420284091b1645246c351a7832a066c03382c724aa370c075814b00fe19e43dc86a1234d170e2e18260a34f066c0ca8dc3029605fc03391a71aae03fc09e51a7819e495a8c1ce2f058e35e28bec1d9012a1a5436380c3045a16748cb8e889a8b486c35a4d17a5263022332c0190186199432d4cc78d2e094436cc7670db1330e6f08e1b186702748f14c119b5e0c1c7144bf583ca0a1239bc71b0e6d2ee691d80c29713016413d81e504252d4634880c2955703ac9398db49177386c1838e2e913b027465746198292186244dd26f03651f2e0f192068f5f041c0a5889a8e3b497c34446cd820e04ea2e1c03102f50ab604a8250848f0c8c1238707055a1c7410c85d70b96330c06a80db03360bb42b582368b53227406142f38bc62d42123c32324e60c8c123809b055a01d431b85d70b9616a45c482f305da32bc14042f38c6e066c330828d0501091e12385c306460ab44c880750f5e0bcc36685a917120bbc3e582db1bb2090c6f047cba4ea37746638de7163e37841498b5118122df43d683030f82493a3d7c323055a1c1c109871d8bae172c01881e323a60bb2384c293069d1c1e04d862d1555091e12383228b870c8c2e18247a4e6091a2e1c2f30bc626441228323055a01d45a887af0f621c8436685a90b862e241778b6916fa1bc618d834a8d9b49cc19142f3864649cc179461b8c6e0a22179c323055a01d42d4861b1712)))) (q (q (ReplayFast.packedGroup 6 0x19c06186950f361c5c1348329057e0c9c34787b90dca19e437587290c6e00249338785007e0914140829900fe246c0a491bd1a9d00262e1808f113a44cc0bf8307048e093c3c2867700111ca62e1808f113a44cc0bf80671baa38a460881991d12465c061868f0d2a1ee43cd86e50e2e0c948ca82c9848a099414c4269811e227405b86eb0b8644cc0bf80dd019e019c316872904d236bc6ea8c110332364c7448107232e030c34886930f761ea4359873102ea1254742914907ce39f41af836b076a0f0c738426980ce170c04786eb016e2274394913302fe0374067862d04d20b242c088a301861a4c3d487310b3a2aac6d5914907ce369c58dc35f06d62ed41da459d9146037406780670c5a19142cd859d033237348a483e71b960d7c1b583b70786371a2cec0dd019e019c3168e8122920f9c73c835f06d61672451c62d043a10344514aab860e170c047889d226605fc03380c30d221a4c34a87bb0f521e6c35987310e2e0cac15f8aab020e05ba587c26516352aae04792571b1522fe16582c3220d0b26899817f0c5a172c2ea8db71b3648140cc80c31c4e1a543cd876505922aaa134d13302fe0c8c94982bf04d236dc90288a1a4fe35ca134c17f0192033c3168307223e190c322826911421b4c3dd869101860874451c40b03320cfa450c25505262a9a134c62d184a1884203848f092e030c34887bb0da61cfc12b8255002e07840ef826304ce09a41eb910707d202cc6604729913a44cc0bf86a7a39a368472f86a71afe030c08386910f761acc8f6817f0d4e030c34987a90e6249c48e246eb8346170c047889d226605fc06d80d500ce18dc05b83590dd6098c140828503c646ec11b82350ac60afc39480c324061a4c1a487a91b4235fc352814b0d991ca691b8e7d08063a12375c5c3011e2274899817f00ce1bac0a58d7f1ae6228c45082650e51228613388a28dd7023c44e88a10dd5228e31583490e2a2c7c9018b210b3e36ba450c067007e091403f867d0f521ba414d927504ca387a375c08f113a170c0bf80670dd635ac6f38d971bba0c1c8ec46eb811e036c06a86ea8e5b1a3c0614729811e052c68a8d491ad51c561a48307161d1bae0f182370ad60852364d1331b36076430c46a78c5a10142048e5d2292396a19fc33f1d0116769278e6c8593191424a84dc837b0b24160910683431604612408f8342023c2e1817f01b6033c0338d631ade363c04981bd23a616746b98261006a07946b582411b261a9c30c80ed1af11a9e06e80d50a96154c1e08d868c3346bc114459d811e364c0478d6f0342363c8e985c31ac6024c0bf80db00ce18b4315859d1b1612542c08cad0c8a35fc9268d6701d6030c34887bb0d661cfc1ed801502e116760de85c31ac6024c0bf80dd019e019c316914907c60f9c6c383e90066008c1af836b0aa6360c02083c3076e1cb439787310f721eec3d487290cb61a4c1c680190186111c08080eb1a7e359c6be8155025906860478d6f0342090c6bc41a1811e067c6bf81991ace06841a48d788343023c6b781bd033e06642eb85cb05da019c0d082291af2170c6b180931afe05fc31b8359253a364c2ce8e32837b036c06781cf03b209846b941a180ce023c0cf8d7f0b86358c6b781991ace03ac0d086c30f721b9414f9182834305fc06d80cf11461b0c36287b90f521b9438a8325060e35cc12e8263053235e2047c5d70b96023c3758619117e0c5c17681bd058e2f444508107062e170c0bf80670d4e068471f8bc503a21b2210ec62d080e102c92841bd811e1bac30c88bf058e175c2e5831705da2f44450806701da06f4353821d1d111a9e1638bd10d4e228210ec093043a389c1838a92843b05fc06e80db019e18b4130825d006a098c1f391a3080e3a020dec067058e2f4407688a10126170c0bf80db019e36b40de821d0c8a1034903421d843a3044695c26304b922862e1817f01b6033c5df929b0d8a1ea438a88a106512f462e182431b3a090c6dd824104860b1c0cc8ccf178b036c0de8307198506f631681bd178922fe3758bd1117e170c5e88da1011e1bac06d91cd1a821864695912ea39f160470f4e3380ce03b48f14d2b8b863684049817f0192036c0678067230603b4731840d2346098c12e8e1f1a56099469691cf1bcd2f4606d808f239a3504375924d17a2170c6ca809302fe36ec0768dd51b761034947910d1b6d186604785c301b618647198da1249a36528e6c199033e370a719c6190dd6023c06d8e33048638bc9268dba9c67023c30c83470bae172c71982ed1b86391c1a3816322fb187c17d47a58f821e942df512fa52a041c0bf80670d931b241134e338dd6023c06d862b249a0cf415f8dad80ce041c0bf92210d931b243b386a90285350672f924d1ba11866375808f0b86175c2e58317058e0bb430c8bbf0d4e333c54c468d8d1a1b2254cc62b15320c6c5494ccf848638fa353c2c70332041c0bf806702861a9c3cd86c724422f461218dba977f36b40cc8d948c330b1c2e18bbf0c3222863228dae8c3318ac45084cd0b8605fc033862d0b96175423891491b5610145e880c3242a1a4c00987a90d8a18641134bd18b8603b46ce4bbf862e170c26681a124a618ac0de87af8636278a0dec107012605fc3158bd109aa134490a8bc7037a24bc03c8bbe8dd7023c2e180db0c5a) (ReplayFast.packedGroup 6 0xd9c1e94d498316063472f426f84de389a6a0d21d01852366316809d239e2362361c62d08021b0a69fc72f1a2b1eec39f43e3813e0f8a669c06701861a3c3dc86790106001430c46a18d421ee48e84ccf8c5a18ac8888dc2998311cc1d14c118c5a303e04f83e6979b16045e64bd18c5a18ac8888dba8d8718ac00486c2978b0d2460441bd8316024c0de416f976a05ba5dfc4671c452ed620a8aa7801218b431586c291cf119c70548b3813a1a443dd865b0d1e1ee433c809300ce09840108031039e07946ec803f048a006403f8083020205141e18d4d0ce2381a134c093031609a2458c18b012606f46c94785882a1b0e28284f68aa30b1c8e042699bea35cc0dec107058e48520b7c62d037a05bc8a48e7904d21b0c26b8e5f23ce3a242a8840b0126019c0ec8553199e186226bc6c30126062c26b46c381ca2ed226bce890c5a452473c840b013e019c061868f0f721a1471f91bb08221bac69c4269837a3a24316816f229239e4205809f0126389c6578e130aa6135c1378e5f031609a226bc1bd177d09a604f8caf1c26135c31691491cf2333c13444d78c5a452473c83c3221639b20b7c1bd177e06f47448e81080e05bc72f826f1c4e160426b8551816e384a26bc1bd04de389c04981690c5638fc1218aeb221a135c553426f8012019c315809d195e0a348d68e1304c20d141a08263039e079415f83471bde090411386c30f721b9414c8e3e82df06f474484070126019c0c580c30d221eec35986d304de22747138581060e095c009816e84df06f474484070126062c03380c30d221eec3698e1304de389c2c0830703b2095a137c1bd1c263a2420380930316019c24784971c7e090c137454d8afa441a160c0c30d261ea4398922484df027406186930f521b1466a86212342098c12f81cf03ca18641138def0aa21534160826f220d1bae13386eb0b851d8e4738e00837b18b40de914916111c560bc8e628d4b1a94004862b068a0afc6ae8d728d2f019c70b8e7d1c8a39c412180410786020a2e1c03b014d06f624a9255031a024c0de85c31c4a1a5c72e828f163e1d8a34bc4950b8638947428cd30912124c92a818d0126019c310862b060e191461c85770afe38ec07680c30d2a1e6c38b832b117e228a2e1c1bd01a212547429255031a024c033828d195e39747078e3b0c8a03b406186950f361c5c2e1832b058e228a2e1d255012606340de8067092a38ec07680c30d221eec32d80d1195e383c742828d1cba191406f80d702da09542a59249222e39a402083c106be006411292151145095606186970ece1e742d341bd892a3a14244849324aa0634049800900ce1c5471282550b86397458f80c30d221a4c34a87bb0f521e6c36986c50e2e02dc0de45c39c4a18ac1838645116622c42e180e084ab125420982551ce91c5624a8e8524aa06340498b1f0e2a1e1258fc0ed1c751d8e7078e3b048644320dec0090c56383c0de8e5d068a0afc3b141bd9c1e0764669818d01261884183864504a2095c19585910afe06f23c2c067013a32bc1308e0f004e00d40e781e51bda090430c854b078249223b1c067234a090c71d471581a6125492a818d01260024033862b195e098470781cf03ca37b406182410d261ea43628227057e0d1445182c71cb91ad607680e51a51023e04e8261004e023a2e1ce3b1c4a0c5c31b80fb01ea37341ac84dd9a6a0a14164c2670e29023e31b809d04ba098407081e5011d04f6132865c811f03d414440098b8600240768d9d0012039406e862d163e065c0cc82c91a662f1426e808f1cbe3a0474483070341023e26e8bc50012039406e82c91a662c7c0cb862d0c561d8c6128c27011e19143c2408f8ec605fc2e1808f113a44cc5e28b1f032e13740048aab0d6a1ea43528d93020e019c316813d00f2303a3b1cb1f032e023c00480ed113a22ea26ec08f001222747148b1f032e387c0cc8e270c8a35cc0838bc5017605fc033862d0c5613743b18c630f5201e48eb4bc58592037400480ed01ca34cc71d8b1f092a00240cc8bbf81da38fa164c2c9163d2ed68dd8d3884ab09547404b219c4e349424a91bb1c492c7e87a80089557364c7318107060e05d2194cd7f1b160ca41e948a39b1e12546c54887a51a101c71447858b023972394c64509b91bae1f483e28d4f019c0a5813c8d3315ac10c4677848e16764438dae87a716041ed43278c5a18ac3228495148d095626683ad1611078634c80c28013023c00481e1016e38ba0f0c00917e2023c44e80091c36170c6ce8307199a44cc0bf80670c5a188431580c30d221eec35986d30e7e0c9c71b91491c760ca472285811872309412b825507ae190c247849703c2077c2cb910686530c1c00a801702ea0f4c12b43278b8600246ce808f113a386c183817f00ce0b246dd8d7902964762164c3ad0b9617540cc847084d3019c91940098dd6170c047889d226605fc03380b70d4e09a4047889d016e1bac2e1913302fe019c31b862b0e520b2406180090d2636546db83590f520c1c6068c090e6216042ce42c9880e228a004c1990dd6023c44e82690e52170c899817f00ce030c34786950f721e6c3728717001219145df8e27060e0c9415f8785059237ba004c5c3011e2274899817f00ce030c34a879b0e2e09a419380091ae60c1c6b140098b86023c44e913302fe)) (q (ReplayFast.packedGroup 6 0x5bc203871482df090c0478dab012e001c94784d6800f023c00386771b41001e3618007113a05bc3169149013e023c00485cb0baa05f43628da682fb18b48a4809f0012172c2ea86c5011e019c6ce91331b5e03b420580c30d261ea4398841116363042003c6c3000e05be0b784190d2d001e31686c32292027c1e5808f0012001c6e58da71c1603b40be824302161a92003c6c30c5a452404f80090b96175400386c582fa00cc1f3841908e1001e1e5808f00ce36bc6ce8d99248a102c0768243082230441b58da50786334c003800f04511b0e3618677011e36bc26b8d9d1b56366404b84070d8a063c6b146c5848603b404e808f00ce030c34987a90d8a358c1638aa7044d1b0e44e867709ad1ad61a481b286530ca46c946b39c76386c2c08e448d4b361c6ad82c70292470234bc0090c5a18ac0c7818502de359c28384f68cef00248d544d7811e19da194c5811ae509be8f0867882df063c0c98d8e811f0024316816f011e03b413786b523762c7c0bc8b3b1c6e104c5da8e1b0b022b5403d8c5e84df05bc04780ed01d618b43158bd11c5e391471f864515b2023c0b7862d0c5601ec631408f82de0024047840104de05e405b8bf1081649ac5da888704860ca2137c08f02de18dc316862b04de49545f884d7060e3094613859f1d1244441ac8dd50692300226bc08f24aa1b0c72f43d984ce2c4a17acc4317a509be047816f24aa2fc4137840b080e1b0c17a433f86922f4a17ac62d067d09be31b862d0c561c547148e89013a32bc8888e1706b237541218349155d023e0b782f5011e05e405b826f0ec60ca603380750c5a174c2e5862b153e2b6456a859b049e160442e8ad284df023c05b817905ea05bc04981690012019c31685d30b9618ac1378bb51bea090c56c8ad50b362b4c2b483ad251a47c492180c284df023c0498067082a0ca4061818d04dd0ca6004862b011e037c1a282bf06820d1c17a8413082a02dc34987a90d4a09a44598e0a84d3019c1218d6a8343041c0c49214811f0bd40b7809300ce18b4184808f113a030c34887bb0d661b4c39f81a109ae09a438a8e5b2292397446c858107a60f6400b83e904a6098c1338d2d01ea02ca134cd5d0612024c3168307115205d40098101020e0944131826704ca34cc194826889af0684184809300ce0bd406186910f761cfc34787b90d0a05bc31684d70e2a353472e809f237610443758d2c89af0684184809300ce0bd406186930f521cc434887bb0da61acc0b7862d0c560c1c6128c27115205d400a801302020944131826704ca09a42cd83ba84d3358469d8df100ba2fea0d0c3090126019c047889d01861a543cd87651c3e09a4714816f177e1ca40d04269811e227470f8e290612024c03380c30d2a1e6c3b286910f761cfc0b786370c5a18ac26b8c4317a60d64888826889af227404982bf114109a639484d6811f0c2417a816f0126019c31680c30d1e1a4434987b90f761ea437286b30da61cfc3628697011e09a472d8e030e2a45241218e5d24520f4c2a58363222e395a134c16f049a357418480930c5a0c1c6128175002609441338d3325220c24049816f060e18b43158c2700ce090c9148c231555023e34b83090126019c06186950f361d9434887bb0e7e0bd40b780090c5a09a472d8d831c06387c8a4808f048639740658785222e395c1b183d507d2109c23384f909b2397a3c2c09d0a962ea2134c6970612024c03380c30d2a1e6c3b2816f04d2385c473896284d30c24049806701861a3c3dc86e505ea05bc316862b048609a43c288b115b2308e316859b184a0c6c14f4785813a030c34787b90dca350430c82bf039e310c12f826305311a5e184809300ce030c34987a90d8a1a443dd86d30d661a3c3dc867905ea0eb43c28697060e380c38a82430aa648a234bc5cb0ba615a40b780930c5a18ac6128c27115205d461180130202166c1288d610d2e098c133805f1a762fee07a80ac8f0b0c2417a809300ce1e147018e1f0e2a090c04e855317531864553c1cf04be098c8d0478582de0c24049806701861a543cd876505ea1e1470b8df511662a9c4b1c7291c2522ce06f841111660d9c707478582de172c2e983ad0ad20c24049806701861a4c3d486c50d1e1ee437282f504861e1404e91a1053e098c621825f057e073c1134785875a18b43158e292506154c611832119510c260c58181199e352217ac16f001218b43158ccd0f0a391405b8df9167638dc6e58413176a386c2c08c25195a2b5418482411c5a317c03e896305ea2ea46558bfb056d2ed6146808e967702dc6fc8e450c6e18b42e985cb075a154c2b48ca518462b4c1208bb5049a16041278e3b167646ec1424bb59c360a3466147858126019c717818b01861a543cd87650f0a38dc7178e45031605bc23387291c7d1e16717818b0126019c06186910f761cfc0b780090c5a18ac5da889d1c3636b43c284d6976b2ed46e3467180be19c26e5c62d24111d8e12187629b8f0eb42e585d30ad218b43158e2f1bf2391471f86450aa632a26d6ce2f1afa39126b5c0df01a6098412e81cf04c647da6aec4151aba35ac6c18d7d0341360e2098e5a9afb18b431583070c8a309a6b5c4131cf935762098e229a9f030c68a8690834318b473c8e271d12452418381a11d01135e0b780931d12389c26b8e811a9b) (q (ReplayFast.packedGroup 6 0x21c0db800904a20b240be821d1c4d05f624a817d0d490b260038cf1223235f468441b79c7e06dc24a83050d4909462eb85cb0ec63a22004c0870316024c0038637068e0d5c0048d051c1e38ec740806f0d8601ac92a8ded047e0ca41288d34852337b471d86370c5638941408307161d002631b8357010e001c316862b05ea00241648cef1c2601bc24a864511b6094414842c980120c1403582910d2e001c88c8d090c8a18b43158ad9171249da148c407060a02740c580930c6e0b2406b80cb0522057c361828904be0084042432984da03a48d14291800e4464684927b01861a543cd87650e51002618283470316024c0038d0d1d1201bc0af86c324aa0a440048d3a852337c4074826d05210c1604e800719ea03dc0af86c3060a0c9e010804f0c36097a182c00723e633d217ac63702fa0d5a10ec73f07b105f604385d70b960874176869702f9094602786c8843b1cc404341b78f0a386a043c18b012618dc2eb85cb0c560d6404380cf01b606dc7078e3b1d0a3734035834901de0bb46c5929d058e2ef45ef83070b3e38946959202836f021c06d80cf0c6e0d642eb85cb05da06dc12e82c904f609446da8cc51b7637546b38db1058e08fc54c821c84a3098c2eb85cb05da0bd424784970316024c3108251069203bc94e83d1052215f42ba8305199235bc45f821c860b01ac90142919c2e37c4035823f234509462eb85cb05da37e48c183e6843b0bd424784970c4218ac19f929c836f175c2e582ed0c6e0d640db821d1b6a36dc6ea8d67058e19da10ec2f50316024c1a480ef253a0f44194806901861a543cd8717043a16040de8df4843b062c70b8e29058e4a120dbc6b31176345a043c63706b2062c003862d0c5606dc6828e0f1c763a146e6806b069208741288e81010e38ec6e680ef012618b431582c901be282c50384f70b3e13e449942519d0a18ac3228a0a843b38ec6e68349000e3414037863706b20a4471284dd060e026402780f1068a1b120dbc63706b2001c316862b04a20c1419381b7043a021c673433f8afa15d45de84d717bd0876003862d0c5608740438cee843b18b4315821d010e03bc2038007037a337a10ec0070c5a18ac0438d0c836f18b431582c901be13dc27c81b71b6a375410e8d1901d206f46b341b78316024c1a480ef103218b40db43278c6e0d6419f8dd5064e374219fc62d0c4218ac1a4833f04d233540b7c9ff13ca282c0b78a06867f18b43758e88860b18dc1ac80070c5a18ac67a8df91b762fc41348e3f060a021e02780f1082a021a182cd2901ce16a2164c09d0c6e479412e42698bae172c3b142518c6e0d6414887e704d221740378251013203c41a242518c6e0d643f38285060a0b24134863706b218b4315841509ee13e412843058c6e0a1431686210c5638a46658df51b6e01ac1a4833f13fe26744f28a0b140e12c424b8591060a190c2a6485d800e34346788ce70b020c1c5e247e78bae172c35988bb18120bb494947318e620f643c247318c6e0a142eb85cb05da001c3168cf11c3637d47138d73092a0b1c3528b050d86246a164cdb505923482134c2691c261254398408789ee01bc04346c58c5a30043158c0d000e34140378e8109a2021c60144dd9c4a38ec31b84dc87b30c1c0c580930c6e18b414283d90d8a099c0748b1310f22c5c24a83d11c26030c0ec8cc687b3001c316911907b2335a3c2c3070c5a18ac88880070c6e33d471f84950d4a1b0c1408de1162609ac694873f809e449234bc04f224d0946035818b012618dc142833f060e076434b873f0f0a346413380e9162e09441e88d1c8f0b0c1c1a489e48d2f0c1c3168dbb1a52039c4fa89ed07a216a60de8d78867f062c049862d1c3634946db80e9069206de0db8a0713fe1afc1e885a884d301ac31b83590316024c34b833f060e1e1439884951ba20d240778c0907a2030c34a879b0e2e09a494247318c6e0d642eb85cb0e611e162eb85cb1c7e1d8e24a873185da0bd219fc0a10c6e0d642eb85cb1c3636dc59082ed067d1a5e31b82850e620c1c34b873f092a37441648d388e7f18b46008b130692099c68c46978c5a1a5c71f47318c5a386c6db8e2706921bae24a89fe8d93057c3f346c58c6e0a143168d291a721254589891b0d4a1b0e02991268d4b18dc2eb85cb05ca0d5c17a408788f6021a34bc49513d91a4e2c08d1682fb001c316862b19de337c68691191a120b1c0be4677860e2f322cec0270042022226bc3050c86441a1f3c62b13c6273418d89ce868b105407043239772029a134c49511460b1c7094247939a0c744f2417d8c8a2fba0b7c305092e123c321857d0aea441a047c59d0645002602787e6800f002405b8006801319dc0be809f02de02e4003808f001218b43158d991b3a091c6cd828d06820d141308347057e00d413483e6848f023c6ce8d99048618b40be91490796001c12385d30b9605e42b49245154a29ec8dd91ea82fb19dc0b780b9000e023c00480670c5636646ce824309ae02748d6828d04c2098c1a08345039e46fa0b7c00923560024003817d0d2619dc0b7862d2292001c04780670ba6172c6cc8da71b3a090c0bc85690816154c364886f251d05be00491ab000e05bc00486938c560a3c1a282db011e367a0b7c16f02fb19dc076808f1b3905be33b8007062e023c6ce8dab1b32) (ReplayFast.packedGroup 6 0x17410947698c4646423b3c62322d9020e033808280ff019c03f408180ce02022c5c6250b15161e31285868b1318942c445858c4a16122c1c6250b05126631384988a77179429d453d8bca14f2113c06b044d029e04880a684a702541294171812605c20bac09302e90ede03683b68147024405143d7812e0f5a1dac06d07690eee03683ba877301b41dc4173812605ca116c06b045908a60358228845701ac115414380d2050a09fc069027d05060348140827701a409d43d5812e0f52052c09101490aee2f482ba857317a415c42bd8bd20af2229c5e708a5115e2f3845688ab179c22a44518bce114215bc5e9056d095e04a825687b7025c1ed46478c46191a185c62906151276313849c8937189c24d43118c520c42187c629061d0c36314830c889f179c22746498c461922326c6230c9914fe2f2853e8a6f179429b45398bca14e237fc7b10dfd1ab63d886ac8ecb1ec43bc47158f821c523a4c7c10e911b763e086dc8cbf1ea432f469f8f521a7a2ffc7b90bfd14863dc85208e5b1ee439646578f72195a39ec7b90f2d1c9e3dc873c8e4b1c9c39247118e4e1c4237cc7270df11b8e39386e28d9f1c9c36746b18e4e1ac23b1c7710edd1d663b887588e9b1dc43a6473b8ee21cea3b0c7a10f1d1d463d087868e971e843a547398f421ce23a7c7a10ef516fe3e685be881f1f34207471b8f9a1e222ccc71b0b3112f638d84bc8e8f1c6c3cf473f8e361da2398c7670f3910ce3cd84328e571e6c3b246bf8f361afa32dc7bb0cb51c663dd872a8d831eec36046338f9218ca38bc7c70c651c563df86328e0f1f1431946eb8f8618ca2ffc7a70bfd16fe3d185be8b331e542cc466b8f261662290c7750a4112f63b084bc88671d44219440f8e9e103a00cc66b0031199e33380188cc7198c00c465f8cbe006232dc65b0031195e32b8018892f03ac03384968dc30c1c0c583248da70a3413046cd80d64692364c10700d247ea362c0f1009e47ca361c5e925151ade04e915284b3027412c4279813a09e21efc09f07bd02d604c80b4846b01c411a43e1813e0f821f2c09f07c908f6038823c847301c411c423780e208da11dc0710475098604e826084b7027412d425d813a097212fc09d04bd194e31586528ca318ac32846558c561952253c62d094d12a631684a8895718b425544a58c5a12921e0c07307810236037808c815f026405740ad813202b2059c099016515262f6854888c317bc2304177813605da0bdc09b02f512b631684ac8d67001c91146a581f2484a34bc05522491a5603890f08d27001c6864691800e3422347c0071a0919f60038d028cef001c67f464b800e33d2321c00719e118860038cee8c37001c67545a9800e339a2bec00719bd15360038cda8a0f001c66b44dd800e338a26bc00719f5125e44d807e891f098c10943e78cfa1ea4374829e87b31bd43d086e0867f03b48d9432986260a02193c0ef06920a62182c23f05350b2602780f100de483a148c18b00d60b1c36642518332141c0e2421d8a0e071a0b7c4f7087a12aa0acc64b0d6d02263b38718810b1c6c3a34009810a023c004870700de09440648088810f0244074826d008a028a042c00924e6002400380851afe33ec72e8dc31c5e01a40c18159012e03bc6ab80ff028e09440ce808723b90216004800702de0024042821c84a346ac004421d812e001c67a925b19be339c034818f24d2336c07f814723560674684840523b905be682808582ca1c1c0378085019246aa0acc10b02b222648c0415f81fe051c09d408f800e33e2004c009113a023c10e8e47043a00240b78e2f000e33ec07b889d1c3e397403886370c6a057c36180851bce0a04027805504ca34b41288e56843b0a440b7800900e2175c2e582c9064e0c14173821d1ca90c1607b8304864f05bc16480f7001201c431b8357060b057c04642c982de002444e80070c5a18ac686911105910a460b78009113a01c470e800719e203dc7128e1b0c6e18d40af86c3010a0a0402780551a4a246c710825187fe0fac4d0421d843a39320b7c009113a01c4003863702de33ec72e8e2f1c3e1c542c080f90112014c0278281123626b20b7c63706b2002444e8071000e05bc6828dcd09ba013c078808882df002431b835902de0944183829101f201c404442f583c608620b7c63706b2227470d8e291b6e0d24665862d0c4218ac0b742918c6a18b4027805507fe27b44fa83cd13d1094644e800710ba33d2061c0c30d2a1e6c3b284d8810f101458640098012021c0478d9f000e06dc6714087801236640358dab012e36846ce8d95030a03bc6d7840701861a3c3dc86e524ea001c67180f9047e484c6cb40098c5a18ac0048e5d010e44447018e5f092a0944723426980aa443a128ce2f000e33ec3618de7047e06dc7178de70c6e18b470f828104ca29d2043c0091cba024c6e18181250e38bc6e180ef1c0601ac06186910f761b4c38a800719f601bc07c80870112387c00e8250810f001c67d81d90b02094c1318267010d094607c806f0c6e484c0448021009e0a2412f4087a42234b2004c62d0c56021c8888008843b0c1c349417d892e123c8834009810e001c0048d051d0a3a04322817d036e39320bec0071a0a0a443618e4c80130024043800702fa09a46848e51036f03dc037809d02be1b0c193808482fb))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec15d4e79871239d628b85369ce318447344e0f8b5e16c47074e6d8c160cc432a4e69887a12946ab84709cc70e1c29b4e5f832e362a72ec4b109a2126272dc05b0169395e8738f2b078643aa70fc5e91c3d395678290b9078642ea728d0af217a16048604e4da2ae0ada723c5fd0a36441a722c6070ca538fe18b86529c7709b47c54e3783fe14fa719cd9509fd233e3ac844e9103165c46748038f5a45cc950428790060a1a403c58f11010a1e7148806805b026400e809d005a08641434e2f8a7238b63a786f49c530c4c713c099013a0a12712c2a30571200e40188169c47101c12a4e178e624a8a401ce17100600b4131801d04263894068802d046a031400e809d2126388c84d4e2583fa203a711c24322423bd23c3c5e306421e1a710c1c105f9387e0f486c29c3b1eb48b986c29c37145c29c4e17849e213a467c591119d384e21584509c07027c04d84c11c05383e2288e0b8572381e37c875a9c0710dc2554df9807601fa6fac7070e9e14da6f8c7610b0937be29185de9bdb007401682189bcf027c04d843d09da12b20f9c62903e537762fb8ddc9bc345643e84ddd85a2376630a86750f6d375621e84aa9ba30ae46e3c6f91b8d3736189835c9a1b34343754d499a92113a6e5c5e30c2a1eb43bb87150b6614e26e3c7b70c29370e14581eb046d2b268db813a956f2b2455e8387156d07ce2c8824f0f7a499418541f183e207cc2ef4d3f83c608da1edc40306ce0eec69f83da9b7701ac0e886569b6f101c1b38db58aa60eea6d8c4c319e936b604b84050e59369607480ef1d2136860cd8176919b17e432448c3a3361eaa460d1030c2911be21f846f06ea177a16ac2d511820e2446642d587160e1446142cd859a16c416a4d9f88ce19426cec49507a9365e2c083d69b2b1d8c38b4d93a166432407684071af9363e2c085a49b17027414680e09b0f0a3c11a4d8381fe041c79f4d7f8cf6491c0514d7d80d247726bcc0611ae7151c10c4d6f83a60994129468784da1a1c0534d57882e355a6b5c183243e05026b3c19b051a0cea6b1d1570e41358628a85388fa71d8c3e94d5d898a18fa09ac10b02ed04be09a801f025d356e1be844e9aaf0dc41e043ab8eca1e321d0c3a100460eaa6a6c2a30df20ada6a4c7590e2d351626884b109fd35062c68ce29a771d4c3bb85370b72113a69cc43708c134d618d830e9a670e64230471b8e921daa2c3c5910f7a1c6c2c34d2d8c2211c2695c2a3063a0b422c4c7070ec21622694c3990a91349638591572541348630882e69a3b13342534d198eb21ed430a4d178126025c24e842b0ebe34363aa84509a130a341a04d058f5a185267dccfb0571340e1be853699ff149c292803699f716c430a4cf9886e129267ac43d094d1276259849c99e31fe41a642758dc609d2677c6330b561852188c7bd054a49941884ceb854a0c42673c1e504b5338e04b809519ad337e30a8cdba54a1e3266bc5170b111276215849c99ab0a3493c473580d61cd491891b9246a003c1144cd3812e101c3964ccf803e084a666c4c309552aae0d98aab0145332e02d80ae99930c1c1954b0d80ba0862137c0fb1619020e1db826f0105331e0cc80fb06893316021806901ce028c0af91cb0d09330e2f68218995f03a41f580470645329602083c3076e09bc0404c5f98be3bb40728f7898bf03ac0738ea0809f013c0574c43804a45fa613c6090ca5308e0518aab036930361a48185092d300e0c782c7027530062a383a497f710f425f84df09492fc60858bef832a05da5efd22f0d512f4e33c808297a300ec0524bcd8c1619421b9c37506e6177a5e2c41307812efe2158498977b117c1d34bb584c608520aac19702a92ea69408226969f074444a919d044d2cee2f68214964318242718654963f1c740524b1b8d7e06ca589c4b10dd52c3e06f8426961b14240e44b05836a1afc3314ad386c20ed2557c1b5014a2aae92386ba954f12ec3194aa58146047c34fc69f0d112a7e34e81208457470c1154a99a4de06d253dc2a5061529d636191650615258e15f833a926700d410c491b8d361ae408f81b3056e45cc38f834a91cf079c10c48dba26e198a46cc413084d22fe13f863e917703d41fe80ae91671fdc0d947c78f8e19e2458c2bf05f122a601a83a48fef1fdc93648a38e5a47423dfd26d1a8a05c20e1c1210f7e1a6a0aac1550385228601382129137132431f489980a647ca443c35505ed21e6304865090df0624083926c90bf010c051485da26214f240cc547074d1f9e90d86a68f9b041c0c086890d16486c35f813b03660afc3e4c34706751f1e8e586a68f8b0da41d347a380ae1e8a3e1c689243649b21b7c0fb03890db61b7836d0bbd1f0630484e30ca11efe8e5926c8f7701448f9479d847e03a4022826d0f391ee607d84268f631d3438b47a98d8e44dc0a147a782961b223d1c0f501591e8630882ec85d7013c078912085c70b8c2e882ea8daf041c0a143258dae469c192479f881a48aa005c09700151e7604891c886470244191461980d618623cdc06b1a811e5e31191848f2b17dc8a2479381ce48f22b0c0730ac11e3e0c1920c8f130dc489a43d3812e0f4a394c40d0e511e1e31190fe8f0b01748a3415f8306057a353c1830d4d1dee0c18b4e8b8702442e147798c52217a3bac62923a91dc600391188edf) (ReplayFast.packedGroup 6 0x489a446c47711a2114c2de82b911193f160ee802500364a643568fbd11ba3ebc038806f1e0a154c7954fbd8d5a07747d78fbd00e201bc7e28f050ad63c54436823f228a3be27e2c88303b93ef6014801b1f7a117c7dfc56b074d3ef61e18fbc9d77057475d4fbd80e221b403e87ed02ba48827d7c1dd24323ebc35684771d753ebe0ee807300de3efa7d4c7ad22e63892160c7ad0ea6115a0eec07303ba3ff428286ad03ba01bc0398eb700e23f3c7d48fe083bb07741e186ad058221fc037854d00e21a347e58fdd1f53090c4364ebb8fda01f443642c183ba0f0c03880650052006c23985051fa63ea47fb847b0a22330440c8fbd23360fc47e280eb112a1f5c5fd9001007e074433d8c4306ce3ebc083865a83bb077423c919483bb01bc75d81dd1d6605140378fc902c63aaa0eec5050581076e0ee81db0b7d218630a85bf0f551ab603784f910c246543568eb30582058c75581451f9301bc753818300e23abc0398eb700ca3ac475e80ef0816154c7e383bb002200546be4fc78e6648c489b9235001a49b2160c0d9018e109c03780711d5e3a9c0398eb700ca12142648435233a118475583f107f6060c75c8e8b012e100c07382c11d791ab627c886100e601bc3568fbf91063c92356d1e510c21ab4038806f02ba3c1477c8f2b0aa6211c2b591449f67145c2c685388d5b21848ca8fb300de14043b692a50d5a054c7dd815d02ae3b927ddd0f90ff53ece43088830fb701c40378f051d963cac78a81d10306102c2a9823f01de1f6c30c4faba1f20f2439dc73b0f6921864308fd9110705748f2486ba2e60af2430d19501b2031c0398fab084e3ffc0398fe101da21840fa8fb310d618f41fe8f51051209b4441486b80e63f840388fcf048621aa7d9c03f00e201cc7e783e91f4a019487c87b50ec614040a58183112a19e433d8cd3248e3fec0528fb187ea3d42435c87321f21ecc3da87390ec60f1427e837d096e12c44338d3910d5218603880731f9e3f841218fa510e643e43d687b522e61d8c280877b058a0adc4304fab9fb247541e18c5f8d1a21fe014801b0bde17b41d38d588d1b0364063842710fe01c47e68ff90aa6102c1f480d7004e1a347fa8367223216041308fda8d1b01c47e68fdf048603b41f480d7004e0fcc1fa863f1e9e02447d5825b1fb6099c91f868d0b8521fe1f483f107f60fe431f887f1f623d4c80180910816317a7d8c0970806317e7d58c5f1f5b058c8ce4fab81aa031c032802504c60c4c0bb81c91f563ecc7a48fad00761e4a7d5c06501da090c8d0829b0dce491c2e18fa79e823e760c18f3c90ff0354063807100ca00947e48f9d1fa23d140768403007621fc1318313064605dc0e481890306414a43fc0711faa3f4406b802704b63f1c133858110fd317e0328c5f1f563f947df90031eae03b4121814b0306025c2018f9f8076482a62fc06f00ca102c7cf8c5f1f763e9c7f18f530296060c121809100763fb27cfc5530816035c0328027012e0d9c88c858104b63e7c7a38fd71f6200ec07282430296060c7f6c07f24be447a7ecc0d901ae031c0398071004e488c7f58fcb084e0f0c1f48fe907e23fb47f8840306ce154c88c858104c23f62911d2232453055c8ce5223a32a488c0a2918107861214913c45f207e48960a5907ea447488c3f050e987d201cc03283c30082410484080eb030601fc33c867b19a6491c87483f5014a3e5a911c4772431488685c824321a52066014801b103145b68ac916ca43b1cd400883baa28f01cc038914721754866012801b026548462a39144a41f17b431f520d80e6404c0a48fb8a413145c903d09321f148162618c42a3f710d43fac4c91a651fbe31884af096e1fa421a846107321fbc29b85170fe947de1638d6a8cdb19b41dd51f186aa072a8f6c1630389479e0ae845f090945de18d9176a3b3024c8ec51e5804a006c09551e386ce0f528eec5530b4d47660c491de9887035462151d781ae03541a88342a3ab036406a806f0c5618b427b8690a3a71eb48e8d173056d473e23b8300a39b080c3614803900643e28e4c2c7242d471610385950a7d1a7e052869f024138de2ca8e36a35f01bc8d74665827204dc33251bf8236115a652c36119494266039807100de3c2484c8245216946de71682b6a32b01bc8ca814508ea467430f91a5235f46ac8d78eb300de46ce0a38ecaa35f46ac0378ee4a35746ac0a5814d1f4146ae7da8149201d1ea63d4822ca34b009400d8130a347052c842519d81aa031c0e2519b8292052c7de519780de3b4c77781471d75465623e87e0a32303fc6be480b90161f828c2ce072541460e03e8ee4a30301cc03790411e4a052c840516d80e201bc78290b1048a42528acc2430482427a8a9c0170775451e039806f1e4a090c86a51458036009c10c5135a36e0502899c1d1045144be2b18d3ea24f182c329511f81d248d2250c4a122fd44661eb85a30e621d1236bc1890dad443621f83790bbd440e251911ca1ff063c0a150f58312041c0a387be852b01b42a980970b02076414a82291c2f385c3654295852a094c36d8e178e8e168a14ac2951c2e168a878c39f00ba1522873ccf121f142ce38387610b05426e4e18905023628ca405c80b023620a2849c7ad0eee14da7c5c6070ca13a262cb83ec9d0b10d4740c6110bbd398e2c98e629cfb)) (q (ReplayFast.packedGroup 6 0x55c0a680eb007a035c06a807300e2019462f86bb161240a47c390b511a206cc34483470692486c861896302bd2c260398ea9228e090c1208b091f2240dc753914504c60c4c2b888b119893aa60a680eb007a035c06a807300ca01fc33c867b0d02472c92386ed11a23d9c7c8815f24ea0a7c15f87c91f311f9e46887e70d113a9e03988a121453a7e07f86a698bf19943ff863d0c7601cc037867d05822c267e98073213209048514a998a1618fa3f0c66502ae053423d87e08d7719940ab814d01d600f435e925f00fe1aec92380731532028c13188a11fa6426444a90a29143006c4504a9980e601c47c3833f1f211996039806f02ae031c00d8f251d9e03fc45d8eeb028e060c936921b0d7a2a6458480e70cca3a7a584c4f900de01cc7678183028e06d254cc06f00e63b3c0ab8f2511763bac0c180ff028e49b435486ed0d4601bc0398eeb01b2031c2138a990086012c74f83fb1e652a661f4924700de01cc76780ff00e23c2403288d11d3e0fec79983f515323ce4788836311bd2a66063801b015a098c038807300de3c2454c8efd1e3608fc077829a9533031c00d827b0159237e04a81d90cb5237602188d181ce029245dc163111b035406388838a220712436c0d5004a05da160c01b004e22fc10941dd8086039c34f41a18bb211820abc157058206840ee80d9018e109c037861f1f5a220c7558fc9028a1ab62428295899210d423041dd81b2068406384270582055c0ee807300e201bc032801b011e33dc7928f051d963c8c204819106c2395c78a855307761cdc3fe8e9b11760fd431f8f271f8a0a5413e8f0e83430b040d086ad00de14444418eaa8ffb024407481e08d5b0684160806f0a223b920d0c2c100de068446f8eb283430b04039806f0342220c75b41a18a1607740ab82c10ffa21b435681a10c7d21b6266807316111ff60378025003617bc4468cd8834301bc0d088df1d4d0686204818703421ff431e863b0c6e01bc032801b004e187c4418e8b04260244073913f24fa0c0417c9137028a0afc0a047fd8036009c13f8212834310240c380c700360684332c421015d06860d0806f11be3ac20d0c06f01de06844418eb4834303540378065004a0d8446f81771d5a3a2c75481d1009a02440d0866523bd1ab6160807100de3c143568eae858301cc03882c10ffa42ec4418fce8ffb1ff402082c103ba01cc468851111ba061c43688df1fd521b627c888300e63e940758fe1048621b246ec0731f72220c84048d18582234446e80731f5a220c7dc48dd858201cc7f592292101234606c80c7084e1ff402082c103ba01cc0d188d1228e460487490ea91a3061c07580d9018e109c039806511063e940a58fff1fc21034121807f0cf236b43968ffb01223ec243fc2c70ef521b60a58a9890cf1834238481984da029a3fec07302ae0b0487288831fe51a363d990f885831a3416083c302ae14443fe8fa302963eda3fec68d058205147d7468d858205141e181571032051481f919d24490b061e181dd0812055c039807100de01943468191058242e472b90d30aa603b4121921d1fc90b061e182c102ba11ec3fe42c187860b042108819a3ca1ff60038c5e89b3136439f86aa8d1b40fc4418fa285830f0c0ab81dd01b2031c34682c108f6109a346c409000e01c40328fe910fe3e8c7e6868d032214447e88fb71fbe3d3c0a580911fc90b0606c80c71f5e109a0abc02900360b041d18477003600a416081570c3e0e8c22c81dd099a01cc238861105f90b060ab802500362344160454d80de061c0c88ec085831084037854d03ba0b040ab88c706fa1a3403784091d4e1ff41f883fb03223ae4745806f00e23abc0328ebd1d6236dc918911e8ffb024404b8e8b07ee3ae23edc1d1044d1f5e12790f28ce719cc87c42c182ae0b0446e807300de1444014801b1d6e3e947dc814b08420e8c23f87e0858301cc0ab81dd099a0364063842707f20fc446e8fa51ff6064420282c108b2129423b80731f4a01bc75b84cd233a3ee4238814b0c121fac3f684d10ff90b0603980d9018e109c46e83fb1ea2187c03780731d6e02447d280711f9e019424281451fca3f820abc0730fae3aec3eb806f05823acc037881902ae3be43ed8ee485833fb4014801b0fae0e9c1be88191fea15c48b6886710e621b487c84b705813fd623d91a49fdb00a400d87d707460fec1f481dd00e201947d08fcb1e96064401d80e510323f0c12083b31fb91f5e0ee807308be3fac7d0840903221f5c7da851108ee46723ebc0711f963e840378eb300ca068c0a581670fae3f947ee4ebba4323faa0abc1571d753f9607682430e5a35f433c800300fd19be06c80d70052304433780089fc7154c8994fdb83b2186254cca9900fd3f66716853e9faf09045a74fd584da170c38e807e9fa7090c84c48c391860bca105c20b05361b043734fd1818e006c05743b383a209b41d94fc5818e006c05643b38646029c1d986891f7b4a0411448d3847e1862463c029003617bc2f683a6827b04f432142d585aa231c1c388d29c2712cc70946ad82ba3eba0eec6ad11be07727d7c4732349371e6e392a09d77117c8d248dd88be237246fc473243123760ae91a491a3117c446c15d02591ab60ee86ad232a237c7d78fbd11ba17d430a87ad22e61d4c7e283c31d76223424287ed233a) (q (ReplayFast.packedGroup 6 0x214c2b590f924da211c3d586a30bea491c32d88d103b63a52439c06f1dc63b5c6d2818923210b56330850b08fe0b5431f47e780de019477487c71d390b5603785ed19fa0ffc16a467d880603fc03787e70cfa141454c8d0719ca33cc3ffc191039919f606c80c700de109c43981830ffe03bc679867c90e701bc672867c8fff100c6be47e78ffe01bc2828a991a0e33946798ce103221f9a3ffc0d9018e01bc21383fd0c7e33946798ce103061f9e07791de8cc3035c06a866100111f36049809101aa01bc01287cd02ee3a3a3e6c093012e031c037801b10da02bc1fa8eda8e7b1a8c93645a3836a060c07f87f6891f0afc6b343b181ce2aaa162c0a702c60514110815707860b141d887e120f201c43f0906f01fe0364063806501da0cfc33c91cb0fb24234282842707ea423c845886d19a6062482b43b1858a08841e18157007a029c0b1814500e20ec48378f7124221a84072906107d241ac1228fd487630b1405381630442055c24783b101ca03b47b943b18d420fc41f48163028a168c1d846a181b2031c014801b084e11fc1d143b1807a03fc7b983b12422418a2d1c03d01fe0cfc33c85a31ef2484404b83671b763dba2d1c33f18be19ea247c2c504420f0c0ab80a702c6051407f90790c3e0cfc121867923961cf443987d91806230c847840b23b90b1607582210786055c01e81450b461f34350848f01b2031c21383f50fc2060c0ab80ff0442019486d809708060d9c90b8b510e5a0b1c162865b03a2246a247c7cd078600f407f87e71f1e123c1d890a08fcf0364063842707d21f34075803d1d3e1a8c89b92470cfe234444a92111ef91a8607581450052006c27c850508fe1a8421083a28d43060c07f86a10fb243722d1c2210786055c0a2847b030603ac01e85a30ffe0364063842707e20fa40c1803d01fe01c45dc888d0fce3e02446c071153e22325dcc40b0806432a54fc091012e3e22446c0eb007a01c40328b51246a491c92f88d1242201fc1228f7a8fff0364063842707d201c40328f8501222344864868508161cb22d1c0d9018e109c0c180ff00e20fec1fa90c5012e364a247c0eb007a006c0138e9f0d46491c24780a287630744120809101ca225433c91f51b760ec41144225953e1a8a0e6c0ef1af9029e0538157028a045c44691ae814f08942d180a70d561cdc110806f1e460d840388f0500e6395c2058db4814f036406387ff0a22109c03782250ffe144406380711e0a3b2c0ab80ff18063c8467b808f01aa073474d80a707e618fc1a981c8839b0ff40e647ff80de08940ab8ecb01fe3b940c1926c839b144431f83530399029e110806f044a3c9c201809707d2055c2d18f2300960d8476580ff19ee023c03280a1014e0ffc31e867d1e2a3b64074818916a1168e0ab806f044a3b2c07f82210fc23a6c02185a307d20fc47938367014e1a8c3ff818910da3b62053c07100de3c1406b8065004e491c46f8f0f04b6098c05380e91e291ffe112806f02ae1fbc76547c7808602440c188d101ce2ee2332c1830f8623422d1c0d9018e00a400d87fe844b089407680e504420f0c86987e11f1908960ab822504420f0c03885a321720cfc86945a382ae00f4112807f242245b2112c6650f8e19ec92386790e7a055c01e822101b2035c0638071004e1f8411290251ec6144421383e907e2411c05390430816154c2d1858104c6096c81742258cf2472c0ab803d0442036406380ff0a22109c1f8926d027e02f40608189044a21b482e422587d219e439391e10cf601c4032836707aa0eec32d8487044a310c82d4ea983061fbe07f926c8f8f01bc0ab811702ce19ec9238221078600f406c80c71d52109c3f683e907f63aac3e384cd232a3eec3d687b50eee1d8c3f784fc9d57403c4688f629d5319fc35f84f90a0a1f1c8079045030e06d23e3c1570cf2472c07f87c7210a1f660c8926c8f8f1f1c0ab466584420f0c03890b90d021bb433c91f501ae01cc03780271cae434c2a98243053648fc131825b219d08860ab80d5018e01cc038866504421f6485d9041029214448a390d501da0cfc34086ed053e0d1c0e44c5f807a258e92380a48fff330421347e1818e006c1fd80ae8fbb09b4051413b832204ea3ecc8bb044301cc110907b02ae08843328073202603fc08b920d00e241c419f86790cf61a7492380ed007a019409084470fb242241c2837f014a237c7bb9075171241a46dd80970fba0fd484847d980e600a400d83a307d20fec0528f768f9b03fc3e647c781fe1f1a3e6c7c7067d1aee8cf833e8d3f035c06a833a8443035403980250442060c0c08177201119f6902863e844319940ab814d01d600f406c80d5018e01cc01287e1084e0fa435d896318be1a7c33e84c909860fe48bf87d910521f341bf82210d1223447c882430ffd08860a680eb007a01cc032925f00fe0cfc81b921b01fe057c110865e8f9b035c06a80731f36412c82f88d101fe1f3434490ef2436300a753c8d10e3a0cfa34fc0730bda231c6c28e651a6203fc34f8389107d317e06c80c7084e0534039806507ea0ff433e8d851ce6025c71a8e7b080e3f9233ec07300de19f431f496381b2031c213866500e601bc33e815700e238244b18f8716130ff431f496380e601c481480ff01b2031c21383e9007a1f9a35dc0d9018e1f8421383e90cca) (ReplayFast.packedGroup 6 0x3afc76881010302002c24a8e23090e3b4c32084f6844b01bc7648ec101de0fa4013863d00ca3a341ff8793044a3afc2a68c4309463b4a13cc0a700363eb4037815f0442055c06c80c700ca09e476080271d9a109c3f083e907e23a34768804308060d9c46886850e4e0f542438c430f263afa13cc03d01b2031c21388bb07d209e43f082c51eb24844072900d2016091434342c58fc20364063842707d201c490882c50a16090412290228a170534075803d00e201fc33c867b23ea491c4688f5d1fc63db2162c14d007a01c47ad90171d4e406a13cc8bb01ae01c48089027029a40d48288243067e154c33c91f5247e44cc8188279203d006e0af80a70442055c16283c30036136c28586a180de19be2be863e89b7231c6c0401b8786141428880d701aa01c400d80b909b605340c28187209e4124815921106a20cec81c9021057e090c5a744db81aa009480a818d02ee401200dc3c3007a141428880650036404480a87e108123d64806809101ca2d4492392110fba402a00dc3c30a0a01c403280eb029a136c00d866f209e409c204886d206a401c19f8093233d19be03880650fc20fc47ae8f6b1ed2102404b86bb1ec1006e0638029003602bc6608f6489b70534075803d09f201c455781b518460fa435e826324be01fc45084db0486091480b44db878600a400d8cc120690b16282851100de057c11081571da6153426d87cd058a3a3226dc40900de031c00d87e1015e21b476683e907ea3afc1b08ed1020212541ea91db02e10b16037815f044214442828ed30a9a102476081570086039c112c06f00ca3b245a892470fba028c76182631141009e06b806f004e02540488ec710423a320e1c4c908c1057e0ab80a702be070c162811701b2031c30f81db890a10d423084c9084d070e0af80a702ae0df430f81db028e1fec7d580a70c3e057c0ab81db028e060c07f803d044a121422381c2844b13e40ed80eb02ae029c30f815f028e060c07f926d24361af40dc83470601076e014801b09b63efc053861f02be055c110866f03b60df411283c90e721ecc7dd422582ae00f423981570442029c0af866f03b6187c112914f1f75136e26d866f9176029a26dc0a70c3e0df40af822102ae00a400d81db0ff61fc42fa86150f5a1ecc3da87530e721d8c1e4803d044a11cc66087e907e22fec3f582d5896610ac227422581fe1fb42428501088e08943ec41db8c3e231c07f811701b2031c038806f00ca052476f87e11d223b8c0218da509b6121421383e90732076c16a44db80de01c476f80910cde019427c8a990a0a465c0c884090ffa485439f82bf058e136c773864123ad19be037866f0b511a7e8c786468cfb010c55743b383a2234a16ad1451db90b16239880a83b7074411f881907661a2409c8ba882bf055c0538221058a057c0ed82d48cc345c487c42d585aa058c0a286a107d21982332cd950a051986050806f0cc23b8c6d286650312063c76b8ee7004a3682332c04301fe258c39e4661808603fc33242d582c6051407f806f0fc23a8474880970806073474c41db82be0fc4350415f858a029c0b1814502ae03fc11080d9018e01bc3e6815f03b6060c16a842707d20fd43308e9d0f862372330c0d9018e109c1fa83e9030603fc037804b0cc2102c39e924711a23a92330c0d9018e109c1fa818300de198474c80ef232119860c180e723210b762e385c108e10b560a281630f9a076c07f84f90a0a11fc16e804b05aa060c03783e907ea198405d8409155e3a8a330c06f00ca19843e38e988cc3060c07f806f01de2abc3ff8ea285bb060c0378f191e6e03bc2048d7c83b7076c07f80c700de006c77182dd0a0a3bbc0c884091afa36941fa80ae85bb01bc672866106a2036406b80d5018e109c1fa8ef1081621cc621869f09460d0416e86508cc300a406c8c11018e2a6421383f30c7d076e07f806f03b60d8433080c10176102c3fb867d0fce1ad477847e780de3c7a33ec06f1e61076e07f806f1dd23c64796818301de0d24459415f84420b143e680a702c605140ab80ff00e201bc032815f03b6100c1b386611e0e3ba478c8f2d030603bc8e4466181fe01c403780650096198476f8ee31dce063c60182c7242e1a8c6d2865b11be07447708b891db9198602580ff00e201bc032818305823c5c7818c03058e1a8c90b865b11be039c0e88f0d1d322e2477b42c181fe07320edc07100de01947768f0b1e3a3cbc0c180ef058e485c2058f3a82bf088416287cd014e058c0a2815701fe035c038806f00ca009c0af8eed1e163cd478e818306c2012c077873d248e196c46f81d11e263bfc12d826304f6028c750415f814e198411082c50f9a058c0a2815701fe035c06a806f00ca100c1b381db0c7618f41a8867d10da1f9c025833b057e0b0441486a302be1b2476b482980e201bc032865b105220c40ec81d31de520c6038806f1e02074477a482981ae009c410c27d04b51f9e20180ff00de1f9a33ec63d0f9a058c0a280ff01b2031c03783ff084e11fc33e87e79e323ba40e6c183039919f631e83ff05a91136109854885ab20a41c2882083b708841b38403014e198416287cd02c605140ab80d9018e19f416a842707d20ffc3f384c30992012c6218829106211341c48627107e21cc23e81831052179c162814502ae03fc038806f00ca)))) (q (q (ReplayFast.packedGroup 6 0x2cb61038b2c8a57183c29585de9ed3081c1018a7e9ecf293c2588a449ecb2e4425a8ba49ec701f40a942318bb2173c1184f5d8bc6202a7acc9c1096226fa66dc5e319b53cee5028f398fa23b7a59cc59116713cd64ff84b1140108c611885689e67178c30b4f318c2a17cc2fa8a5e990f17cc2fa8c869e5f06bc4854adb83fa2b6a796c58d0b2226a2792cb8113b53c7e51584b9149d3c7623b89709e370c7487b8d9b0f5613ec87d87669e33292425c8a249e2f2804789c4b913f53c4652884b914593c2e4e084b913753c2626084371e0f018402e8460965b17a45964a9f8b1e1634638425b953e096a781c4d11de53bf677e8a2e9e0345c430a4effa2a20bca77ec4b1146123062c688c11ce93bce64091b11dbd233e467877c94db081c1018a6c9de3108c0704eefa26239d2776c4b309762e3a775c3851a91114608d8450953f149c54f4ee98b260e2c6a44ee78712113a771c061074d3b8620883e29dbf166c2fc864690c30a8c4304edd871634ea76dc1ff22093b6625984b714793b5e08d882088af382c22b4ed589761c1a769c4b713b13b4615185fd0b7d3b362b58a049d9306bc3324e918e4a1c226f7c6111bdd35262f38d488583167c1604b819d2243da3adc4b713811ac63ad86b102a52dee5bd8b8095f72bec5804eaf86f23aba763c2071a9b0a8c15b444d8b1a11321bcc03500460de2640c51b0b36160a5a1c5910b1e2bd2596cd4d0c652cae59585950b262cb2595cb430b2e3202226c5910b1e2caa1bcc37906d611321d1c3a30a913b167628a1f097228c2762c4bb096e288a761c059015d3b062c78ebf8bea3a9a75bc77d0efe1be43ac8eb70575383e07a82849043383c41047e180b21f8275ec43d1a593aee2b589c496f7166c5bd4eb78b7a115275ac5e710153ac62c7858d14493abe20883e09d5b080c6b04eab8bd22062753c5e90c2d3a961b8841707c13a8e2c687149d4310ac6b54e9f8ad639c274ec6250a2e163474ad1310a713a4615191d29d1f189428b858d216516262c4888e9d1b148c30685de9b5f18ac6d74e8590d6185273cc2a119c5395e8ba90f89c47188c33247c3813e00dc09587c29b6b13fc8a786149b5f18242ef4dab88ee04aa6d3c313156936962f185e51765231618c891a8017002c46248b5801622d26cdc31d123536660cd8340826300cc01181309b2b045c15c4d9382360ae266bc58d19ad35fe2fd831d0c9135ae312851b0bea218268bd16514f533c6950917505e51ff620e8c0e8fa31ff43e84ceba2ce1922410c6150f5a45cc3a9882099c7474c87c4cdf8be6337a670c7ad21f1336e38a86eb0f5a455c67d4cc1a21a303a62fc47d025d310e30f8ee49847046c486486b90d61eb2601c4410bbd30062208d2c9777046c47c4bb98bb204525d7c44102292ea626888c296d30d3c3fc8614969f008c10c4ab58bd618fa557c05d05112aae8a790f88b17146c2cd858a953f07942a44a9981ae00da4b1cfa921ed246e67890f692070e7446fc2110a91234e2f185e7174123463d682f2918f01a46b548bb8236240a459ca590ef30c6c3bc488b8016222a450ccdb21f1225601b881f8016207a446ce07057916262f2858890e706bc479486d8c021952423c10b026520fe2918e688f2b0c643ca4831832a07222c4c6250b1a1622414c7fd0e15208622885bd05710c4631483108b13145c2c448198c4617cc30b480b975e43e2403c6290c4a2da23ffc6230c4a2eea3fed2a505e51fee2358d9e8fef018460047958c521e5233ec0e70cf91fc6048911e808b011440c47ed8b1a39e23f5c5ef1d090556079815487a7101c1e9472983261ca235ac1ed0d691fa60b0822082af06740ab47e7863a1d9a3f0c0f5015d1f762598d1684df066413745c381ca170a3c8c0930c5a025c6d591491b4e02546cd889d1b3236bc2e985cb0f211f36316817b006646a406e8c0f03360022078c19d01e11f1e2cb880684eb024404a884d100a09d442047c386d611823c9c093012a33aa3c8c5530ad2212239fc6230e0d1cf62f486290e0d1c9e0f1823484eb338c10382750f21161e31285868d770cc489346b783fe16546b046b585b208e2350c1e304711a7e2ee82e88d0f03d4059432784ca0c9a337c4ed19e9153602e81328a1712cc25d8a2089430e2c1c48ab4844b00ec11240f182261282027c0f1009d136e21b84a687ab067409a433b8a5600da162c5f30d3d09e60f586b6844b03946bf807e844303dc046415f86822f3419d41578832128c27b40d981b2055c4cb82031351055e0fe81ff138503664bd898f040e25f2063c03d01da01fa053c023025501962c98536804f164c882401b8aa608a2005c06f02be029c11080d5018e006c005802700ca47b4760406581b2031c21383c3058a22ec1fc9010804f002c00d815f0442055c013803d0786136c11283d50d420fa403284c318860fe41f98f65200e4134048827887ab08941fe82c58786136c350422581b2031c213402780360364063842702ae057c03780271d1a010c048800b044201941f4822509860fcc6218ed11d7e09e62018792844b01bc66e866e804f057c005801b00de33742be80d9018e2c24213400b8036057c053822102ae036406a80c700e201bc0328fad04f20df41e1804b1d8a3b04013842707d23b2476a80ef0816154c112886d07ea) (ReplayFast.packedGroup 6 0xa2c11a40178022005c30c5145941629440d7890ca2670dac7dc4f73881a13f246dc06900d60b4a181c2d3060601a446d4dcb897e1384253466f898219ba294cdcb0b5a14a26e5cf730c2921862f488608437018410d43258bca372c2d685ab1d290c0e16782d3031e49b20ddc1bb065e0d6a0efc30303be0c94156511f86260d6288cc061208537c62f28df09bc317ec6f08766a21b07bc11c50ef8ac64452875c1910fdd01be07c806f033e0d12874c09d051603821dac40306ce0ed2872c101030205c21a9c3530c7d436e0c88142a19f03e42829028a193432438f44db8982136a7d7cfaf09fd432e18b8faea08b0c6486245018f6a1d8c0d885009e5341148d18f28a19324ac862c2a50619430e15582cea16b05a43ba50b3887a13b423850ab8bb6173417450a38c520a942df4dbba2e618a415285bf0e2a12bc6ca4bd3807e36ec5e9509985560c6416745858b1a1ddc3c58d610b0a07d48bd50918bb60bb2664c1a10a91062e0c58cc89d53051c75445858b1a161277ec62b241d3b6676c8efc9ceb163473a404581d2011242fc0e710bd05561aa8154973712fc5cd50618c4641826d2c5e91b49391e3128e46a11f01ac8fb4fc780d2485a363c0691f8d0016363867f00fe001411447d389fa1f4c8b4508d896a1baa845c05f025b452c09644e789ce1942844c335066603827f1cfe3206142162688766a0f7026404f83fea0f3026c04f84aa9807035c6014f9b8bba34827b2cf9b1ec92d7618d8b5c9533034454c492f863624ba83ac19f068141c620884268747149c1d14fd18c223f42675c31b19d61b0a776c24f04e52e6e26f8cf4971b3bb45cd84b5171941be8d58ee523663aca32ec64b0cba141a835c2a520a141a623d8300a0c7080436150618c52189461c505f872e10e4230505d8b2e164460c50578b6245a2829c26514f540be7408bc08f630c6c8174757896e1d5c1f685b50f6138ee8668e3b213919962cb84b90cc9410e04f90429d0318b4740505186360c3209ec64b001204f430d4e8181ae12a621e8e8082df05bc254437986f20f82827c24f06153f7e0648fdea09b0de4607465da35a19741338642a097032c5875049833645fa667c031199d410e1b580368747008401a83a2a0830a0481fc6d306b104f68d6813c9823160412943df982200221bbc37707bd1bce37982b6892724ac3d284930619234e2f488d2a047408c6909039851e08da81bc41b078140d62fd8d2aa0630c6c1a6502f9f4a358c36150119f7212aa307c60f01ae177a5bed01116f93b2625c8ec8994f329c77c9159212940ae0fe86c2a02b032c0648340980718446014ea18bc63a8206bc2af2055035603880d701a935ae2f18d6a994f329c80a502b856200da814c415084d3f960358fe4a04f0c040474fad835e302e25c850296fb302c1908bdc96f72dec5be4cb58b1e3eb2653c245047e3c12466c61108820ac42ef464d8c9a233465384d11969408e30882e8a0430a9467143118bd20c4280bc31b061524f618c893ca02b42c48ac8f14a0270acc1b65011863a0c6c5e7500d821a043c2ef41cb819a03740e54d178d860c6c68b500b854a0a8c5e34e1d9c3a0bca804c2232299035606a834105c5401e1c48eee9fb33f6415b4f77840e3dda802d09d215a1604855487f9df2407484a909f214a21fc8325003863a0d2a7ffc38b1ffd40062718f8a8dc71b8c13b4fff8712316271bc3871c6d20662f18f7b10322fda7fecfd323693dc608b8f908a533dc429c433b8a520cea76dc5f71db53fee1c984608a7b165429e4edb8a2e163476d468d8d1a14e229ec5e5040e1bac3b29157057a0adc08b85bb0a7a11825a6c5950b1a2d32346c74f0d193fe63138f7a90c317dc4304d938546364a29ec37d0a79161628b85849c37080c70d4eef8c4a3bba371c6e30efd3fde0ff89109feb0e2416a4e1b9a9a38b470d4ff3840e3fb68db8e1a9be31c1c28b8df09fd745ac7f1cd6305713f8611185568e371c6c1f64b2b879a0fb2226c44d16553a762f28e9c88af046c22b4fdf81ba109a7eac5e310313a460d78e910c653f4e20c83e29fa310fc2ef4fcf8eaa0b527e6c6270c4a31e27e4c5bd1f09382e08d8e0b1c253f1625c84b71719191e38a87cf0c8d3efe3118625197d3eee38a87cf0c993ee620c83e09f6f133427e4fb18236384a7d7c4cd0ca93eb621583cd0eaf0e1422783ed0e961d5a68cc6251ef52e562fb8d1905a92d0e8a88614964f2c9c2cb858f16692c9e6398591164d2bf65a18b9515f9126e215849a9bdf16bc6a44cef8bda37ba656c6251959185e67786f9056e16dc2d886169f5717dc2fa8be89f530a8c2fb82ce9f4b0a4c1a54fa38be617dc2fa8bf8972b165c5ca4f9b897212c45c74f99886a36ba7c8c5e922c532ae3138625195533be3db8cee8ffb1ff41ff4f8f87323e261b583e09f0f17cc6e84c899912163c2c88b2e99132d342cb8c889b2b10a42de8d949f0b07f415b4d959b2a11827c0c1e7042532b6311862719593df60fe8d4c9ef717dc7534f79897228a266dccdb0b5616dc6e84f7785e63dce88287ad0b7647427b8c5b1236d3dbe31185f30b263cca435c86b21f13db61018990993b38b46b04b2d8b2a2cb263fca550b2a26b253bc207040629da63dcc7b096a12c463f4c7b993a12e463d4e7da2ae39f27b5c4d11dbd)) (q (ReplayFast.packedGroup 6 0x3d021dcc1f104c107ae07780ed1e821fa4745418b81da463a008c01101924a341dc8f571e7a062c3638f508317036c6c78563046d00467ab8f3d1d16062c3958f41032e3d340cc8f55032a3cfc06d8011046e08d42a582bf1eae1b2435487310f3d00467a081971e9a065479f801103d616747a3472b9eae3a2c0a592850e5600fc6528f428e57052c008872b01d605fc947807f001a2b22947c18b00ce00440bf80eb2415167618389808773036c11a80c90b39004679e928f07723a2c9488010a51f032406d823500424a3c0a291f31d164a460c58f56a51f036c11a80210192448400843b9877203242b18f571ea21b1c946c14501191b1e15f87e91e821b1c8d3c0ef1e910ee606480db0b3a08da0dec40b1ead004606d8e8b002234fc0a0c1411e85004679e8f570ac63d442058e8b0022036c11a81e31e863a2c0a0c2451e9100467a8854b02fe0afc0a086ab0e6e0ee41dd807b002200547e3418b8f923d049428195032e3cf479f8f4d03163d142d381bc8317052c7a080690316169e0768f488317065c7a681991eaa191420681951e7e024c0bf80db24fa07848d387470b4e152c11d8dc3057e062c7a3472b857e451c7a3809501b608d40f18f43004208ec06491211d161e3c205872a8d8f05fc20586c7118e0254945c0111e8e0eec2a58dc2994b3a2c07580db03c644bc69f8f510a963d5c2058ca51af23d3a3d4d147012a3d1a395c5631ea1186639585a6845708ac0a0422d831e01a41638619246a4854940801304591866006800f0f510ece04a81d9076618647a1824324263a2a943cf57250b102c20692839ea2119c7aa4a6f850609941228a6e81130d249518089057e1b8479e8f3f02963f1c07e81768f93052c79e429984ca1f2414c527f802608a293dc23f1e9149e60bb8f3ea4eb025491a436d80e23444687918f00fe3d0c01c81e3008200dc1b68f4e9f133e24887512583223cf26c7c59d019a00d42b183c08dcf007c892430584ca0c1214ec581012a35bc13286db24821d1c3738b511b1e0c7c14e52738e4e3d0a938c2db1e953f6e04a8fda9acf359c79f501b847e090c7a186a51d153e260b28f4a986b0fc47c441cf80d618648d081cf03b2098c12c8f46984b3d34602c18f1e791e661228f428e571cac3cc4bf98aa60d8420583ba97ef47b40704bd98c4a3092326c6490be61932598c5950b262cc25ebcbd9186a0c645fc4bcb97ee312c18c8c30928f251c5eb83211809251e18e831b179124f65ec831d06362f2a49ac92f127a251a497c92f12693d8687b8bf69eb73d6c13582651ec13d6e7ad82672035258691e8960a4df035c69048f191e2268c08d8996984b189c3148c2485eb17b417a526b8ad215ca933c0951f8d495e8e587eea4ab0f847dc83e501ba05dc253525380be04ca928c0570265493e84d88f3249b080c477524984062b7a922c3011a41490e28884849263241c51a811b1389127e0ce849f235124be4978930a47b308c4e55233a46623ba5e3c31b063a2f1a91bc4b7131148ce4c681af1305456e0b28658956304440bb4a87950e29b45584b238b262c8a7f1c3a7006a086a7e0c021006a0e9a0e4c0cf018a38a40e4482da1ee456c8794825905a12ec25b8825084220ea465c4c9073241ea464cfc1119612c44644fc1896a12e446b4f0d854a382a0b7c62d01a6033c04f809b02dd3bde13582671f812c861988b209d1f17947474e99a0fa052c81e4e97854a3f8a749ce971dee3a4c1328e989def099c1358ef69deb093c71d4e979d2e3bd41368f0ca45f10f4256522b806a00cc15941a189920e640d08d289c37163470d4ccd93de12dc4f544438066110c6669167094948a651c84b7149d489e31891d0a44b12dc519522393da12cc4f552218c5618fa90ec9ed096227ba90cc4b913dd237e1cf88dea42f149c1078d2890f313b443c50c9863643248184db38ac615ca38ec71d0b852eb62c98528827f03fc09f4b3f94b2080c4ca4af7951a2eb40ff8af69267018449983a695b7090c6d94a7794ee2b6c59f5211840626322ddc5bb056d47562ca91d4a41b02a4144520587f6332a8fbc18f0fdd3bbe2c68eeea3db13cc32851e59472046c4e451df840638727f0c5fd1fc145ee8bd90f294eb0a9453a51dd822e200a8edcccd23af0f5425251d5840e14a269dcd3b1a090b862ef856903de0b82454c02111510b8614782e10469474e02b80b4a3a3080c2944c03980600da8e4c60909ea19521bbc43d06ed430e11190c29d9f019c76751b58c6e0a0409e4ecf80d201b47674b0d83c62c3214cd18f048a0a627bbc5f30b2a3dda8d9c5ef0c5a130431f51b18086039c051859711b946be2f489c8a35718f41424aef962a2bbc1018a6a989b0f7c1b58008980f0c84155830a924b179c2f48924821f042c08784a697b33134603832117b142662fe8223213146965718a8f040e29fa5d9c1fd03fe2eca8d1d1a316ae07f458351a3840607fc576519f80a63e02471c8e3110a081c448518f807e463a8cecccf025500161218004a33708ec11b82df03dd465e018812aa32b40340954299a3fa0a628c8c55f0bbd463e122807ea3031f3426e5171807602027c4c4111f11456600f9158a2db0aac1865167833a05da8b1c061006e0e5c10d515980660e92809c0350066404a8a7ca4b120e06bc502514783d6) (q (ReplayFast.packedGroup 6 0x3a2c033923524363cf4008872b1d16005c00680fb1e821e9c93c401180723d4420980730e563a2c7a480111e8a090c0f5800d011230946c58f470136152c88b8f4f008204e43a0925f250201fc04186cc827300e47a884130136152c1e0835f02723d4c7ab800d00e602246128d8b1e8e1604943801707a60f5c24383e911b2050c7aa818d22fe3cfa0a1c5091f4d026e09c8f531eae00e47a88413001a01cc0448c251b163d1c2c080111e8a4a1c7a4872b1d16090c70b923e811304e47a9809700723d44209928700e63d240088f450e563a2c12181eb001a026c7ed80891b1d026e7a480111e8a07ac09c8f53012e1cac7458067250e3d5c66986e500723d44121800d0a96445c7a780410136482a044d2871e9200447a2872b1d16090c0f580890f3504e601c8f511aae152c0088f4902723d349438f4503d608b479e413980723d44209928700e63d240088f4503d600346c58f471aae152c1d984671e7a06447aa40399e7a00e46028f4d001a06440c18f551e823d2c282816323e1020e09c8f3c80733d240088f4503d63d5c2058174802300e41458f471eae3d246888d0f00223d442b18bc51aae0dd47a9858101061a847e886b51e95020e7a3872b1d163d0c1418245031100460088083186a3d4a041c03905163d1c7ab801108160a3c7a68f4903d61cac745806701060a747a1408383c635e2008c72b1d163d3c1e1808300720a2c7a38f4900221a845378f4280231cac745803905163d1c1478f4d01be00447a08f4b0c3e14440b181da810700e47ab840b05163d1c04a828f1e9a3d240f5872b1d16152c11781cf1ea630d47a7804106c20f0c0a18082839f3d5c7a380950e563a2c2c0836702862aec1e18f4f1af23d0c141818984ca29f20a1c54b081607ac3958e8b00ce09147a18d791e9e0f0c1db9231180a48d201cc0711e9207ac3958e8b00ce00343c08f53012e050c7a8803908060d9c1228f431e9634fc3e5854b1e9a3cf40c7866c828701c4006841301c200bc2b18bc4807301c400681431eaa105487480e100723d1a0a1cf491eae44941b38403012e07ac3958e8b00ce48d491883bb03d61cac745806719a61b9433c800d0a9634fc7a1918f013705142ce928924c502261638f3c80733d5c2c08870804b07bc11b40119e92093404a87c91f3a03ac15f807100ce005c0068011048a3d0c04481e30802009401c808101363d3c0308142807310040388017007201047a78143a08643bc7a984031ea100961a4802481370f0c3649282804b005c00686790e261b8493c40118f923e7415f8f4903d6005c0069271004a3d2c16f82d91e7a0db40088ac8804b3d347a3809b1e7e0c1c432401b830e36b200bc03302863d4400d8f3f002e100420484031eaa3d4c2518c0e802f3d5c7a481431ea20a447a2855303123d541a281cf1e7a0094015901b002e060c6638f40868b0a447a281431ea23cf41a285671eae154c1168f4d051a3d247a3901b247e1b2c39b8db717f23d4c8858f4e868b3d5c2b3801b1e7e06247aa84a31ea6121c1488f4502863d4479e8553045a0f6c7a68581051a3d1a148c34500363cfc089811105210d161a28f4903d63cf41478f4d031e0a2c7a38095175d0d1600d8f3f022600cc00f8025005600c46888d0f046a08dc2af860e839f0094015800d01c60d120c4c1431ea203f479e81cf21b61aac39b921b03123d140c880690ace485493a928a839f06247a282bf0286133400d8f3f022600c4433823883133d247ab81eb1e7a06440a18f5102eb154c80d80178e6a005c1dd401b9eae159c0a18f51081605d47a285531e7a06240498069254607848dc87371e92406c00d41758ace05d465280310f3e073a652c143083706f47a84175806205d41479271046905d62b3854b1e9a05d40a18f511eae102c0e7cf3d0126062407e921482eb050c7a88f5708163cf40c4809300d203f40198031057e3d240f58235228e2d440f080df1e8e47bc39b830702ea121c6078f5306ce0eea0a1cf3d006634446878143032206247aa8f3f0836044408985608287423c7a28f4903d64a1c652854b1f123a2c1218fdb1e8e3cf40a182c71e9a0afc0e78fbd01260d1c6b34fbd83d6073c14f800f1f7a1ba2847c56319493e2600f8f889b1f3d346c58f46994b00cc5e241438826007c0a191131d15050e7a4803308820f0479e80fd001a119c7aa8191028644dc652814502963d046c1c0fb110532960f5854b1e7a344468780051e8a15440888f571e7e10348ec4baf81fa00c490a879f857e08e22d3c2b1175d006e8a9801a8acf159c2d38e8a8acf1fa48d38f408aa315942b385de8523343c688860d232108c615782310a55004607e81771b0500362a88e8b0fd23d047a480ef0aa23a2c064928d00223d141488f550d923294049800d1e7e066c79e8f4d0f3e0b1c6c742919e7a067479f819f1e9a00447a282c70522363e8e180111e8a154474586a51e8649ec3ed4ca580223d14035817f24fa44dc79e85511d161fa47a080111e8a1e7c6c1819b211e3d323cfc17f24d91cae8ad8f4a8aa315447a6819703363d0479e8d830e561cc689b86a68e5715447a6819f1eaa066c0cb8f4101d61b2479f809300223d14035817f24f91b262068f568aa33cf494880111e8a1544363c2431e9115460088f4502fe169c2a8459d8f92) (ReplayFast.packedGroup 6 0x34ae0cd8ab09a3b2d8c5bb9177176134462c98bcb8b1e29524a3c9471795343e0b48d1c99f310f42768609191e334e75284708b9317442e485d70bba0ee25b6cdd116d9100620084aa997b04440bd4cb586421d9a537c59314dd155e2fc8556995306bc56c4ca5830648ea221c4b71dcd0f761ee8442994716447764c9f8806478a0dec4f90379326e2648ffa8cbb47ac32e4c9981ca45c20ddc2ef0375323e2608cf898ef18248f64c6381ea4812249c62909251d5e2f3875698b716347f646178bd2185a61ac5911fe530961998c26895318b42544c0586260a225ffc4b3196914ae157852a97f3104c3d444d989b21fba5f5c0f319952ef602e916e8d3f016c1b583f70749173e2e7869e84ab064c3228254975f0a3c11d4bab921206bc5034ba589720e2c69d4ad9a0621fe63fc82f295a337bc7994ac98f5a24ac8b64abb8bfa430a364c6c905112ae611182488b673ccc30a85b321252ade2918d2894df12ec76e493789763baa49ac5e50a2a164c8988e62925f17bc6ae490395fa3cca46bc31306ad221e0308fe290e33a647904867a10e411c0a58f2a90cb130c1ee839507fd218e048806701ca3e7a405c11117dd155e28d859b0aad1f2e2f285e718b5128622f84a08f9302548c447a98a221ee202fc05f1779123e2478f5b1ebd1e9e9158372825b017c22f812c8f3f117c09742e785ce0ba414780248f3741b43ccd02502963c1211ec28f04791e062fb8f328e4f080c39347358c520aac3d2473189da130c738472b856a4144080801689f7230c27d90e6802f29ec82880171add1c9e2f487070c661d3c37c85bb0a710546034806702a11b9618d8fd505e6230c3db84fb0dc91c6e18d86e311851b9639290308d9737843e787d522e624ac39286cb25411b8e26684fb19ea05a486446e18bf60c7415185e90c461c5431987971f221bf438f871109a234ac365d03121ea4142364c21517ea0862363c4b909f91ad608d89fc8d571b0c15e811b13d519b61528fd88c1f183c2c689088c1f23bc101856f120e35843bf86f90d8623da2cec58d200d159e2f689031d0114ee2698efe82eb10640ba440182ee05ec0ce84a48007101c00143e787ce100456044a180be04c41d3448f81423d6c80c826d2059106e05082671c75100655b83e7070a2ae21f3c4a1156d0f6e2028d9c87a7164c2c78cbc876f0c4c8d943b3a3ae37521cdc0f300ae02ba1b6c4c1195a298c23a8a650bc61324516858f095e202a1a2cb7d17fd0c9e25c871b0a05073e10181cf05790c1e0ad808a85bf00c400f8216853b1b8c29c4299833e3912148c203045f0a9492c422d8b1a37c20f5c5e9221107a61cd81c283b716cc8824189837a06242fa8c9b1c8a06f456881bd0bea326c0f481db0bee06f45f5818906720cdc46b88370be2164c63b842317ed07a60de8ba5037a17d464d91d103b715ac64c41bd8f8206262f985b10b5a327c0de8ca317562b6410182b70dea1d3c29d818918c5073e716853a837b17cc2fa856b195106261c48473191d05d61b58c0e82b313d469640a78066029a0a1ca2f0283046c4df41398ac6355a060c41107ea0f8a05ec19d22fd026e21b85f308c20df4460408984e20f6415b408383d23df201cc0ef2341005e0ac81708023093c603400f828a04bc837400d81de48d2002c92f126a0c74190893680070d8c6cb40018022000c07d800080073d243958e8b0486003c7a2400180021cac0028f531e8206f47a88f3d1d1600347a280030cf2472c8fa8d570a9649fc3534005880e3d5a001cf41001a3d1479e872b1d16052c0088f49000206f47a880e300fe02240018f4f222e152c3988004801b005c00880cb24e63cf43958e8b02963d2400b801101c6032c006918f0d021bb401c8f47064e0a647a640398d021bb47a4801101c60a6c1318278801f3d24000872b1d16003c3cc401780020afc00b8f451e7a00443958e8b01f63d043bd8f48802f0afc0608f3d0022038c3958e8b001e3d0c07d8f411e92052c89a918e801f0044065912f0835000600780011e8a005c938872b1d162c940a0401780023d140078f3d0e563a2c00b814502963d2c7a082db110d005e0ba800f00023d1400b8f3d0022038c3958e8b00ce482c001803f1f8e3d0c15f809a802f005c049803880033cf4008872b1d1600040a581388073368479f4001807200440718f4901060d1c1f380390022038c3958e8b00fe05d400080bc810700e40078f3d0022020c0a180bc82eb004479e8143830604e607d8f40817b3d2479e872b1fca3a2a041cf3d0022038c3958e8b012a024c05e8f471e7e123c8e040398e561b1c745400f9e9200e43958e8b001e091412181391e86078c7a2400f8022038c3958e8b00ce3cf47a6818f001e48d4940921b01063d141638143002643fa041c0390e563a2c041803f1e86026e0f18011019608d2041cf3d1e9a063c3958e8b00ce0044071800f24161f240418f4081131cac74580410135003e01c8f4d1e7a004406580950002003c7a380891e86079409c809b0cf247d40a187271e89050e163822682730044065872b1d16090c11a8f4481370044071872b1d1601fc07d859c811300e479e8f4d0e563a2c12280891e8a0b1c43140898f5200e601c8f4c810703ec00840398072024c79f8017001a05da01cc2bf1e7a063c00880e30e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf16002843d07ee11f469683ad14ae43e43d98739078a28521fbc61f127102ee002843d0c7a33d469684a50c7618dc0cd8ab10f11001643c810f062600141fb80bb05ef0c643d740bb84c60c4c281810f000a0bdc15283f7067a121c3c281a30e2213e45cd8bfb09be11e423d816905f604bc8628959207a438c7f3870b12c2060c26c867d254a02ec7c982f30fce0fd45f24711821e1c44518810f07ee1e143888a3b062600140d788ff13aa11f42fd8a388e231e1417b8313021e001431884870e22451423e82a514ca278c4108ddd21ee43d456447118f0a0bdc1fb8313021e001421e84870c7a1c440d781b10352219c8628169094e13341b088f508fa230c4f0486784c60c4c087800505ee0a941fb870b254a1f9c47a847d05e627823f3c92b0e3e1c2c37f91571a9a40d48a682b906961fbc11f8bde8e230a9424389d906c213340c38cf502d24114385871122ae1bfc3ea82b9206a35fc0a3840d09b11e16189810f000a0bdc1fb8631087a121c31e834d0e3e1c8c4958763218a05a45cd84a7099a13fc528836113b10bde4d98313021e001417b85fb13950bde17b847d13910bde17b847913910bde18981c7021e04bc1fb8313000a0cf418c88f305ee25622fdc5fb064218f44618615099a1eb467a892b21690fde189810f000a10f431e83f70626273c3c284790fcd1e1608787850626001419e81c714160c4c190812f05ee256447c47fb98961634628478588fa1e143f3c31314111e16189810f000a18f421e83f7939e17dc30a87ad0f56282c49590fb06421dd46878766800b00144f242cb8c3e3ed2002c631059626d4318800508fa27ac1fb88210f0a30ea1fbc9cd07ee27d23c2c785054617ec6e889f68f0b2f0c4108bce800b04bc322917d00091ca60d789ee800b071c19e8fb51fce451400281af178d0b2e19e847908f60bec1658b5317862f3c365c64510410b2e4da812f054619147d08fe705960c745b68c3a8c8b27ac08d88f687ef0a8c4fc881513de27dc409831d1bba1da44618d9b03223aa42cf81b1243d0d8618c82ab0d961f9a0e1c8791909043e23a843d0386043c27687fb1a59043e18981c3128e035431b863b0c7a0d841ee887f0c2210f483c895b021e07a401b80d724de0ba408a82331b31043e4ad89470c7a11dc087843d06260ecc3c283f712bd18662a882e887ef229c04581170a96121c23383f719ea3ca409a819b10e2219c3228729081a18624afc3610626070c4a3843d1a5a13bc4af83f50505257e684889d05c5256e0878572928f11dc49cc31306010fde1fb858d138e25dc49d8cf112f10fde493897112e633c449c41c386260be41898879067a043c0e183f710e3051423981c710e2022c4ac43f7928e16344e383f714c626448ef89f483870d84281810f08ee070a1fbcb7d197d070e31e831310f2256c19e800503861e1485288a720fa0fdc81e48a7838e2fc45cd43f781163c8413183f70cf219ec8e592470d4e170c07e8f93015604aa1fbc18b21a1070e223843d038611cc1fb81c7114d256e223843d23b62fec0e18477038e09a483783fb114d25667f3907d028e40f2453c33d000a3f9c83e903d1f2603fc0ee487f8c2210f415781ef05d111a68ac846086c3043c21e863d06c2045c230887f0c7a10f41b0811708c2043c1b58fb9087a045c230836b074a007c2398cf51fbe05da1b0c36108ce3a9464743618c7a140c67c847514560d8423b843d1a5a11a423083b3014e3ee2234c63d021e10f4234887fa2b21002234c50319f211d45158361087a44cc6964361937627a41528cf11ba217dc5f3410f88ee0c4c281810f073218f423a8cf9072e0e7c21e90790c7611cc22f8361099a11a45168a2b118627ec18d831d114e40ba234c4cd07320e7c291910f08d2256c4af895d1e722562234c313038e0c048374361991e043c1cc843d19a6323c1898473038e043c22f8399073e11d4281861105f63e3c06691f320de23f2087c43d0c7a118423b83610b9a11a408743618c7a11d421e846108e611dc1d9863b0c6e21fc2ed85230f1239a4276836090ff18ec31b88df23290d86189863b0c6e176c29385230a860d8418082e686c30f54189833d06260bec0e3808b047221fc653923320fe41dc807905521023b948368361078603b4049810717a52eae5d58a4c8e57443c83745038c7a3444395847507d233e421e9079062618ec281847308c2417c23b839f0a82071c6b082fb18da0cf40e3854704d248cc83780051af33c84852824521a13586740830101a931b619e82fb20fa00144a9c26920dd140e31e8d110e5611d41f48cf9087a0ecc239847708be029c7528503087a3ee4696450386260bec19e81c70ad6355c045850318da45145be8f2121c221c486f83c312a531b619e8ee5210241f483f8b7d078631b2281c08b1f4618543d687b522e61d8c18981c7022e140c6b089c120160ae26b0c58f06262eaa087c8df021e04aa281c6311dca420483f83c30a06284a395cd110ae23574688858f062618f431d872b0ad6359c6bc8d8f03ea150c6b04d8f8a92173487c8e690f56133427690fb140e45dc5314d798b1e27d26b3c58f14c11cae1f4843d0c7a452c200836b24a90636152831b20a21bc48bb818d0e5535865c08ce305420a9425489cc8577381c15d4d5d8b1e271a69dc31b1185) (ReplayFast.packedGroup 6 0xf74527831b079627244858a61054a0d847f58ef313c2045c52e81e90a561f0c06b8114868b188c5278f2f1c6505ce31e843d094e0c4c0028017099a121c4698623245227dc50484eb06363eec3cb85af149e024c38a876b1c663dcc0d481b110a228e493e8d0d23fe4392014c313000a05cc014810f1fa900a60b9831313ca0d140b9863d087a01cc6ea831310f200141ea811708c20dac7ea8f13103e07a431e843d094e133483c863b0bf6273c06b8e810052045419d43d582e60c4c67889b6868b05cc1898a0082e718f421e8073094e1334189887902e60d143e88d1c868b05cc002831f8dca26d20b9c63d087a01cc25384cd002e0c4c243834507aa12dc38d89eb102620544fa82f3058a230c280859f063e49f423b91ff038e23dc0b981af060241521eac63d087a01cc25384cd1a7627ba1a2c0051fa901ce002816900e613341ea83450dc23f54189863d0dc627044f78a0122ee2fb483546e38be610f425c86e313f6043c23091fb06fa280c4608a068dc712dc37189b5137a32a423b88f28dc712e42f9843d0e3633344f4846123f60df44f888c113e91b861a2863b0c6e10f403984ef1562177c28983d510f2001431e86e11e22294425b8a3b08c247ec1be920714b11b8643c89f9068a00142b3c6291eb90d1600b887914ca01cc2668169002e0c4c002834489d70c6c31187bd0f2e49942d89050868b0d1423b89f7141227248648f2f149d0d1631188d324521c543de87cf24ca27dc504831b20ae4142039c345087a18f4252847106e2105c0398169062621e400290790c7618dc73485610aba13ac15080d70dc243e43d691730dc60ae408b85671faa1c441fb810f03d23a92388cccd243207a44f4456790f227e408b8879000a10f431e90790c523d74788856703d229648e8923715c11b8e49589cb03862d8c8288b768dc30c4c43c8169002e001437189c90dc22992371c0170626473c91446e18c4617a43de9265141241ac4fb46198c7618dc30c44eb86e2105c09c85611a560b8a1a2c8790c7a05a400b8e690ad60d144e484eb17622d542fd8b6289d721e44e580050626070a1a2c31310f2418400b80050bd20d142758a568a071b8c37044eb89d60f1440c44eb985231141fb8cb0868b21e48308345149e13ac6168c470f2a2fca275d00b0c7a3f542f98dd1022e13ac666809b185513ae1fb85fb17a90d1643c84870c7a0d141e289f713c2282453286e306c10f161e285f70c2a1eb449584eb13f2411450544eb8eea3c6c4f243c5939a278c1fb89ce868b1ef43759265254a43e41e28bcf068a43121e2c9f70eea41146294323863245b20e1c9b50dca26da00bc603002e13b432840178626001400b418d8bb60b9a00bc47908fa071c23a812f0c3e18f4301843d090e18ec31b85710ade1964734906f099a13bc49282d91baa0f2c0c68017138e24b47798928831b043c4a1893f128216744a24017802e25b44b38ef312d1005e4928323031a005c0e14323922a244c48c8917246e167216ccab122aa05da119c2a50406316a0e1ca371de628d200bd0610386005c25b8a4d1de6292a00bc31b054a17a43de863324ca1c9437c8e1f254241ac3c986f120621e5c7dd81190302439407785f9002e47fc422859f24f9070e4fa8ef313e5063651d906114a212dc393857114b1043e4fe84b7140103a62bb825281770dcc2b0400b81d20c8a002c005001602ec23e80d594c2163452b40bb801602ec26f84cd10f2043c24286590626071c09786310c3e15bc83780d50b1a241206ac96912ea25e43f985f90fa50016002800b00e3184c2b94005801602ec266800510f2184428184870626035403885db031a230c18b855f05d906363fd8a590b1a271c0c682a5187103564fd80d51a76070c2c68c8a81ab27c42c68c1880e302ec23384ef09d60014308843d0c7a41e42b4807104663bc2005c0bb08ce137c266800510f21844318843d062618dc2b880d500160f14677852305b215a21e2c029078a29442a8d15121f10f1646182c5063627d42cd89f28053282c79d8a06801718dc31d863d0626140c0028879017600a41e284df099a18c421e90790016159c2918a4f141227dc52e8a650bf20c6c3e943c5945627ec1e289e88053001421e863d0c7600d401480330046149420090430aa212a21e2c4cd078a148c64386150f5643ec8bb8a2c878b10f44668fb90801035608780bb09be15c4242863d09de001443c86110a0610f483c83130c7618dc06a83c50bb62ac415782b11baa15441b592532086159c02a8167034628ac4fd89e915b228b22a8c5db0176133400288790a0610f431e9079062618ec31b854903ea22fc10880d710ca15445b88b5f173234ec5cb45519cf228aa1e2ccef05cd02ee05d863d1d3e001205dc3c5000a10f431e84a51a5a02ec09c82e2831b271c87c87ad0f561edc8b9892b21f61c9415c82b713ea06341018aea87ef20a483543c5817610f431e84a5000a33d4696837100e605a443c861120f20c4c75283f708fa39c426c82a101ae2ac405580db0b920f14141858d03ea271c15b86f90f6e43e465f8c370ef2313a1e2c005087a18f467a8d2d094a3a94039837120f2184405d83f71ce2136406b80ab02ba059423e816910f20c4c4f883c506fa018c0fa89c311661fec70e8c4889b318ec31b855105d9)) (q (ReplayFast.packedGroup 6 0x20f432f866a806f001431e89dd1096294c51385490bb214942938bc50ffa056405591a9035600da1e7ca150a9228642918d6b142d03a615a827f08ee09f40028a2f075e03a451d43af89a234ea074c2b521f21eb4495827d054a338c02487ab000a005c13f84771db218a47ae812313aa18444158a0f104e28bc0a2826309aa06a40d89127062e4314185810103a6048434d86d10cae1cb407483cf099e0ebc20744d5a1f21ed43b190e7094f432c27f43058ec63eba15ac27f08ee005c518801704fe11dc0028ed904fa0a943148a3d085643e47ae87ad0ea60b54671837d03ea14d45248549149a148c6b58a4a84ff09fc08b8613002e121431e843508c20c4c00b81c70602254a13fc81f04fe09f415286290246045c002863d0c6e240447a84b1056a241418288ff094e24c429190f90f5a338c3a981f505aa0df42a444a7885635ac48443058fca10d4230905f23f60e7c47e80d719de241c7608908856b4934671427f802e22ec41b827d0c52048c08b8005062618f431b89d9146220ec51e843508c209fc15a8a49073e417c1cc80d7144633bc25a914f1d7e163c52642b5802e09f4152921119c509fe56c8a51056a439a13ec01713de001400b921d0626279413e8477024623dc0d789ed139a184413f84ff0eda1dcc952872505e645ac4fc82b5862e449a13fc4cd09a227e432a831721cd09f64da89e713d600144f6842b1026205400b89ef023a046409189cd0c8a051431e8611243a18ec31b90f90f5a1d4c227844306fa0e141bf89f10ad627a44f989f51ad60a8415382b50cbe196c36a86a3027e09f41ff8411198109f6131827d04fe0ab480c4123860a048c0028017243a27b44da8b950c4e10ac5c08f7b06fa14d443081f513e212262898548860b0c4c09189e5000a005c90e89ef13d611dc47b90f7035e1ed46cd876313f213fc304830488a7146c7f04305899a1942091c017000a0c4c0918f350c5217dc18289ff136e10ac5c08f7b10c218540fa85310a261eb450187531ab61522182c313024627f431e8313002e048c0028435140e045c2fb8f350c523ccc2c6858f13fa280c69989fa82470aac2fb82630632114c87b891b1bba1eb43d587b7028e03fc0c18ea912561d7437d87250d461aa490d90f322da0b3c1a592410d3a1bb435e809521ea076407781cd04a606d41e884b1093210ac1828b810245114e18c82ab21ee246c6ee87ad0f6e051c0c380ff1d5224ac392921b21e645b41a586bd012a43d407781cd099e06d21ead1cb1d510f1637c87b721ed0d8612183e6868b15c4482860f11e50c3604c828285f71fe41a642f7a47a28ea123c473025d06ae2ed8bb8802f11ec00b416d9f360a3c2e740c381a2035c0614143848e01ce17b80731415030e30891f924dd01ce19089ce805303946fc401789f20014131847908e6234c00b80290c820bec0d585f30c2a050c3d687b7120223fc47b87e30fbe23ec039892b0ea61c940b982d5023a0a9418d8e1d15b21bc40b6837f01de030a0d5ca45022a28e40b989f6828717cc30a87ad22e61aac0a192230d9627aa0a1c5f30c2a1eb44959173054a0c6c95083f715b234ec185811b028605ac0d584d50912074c41384931d5615e43e442fb937e27244de89b90be618543d6875305aa0e1421089ba83870d3438f872122e64a9467d4029805206963e089ca805311e400b8473000a00a40a0c7c1147500a627c8029148a24044f681890282371a014c4b300521b2c4fb402982e600a408a4173a30a384a014c2a5096613e44108c23023a046c08c860909c619543f187df11f60c5c01487ad0f6e45cc3a98725056e0b541a6834b06fe03bc49580c3861a0c2c0b581d3160900a68bc8f8b1261005e2398479000a0c4c4ff89fd141226dc47c84b31dad0016189801710f2001423980290186282c50489e5136e23e415286b51f0d030e23d80048053001423d8473173605a427c8879090e00a40b980730186191408d83f7147505ce014800508f62e6c0b484f910f2121c03981730187272c4da880d10120c6c69d8ad90ed210340d281ab018505ce43c8005173605a4014863d08e6137c31d8173100627e20b9c2f31f0e0fdc3d685bd05420a8c4f589e70ea6114c4e683890c2212a441f89f080e7243447983f711ed00a600b863d000a11cc23d8b9b09be0c4c43c843d14ca00a43088d2d1cd20c040394115a3ca242a039c12f0c322ac440580c9011a41bc4854029825e0cf417d8b7d12163f9c81e895902922fbc3738f20800b0c4c00b80050052184403981150c4605cc1a281c30dca273418e84fb1ef50d1608a8313000a005c014861100e627942fd89ce82e704541898005002e00a4308807313de17ec4ec411590f22944189887914160c4c2438005002e21e401485f10c2201cc08a82f713f104564e58a0b13f2278c31482a51ef6371c1e2891b21ea3772039c87914ca293c31e89c91412121c0b989f70a062782014c01710f20014014807314ca21e452889f9147618a425b8eb480e700a431e8017062621e4002807308ee178c21e8a51139627e4505890d0c523b245168a631006045c23091fb06fa482452c407390f22992014c073002e0c4c0148115141105ce4fb89c906c2278208ac1730c7a005c002863b0c6e27dc21e84a7099a46bc6ea9079090e11dc1a288531e3e) (q (ReplayFast.packedGroup 6 0x2d1205fc5950b262cba01bcb4d168a164465d4017840632748e640058c7a18dc0028017006e05640e1837f02e63d9c52789f70c520a9405f8a390246035413f81af08ee242a13fc117254245cc38f86f70ec6293c7b38e97069a299418b86091f5d035606a8477121606bc21a846110a6215c4fb91fb20be0e7c515827f181627843b983190e4a45aa091ca4f0bd21c5c3b1812314ae3e4408b847723f6242c7d68a2a824717a4375876514ba3dc428a84351a06118205fc173006e27dc3148017000a3d9c0e18123017e295c3938992817f048c0b9803713ee18a400b80051ece070c05f81f51c3d02fe0b98037017e28ac0028a4514c22ffc50d40bf838617a40b98037002e27dc31480051ece048c3758755017d048e09187630eb205cc01b8005148a070c4fb837f002e293c0ac8a5d1ece18f431d8637059607d445f89930d861bbc37d909913c229842c78a2b05aa0df41ff87fd09fa452421f84cd1a590b2e0b98037068a295c0918759060a02fe1658117006e05cc0ac8a5d000a2914429885713ee005c527837f038618f416a837d0a9214944c987fd015602fc67f840f13c10d160918759000a05cc01b8a450856005c52784431435048e0b9803701aa1c0c37b870f038605cc01b89f7054a0dfc0ac8a5d1326426415b89e103ea048c182cd671455048e165811702e600dc4298857000a18f409183050a9214940d587fd015633fa182c173006e005c527861103860014522842b10a6215c4fb8f6706fa113c3a9876b060a299463b8653062e0cdc19c8a7b01c209340548282859705cc01b89f703860b2c37b92a0859700dc0028173148a1d6470942b98bf213448b4427d873a23ea05fc31908560a8c31385e90bfa426411186fd0e0219d437f917312561e943a887d50e42353415c90630f2643cc28f851d0a3642141a581191ade1b5436d865f0e8e02fc03685a50ab505ce23e82cb02e6001400b84751db2180c1bf81c3079e0d144f588ff04fa45cc95086ab040615c484d427d835e1c7c074827c868b070c1bf847502e60b2c1e783af07ee0d12207c12303550fde0d7807d1f62046c35843cf930223bc7868988875f23ec507839d9c160a944f342cb86fe05cc002801708ea070c189847d05950e562b88a3e859728bc0e3812f120206bc08d82ca82e7001400b81c3147a11d44f78a3102e611f445d437f800a0c4c4ff8313006e0dfc504847513f90dfe01b831314120c4c0e189e508fa2eec0b9430b8c4e18a45b041c38386005c0028f5908ea26e44de85e70ae2270c2ce89c6822705ec8d48113006603741e08470856b179477741c3806e27220b8c19d235105660028159006e15bc5224159806e005c0b8856f006e0c4c0ac81c30962242c50d8477147210ac15a876b060a29947db8f8a860b12c426884fc856b1d4c221856b14ad070e0d781c3069a0c5c722856f13ee40c4532427d93d640c451d41c389621c8c3b18d4509fe13347c5856f14c905c62b78a4e82b315bc504411d8c120da48f683c0806f047401b880302b105ae02291c72471056600b89ef000a005c90e811d006e056441089ea82b30c4c4f28005002e047401b89ed243a0564394847711ed05660e1831702b2374415c85f10be61bdc18289f882b316c41518615139a1ed4308876309fe3514266865513f1047600289bf002e27044da8313136e3d641d789cb0c12056408e88f282b3338401b8005137e1d4c7098477137900de0ac80170c2600dc242412382f6044c01982b4806f00dc0ac8005137e26f40a28017006e048c30880051eb20c4c13e89b7101a270440483af21f2272c3d687b502e213543a98763020205ac0d882d50096047c34d84fd099e1cb20b8c037002e048c30880051eb209f43148f5d21f21eb4495875d093a126c2668655062e0c3c2bd89c6824700dc09189b282b318dc31e8005002e045c091803702b205c215ac611197a46a406e819d1a5a066c26c83c082e310d431e846106fa3d644e389c30bc63bba0acc88b086a118482f839f1366203c13f40378246045c00283130c7a18dc01b815902e210d4230905f073e207445a89cf04ff10d406b87eb19de33fc0d591a901ba06741e08d2c82e30c4c01b89fd0626001401b89ff0856056413e82a502e207d487c87ad0ea60b541be85490a46281c6b58a0482e3408413e4159806e09f41898a031306080c810411d835e1352074c76b0e3e06bc253916a806f09f41528005056a03a408c8037023a2b6469d84d307ee0ebc0d481b1012605c44178742823b2874523842b023a296421590f919c61eb40fa875305aa0df42a4852314c635ac52f411d8ce6110a01bc0e9056a001400b811704fe11dc76c827d054a18a4091803713ae284487c8ce31eba1eb40fa8777023a05640ebca3f0406262a0acc00508ee290c0028a4121f21ed43b188350c12207c31d86371ad6163c2148a2118ee075c1ca839d0782035c0ac85df235206ac67f41d7800a005c76c863b0c6e15242ed85250ac23edc696411d94861fb42b58a3e806f03a440f811d0232001400b811704fe11dc76c827d054a18a4091842b21f2338c7ae87ad03ea24ac3a9875d0f260b541be8535079e0dfc1c281d7006e0c2c2918548861729547228f8b062e1334185857b0931075e87c81f50f5a178c13185f51ad61e9428981d70a92) (ReplayFast.packedGroup 6 0x1182161d0f505a109e620c8a5482a724245268fad145105467858780829f163487b87ab0c4a17dc15184491d4d04de21a85f70c2a1ed435787ad0f1645cc3bb86250bc6163428b8d411cea3ecc3c0837d0a6612bc23984610dc6071c7ac811721ce121c479804d029e054c0a88137058e0b0c03a879b0f4a09e41b2843320e6074c33142ad809a350428b86250bee0a8c71281fb10c2236c1b281050cce198c36c84330916123466b83230559207e31285f71d6211cc40f49598b1a18942f184f59e161c52279c4f509e520f62cb84bb070a20f2225c44b1ad514ce3c084af0a65255e82e8b16920f241c51046e190e6273a299cb8106fa14cc37049538bd2428a0edc5ab03b513862e884e087bb130c1ee44398872326a4a4c5e91b75251e033920a928b178c8d7429d8b2a0a724a1c4b71e651d5e1c28756927f0c4c820427590fe09d2116c6250459076e31781da8a6f17a476845198c52387a1c0c3810a3214da482ca03120a06bc524487393b206bc47a46e390e627022fdd0f90f5a45cc3bb86250a2e1b8c73a4419945217ec51b413587660f8406e8135083113862ee84e11b9524f61c4838712ad24e61be8e748893178c28b88c1089216fa0bac009229205d4238492da0c23d72494c4b1147d24964ea84b313ad246652184b51451070e2cd81c2922b045c2804913946a12dc52549078962288a3e7c7cf146923ee4de84bb137523e651b84bb14511f5618987d50651233e49e8bd6917f261c2c789909177274c2c789de916b3f145ce84bb172122ce51d84bb1459229e4fe84bb13f5226e76989d485970b2c4c3488b946612ec5124255881a095243fcf2d18fd21c64e984b913b121b67bc8a4c90cf188c3128bfc90cb275425d89d29017202c4c4483b907648dc56348538b9a14c240ec0f30509195618e881d11851386270865490a337647d446559a561952422cc6302ba11823cac47705f913be21a84c1094a12ac3ca84ef156120fe51f84b5144920f656885b58b6a113a41dc4b7131920de25b8a5090531f54140481f9e323cca40ed0f70f6e1c940e1840d1b36400c0c380389033370c140475b8eb626f219bc337224d202e25d8986901317d45a547fb86a218fa3fcc65d00111fce0cf84f68fcf267c2cb8a0c8fbf26ac2cb8a268fab3b0c14247d381ae1faa3e8c423083a0382274c60b067213a432a46f185e61edc39287ad12560c6c70e90530de11f3e25d8a2682d305a46d847cb897e18fa10bc0350046085a3e1c0d91f851ebe7cd80248f2f10d4238441989b610641d9c43709820eca364c3130d911e562f7862d086e177a3c4c281060a0a123c2c4ff145d1e0e2f984b109a22d0a3bac19f01c11dce2598a3e8edb0ac4174476b8d86358c3784767897212dc63847658c46461a3a3c32f01c11d0e06b85de8e531bec7d4471b8e3628544f389b923be2612391d0851a8a0c5c0d1911e8e37019450e4717864243ec9328767099a45b40b484da8d970a140f383048d7b07c412f46458b2a3a42032c06508ea286c50a85f10c8a1af450a80650d9626e48ea899e8d970edc50846bd8d96191419886bc8d971c5c3658a150a6a27444cf8a13137212c459647178c8a01942f79141095e14d43c089d08c8b286c032862b142a1c6c39187170c891c8e31585930e22283238dca15137247444c24717862a09fa388c00504fd1c3e50984b91419147e276851e89e713cc0704703a06640741228eca8e0341248e4917e8dc70df4370cd9510c11b5638a80e88d9711cc03246bd9c8a15ca267cc77099d0f3e40f83ce875f207c1d746b1903e2ef2061c81f01850cee40f833a899f207c26746ab903e4462354c81f17ed1a6640f8cfe8ce7207c8b1466b903e4222320c81f2085035e40f80d68c1f207c72f44fd903e362a222c81f198d038640f80e085b30c5c613427d8f063f820cdc38b1291019613e80650c0217ac31582d9098610f4276886d1f16066c66984ac85b313f413e419b833605dc22282d880cb09f403284c309fb13b43074065941e09f427e8641142a13b47c580648b5f3a9425640658a6a1f2c2d786eb254a01943e585611dde31a2032d17918aa019463246458b2a2c8a320c27d0c33138425f860f9f16147a2d7c5930b1a315a27ec4bb1419019625d838b09fa16b42d788cf00c917ee5378d048b3f30cc653427d941e167c50889b908fa09f2228d1cd1c5a1ada15dc4b30856046c15d84508b3f167c50745f18b1a28622d2c261051a194a2cfca150b3e12cc508459f9432163429a8f5d143515ee1cf90f108c1158662e8fff18cd14d63128a188a631384328451f8c1239a228ec11b1b8d144e11f8cec8a0717bc26292208a03130469c44df89be39a227fc627211902e605c808089fb164c5d244fb81d603b45b444eb8b1e3d72271c5f50bee2a5a26cc28d0b91135619c91c8899f422461344a7a44a292224dca7715ed126600282808887160486b443f84ca3dfa21dc00505110fde0299121019634fc0f1869880070fa400143cf887611821d7cfd118050d261a483b0873b063c933437f80a608621a2c54d24a61522182c05904310b2e25c898c84a705743cf414383b2094a039c14300e627e213fc5ef1135070e87b90fd1afd05ce32880f92051056651c84bb1455048e77b800081ab00f4075814d00fd02fe05f8c830b2e)))) (q (q (ReplayFast.packedGroup 6 0x17dc30a87ab0df61eb431289430212266a0fbc5f70c2a1eb449586250b221f5c6668780821324ac18c8323118a06040844151826e054427582ad03ee0bec13181450556001423d85f70c2a1eb449589c1040227ba155c5f70c4a250c30a87ab0df61eb48b98073123606a408489b5102a204c4fc81410ca9042649585f705560c8c2bc82d1021210ac3df42fb800a17dc312856b1dfa12bc2618f330bee18543d6892b05f645ec2bc81f508562e044df42fb936a27cc4f682a31d4108063708b8083ef11dc0a281f704010b061758f04840317dc30a87b70e4a1eac37d90fb0f5a45cc41589bd1476389418e900305f635fc160903483ef001423b81450ad63bf426185f70c2a1eac37d882b137a28d44c48a2f05462e046b581f70402088c2188302855b13ac09b853308f617dc3128477055a3cb47994533826e11ec09b84eb000a17dc30a87ad1256189423b82ad1e6616344f8917b03ea2e044e142ad8eb60ab425344eb826e13ac23b847b021e18944ce85911eb913ae09b847b09d604dc2fb85370bf6282c30a85330c9117ee23b85f70ad617ec30a86498f661d447668453130517ee304810f184e194418b84cd0bf618942fb86151e661eb42ba875d0c922efc5ba46498f561bec76687671f5117ee2fb8b7318822ab430a82230e521eaa29bc4eb000a05442618efd0bee18543d590fb141614cc03986488a67166c76644eb826e11ec245810f0c4a17dc799858d140510be28d859b1fc1054609b847b02a110b62c78784860710bc18141518bee05443128137028a122c7628f330b1e26ec87b87ab0df61eb48b986250bee0a8c5c08e25009215ac50f81191046261c51381f70a3614dc111842d0605122e23b813682a313ac2fb81510c4a3b147588f3282a3122c51290f70f5a45cc31285f70b1a23042998150891718942c786670f02122c2578f0b0bf63c62333c6250ccd122e3128a9f0f0222d4156848a8ecf088c4c147358b1e305a370c1f522f515e62fb85e3105a15e439a45d18ba2136432946b58b1e2c42356c63d19911a3670188c88ccf163c25d87808bbf12e451e44fb966e3df456744e19e4e3cac2c08f0e891b26ec25a89be858f13842ef42b5886e404426d415386fa0ad209bc13713be04dc2fb861502a61eb48b982c7138e35340fe89ac858f04dc4c84153826e184c17f848d000a17dc30a87b50ec61eb48b989c71a9a38944c881f50406045c5ed8a5503420b1c0a9448d826e281a1a7cac309fe2b52105c2031a9904de09b88f5041604dc1a7897f133226cc87c87b70e4a1ecc5ac82930e1207f4125814d10d50d3e09b834f038626cc09b848d0c623b5c4ea448d826e18947ae84af124a18b4002920e869f184c17f86b50cce082c0e3861305fe04dc37080050ad643e43db8725069e18942468f5d12fe22ec27d83990d4243e43db87250c260d3c83682430d5a022c772448d8bde21cc43883990d5a00142464667826e070a332c58d13b5070e4d989db038625fa105c137139d070e28b858d04061a320d2c1f5022e06820a0c5f71a9a3c0411f8fa8826f04dc0a081a5038623cc2fb861512fa1ecc5ac899713720a4c03e8ab91d75070e0a0820b0bee18543d691731c4a1d9c7be847311e1069633381418416184c17f866502823aec0e181a4828317dc30a87ad22e638942b584731262070c0a087c112c105066c981408ecf45cc23988ef1b262622332c5f70c2a1eb48b989b70cca1ad600282c68ccb38941a6cbbb0d6a2502105c5f70c2a1edc39287ad0416199c33287670dc61c241a68d9b062e309c5804767838e17dc30a87b70e4a1eb48b9861305fe35342b5881f069e08fc122906d1dca08e4010910e8ccb184c2f19233090a25f48b986251a9a38940fa8117034226344c3866512f5199e2fb86150f5a45cc4c189b71efa2672105c1c70bda17dc30a87b70e4a1ed43b1861305fe082c0fa86690cce2e043718ee50ad61214350800520da12348fd876704860d3a3b3ca8d12223eb45444667841607d42fb86150f5a45cc6a689b68417184c242856b038e14bc2fb86150f6e1c9430982ff0cce082c3b386e3000a0d3c27dc4fb20c91d9e0e385f70c2a1edc39287ad22e6184c17f8d4d103e00143b3481f8bee453c0e18223228a0b644284767869e13ee11f8281228e41b2105c1c70bee18543db87250f5a45cc30982ff246600144be906504c617dc712834f00920a0414491470d8a41b477281d109f6082a333c9b70bee18543d691731c4a045c0d084eb9e2e189427589fa8cc7412c11d44c584760a3c613448d9b82112622e863e858f13144978449058d10ce06585c9050104de2fb861305fe18543d69173086604dc246909b1c4a270a246c9c30bee18543d691731c4a045c6a687b70e4a184c21a8473103e07a40e38905221e0d3c6cd891b1dca15cc18b82451c8a2b92245c76719211126134808e826f10cc30982ff026e184c2fb86150f5a1ddc7d98449090a1634312848b0f0104de2fb86150f5a1ddc73a858d22e6189422384730a6604dc0e386e3000a370413f89588917108447d44498406053e0a78988855b17dc30a87ad0eee3ecc73a878b0b1a1eac37d892b22e618947538ec7029e0ab2219c5f70c2a1eb43bb8a031f6626dc1018982883318947ae436594da2a1c0ff8af0858f24bc2ea808f0116) (ReplayFast.packedGroup 6 0x32b41be83c9116611ec1f785f50c2a1eb43a9871c87df24c464b8821176d0f262f982f30f5a1d4c28543b18c2212fc26f420586260a245f5835c83830cc41ab4109984a097203bc20500ee0e8c0398109180a013c2b58073131208e430981c0821315ac10280771f5618543d691731296262203bc20500ee15ac1d1823900e6184c0848c05009e07044bf41098212081403b88650ad60ec44e9838513a10ec61d887ad0c2a17d44ee43b1a2e61d4c227897f1f922662084c9b300ef042403b856b040a0e8c11c80730c262bf44e38c050b1e013c54481c1994e0bf40b1893e821301dc10288fb12b501de2b58205074608e40398077021217dc30a87ad22e60e8c45f8f7d129e30140278ca7225624fa084c5f700ee18543d691730ad608141d1823900e6184c45f8f7d129e30141758ca708f60bf203bc20502123b142b583a3047201cc03b8d19132101de1d1834700ee0c4c602832905d6329c895903e80ef22d44cf89a7134222d403b4109854617dc2b58205021223e43e7844b1ba104262b5820500e63f543e085f70c2a1eb43d586fb0ea628744ca8a5f145a0e1411188b50e3a3ea44d881c1062e447a03bc385097243e43da87630f661ce43d6874902121b1c1e483ef030e01dc03e83b0840b138c03982050c26301419482eb228e1e5465344e392fe081403983b712a211cc16588bf09c63fe455f44e3917e15ac2718615254a081403983b70bc613fc4c5495188e6081403985ed151a0ca41db8a8b0f062a4421a860903e108161028999040a25444aa89a1097225643c04951840a253e4ab89a0840b257c10288b508e625442cb859117c508164bd897f00e611cc4af856b09c618543d6896122e6389408b8d4d040a1ed43b187b30e720b2c1a38f5d129a189c3148625129e0df44b28a9d18161b1c1e48187029a125a4b2c629154125862cb898692bf11cc7858afd12b7201c7ae48718c2a1eb48b98f7d1f0a21c42db8f3292b318943148b1692a343e48ba895092af163c4d6495588e6269a4a8c1fd1efa21c430b494f8a022b52486cfd5139503de134808d011603dc356835c826b029c09a45dfa54a13fc3d686250bbe1c5238ec90d139646fc51d40298e3a00a24a6c5350e1e3d720cec19d01c1252e4de89a31efa275245ac1fd170116d62da87148a17142c45a8b2705aa2ca42c78b3c9287164c2ca8b029283164c2ca8a709253305c2cb8b148d6b255c82e86b4924b29e42cb8ac0923748644f440c98fc246aa059c0b50166007c06449118f8e3d72484c965079a25720f9ce3f03e51bf638a86fd213107c631581f10b49236e1998e44918b032c146882907fa0a122c2c1ff0f7d09f628b858504f922ee2ce835881bb03740bb48b5964e165c2c882d518f122064948a4885cb0fdc17291f28ac31f5c2b0485d8bca2172234c43508d108f611e865290f746b432940c9819205da3d1c7a30ff9142e2f18f330c2a10b647c850b254a10b2172d01505c92146598885090e700bc1d3907a881f103c4664837906e28ea435c4c10a3d12ce4d184b3134900e6206803890c328240d78a4e90a332142cb8b4688df355c647846f206d20b66348c59079a318240fc4bb1dd1123e24781491d25204e2cb8a248337252c0cd89508fa73b943e9907e86f717741bd46478c46191a3ebc7d7102632523e3c8810f8e21ea409c3850712320a3ebc387071231d22d7c4670b5d1f2e31687ca8fa70f0c84047bf8bca3a520b7c3dd098605bc44a47858c5230c23b9cc91070a31f23b3c387071231ba221c4431ca11a2e2a385728c1b2c6c345433b8c1a0cec2b44729929a2554268894e8dc3060c2be45338a662ba2354c033074d199e7e986508ccb49dc31046558a4e1522324c4c907fd0dbe88d836e87e70fcc83844e186661aa2221c44304861382221d0cd088643622fdc29f23fa01fa2dcd0d521a60f0c78a459d8196036c0e245799faa2b3a29bc03d007600020dcc0eb03710dee2ed837a8a672b141e68ad68a6301f41f344eb81be4972255c5e50b39122e81c82e889131a643e94455897212d451e442d885a287a218c9a1096a26921e7c9e9096a27b2191c60b0a610c0e4df84b313790bee4c584b3131108063b98a32838710dc15a836b095504de122894682132aac605407380e604244ef407380e611ec09b412993a612d44eb4073838601cc10081091136042409b8399024e07d44ec84b11366275c48a886a824f232c0d08d29024e04a434c41c38212070a039c62500e63d740848591133101ce08489b30212080424582fb000a43e43d589d500e615ac4ee851b139a17d44a940738856275c261856b1dfa27744f1859b00e61da217dc1090c4a19947ae4201821221c410042c3854a3a82100c1090c4a22ec7ae41a5946e12dc5264151935a3df44c84141a3aa26b2084c5f70212080430a87ab0df61eb449589c7170207d41518dd102820bec0d28a3713ea18a418c8323118a054416141a5854617dc6e881a517010bee0848a550bee18543d69173138e0ab6105899084f318a43c04141821208042fb86150f5a45cc4e3827905461eac37d856b1322296c0a09009062e309c5314279821204dc2fb847704f10aae2dc84548403042450341f783420e6490b8211079d05462158b9510c20df4244410989d604dc0a2847702a211ec0fb89a3134e)) (q (ReplayFast.packedGroup 6 0x272c04dc09b08fe04d2163c5ef079e246c21b8853058d143e1be84731e22115448a8cf089ff164c8e8842d19b60df408b84ff0a02142e6568f5c89ff164c216838b0af1137e2c988fb1faa137c21644ef8a9615ca271c20500e510b62f185b30b5a16ac6fa43c99aba2e4a1e2c3870cd90d3e31487be864b24e4280419b927a066a15cc455120d070e26081c2856b130415a409b8982026a13cc5ef1f3108161a78205180a38a407a84ce840b0d3c35d8205085a04b413c832505720b2c2714325878a474213cc12d040a3c2c19282b9150a09e45414325840a3c2c096842d078a0f240ff832487932bb42fb83c889c74754535827914d110c615182a515250f2679983250c5207fc57743c587920f144a1442d869e1aec09682051e3210b415c8aa304f22a52216c12d1e32138c21685f717c22c1c8d18bc90b2e1462216c12d1e32138c2168f191e6621c4218442d9e3210b4271caf917262d5c5b2859704f108161a79001040910c63148b14885b24a430a82a50f5a45cc7c289a8881f23041f7c7ad0f560df44a4434f869e0fbc2168a2d132a164c8e843ef881e0d3e1f7834f085a138c27784e5076e3f5421882ca89df138c216858d0b26261c8ef8c1889c70d3c0968f191faa112e7588a54869f10b41f7847b09c60d3c277844b130d13be2f988fd09de046c28e8e8504062a72277cc1323be2af21a7c4e307de10b4602804f05e64a9418985e30b2613bc49783b708963b841a7868f079a262a277c59309cb47444058fd489c70fbc216847b025a138c225898e89c7426c67889f089bf0e2c5d1442d885a272a225c31306523014497889d009e1994325442d87de10b426f8f0b0895137e1898329180a013c26f892f113a192c30d8621047e25f226fc8fb08973dbc4dd442d825a270a1f7c12d085a0fbc225885123aa4744540444b93960fbe216812d08963ddc26f8a71089a0fba26fcf7712f6164c7bb83ee889710b422589bb05e61eb43bb897d1c6e26e2225caf50b260fbc533442d825a296409689a908960bcc3d686230bc6204c239842c889704b422544bf9c5a4712247cef9078642a222dc38b0a7d112e44588131fa910c67ea91d11ec910b678c8714881f04b452c43efa3a2265a1e4c5951286164c1058af487631d9c3b942b992822492102c613025a15ca0d5c4bb070a0ae2096c56b00ed03de0fe85f5045d01de03b81ab025a11cc07b847710d608147e689071eb908162f190f90bbe071c309886d17563d741808dbe80ef06ac23b90f90f6a1d8c23980f7040a04b403b860b035628a42c884350bda268400281f1050108162c78bab18162932096c07701ee04b40d586110bda184c23b8301031904b603b81ab08e603dc3098549073e0e5c1d887eb055e035c34684770602081409643b1a31611dc81342b98bc60ae43d686150b5637ba15cc7530b6909762e98548835706ac1d1825d0c2603dc1808077040b00142f682890132013c04782b90a9208141d842b98c22063212ec1ab000a01dc30883a304ba1694140425d88f63b1449681ab08f601dc1d183c9062e097415c43c9800a20643d085db08660a246658548857343e43d590fb0c260ae42c78a2d144e166c32642b9949a298c52d82b914850ec62f6854900b60eba12ec005103201dc308828904ba176c17686d30501097600285ed0a9212a4102c433199506ae10285ed01ee09740d583458bc643e421681ba84bb0c543e5420583563b147ae86290c4a27d20ddcbd91eb906ae59387e721f21eb44a787530b2220f451440df81be1c120c6c5d90ba6063209ec39f072e1222096c92d1cae06ec4a740f78ad603da091c1350a0103de0d5807701ee11cc09183130502235c10286550da5048e1778313051210c449f8c630ca903de0d5807707920fbc07b833106b611cc2ce8d2105c60abc11b40f78bda01dc0d583c91d5e0fbc1d880f7027a10c41ae844b0c2210d412e8687068a048c0c68548824738ec2f68397073e04b420781230912123c3f2444b8c2210d40c684ee87df11dc0d543c980ee0bbc0d58eaf07620fbc31583370662182c1e4863d08962f6403b85ed086a466c17685db0a9215ec1cb80d7119224421e4c60b06620cdc31585ed05de10d48cd83c9212215221f7c3b100ee0bbc75781ab07de112c22d425da096097222dc34520c201dc22d86ad022e43e43d6917303763d7478592a124390d161a285f31011116e21a86370bda04b41cb839f081e122406780d3222a13dc696444b8c7a18dc2f68135086e1004356854111990fbe03b82ef076210c41f78358886344f43dc43ef80ee06ac757831705de17b421a83c90a92174c292863f06da230c2668bc51a590f26134845b027a483a1d8c47303550d168308431129e3cca0ddcafd0d6a16442cb902b158506ae309807703560ec424283a30bda06ec81185dd0bb60ac45588549068a0f2426583ef2316059a1f7d0230bae06fc1a982e3161e08da1e4d18b02ce06fc2d790291a590ec630981ab00ee0bbc24241ab879217b42a485d30a4e06ac1898281227e1b4c2878358835717b403b83c90a92176c2e685d30bb20b9c1d883c900ee1524177812f07de17340d591a909ca044a1f7c3c900ee2c8409785490a4a149c3438425011a018c44a88250f8e3f5442d43b1876201da1e4c4251996301403b8b210762) (q (ReplayFast.packedGroup 6 0x18b42578047156a48a4087875a82873b6431684af008e483a087d2271075011e3ad80b7021e011c4898ec507d220ec14981fd0286129c28a86b7053a1dfc37c8f85057a0aa40c24143808e244c0ee87ad0285077602389131076043c76281fd05260fa431886dd22e609dc7c282bd055206143db8143a2f2050a0c2c2930e4a1b3c7d28709049605340c281dd096e19f2087c047021e0c4c3ad8ccd10760a9419c89131f0a1bd437c874f0f6e1adc8bc84a7028715c49144047808e043c189875b02861aec41b4143999a0ce40a184a70ada48a40bcce1d03fa20ea0a1cccd054a0ce461a81a4808f011c05bc0050671011e13183470629002e31a862d07d2098c05b889d0286083c2a3827b0da60ffc1e591490d4a1acc91686772302192c28386930816011c184800a828718dc2e9854907f60a2205bc637050218dc14285470c5a18ac1f482630a3a46ec3529111001219dc8c086430d1e1a4405b836307b605e431087450b02050a28ec2630a3916a637085a88a3b46ec35280092302190c32585a90d1e06040778693016e1604203851d0c410aae3ac82aa8aa703ac45144d78ae2019219ec405012e039c93e4235882a1dd20ecc021232d030606091a4810b3da404240c1810a2ecc7b48afe810b2b8c5d98b448007008c01a862b222608d431080c100121a3c19e91930da6190c8da81d9040a463413186430d2630442a386db0cee021400187d48183188403586370c5a174c2e5862b0796452435980c10a0e0244325865d0d2615a493084d70aa6233c12a835922221a4211ac62d0c56227411c8d87046a190c2a584d70012192c20880db012a0f2c77092610d261acc210806d09ee095434846d98ae2286a0cfc19f09f90f660e38fb485230a4c1ec403986360a4456c91d500710f660fe8ca307b240aa363c5e50bd22e1a356c58f19011aa621789c68cdb278452e82231325199665389928c9b2d745b745df8422083c44a413b81fe04ea2ead11f06261392079c0f31d8516d60368097080648d211fc23f0fb50c9624d81af064a2a1c5bc81fd163916ce2f98f328b5f179c76a45a5990a2f8418e8c3c8397072c3dc4585803e1aa22bdc6c5051115e65d7915c8acf3e5c74d83c31f29123e24790a680ef068403b453fa176102485f451d80d6143e0ec87c889bf370c11b80cb1051035e30880d705cd030e26f80c3046d13fe293820f0a91139640e882889c718b42618da689bf18443b644bb8c1618ac225c5ed0a82112a23fc1270259116621b862d0bde3c247c0445580c22252225c39f08b20e5c3a144399d6e14fa216c2031d39070618981c086730ce44d34419938e080c4e3820714f9103e30285eb0f5e0b8a1b2c365121e080c48e43ef83323e6c69640a7814e10e21c5c595040e1efa1b2c2071fed0ab610382ac867312dc4d142ad8bca0ab2192c52f06c90c3619c87d0837f37340df87d4803b0074439409d813a0c32156c6eb1cfa1efa102c035169d06f610a8204834716542c2414f8bca16541039100804f009c03941438db2050a054c52f01b1009e0548027029e17bc26482ad22820e2c01382ad029e13242f79141015206f40d185170c4a23041be86150f5a45cc01384c90bca36543d282a313c5068e01382ad029e13242f7914103450ab615691d5064a17dc4cc4325837a0ab48ea814f064a266a1c5c5f713c50c9628b858d081e1852156c1bd1366265c76d897c829f06f419282ad1c36053a156c2ad037a1634312889b1d6a2752192c2ad037a1634312875b0f0226ca156c421004d06f64e389df1eda2e020d1c9cb01530bcc3d68777055a3ecc0fa858d064a0c4c013878b0c2617942978329180a108412680a919ae0f2c20e83fd0e361fb40d1827f0baa00243078dcd108a0bf20d1c2f30f5643ec3d68623071606f418985f30c5a18fc2e384a5080213340189169127e0c840d18ccd1b6a30721c5c89b1fa90d1646b8e21223d0ab64ef89c705e61eb48b982ac864b0bcc3d687770a5e03647d981418282271a191c9a50962269a0deced90e29009e0de8027013607d45c089d2837b26ec013c027013607d45d64027936617dc04d81f5138e145c013409b825a026c51281bb837606f4239809b025a3c6420c8a548597188c3c241bb859606ec04d812d08950b2e04d812d111606f44e18cdb08f6426a0dec09b025a2f2a0ddc09b025a28cc0d5894c826b001418a409b826a026c0de81bb06464744165842d19b60df408b85011f9a3d720ddc09b03750c8e04d89ba837b11cc09ac09b037a3b1409a42c78c4a16347ae41bd89c606f4163863111660c8c1a242c7813604d6514858d026906f604d81bd0c62139447d41bd9faa06ee2c68a28826b159c4f4409b8b26138c09a809b0c56182c1c581bb096a0b1c0de845510da43e440187ad022e1ddc19241bd864606f448c86151182145c1f741bb871604d42c98cdb085a045c1be850103750e2e04d84e3071612d425d8ec5064628ba1c5c1350b264744216838b1311026e09a820508fe13fc04d850f09be23042f984731e21137e239886c813727e41e7891b013627d223fc59308fe474427f91d5097622cc4f58827105617cc18d8ad90073230c3b48f01030e00e223fc593114e3f54505413589c6201c09a847f1e160c8c246447f8b263d7209ac9c70b26137c4868f0b091a) (ReplayFast.packedGroup 6 0x25c022803b1bfa380407e83fb07f23e0c0728d7d23b2063c82d90b706a620c2025c0e31f963c14812803d217a42ec2018045009642e205cc0e31f96409401e90bd2176100c02283e901de42e41f58f83009e3c14025ce5500962b4c3998737226e1a0c05c87ee81df40941f490bb010241b46318f8301de1a5c78240fd8a1240a2077c0e501c63f2c07f803d217a100c040906d012e011401d85112052085c85f408181de42e4040803d217a038c7e580fd1f060fac12588dc81fb00f485e8081080a061c04b8185204a44dc034927d01d60b02077c03d217a050c07e4081810242fc01e90bd08ce42ec201806d012e038c7e5803b082a141421383e9029239540bc90b101de2d4492388dd05d63e0a0a4d0bf082a141401d8427007a42f41fd81431f05020685f8467217600f485e80e31f960ed40d99024807b00f40cd81a4807b052483680810079066e0a4906d030e066c7c180e31f96104407380450076061481286a30b46491c27c81dd084d066e1fa819a836744e4754419b829241b412390b901c63f2c022803b007a44746ab88d90a0215ac23d819b213505260a48f8308220fd43d441498fd23c1407280e31f96091c85c804b008a09dc72a814907d206ca13bc0e31f96091c85c804b17f2119c1f490bf014a092e344921b030b038c7e580450309091e123841107e200f43d4906c848f105c6ab803b07e2109c2b584730741085e0c88d7c836710443d44143a04a060c0718fcb00d2039c022803b1d52168c351913709f2491c46e83e920520cf485f408183ba1a2490d80e31f963aa4812403da176104401d803d1e0a433c21390bf0366050a01ec0eb007a19fc35f84110076109c02284f90a0a06d40c390be807b03ac0718fcb007a01d402280d5010239541b587f7194d07760718fcb07d20fd446e8f82836713e40d9851120d906ce048840900da01140c380e711450616875902482c3058404640e381c611ec12341499932039458f4143809e3e0a07ecc631f05038e07e80e318bd04360ad87ba81fb03f485c80e3008a1214891815b20da3c1481280eb0082043404081430cf2472c65282bf028f009c50d410d81c6448c8368485204a060c0ad80fd1bfa380472a841308ce021c85f90c1021a103478280eb0a9a49440c28f828287010407580450076020433c867b23c2472c38c86a7002a0e3c1f488d9205242ec29f8ad281fb03f40719252817702ec2b940fda04a042c82d804510de1a8c92380e322960fa42c280fd090a448c0ad906d1e0a03ac1fd8bd11f0503f66fe8e010c06150480640e3808a00ec071845f01fa23642139029217e323c1838e5508ee31dc39440fd81c600ec83840e389920fa4223803b08be11dc071845f099207140e38251032a065c46b84db014e46f43fe40e3a1720c1c78280451bfa380483680eb01c63954209863f2182119c0438005217e103407e905b23b2409207ecd2b06b60c52071c0eb0082011404086790cf6472c38c838d002a1a9c812404581fa3c14071906d0076051428881c5032e071c2ce81431f063f7c1f488d72162051c2e1804504ce425467390ae828f038c836803b028a14440e280fd1e0a094485f817f02863e0c072806701221a14396840d2181050e071906d028a00ec44182c91e0a019c63190b901c641b40bf81950332416c85f9025012605247e5839b21620fa41fa80ed217a0d8c2028d4f07b503f60a2803b0119038e0a2803b01c63c1481281470f763f2a071c0750f3102ee2a38ca6810f11ac23280ba8077430407c8f0501ea3e0c01d80fb01c6050c0d98e55010e1e6c0404087836642ec20580fd217e03e4782806701ea3e0c04880fb20da038c33c80870e5a060482d41b381fa069623390be81fb42c407c8f0500ce03d47c1803b012203ec83680e3081a061c5a8872d248e1ae40ee894701fa3f2c42f8293036503f607d906d030e03d47c1809101f23c1420680e32162050c85c80670fe2497c0d28e5503ba06140628dfd1c020174812846508d607340f380fd112a0dc485e8caf04c646320eec0f901f61e6a0d2cf050f363262043c67901f23c1403380f51f06024407d906d01c6021c0bc872c810f03d47c180fb20da021c33d9247019a03146fe8e010816101c85d90bd06e2440c1f488dd1aae44ec7e5846d0aba40343584087810e19ea0c2c0911e0a019c5a88087a48e42c40439094828703ec836814302f3060c8124143828642ec20580f91e0a019c07a8f830076024407d80e316a2491c0bc879b128d05e607c80f51f0603ec83680c5194e151c03081790066085c19d82630ae6217c7e5842308ea11f48454179874a017c1f488dd1f95050e85880f91e0a03d47c1803b012203ec83680e3019a03146fe8e0106d244ec2338465217e40943cd840d030e251c0e68ca701fa079c22a410f83fa1ec205bc4ed1f15011e8f48356802f0cdc0704011895e3b6431680470022129c0139229156a02dc3ad883b008e004425380272452226c10586f50e9e1adc2b789128023043c25781432452333476c862d0eb6369c19c8017106e011c44d81a500221c2c8ab8f7d1075050e08784af1db218b4907831306721d6c666801702f220da087c0470ae201cc9144017802e129c2b584af0a3e3b6200bc75b008e009c914856f122618c466680171075011e76c8143094e))))) (q (q (q (ReplayFast.packedGroup 6 0x7d4055847301e60ac415782a1000a10d42b58017024604ac26f846106da057c6e682d7223d057e00b83010392286c06b87d308ce412c7ef815f05c5072615c906121f23d743d687b522e61d8c08e82b7138e091c2c78d4504a504f609e80ab80b60ac4055413d88e60abc2eb8611000a10d42f7878920960ee2055c0ab08ee04ac14a405b80b60abc15881c9013222542eb813d040a0e4c0028433015d0726002805b055e35cc144405b800a018402d40f381e611dc23985db11be0722055c005086a02ac55781e881e711cc1618005055e03cc23b859d0b92086414041c9855e175c3088005086a17bc3c4859d077103ce0e485d7000a09fc15885db027a1524079837305de16741f043738bb6072415885d7027a1524002827f01e6011a0e4c1c90bae0d5e002892e858711dc0e34253971e387460a42478dc626da0bec09b038e0c0406b803b20fe419477290831eea09041f58ac482b70ac40188611048e491206bc8611215017e3cf8253056200ac0198441003e017c0ad85ed011e03c406b411d86ae270200bc60b023a42cc1f780ef0586005c31585ed01ea0dcc2a086bb02f90dce2a3843a82fb233409e862b099605f2077c3370ad605c4077417788ee132a0b8c2371a7e1952077d127023a182c26a80ef02ee3004859817081df0b0c1f7811d0c160dcc19882e90ae203bc180815d0b4d03be161801701ea182c2b8865106020dec2a180ef0d310dee08e82c307de0dcc2f683e286e7005c07d80f90c1618ac2f685dd0542176c15885490ae207d4329887905ae3b841bd86b102ce41bc1eb890a823b0b0c00b856b18ee182c31585ed023a0f0401a80230a4a0dcc2a48213000a174470743ef8586038a1f1c4631b5d0f862e4828485871aec4278de7106a0f841f1856b11960fbc45b88b9114a0b0c44443ef87c20f8c2b588cb101e205c04c83ef11aa21a42fa8291045e21f4208c1f508750fbe152842b1ad6212a1f1c57110ad0f860628c77084d0f6e3198f910df20a9415e8aa903fa2c621ebcce311e507fe024909b11e207fc18643b59aa6355431f430583c60c121cdcf37218e090c86e438f897e3b1a1c6c4b709550e2e02d83a6870b23d44ea811b136502b624c80ac86eb0f842004371823622321b5d2a113dd029e05387a286cb091485443638c66217437c85ba86af1b0c4f743539f66271a1a6c5630d410cf628a838a802f31dc26a801686773f2449b42ab8da60bb20e7c203057a073c15586f6867316342d9430d9312046c4be4309a1360e1c1c48a1e860f07d408b81a102590b960cb83ee831b17340c642c9896a0b22160c5ef058103f607d80fc83ef232c0fb42d58d1a0042029c05305c904de01f8136822705c4089418d8b8a0632164c58f16550b06316846e8553066c50a429d8b3633aa14bc163223d070617881c084f7271c3128ea284ef18ac388424b9c7e413a02dc05b051107de26481f6848f0c042454217869a26da0eacd29025906ee1f481ba8357451c5928280833710842f6819b0f962fec002841f06f1066e210819b0356075409681f5138e298c70e89f483ab066c10b81d500e5085e210819b025a06ac4e3850503ea39b45c089de83bb1b4c41441ab8f8206aa0eac505179906ae0cd84730ad610840d58a1f146a28bc0ee8a3a835710840cd856b03561d643da8f30835706ac0ea8385143a284450b81dd879a337c35641d58c4a178c5168c871442261c513859b085645e428d87690f5a1ecc18b87a50ea20a84217855713a6087c3d041ab83560b5451041ab8b1e0b540d58a10833711cc2b58571084229740cd8a611456286c51c8a4503660e143568fcf0f19066e0cd857114c9066e36c857108e6066c2108c7707c611ec4c981b3022a04bc485807d1d7106ce5308a45079a28aa0d2c90912ed066e23d86588333151c1bd85de832b166c530418f82c246345e2418597d22b2c5cf8f7d166505865e2911702c105f618a920e82f33c3c8668245213905861ba85488293436485682451e55050e2cb86ea81e317b474640efa2b60574031404986ca0122071c337061a449a05cc2230075020e67582a51a2e1de43b5831b0b3616843798181052e143a040c31b0ed101b62f48082809714540d140499242249c0fe8916808b407477c814b20c900f67e18fdd048a3aca01dc03b1e0a00f485e809701c63f2c0228049217e101481280ff02850126233804880770204836803b02c1012602580b9007a42f485d80ef0d46345464f8487009242fc24a905b010241b40ca86e722fd012685d803d217a0d9c2019025017203c41dd80ef0d4634541eb851b193e012c0718fcb01fe01b404b803b1bf637fc860854f0aea484c84a80490cb607540a4817d20b5052601e90bd010241b40cc8d15193e04fe24391a881df00f485e90bb204a02e41b384030096038c7e580ff00da02048368097008a00ec3f7813f0fb221bc8fb817f057e42fc82d90b72426425402480ef07ae1d0432f81d3215e183c66a84f1235103be01e8dfd01dd03c60718fcb01fe00f485e8367080601146fe872f0e66345489b83d7027e1f6443791f7057e42fc82d90b701df39440788cd50c9e07c2025c04b01c63f2c782902501fe00f485e90bb080602048368097008a144407790bf028706446be80ed216103be0718fcb01fe0204836803d217a) (ReplayFast.packedGroup 6 0x4ec6068e42827706cc06a867923960894131813b04da099c7548d691ae2079412c8e608277061c07380d5044a010c24b834b0e421bfc38f86dd0cf6491c8d8867923ea472c09d83d50b6e16ac16886cd1fae09ca09dc5b70b560b3c09d8d768367061c2068862834b0d2c39281eb01220492051c6850d36028c46e91b10c661be40d28105020624dc7c28124834b048419d811e833b04f41bf40e9a31a333c1ba4097835e28c204ac4150339024e20980868123179c55340898122022404988a11a81024e04987ad0349024e49580e8812321340d9808901221e3495282f30c2a23942fa81e8812302240d98097109215ac47288d10122024c04a892b1a6a22aa04bc097012a162c42c41b383660224048834700e607060cd8016836706943d6892b0365069687c8088812302240d281c1012208640e440918112074c0d2881b004e024417986bb11d5074e0e0808903a6069440d808905e608640fb86bb1125086604481a505e6070440d86bb11c907de1018089034a0bcc40d86bb10ed07060d281c1011107a62b5884883a7009c0d281c9912e17dc30a8088838315ac8bc88488367223c3c988aa834b20543d6892b03a503a64e38793115902467d983ab1a81022607488550122025440281b3105620340d2880103fa09c404486df0b6e455c15e811b0fc6120c008814f039106960d2881b01d220141498800836711d442a40e990aa11d4406885501d220cc41581c10365074e3c9880c839315c442040e9902a215440681d301d220ac08d81b281d308640f48859101a074c08b87930e16455c49586191072215430084810fc603a40e481f710824734400421990aa025c04a884d04321c343b08d410b1621042b68848843306940498095102a34d440d41e9834a206a0e8c7610e7d06960d2885508fa20cc0e8880d012e024c24e875f0eaa3ec43f141d39a4a1e4a0e0c11b0fb906960d281c110a9074623a882a8383205431681c10ae207442578da704ea20320e8c097012a07442c489c683a3024c04a8310839312e441141c18ae218b40e084e310fd070622683131b4e187c30e8dcd11ae044c462819709b2227492541a590aa20340d288150f260a9438591571f0a20020d2c805062607048d98811105606940d9c47d0fc5069640a8d9322ca1e4a0baca61135e3bd44fb4147865a1d1a078c33509c102c647992a111ed01561b589c0809f013c23982c2809f016c17c804f00b611cc23b8174809f3704078804f0216016c21a847308ee071c17f81751eea015484181a50162130420040b180b6042c239847705fe071c0ba804f00aa420c0a3907f05fe071c134906f0161051e0a38f74834b05d417f81c722b241fc0a3c3eb1fbe412c1a1907d0b4a009c515405580b63b841e5847308ee05d417f81c709821404234837d115219043558055013641bc78e896b12ba164c193404f80b6013c23b82fe809f11cc02d8477009e071c6318175034a051c50a41a58fa603d446c417581ae009c482410b88ea042a0aac6cb0501042e02d84350c1218ac002810b00e609fc23b85ef05fa0552085c47700b60bf43158005021609fc30484350bde05560f8811389ca3732085c4730c12016c002843505fe071c089817504ee05548d9810b1ffa1cac058415f8bde057a0bac01f02ab00148d98700822711cc06b81c700b60bfc30484350cde05540ba800500ba044a0bac1e91ffa06cc84141558bde10d4337847300b61824002815502bf1324910415581ae071c17f8ffd0162420c416910f230614ca09ecbf50511048e02d8026820f1b4c45d826081630bfc0e38073034a035c841405b8156016c09140538c56014c047405b88ee02c4055847500b6184400284350bde041c3f581e7027a0554239805902be47a43c4911f0b3a09820afc3012155055621a85ef020e02ac30888e7016104f6083805b0abe1faa083c477016202ac30884350ba618d408381550ad204f4586846082ab02c423b84350c6a02ac334808f02aa2c3416d8c4d08c1055608385d30c2215a209ec62d0ba618440668899011e15a416d8174820f18d4316862b08ee02c415f8435075a0ef41df914907be04f423984610fe62b9c3c88669240215f4359808f0d22137420281070ff20554325925b242904f621a80b10c6a3c1c05583a50c5a452423b866907f61fe2058c477016202ac23a8005086a04f431a846105120afc0af86c5204d057e131834705020a2444e86c50d3e188430d808f0c96002411f835524ee496c8a1413d800a0a0409e805b0fd6157c21a85ef0a56016c30882aa827b02ac091c4750ae5044e02b8288816302c4078c0050bde1122058c0050af6117c23982bf0c3619dc2be804d00d202c41af92690f22137436b81070d46196c0e881d30c42227432140b18c5a18ac058912d001210543f940b18afa023c3168611086a11c4348914903220024058864a8157016c21a80ab01e21fac23b8113000a048c29384750c220c0440c82ab0651044e02d80ab0fd615140918525086a03c423a8301027a14040898e290bbd044e30881130b4d04f6055800508ba483a091c05b015610d407886110bde0b9a079ca1b01ae1f4a055c4770ba6237c23a80f3221e02aa079c00b0c5a184421a8ffc8157023c004864b06020d542d480b080b711d409e805b0bb6152446f8477221e)) (q (ReplayFast.packedGroup 6 0x18a436184f4805f06440f0402b8016011c0438547033600ac07780728057002c0cd80470ad615c404382190175002e2b88047010e15ac083819b008e15c400580870a86083c10881f50ad600ac04183cb005e29744e48f1f20c217a406486f50df21d8431980cf01a232342c78cbe81a32984356820d187d033e61b8c3b0d5a306a064c5e90d8630dc61d8c1b0d5a163c0e8402f879607d42f68f310f5a45cc3ae811d005e0adc36185bd054216c425480431cba27e2017c5e320c23c2c4e389b5024a1c52015c02b005e033c06882d5023e0d0406485e302de0a843d040c994ba22bc47688e91122083445e40838336011c2b8800b010e07d42b5826300b6004446980c905420ac40cc83ad02de299452e88d3002241844e482b70dea1be43a8863302fa0654041416fa0c23cc43d691730e2a0adc4e389b5024b163c5138b9916e203362cd8080810717e42aa855b0a3601ac4e38c4f010630da064c56b0016021c107800509be011c3d0901503b9002e09280870a8e066c07781750336011c04381f5024a002c2a1820f042215ac2f6800500b62334008816f0a16032406682a11c4e0eba066d0f90f5a24ac8b982b7138e03345bd859b0aee405c5b341758ae205d44e442198a8e03ba0bac57113ee15c40238a090ae2021c0fa856b14ba04942a3819b02ea32dc10680ef197108362fc829c82eb15c404381f50d861bbc87d856b14ba04940058543041e08440cd85ed07de23340b78a6514c23dac52241258ae2011c043856b020f1a8408340bb8d4202ea083c2f900e6041a06fcb5b04462a3a05dc2f9020d021e043800b0bda0014584843a810f02ec2b58047033617b4002801700b620640ba85490bb2174c2ed863f0f42132c46280df1b3241d40438125095905f6562858f15d105d60028c63051102ee2b8804705f2066c2b5866301760bac21d40bb825a15c42b581750176264a0bac56b09fe08e42b8804705f204b4083c66d0075033616289c109a22dd40408b60819343e43d6917313961b0c4fc40af804202bc09e40478626066c0ba84ff008e412c0be80cd04c220a2023c0c9062617b4005810716120bbc023410782ea13fc189819b0bda002c5848107050905f6189819b0f72109c88f817781ea47a2064c5710192042608488d6819303241468c3302ea13fc064819b062617b460285490ba62c24825826082eb151c6318c0482270bac6024109852e0bf2064c19b01920c4c2f683290ae204240ba81130c7e05dc17e410986260a142f68108819317b4189862d0c7e458406485ed062618b431f820d118a0edc8b0817c841b066c1db81cb91ae44ac88f40c981920ca20bec6d318660e8a0bac62d1dc200243f091ea82e70c4c2f6809b180a04260058b0881e7189c58940b58bd21b52036c0b500da04d48d9406d816a066c00b8073021215c46448c7b195603cc44f8885112201b443a40f38c1218ac21a85ed0336005c2b5910d01e615c40848c7706f202d40b98571033611dc22f865923a605f20b9c19b002e02d417c8073021211dc32c81cb027503ce2b580b50336005c039843518ee182431585ed03ce333c8cf918d0ce60f0423b8475038e0bfc07941098ad60e6463b829510d641343248423233102d623b8173073215c42a0856b0d1607541cf80b50212215c25d82fd02e905ce10686bb050e15c40cd8c250ad605c42f68609099e10d42118173044a15240968218844b18ac7c042198a8611dc17e8664841b1aec1438571184a096c10684cf08ee108c17e86870a8604b40ba420d8d76008400f82b304f107e6481822f0d6a3d72029c5d700a637920fbcf090911022604485528073022401c4137811204da0f9c08904a90036044800c83d702244a341cd811207320f4c0891fc9079604488c683c302246be4019811200620e9c08903c10726044927c836b022439641b3811248d20d2c0892545053e0449202828702243c7413ba0de059c485412586ee34b2090c19b0ae5047e54c82368233270453a89ee820711e423a8102820b0a647c54103942228f4521838d145d039e3e8862b0bd64574146800516120a12048c2a503e5010e30a87ad22e61b0c4f6401b803609ac1368e188037376c1338dde802b38ec20d826b213d004e0a681c90276035433d92472362061c073867f0d7e06d446e84b9044a010c00981b30d3a19e48e58067080a3aa43ab812503a640ea009c089027606cc0c380e701aa19fc35f81b50cf6491c46e84b923621b0434e867923ea0894021849724be006c08f8125002a004c07f81050206179c04885af1a92207c33a87510ec20fac1068119034a099c2c389470812134c09082d1059a17f41144121a3ea089c0904119830e125c8fa87130da2019c606910124ea102426981190632093c36681218242156c2d68558824314847ae85ff220d046612b832b1c8e160c11485ad05a5006e0c380e701aa19fc35f81b5027619ec92388dd097246c434e87190cf21c4c1128043092e497c03385e902861c1c8ab874b03a6069400d811904d649d428c8d4d09a60caa08cc5e9029e44040fc8118803712e400d8e888233048400a81190721048604481e50241074e04485e90e0e1d2c0a1915701ce010c13681d3056e006c08c82a707da07961c1865683a7048409281030bd239340a141c9830e218a09dc1b30086) (q (ReplayFast.packedGroup 6 0x22206ac5ed0bde035420684051d0604e41b08e1481ab061c07584f901c900be0c380eb09f2019c2f58e411aea10340a581c90d7e06e409086610a9607ca009c04b00d2064c0b7800d040217b42e085eb0bde171c2388485028a057405180eb00261f5c82588d921f203d43d69173013603547208d751aa2103407f802e81ab07d407580410bda17bc89783e7042a090c1318d4b1ada347c66280ff1a9a2a92051c0671b7235946a180ed03221fbc6e9921b081a06ca009c1930bd617bc242815d028a171c2e0847100d205bc0758187002634f46a88d5f081a04dc0f281e91a8e0afc1a68d4a802705bc0c385eb0bde12140a2806900ce004c06a867924be472c3f78d75041e3642009c5c70b8217ac23880690bda004c6ba82430ae6158c6b6401387d217ac2f78485028a171c2e0847100d218e407f8ea90d46486c92388dd0026349c1ff82430272347a009c06901d605bc1fa80131c721014017401382de061c03480eb00ce17b42f58243002636cc0f140138bda2e241828df31c1a101493a400d840217b42f585ef1c62371400683e9084212140a2815d1b02356475486a3226e491c33f88dd03160cfc6978de9060a3812006c2011b8a38c40768cd1009617042f585ef0bc2171c006801108e2121446c814502ba360407a8d591a5e14dc75480132396028a006c00d030610147528e66830708046e28d81029613e40c38e3101da039603385eb036a1ae40dc834720d100361008dc5030e38c40338e650812003490d8d8101ca052c0ae87ef1ab105be0c980691b1a38f42f685eb02de090c2b98e110ac60b720b7c2011b9e052c0c18e3d1d0e03b402585eb02de39ac02083c303d6078473b8407068e39fc6ab81390a963844458822a82df17b42f783a107e20fec73f816f1a6d078607685fa832701a472785eb0bde35ec0c88e53081a07840a29243032507860338e2b01da06d433c81c9226e18e431d818b0fde07a46f183b503c200ea034cd070bda17ac2f782dd075a012c0348421074233f42b08211a1f21cec1e3406999ba17ac2f7848519ee05140c8806919e608040ae8ce519b21fbc90d8d0b041f1034006420da46213bc1dd41b9830e06e20f1c1e3041a33a41218dd6841b091428941e399e6377c1208df6827b17b431d81e30279006e00d8d271a36099469142018bd617bc288912881cb17ac2f784850a0a0b72026c0ed01ca349a01fc03f19fa0134674413d8f120852030c0610bda18ec2f78215040a330c1d483fb027900fe020803f1bd1078602e82f48327064c6bd41df81b2378a0c9ccf7029636f20b7c40710c5012e0b7856f142e05bc29a82010096098c0f085f9041a0d1c1898a190a36166c108821909c62e141078a150d8e16341168e8f0f7a191c3b28491130a16fc0c9827d03bd08660b78571143208341088b830b1e07842cd804b0bf2080450a86c7045a1d9412683170ba9084650c8201130a083c2168a14841b07842fc820102de15c450a86c7042208644e3858d041908660b789850ae228542168a18842307842cd8a18841b19343b241e182de07841068b8b0bd231ac10085350b1a1c1c3a78ead1309012e4c2820f142a084457982010a6a012a108c16f0ae2080429a8a15067a267a107c57102dd083626b816e840326e44f3816f0ae2285415289850c623ab410191b683c315c450a416f943605bc0f082a90bc614d487c87ad0be21c520f0c9b9143608040f08a148403066c0b7c9b91436080450a820d0022083c0b7805b13a105be1008a15041a004450d90f90f5a45cc4dc870f133e47ec08b816f0579083e5c0830712c5083650d820d0bc614d487c87ad0e2a28642c8899e841b08040158a148403286c2f1853521f24a9410085f10dd5080650d89b903c3489c4c2416f83fa2612070c12f214e0c247e1401781c2005c008816f0c4a07447b689c682df038400b90f90f5a45cc00885e30e2a16344e380b7932247344fa4017802e01960e0816e802f05bc87c87ab0f5a005c07080110bc628cc52a8a530c4a146c2fa87151d621cc44e18a3f0856254c4f8401780ca038400b816e80cb038400885e302de43e43d6806514aa210c312871501c63ac2032d0f90f5a038400885e304f601940708011146e10b44c44065a1f21eb43a9877700ca3fd43f680b7148507762f1871503a318bc3128617138d06660088f5c832b12cc18191d50401038621080e082fb0c0c1858714826b009c4e140e18c3204d4181809b03ea038487c87ad15fa05d209ac09b03ea18640be8e57026905f604d81f501c2066c226861682eb178c38a8617061504d65c686c3079d0386038819b01c204d401640e182de0cdc30484e709d21094070416f80e201ca00ace3b002a10fc7c64107861a23ba038c107008e01c2083c0710382041c304828701b904a64e3859114ce271c4e2845315d904962c88f85138d029e4bd8591132101de55b8127099201dc1cc80a6823f12345c08128820f01c40cd807110f215ac5ec82b9025a07d47ae81f90bea1f7a078c0ff039903be24d811c81d33b8c1c5407180e21aec0748e45050e236c303809b037a30cc1898e0f01e103a635d8071050e181c06ecc770ca6108c33540d1813607d479240cf93ea16444cd40c9938e16444cb40bb898210dc8c68ccf01d2037415a40879a9a1b0c5e04083a2e6) (ReplayFast.packedGroup 6 0x1ddc0548fb2823f129400d411b91f61c5208cc59308b5043659f89ca818f0c5406341038386140207cc11924922702078c4c700e5024e1c382c88003000404940ed80020552072c0010f4d0096000802481ab00043e540d1800207c2063c001244102f6000836e817700043fd40a780021af2051c001228102860008b08812b0004118408d80020b82044c001202501fe00088cc80ef00046d74073800244fa034c00103dd018600081e680b3000431f404d8bca1912021c9f91dbe27ca020c021004614b2014c0290336010400b8011005643e43d987510086148c02c89c70ffe3d742c8804c80b343e43d987510f5a45cc008801720c23d7402c815113bd01662c8805912f5010e014856b005200ac020801703363e8c30a87b30ea2010c2a481f500c2271c4e2897d139610bc4d94061802e3e8c30a87ad22e601846a6897e80c3005c7d186150f661d4403080171f4618543d6917300223df44338f5d0b22277a021c02900820df4015801720c23e8c30a87b30ea21eb43a99173033600447ae80a70086113c2de812500c326b402cc9b1135610bc4cc404d8056271c57d812880871ecc3a887ad22e6005c0c289d500861aa45d140438f661d443d69173002e088c27d8f7d0aae26b2020c029008215ac309804b00e60d1c021804d073247ec8cc818f021a016423f865505fa08e401d848f0ace1e742dc40598ede11dc0ec404d8052066c020806d025a02ec15c8cad03ea15ac7d181f8808700a4020806d0ad63e8c211812d03ea02ec656811f03f101060158029804e0036014800d13b500a609a80290082009c03880430f5a45cc84d8e2513b5010623980270082006c5248071004e1e0c52c404385e63d82020c02700e2296402087ab05e501064f889db0e2e2962014c4770052010443f8071004e0b2c2108198808306f4014c1350052009c06840298052009c5248071004e296417987b50ec61eac87d831313b60104391801a8083000431691608053009c0388a59026a009c4ed8a5505460bcc3d687ab21f6000449585f30626178c3e589f100361e1c65a8321180e15fc249401b8052006c52240398712012a014c04d005201640218017148e010427c8189105e28fc01c89ec80b3010402c80430606005c020850b0b2610845c7405983362e9a026c19b0081010e239804180360102014c02913fd010601489ff147a27b44df804103ea40845224041854a01046718a44808329140dd809b03ae14bc017856b0022005c523853b06362b6437286f10ed220bc52081a90362166c2cc81d2805f47740d04029805228f40cd8043008200bc5228071148e016428584730329010e4df8041005e29140388a4703362cf47bb8ca0808300bc5228071148e01040218047174e10840178a4500e212345c785930a15010e0148a3c808317cc02181f502e6075a014c9bf09f200bc5228071148e00a4020850b0022016c191804d1eee220202cc6310c460ce459c404d805e29140388a470be6010c0fa807701350106318802f148a01c4523862314860ce42c88a3f008e2692017c47d08ea04bc4df802905e215c40258901005e00fc759807d131500fe1758669180a1f0a017c11b145d00a60148a45005e009c51f402f805229144df804713ae2e044d281fd131500a623c847d08ea004448089bf0096275c51782a308ae0e241ca401b82060e52009c3d3190a3ecc645400d857e01ca000c00101f21a94000808d05d6059431d82890bda077a000c00d19ee003400085ef0bd6004c680850519ba342c2058cf3090a0514100815d19ca03c466c401388ce0002006c00108ce012c00084cd0bda17ac2f7800d00261f5c28280110aa20ec2009c5ed0bde0e8400085eb1c62399407e85051b8a12147378145081636040e68e4901fe05746ac400d8096000431c85ed0bd617bc1f4801d001a004c1e18e350a0a121473d8d85003637ac122816b1a620fd47398e4b080e08040a18dc880370f0c71a81450846010400085ed0052090c00d82151c1211143e8823504c60c146e4817f1cb20d246984029878638d407680410bda01fc34086ed176a0a6a00dce350486006c70440138bde17b431c801d000217ac7188e650a0a108c07684851cde05142058d8123b2368c04a8013048a090c6f48e0500370a2c09e40139b0238c40a28001002600fc6f481e102860d1c1378dc4802738c40a280ed000217bc0098d2f00b22cec131829b108e1ba46ac925f018d004e1f486390bda028401483ff04c6055c25182df0e0100361f480010bda17ac2f7800d1c6a14141fd84851a620514009802904c609b44438dea802738d412280611bd500362108423000217ac2f785ed0c7200742e285c1001a309c279828f24d500361fd804d07e2000420a85eb0bde12140a285ed0b0a003427b80bd02fe004c1b384030bda17ac10685b480273a0c6c48da908164762006c3f10bde17b42c286390b8e1002000c5ef0bda00340c985c70b8217ac1d0842108e20da477183fb222e1f14010863b01d208048f3825f003601a429b8485028a01341f4816f0146061c009807f005219e468992570001004e2b181e2801b064c100816f00d200340098421005e012c6dc83c31b9217b42f585ef0ae60f9c2b18ada805f012c2f685eb0bde10843eb802f0a62061c02584f90786019c06a8e7b081a)))) (q (q (ReplayFast.packedGroup 6 0x240018047027a0e8400c911f11ae17542868073036e19da00cc0090626109441480af0da5002600480030626011c1d0800b027a19dc02c84cb10f2000c0e580470ae6002400183130742002c09e867700b2132c00c8829205223641f98023012a1b4a011ccd5245d00661898176801300240018313008e03a40118c630d910026001800b0022012c023815100120e240668019085a004a005c313008e002c0894009862619dc02c83fd008e0c4c142867700b2130c03581511c52108c20e84cf01f2002408040f991ae183c6e64009849a006c1778163228e0d6418b819f00120e6c268806480d71214001c05b076e0c4c07c892f0a06004c1a2800300360c4c1a3826323d613ac0d582eb181e023c32586210d1e0d5403583d124b616a40a740f986260edc084810b003613ac5a487f3084e09fc3e691eb23760bac3b84009801203e20a8c00914ad052e004866c81bf002406f413b801204ea0a3c0091215051600483da81af002406b4085801202120a1c00914b9030600480c0828300247b4413d8012158201bc009006d04e600487d6826f00240ac40bf801202fa08ac009022904d600488e2825b00247df412980123222092c0091ecd048e0048f1e8243002444f411d8012238208dc00917c904660048b2e821b00245cb41018012264a07bc009145503ce0048a4e81e300244d740ef80122dfa06ac00916d5033e0048b5a819b00245d040c980122f72061c00915bd02ee0048874816f002444240b18012306a055c009163102a60048bce81370024585408380122822040c00913ed01c60048aa880cb0024532405580122b12021c00915fd00ce0048a7e805f00244e4402980122a3a013c00913c100660048acc802f002451c401380122982006c009038200da005c2eb03390026004856b0052009c00480ab004e002c87c87ab21f600bc00480170032004c09681d5001a0f745e285cd0f2e13344d88a5f139603dc0194013804e380c31680290012333c8c681f68017006c87c87ab21f600bc00b80190016015487c87ad22e64a942f180130b2203cc08e81fd138100ce02189f48017002c0238008804f009c014401f8062007c01980c2804f002c00490f90f5a45cc01780110032009c038902b03fa074402390f90f5a00440324071804e0024005804721f21eac87d87b30ea21eb40178011002e26b43128065054a15ac4d889ab0be6146c76f859b1ad615542668429075a34b2032c5e3019e1c52013c00b0012011c87c87ad005e004400b85e30ffe032438a400b802e0024013806500160322032c0170012009c00c800b21f21eb48b980cf205626b42b5899d136203344d54055935a26c44d38f6b1355009e87c87ad005e00242f18027025a07d4041891b21f207743d64027802e43e43d685e3004e418438a40278012005c01790f90f5a45cc95285e3002247ec08b805501e6006c00689cb004e27e2017c19b0011004e4d689c7205627d2006c009001a10dc014804b0fea045c1cc84c10c5a0bcc3da86af0f662d643d691730032184c23b86110cb211646948ab703b2176c160825f00aa02c47b181af034e06b403e818d1a5a3b3c18080bb099a0bb4162821f02e2092406591991d260844205814e801b02ac01440098012003400b8a59001227c44e180d91c39003600b800d00122962006c00d00122952006c005001a035400984210135004e0fa801708420bcc3d68777001220fc0098174801b00245248009001a002401789f11d620bcc3d590fb0f5a24ac00480651406020418d91770aee2ea418784cd02d2006a032c2f30f5a24ac8b980091386387495081f50652093453d831711ae0bbc02d909a805f00244f88fd50012489444086e5076e280a009c0090792004c70e8735185d005e03280170c5600bc210809b06ae0852017c065005e43e43d69173002e042c077402f802e042c87c92a5002e178c017801b01e601b400b8071089a1324063402f802e01c426080c6803300244c7897d003243e43d691731302009e36181f5004d006600c84f9002e00440178fd513221644005897a805f005c4ca4019803200244c74027805e04b200cc19b131900260138121015243e43d68777003207d47d9800918e6076c87c87ad0012178c2c98bad023502a600c90f90f5a1ddc0fa81191f66002451440198136002601380a900b6002405b90f90f5a1ddc02587ed13d5002605b90f90f5a048c31880a9001214a43bb8e7506fa012c3f681fb04120e04086862d090e24ac8b983e92542045c2808017002203c44fe882700324a84080906b1475006600884f9097a0062091c2c7016f002487c87ad22e602da086c10d21f21eb48b9800902461b0c10187530096006c7fa8017159e43e43d68009024645cc09286c304062f6419c8990824b002487c87ad22e6048c3618203021a0bea091c0a9004e016c87c87ad0ea6012c00d8ff517b2005c60f8c210b1a488c2d9412180b602a2086c1230151002601390f90f5a1e2c3bb80a9138e0d4c73a81f506fa0494094810d06523014906824d19ae0f2c1fe841d00b2051c004410d825204340af8016821b04844e090f90f5a1ddc1a989c70b1a14bc08641218252009c4e3858d015203540904129800a02a2086c9b7063e0432092c0a91c4e18f483d4121a1f21eb42f1805b02f902a60a090f90f5a) (ReplayFast.packedGroup 6 0x11cc72d80230042013403487f8804703140698426804300b4308844a803710d402d8611005a0084011847300a215242918143003600b421a805b0c22008401185490a46176c12e801d002618940a3805108c2443c08b812b241e007c053803306a201b41768171019602b401b4023999e084c09580610c6a1182010c473005a0e7c02d8435001615ac0968143004a008402b91fb08c202cc0114025805a15ac0a1805b08e6014421a8f070037006c01280238992006c005812906da004c07b80f300463c0a010c01d073e00840a3801304be19640318117006601b401bce9301e100ce0198591005300dc0144051805a017c239847700f2014402e80d7038e0e7c2b5830120fe3b940b0804b210101e603c802c80bf00b402f8079a3f611cc23b805b003a035c00580f101ee03cc0328597128a388a02fc02d00b636ac02f80790a46333c2a440799b5611dc0ad402d88ea00b2012c6350c2201e424f8055027e34b4088807f05da036c2b2802480f30cbc09f402d805a132402d80bf02a200bc07880f7040e006c31384af001a01e2016c47500b610d4078801d005e002c096802c80630084018813280f711ec23984790229009e1c780268007000c02740798bca0d8a03bc151040600ba029c053023d012e1e1804a80e301e4025406f80f6012a036c07d009501a624383e480ab121c0bd401b8982006a029c43d00350136316801a808f172c029403f8c7a231201bc5e9028900b629e8150803b00b4239801c805b04dc210801d805a04940918011002610dc3fa8117003a18c42b580810766050c1e58c810f1a455c950802e805b05440408101005e08cc009401d8016019200cc47d0cb100361c3804a8017002c016800d0d76031a006c60b1b3e011c025863d0c56013400d801904fe00b4305887b038200743e086bb001a11f430f82150cb200fc0e3800f00924012006c02d03821f040064019809a1f04265802d003a0704305801b0c4e012c25784750286004c0a88935006d00360a8800d0031011e00e8d57008e01362768ebc808f027c30580e30ccd00b6005802b005a00742b9402d80561f04315805b000a135455a802d01ce21e426540418c3e420201fc9c7007e324c6178f0d12dd00fe0088627007e10640208a7d11de2b745598595016901060088627008e010458b8c09009a24ea020c2a50d861bd43a78041166a382c49140418b2a1adc0208974808f27bc6598451168100fe008803f040601544f78a31054a011c15d891e80ab163431380411c3e23da020c627016a27f41b88fb0807f1634008862711de00fc15280471c1629ca01fc9ef016a2a6a01bc1190162011c086400b806e180400e862b18ee00fc00584630ca100fe07283c0801700dc30085710c56002c00280d101d9002e01b8601001601a4238803f003a015402585710f82187c10a821d0cb21f4c653848f064a23ba01fc037007e18042b8801d0c5602242c283a700420acc020807680d311f401b403f88ea00da005c03708ea00dc300828701ba00dc034800b0ae208541d0804b0c3e11f409780e103fe00fa034c0370ae20e8400e857910f21f0426580a3042a187c65383e708fa04bc0838fe880ab18ac034823c808f081c36186ef24ca0a941254037803a131401b800905f200740a5803a806f00bc00e81430026146c023806d02a2021401b8e2f00dd011e2f487c1002218240238071012200ca023c60901e2011c02a812101520a4406e80c880ab00740a185fd1efa1bbc37d8e3f22bd011e00e8143008e043402a80b10236021c05c82f9001204647be86ef0df60b6455d4087803a1312023c047005601b400b804b010e004a035c06b01be00ea043cbff10f2006a035c1fd0172026a023c01d028605446d28593008e0304004806b0202080c06780d501de18a437e404782a2164c00e8143193a05442c9801d028614543e080471382035425c834e808f0544043820b008d021e0a88593003a050c28a85390e9e1f04061807109721cf2037c06f0d8601c2037ce1b008f1b0c054401d9c8a00742b580470662012c037856f02a2030443c801300363ecc3be877f0e9a1be40498087021901be023856f0011011e00e856b008e15bc0358f8b0f8240a407a81510026104474e406b8f82048a023c01d0f8201ac16a804680d701ac00e8e451f161f04046904b00dd02362b780c1003a02fc10a8e451f16012c0a886070c560254653855f0ac6118c046406b8ade0c040b182150ade0be472280c105b60c040b2856f057e007423b806a812b015401483c500e101ae02583a10272407c85090971df61dec83340478ade004c0a881351d39010e0a98012803b011c72281050f8218ac20e84230ade15ac27e8151002618942c68517003a09fc142801101821efa00ec56f0ad6054408280130a2e18943e0863d00861f4408e801d1bda02ec701809d003602dc25881a2808715bc082841d1c8a108c27e80130ad605440238333066e0be40359213002a0a0c0218033046602aa035c56f066e391419982f9051e041420e842309fa15ac0238005042a00546538032808f3914082862b013215ac2b7815105d6038c3e883fd07ea0164199828f051a0be40098443005210c461a80050065008e1f483cb079a006c1d98102803314bc469862700221bac3aa81511fea005a004c0090842)) (q (ReplayFast.packedGroup 5 0x46791824521a5002e000816d1a7e173a000c003004e005c0128021005e002c0008931070a00dc111803b002a2ebc3508d78800300bc09780110052006c0188001004623ca017c12f005a041c0178fb4802b1b1434a83f7002a0a0c478403785ee0e1418e8036801b0d9486a40018002003201bc001042d00ce000804680630004482402f800248ca004c605001100b600081c68057002430f80411886012c83f40298012000423c83d88003002430f8000804f15c4004401b8cb2006a012c56f0011008e01c81ce804311e400440018012000428880fb00060d1c01087e908fa04bc08388ef038a09447598ff11fba3fbc038817f00ce0a7c20686ed03490086004800100420c4c3f4808f0ade235c0398e27032e00fc05e87d1037e370c2cf4021801215c40048001042a11f4004851101f607142ce82210ade065c0478ca7081e08ea000c009000615c42b78dcd0046006410a835d06b618dc0128ca7207207b4010800f0002059c024801c804b00242b88dcd042a000c23e812f020e1f0a00cc0190011008e00480190012000c2b883a107f20fc41f48dcd1f82086c2c2925318c6009401187c2804b459c02a805280470d1c06c90591df23dfc832818101d614dc052814d0c1900860018030803b42a4853804b1df1006e0368eb2802f11f400440138c3e0022006c9fd012e23fa004c003005e04040098009001a07f4078400d802e004400685190101005e080819b00ee005c017800d0336054403d801d007210e2009c083002600bc078800b00420192009c00b0035003600681510b1a004a006c02b00190086040810f0201006e015812d003a0544009858d005e1c9c080400d80261644078400388ea000c004847508ee11cc00180050042006c17f81c7009e035c2648dc100b1000e010821508ea003400184c90042054400d842108ee071c17f80d71b82419402c800500450036001800d052a045c23a8021003a0544005800901e204b42ca82ad005d00360108475003a010c0a8400388ea00840018151003603dc078800d004e00ba001c02108ea000a011c141005d008623b801b08ea0084239856b004a151c13482fd0276167411d8022804b11d401091fb08e6006c21a847708c20bf431a863d1fbe196405e813a804311dc010805d00564672010c47708be0082011cca7020100862a485db04ba000423a8021005604a400d82fd0caa15ac11c808b0a921734005812d028e050c00e81170f2e03f4014806b0089008623a856b0286002c00e811700360e640938655028e0bf40158013025a196411c803300da01ac77c401b805a15c423b802d00b6006c1cc839704d2) (q (ReplayFast.packedGroup 3 0x9c0038003000a00647918ef907ce329c6e1849901b1001600380170cb2009c0478ef901b20014050843a8017000400f8007002e19c400b82691d66000c01389331df2493c016800e800f008c013806f00da001c03a8017000600a400d8009001a00ac02584a100220072004c0010012002c10a8061000a00543c4402b80de01b403a8001057e05246538703007a370c07f8179001a102c1ce81e51af200ac7e0903880530004013801700060afc2338d57178a00d40988205002a00f40a48ca70e0605e481c80ff1af20e74206840721d9008e00b8003005d006e00b800105ca360a00ac0010012227417484d905c5) (ReplayFast.packedGroup 0 0x4c01080250002009c00b800303ea00cc00440038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35529 : (runProg 6 (evenMask 217) (s35529,get4 s35529 0) p35529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h64 h75 h78 h84 h90 h93 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4051 u14 14) u78 78) u84 84),Z7160,(R u1 Z4 1)⟩,⟨Z878,(R (R Z4984 u14 14) u78 78),Z878,Z878⟩,⟨Z1977,(R Z5513 u93 93),Z1977,Z1977⟩,⟨(R u121 Z3045 121),(R Z6412 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z163,(R Z4240 u117 117),(R Z7446 u28 28),Z163⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5072 u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2284 108),(R Z5739 u117 117),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3357,Z6664,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4743 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5207 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6002,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3577,Z6806,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4907 u14 14) u78 78) u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,(R Z5351 u90 90),Z1715,Z1715⟩,⟨Z2735,(R Z6202 u75 75),Z2735,Z2735⟩,⟨Z3784,(R Z6960 u88 88),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4078 u14 14) u78 78),(R Z7212 u75 75),(R u65 Z22 65)⟩,⟨Z919,(R (R Z5004 u14 14) u78 78),Z919,Z919⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5550 u93 93),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3124,Z6464,Z3124,Z3124⟩⟩,⟨⟨Z247,Z4367,(R Z7514 u88 88),Z247⟩,⟨Z1235,(R (R Z5108 u84 84) u93 93),Z1235,Z1235⟩,⟨Z2334,(R Z5824 u117 117),Z2334,Z2334⟩,⟨Z3422,Z6725,Z3422,Z3422⟩⟩,⟨⟨(R Z462 u14 14),Z4778,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1566,Z5246,Z1566,Z1566⟩,⟨Z2530,Z6052,Z2530,Z2530⟩,⟨Z3616,(R Z6839 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4926 u14 14) u78 78),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1759 u100 100),(R Z5380 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2842,Z6260,Z2842,Z2842⟩,⟨Z3830,(R (R Z7043 u28 28) u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4099 u14 14) u78 78),(R (R Z7250 u28 28) u75 75),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5031 u14 14) u78 78),Z973,Z973⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5612,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3211,(R (R Z6530 u88 88) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z315 7),(R Z4470 u100 100),(R (R Z7596 u28 28) u119 119),(R u7 Z315 7)⟩,⟨Z1352,(R Z5142 u84 84),Z1352,Z1352⟩,⟨(R u126 Z2380 126),Z5878,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,(R Z6749 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R Z518 u43 43),Z4828,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1603 u93 93),(R Z5294 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2589 116),Z6108,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3665,Z6886,Z3665,Z3665⟩⟩,⟨⟨Z803,(R (R (R Z4945 u14 14) u78 78) u90 90),Z803,Z803⟩,⟨(R Z1814 u100 100),(R Z5420 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2949 121),(R Z6312 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3875,(R Z7084 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4126 u84 84) u90 90),Z7398,(R u65 Z71 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5052 u14 14) u78 78) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2187,(R Z5685 u100 100),Z2187,Z2187⟩,⟨Z3322,(R Z6599 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z333 71),Z4668,(R Z7734 u28 28),(R u71 Z333 71)⟩,⟨Z1378,(R Z5177 u84 84),Z1378,Z1378⟩,⟨Z2430,Z5966,Z2430,Z2430⟩,⟨Z3531,Z6781,Z3531,Z3531⟩⟩,⟨⟨(R u108 Z590 108),Z4867,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u1 Z1663 1),(R (R Z5332 u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2647 116),(R Z6168 u119 119),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3749,(R (R Z6906 u75 75) u88 88),Z3749,Z3749⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4964 u14 14) u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1920 u117 117),Z5458,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2965,(R Z6360 u88 88),Z2965,Z2965⟩,⟨(R (R Z3974 u14 14) u78 78),(R Z7121 u88 88),(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4057 u14 14) u78 78) u90 90),(R Z7181 u75 75),(R u1 Z10 1)⟩,⟨Z884,(R (R Z4989 u14 14) u78 78),Z884,Z884⟩,⟨(R u7 Z1995 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6422,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4264 u90 90),Z7461,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5077 u84 84) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2299,(R Z5748 u117 117),Z2299,Z2299⟩,⟨Z3375,(R Z6708 u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,(R Z5218 u117 117),Z1464,Z1464⟩,⟨(R u104 Z2489 104),Z6020,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3591,Z6811,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1726,Z1726⟩,⟨Z2744,(R Z6210 u75 75),Z2744,Z2744⟩,⟨Z3801,Z6965,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4082 u14 14) u78 78),(R Z7220 u75 75),(R u65 Z27 65)⟩,⟨(R Z940 u23 23),(R (R (R Z5008 u14 14) u78 78) u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2083,(R Z5566 u93 93),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6492 u119 119),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z289,(R Z4392 u93 93),(R Z7524 u28 28),Z289⟩,⟨(R u57 Z1245 57),(R (R Z5113 u84 84) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2345,Z5831,Z2345,Z2345⟩,⟨Z3428,Z6732,Z3428,Z3428⟩⟩,⟨⟨Z481,(R Z4794 u90 90),Z481,Z481⟩,⟨(R Z1578 u23 23),Z5260,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u121 Z2547 121),(R Z6060 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z6845 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z768,(R (R Z4931 u14 14) u78 78),Z768,Z768⟩,⟨Z1763,(R (R Z5393 u90 90) u117 117),Z1763,Z1763⟩,⟨(R u57 Z2937 57),Z6270,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3854,(R Z7050 u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4103 u14 14) u78 78),(R Z7262 u75 75),(R u1 Z43 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5036 u14 14) u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2141,Z5641,Z2141,Z2141⟩,⟨(R Z3233 u64 64),(R Z6538 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4524,(R Z7611 u119 119),(R u71 Z320 71)⟩,⟨Z1359,(R Z5151 u84 84),Z1359,Z1359⟩,⟨(R u126 Z2391 126),Z5902,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R (R Z6753 u75 75) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z548,(R Z4838 u100 100),Z548,Z548⟩,⟨Z1614,Z5305,Z1614,Z1614⟩,⟨(R Z2611 u118 118),Z6116,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3672,(R Z6890 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4950 u14 14) u78 78) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z5425 u93 93),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2953 121),Z6322,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3879,(R Z7096 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4152 u84 84),Z7404,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R Z5058 u84 84),Z1080,Z1080⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5703 u100 100) u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3326,Z6608,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z337 7),(R Z4716 u117 117),(R Z7748 u28 28),(R u7 Z337 7)⟩,⟨(R Z1391 u75 75),(R (R Z5188 u84 84) u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2437,Z5974,Z2437,Z2437⟩,⟨Z3547,Z6785,Z3547,Z3547⟩⟩,⟨⟨Z599,(R Z4885 u117 117),Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2665 u119 119),(R Z6179 u75 75),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3757,(R Z6911 u75 75),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4968 u14 14) u78 78) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z5468,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6370,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4010,(R Z7129 u28 28),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4063 u14 14) u78 78),(R Z7194 u75 75),(R u1 Z14 1)⟩,⟨Z909,(R (R (R Z4994 u14 14) u78 78) u100 100),Z909,Z909⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6438,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4308 u90 90),Z7468,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5087 u84 84) u90 90),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2306,Z5768,Z2306,Z2306⟩,⟨Z3384,Z6716,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4752 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R Z5224 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6032,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3596,Z6822,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,(R Z5366 u90 90),Z1736,Z1736⟩,⟨(R u62 Z2781 62),(R (R Z6230 u75 75) u119 119),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3809,(R Z6985 u88 88),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4090 u14 14) u78 78),(R Z7230 u75 75),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5014 u14 14) u78 78),Z958,Z958⟩,⟨(R u57 Z2102 57),(R Z5576 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 Z3191 62),(R Z6502 u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z296,(R Z4418 u93 93),(R (R Z7578 u28 28) u88 88),Z296⟩,⟨(R u121 Z1277 121),(R Z5121 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z5842,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,(R Z6737 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R Z490 u90 90),Z4800,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1586,Z5267,Z1586,Z1586⟩,⟨Z2567,Z6074,Z2567,Z2567⟩,⟨Z3645,(R Z6855 u119 119),Z3645,Z3645⟩⟩,⟨⟨Z778,(R (R Z4936 u14 14) u78 78),Z778,Z778⟩,⟨Z1768,(R Z5402 u90 90),Z1768,Z1768⟩,⟨(R u57 Z2941 57),Z6296,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3861,Z7070,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4113 u14 14) u78 78),(R (R Z7271 u75 75) u119 119),(R u65 Z63 65)⟩,⟨(R Z1044 u23 23),(R (R Z5041 u14 14) u78 78),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2159 u44 44),(R Z5649 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6560 u28 28),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4562,(R (R Z7688 u28 28) u88 88),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5165 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z5923,Z2404,Z2404⟩,⟨Z3517,(R Z6758 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4843 u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1633,Z5312,Z1633,Z1633⟩,⟨Z2631,(R Z6126 u88 88),Z2631,Z2631⟩,⟨Z3703,Z6894,Z3703,Z3703⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R Z5430 u93 93),Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z6340,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3883,Z7101,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4176 u84 84) u117 117),Z7416,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5062 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5711,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3335,(R Z6628 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4734 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R Z5195 u90 90),Z1427,Z1427⟩,⟨Z2441,Z5984,Z2441,Z2441⟩,⟨Z3564,(R Z6792 u119 119),Z3564,Z3564⟩⟩,⟨⟨(R Z621 u14 14),Z4892,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5341 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6187 u75 75),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3763,Z6933,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4973 u14 14) u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1951 104),(R Z5490 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3018,(R Z6400 u119 119),Z3018,Z3018⟩,⟨Z4030,(R (R Z7136 u28 28) u119 119),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4069 u14 14) u78 78),(R Z7203 u75 75),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4998 u14 14) u78 78) u100 100) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6450 u88 88),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4354 u117 117),Z7494,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u23 23),(R Z5101 u84 84),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2316,Z5817,Z2316,Z2316⟩,⟨Z3390,(R Z6720 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z450,(R (R Z4764 u84 84) u117 117),Z450,Z450⟩,⟨Z1554,(R Z5233 u93 93),Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z6044,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,(R Z6831 u88 88),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4922 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5372 u90 90),Z1755,Z1755⟩,⟨(R Z2795 u56 56),Z6244,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3822,Z7002,Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4095 u14 14) u78 78),(R (R Z7245 u75 75) u88 88),Z35⟩,⟨(R Z967 u84 84),(R (R Z5019 u14 14) u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z5583 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z6510 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4452,(R Z7589 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5132 u84 84) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z5852,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,Z6742,Z3469,Z3469⟩⟩,⟨⟨Z499,(R Z4820 u93 93),Z499,Z499⟩,⟨Z1598,Z5286,Z1598,Z1598⟩,⟨(R Z2582 u52 52),Z6092,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3656,Z6863,Z3656,Z3656⟩⟩,⟨⟨Z783,(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),Z783,Z783⟩,⟨(R Z1790 u43 43),(R (R Z5413 u90 90) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2945 57),(R Z6306 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3866,Z7075,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4119 u14 14) u78 78),(R Z7310 u28 28),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),(R (R Z5046 u14 14) u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 Z2164 108),(R Z5661 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3318,Z6574,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R Z4636 u117 117),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u71 Z329 71)⟩,⟨Z1369,(R Z5171 u84 84),Z1369,Z1369⟩,⟨(R Z2423 u43 43),Z5958,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3524,(R Z6769 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z586,Z4854,Z586,Z586⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5323 u90 90) u117 117),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2636 u52 52),Z6138,(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3713,(R Z6902 u75 75),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4959 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z5438,Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6352,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3899 u14 14) u78 78),(R Z7108 u28 28),(R (R Z3899 u14 14) u78 78),(R (R Z3899 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z159,(R Z4197 u93 93),(R Z7436 u88 88),Z159⟩,⟨Z1107,(R Z5067 u84 84),Z1107,Z1107⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5728 u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3351,Z6644,Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4738 u14 14) u78 78),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5202 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,(R Z5992 u28 28),Z2454,Z2454⟩,⟨Z3570,(R Z6796 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4900 u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5346 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2726,(R (R Z6192 u75 75) u88 88),Z2726,Z2726⟩,⟨Z3778,Z6940,Z3778,Z3778⟩⟩,⟨⟨Z869,(R (R (R Z4978 u14 14) u78 78) u93 93),Z869,Z869⟩,⟨(R u104 Z1961 104),Z5502,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3029 57),(R Z6408 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4036 u117 117),(R Z7151 u119 119),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z7162 u119 119),(R u1 Z5 1)⟩,⟨Z879,(R (R Z4985 u14 14) u78 78),Z879,Z879⟩,⟨(R u7 Z1990 7),(R Z5514 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6416,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z164,Z4246,(R Z7447 u28 28),Z164⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5073 u84 84) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2287 108),Z5741,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3359,(R Z6670 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4744 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1458,Z5211,Z1458,Z1458⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),Z6004,(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,⟨Z3578,(R Z6807 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,(R (R Z5352 u90 90) u100 100),Z1717,Z1717⟩,⟨Z2740,(R Z6204 u75 75),Z2740,Z2740⟩,⟨Z3786,(R Z6961 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4079 u14 14) u78 78),(R (R Z7216 u75 75) u88 88),(R u65 Z23 65)⟩,⟨Z926,(R (R Z5005 u14 14) u78 78),Z926,Z926⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5561 u93 93),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6468,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4371 u93 93),(R Z7515 u88 88),(R Z268 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5109 u84 84) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z5827,Z2336,Z2336⟩,⟨Z3424,Z6728,Z3424,Z3424⟩⟩,⟨⟨(R Z463 u14 14),(R Z4780 u117 117),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1569,(R Z5247 u100 100),Z1569,Z1569⟩,⟨(R u121 Z2535 121),Z6054,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R Z6840 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z758,(R (R Z4927 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1760 u100 100),(R Z5381 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2848 u23 23) u56 56),Z6262,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3833,(R Z7045 u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4100 u14 14) u78 78),(R (R Z7251 u28 28) u75 75),(R u1 Z40 1)⟩,⟨Z976,(R (R (R Z5032 u14 14) u78 78) u117 117),Z976,Z976⟩,⟨(R u121 Z2126 121),Z5631,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3229,(R (R Z6531 u88 88) u119 119),Z3229,Z3229⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4490 u100 100),Z7598,(R (R u7 Z317 7) u23 23)⟩,⟨Z1353,(R (R Z5144 u84 84) u117 117),Z1353,Z1353⟩,⟨(R u126 Z2382 126),Z5890,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,(R Z6750 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R Z519 u43 43),Z4832,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1604,(R Z5299 u117 117),Z1604,Z1604⟩,⟨(R u116 Z2590 116),Z6110,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3666,Z6887,Z3666,Z3666⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1822,(R Z5421 u93 93),Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z6316,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3876,(R Z7085 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z87,(R Z4131 u84 84),(R Z7400 u88 88),Z87⟩,⟨Z1076,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1076,Z1076⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5686 u100 100),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3323,(R Z6600 u119 119),Z3323,Z3323⟩⟩,⟨⟨Z334,Z4688,(R Z7738 u28 28),Z334⟩,⟨(R Z1388 u75 75),(R Z5181 u84 84),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2433 107),Z5968,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3534,(R Z6782 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u108 Z591 108),(R Z4879 u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u1 Z1666 1),(R (R Z5333 u90 90) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2649 116),(R Z6172 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3753,(R (R Z6907 u28 28) u75 75),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4965 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u117 117),(R Z5460 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z3975 u14 14) u78 78),(R Z7122 u88 88),(R (R Z3975 u14 14) u78 78),(R (R Z3975 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7188 u75 75),(R u1 Z11 1)⟩,⟨Z887,(R (R Z4990 u14 14) u78 78),Z887,Z887⟩,⟨(R u7 Z1996 7),(R Z5519 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3057 121),Z6424,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4266 u90 90) u100 100),Z7462,(R (R Z191 u84 84) u100 100)⟩,⟨(R u71 Z1167 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2300,(R Z5749 u117 117),Z2300,Z2300⟩,⟨Z3376,Z6713,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4749 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5220,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6026 u119 119),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3593,Z6812,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R (R Z5362 u90 90) u100 100),Z1729,Z1729⟩,⟨Z2745,(R Z6212 u75 75),Z2745,Z2745⟩,⟨Z3803,(R Z6972 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4083 u14 14) u78 78),(R Z7224 u75 75),(R u65 Z28 65)⟩,⟨(R Z942 u23 23),(R (R Z5010 u14 14) u78 78),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u57 Z2089 57),(R (R Z5568 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6494 u28 28) u88 88),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z292,(R Z4399 u93 93),(R Z7525 u28 28),Z292⟩,⟨(R u57 Z1248 57),(R (R Z5114 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z5833 u117 117),Z2346,Z2346⟩,⟨Z3430,Z6733,Z3430,Z3430⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4795 u90 90) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1579 u23 23),Z5262,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u121 Z2548 121),(R Z6064 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R (R Z6847 u28 28) u119 119),Z3633,Z3633⟩⟩,⟨⟨Z775,(R (R Z4932 u14 14) u78 78),Z775,Z775⟩,⟨(R Z1764 u100 100),(R Z5396 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2938 57),Z6272,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3858,(R (R Z7052 u75 75) u119 119),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4104 u14 14) u78 78),(R Z7265 u75 75),(R u1 Z44 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5037 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2143,Z5642,Z2143,Z2143⟩,⟨(R Z3234 u64 64),(R Z6542 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4528,(R Z7622 u119 119),(R u71 Z321 71)⟩,⟨Z1360,(R Z5152 u84 84),Z1360,Z1360⟩,⟨(R Z2396 u78 78),Z5906,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3506,(R (R Z6754 u28 28) u75 75),Z3506,Z3506⟩⟩,⟨⟨Z551,(R Z4839 u100 100),Z551,Z551⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5306,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6118,Z2613,Z2613⟩,⟨Z3675,(R Z6891 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z809,(R (R (R Z4951 u14 14) u78 78) u90 90),Z809,Z809⟩,⟨Z1871,(R Z5426 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6324,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3880,(R Z7097 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4158 u84 84),(R Z7412 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5059 u84 84) u93 93),Z1082,Z1082⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z5704 u100 100) u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3327,Z6618,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z339 7),(R Z4719 u117 117),(R (R Z7753 u28 28) u119 119),(R u7 Z339 7)⟩,⟨(R Z1392 u75 75),(R (R Z5189 u84 84) u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2438 107),Z5976,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3548,Z6786,Z3548,Z3548⟩⟩,⟨⟨Z615,Z4887,Z615,Z615⟩,⟨(R u65 Z1692 65),(R (R Z5338 u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6180 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3759,(R Z6914 u75 75),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4969 u14 14) u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z5481,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6374,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4018,(R Z7130 u28 28),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4065 u14 14) u78 78) u93 93),(R Z7195 u75 75),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4995 u14 14) u78 78) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5532 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3071,Z6440,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4311 u90 90),Z7489,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R (R Z5088 u84 84) u93 93),Z1193,Z1193⟩,⟨Z2308,(R Z5775 u117 117),Z2308,Z2308⟩,⟨Z3385,Z6717,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4756 u84 84) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5227 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R Z6034 u75 75),Z2507,Z2507⟩,⟨Z3606,Z6823,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5367 u90 90),Z1743,Z1743⟩,⟨(R u62 Z2789 62),(R (R Z6232 u75 75) u119 119),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3813,(R Z6992 u28 28),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4091 u14 14) u78 78),(R (R (R Z7238 u28 28) u75 75) u88 88),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5015 u14 14) u78 78),Z961,Z961⟩,⟨(R Z2105 u43 43),(R (R Z5577 u93 93) u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6504 u88 88),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4420 u93 93),(R Z7580 u88 88),(R Z297 u78 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5123 u84 84) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),(R Z5843 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,(R Z6738 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4809 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1588,Z5272,Z1588,Z1588⟩,⟨Z2570,Z6076,Z2570,Z2570⟩,⟨Z3647,Z6856,Z3647,Z3647⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4937 u14 14) u78 78) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1771,(R Z5406 u90 90),Z1771,Z1771⟩,⟨(R u57 Z2942 57),Z6298,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3862,(R Z7071 u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4114 u14 14) u78 78),Z7294,(R u65 Z64 65)⟩,⟨(R Z1046 u23 23),(R (R Z5042 u14 14) u78 78),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2160 u44 44),Z5652,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z6566 u28 28) u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4566,(R (R Z7689 u28 28) u88 88),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R Z5167 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2409,Z5930,Z2409,Z2409⟩,⟨Z3519,(R Z6761 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4847 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1635,(R (R Z5313 u90 90) u93 93),Z1635,Z1635⟩,⟨Z2632,(R Z6130 u28 28),Z2632,Z2632⟩,⟨Z3708,Z6895,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4955 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5435,Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R Z6346 u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3885,Z7104,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4182 u84 84),(R Z7424 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5063 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5713 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3337,Z6630,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1430,(R (R Z5196 u90 90) u100 100),Z1430,Z1430⟩,⟨(R u107 Z2444 107),(R Z5986 u88 88),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3566,Z6793,Z3566,Z3566⟩⟩,⟨⟨(R Z623 u14 14),Z4893,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1700 65),(R Z5342 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6188 u75 75),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3764,(R Z6935 u88 88),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4974 u14 14) u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1952 104),Z5493,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3019 57),Z6402,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4033 u117 117),Z7145,(R Z4033 u117 117),(R Z4033 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4071 u14 14) u78 78),(R (R Z7204 u75 75) u88 88),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5000 u14 14) u78 78) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2021 71),(R Z5540 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6452 u88 88),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4355 u117 117),(R Z7501 u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5102 u84 84) u93 93),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2318,Z5818,Z2318,Z2318⟩,⟨Z3412,(R Z6721 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z456,(R Z4767 u84 84),Z456,Z456⟩,⟨Z1557,(R Z5234 u93 93),Z1557,Z1557⟩,⟨(R u57 Z2518 57),Z6046,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z6832 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z5374 u90 90),Z1756,Z1756⟩,⟨Z2836,Z6248,Z2836,Z2836⟩,⟨Z3823,Z7009,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4096 u14 14) u78 78),(R (R (R Z7247 u75 75) u88 88) u119 119),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R (R Z5020 u14 14) u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5586 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),(R Z6512 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4455 u117 117),(R Z7590 u28 28),(R u7 Z306 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2365 62),(R Z5858 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3470,Z6745,Z3470,Z3470⟩⟩,⟨⟨Z514,(R (R Z4822 u93 93) u117 117),Z514,Z514⟩,⟨(R Z1600 u93 93),Z5287,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2584 u52 52),(R Z6100 u119 119),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3658,(R Z6873 u119 119),Z3658,Z3658⟩⟩,⟨⟨Z790,(R (R (R Z4941 u14 14) u78 78) u90 90),Z790,Z790⟩,⟨(R Z1791 u43 43),(R (R Z5414 u90 90) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2946 57),(R Z6308 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3868,Z7076,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4120 u14 14) u78 78),(R Z7322 u28 28),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5047 u14 14) u78 78) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z2173 108),(R Z5666 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3319,Z6576,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),Z4645,(R Z7706 u88 88),(R u71 Z330 71)⟩,⟨Z1372,(R Z5172 u84 84),Z1372,Z1372⟩,⟨(R Z2426 u43 43),Z5960,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3525,Z6773,Z3525,Z3525⟩⟩,⟨⟨(R u108 Z587 108),(R Z4855 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5325 u90 90),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2638 u52 52),Z6144,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3715,(R Z6903 u75 75),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4960 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,(R Z5439 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6354,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3903 u84 84),Z7110,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4212,(R Z7437 u88 88),Z160⟩,⟨Z1108,(R Z5068 u84 84),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5730,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3352,(R Z6650 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1443 u90 90),(R Z5203 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2458,Z5996,Z2458,Z2458⟩,⟨Z3572,Z6798,Z3572,Z3572⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1706,(R Z5347 u90 90),Z1706,Z1706⟩,⟨Z2729,(R (R Z6194 u28 28) u75 75),Z2729,Z2729⟩,⟨Z3780,Z6946,Z3780,Z3780⟩⟩,⟨⟨Z873,(R (R Z4980 u14 14) u78 78),Z873,Z873⟩,⟨(R u104 Z1963 104),(R Z5504 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3031 57),(R Z6409 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4042,Z7152,Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4055 u14 14) u78 78),(R Z7173 u75 75),(R u1 Z6 1)⟩,⟨Z881,(R (R Z4986 u14 14) u78 78),Z881,Z881⟩,⟨(R u7 Z1992 7),(R Z5515 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6418,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z188 u84 84),Z4248,(R Z7450 u28 28),(R Z188 u84 84)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5742,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3372,(R Z6672 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4745 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1459,Z5214,Z1459,Z1459⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6008,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3579,(R Z6808 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R (R Z5355 u90 90) u100 100),Z1723,Z1723⟩,⟨Z2741,(R Z6206 u75 75),Z2741,Z2741⟩,⟨Z3787,Z6963,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4080 u14 14) u78 78),(R (R Z7217 u28 28) u75 75),(R u65 Z25 65)⟩,⟨Z932,(R (R Z5006 u14 14) u78 78),Z932,Z932⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5562 u93 93) u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6472,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4372 u93 93),(R Z7522 u28 28),(R Z269 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z5110 u84 84) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R Z5828 u117 117),Z2342,Z2342⟩,⟨Z3425,(R Z6730 u119 119),Z3425,Z3425⟩⟩,⟨⟨(R Z466 u14 14),(R Z4789 u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1574 u23 23),(R Z5257 u100 100),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z6841 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z764,(R (R Z4929 u14 14) u78 78),Z764,Z764⟩,⟨(R Z1761 u100 100),(R Z5390 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2849 u23 23) u56 56),Z6264,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3835,(R Z7046 u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4101 u14 14) u78 78),(R (R Z7254 u28 28) u75 75),(R u1 Z41 1)⟩,⟨Z982,(R (R Z5034 u14 14) u78 78),Z982,Z982⟩,⟨(R u121 Z2128 121),Z5632,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R (R Z6532 u88 88) u119 119),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),(R Z4506 u100 100),Z7606,(R u71 Z318 71)⟩,⟨Z1355,(R Z5146 u84 84),Z1355,Z1355⟩,⟨(R u126 Z2386 126),Z5894,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z6751 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z546,(R Z4834 u117 117),Z546,Z546⟩,⟨(R Z1605 u93 93),Z5301,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2596,Z6112,Z2596,Z2596⟩,⟨Z3668,Z6888,Z3668,Z3668⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R Z5423 u93 93),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2951 121),Z6318,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3877,Z7092,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4136 u84 84) u93 93),(R Z7401 u28 28),Z88⟩,⟨Z1077,(R (R Z5056 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5688 u100 100),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3324,Z6602,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z335 7),Z4691,(R Z7741 u28 28),(R u7 Z335 7)⟩,⟨Z1389,(R Z5182 u84 84),Z1389,Z1389⟩,⟨(R u107 Z2434 107),Z5970,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3545,(R Z6783 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u108 Z592 108),Z4881,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u1 Z1668 1),(R (R Z5334 u90 90) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2655,(R Z6174 u75 75),Z2655,Z2655⟩,⟨Z3754,(R Z6909 u75 75),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4966 u14 14) u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1922 u117 117),Z5462,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6364 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z3976 u14 14) u78 78),(R (R Z7127 u88 88) u119 119),(R (R Z3976 u14 14) u78 78),(R (R Z3976 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R Z7191 u75 75) u88 88),(R u1 Z12 1)⟩,⟨Z888,(R (R (R Z4991 u14 14) u78 78) u100 100),Z888,Z888⟩,⟨(R u7 Z1997 7),(R Z5520 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6426,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4286 u90 90),Z7465,(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2302,Z5752,Z2302,Z2302⟩,⟨Z3378,(R Z6714 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4750 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5221,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2493 108),(R Z6028 u119 119),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3594,(R Z6818 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R Z5363 u90 90),Z1734,Z1734⟩,⟨(R u62 Z2777 62),(R Z6222 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3805,(R (R Z6982 u28 28) u88 88),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4084 u14 14) u78 78),(R (R Z7227 u75 75) u88 88),(R u65 Z29 65)⟩,⟨(R Z943 u23 23),(R (R Z5011 u14 14) u78 78),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u57 Z2091 57),(R Z5571 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6496 u28 28) u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4407 u93 93) u117 117),(R (R Z7530 u28 28) u119 119),(R Z294 u78 78)⟩,⟨(R u57 Z1254 57),(R Z5117 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2347,(R Z5834 u117 117),Z2347,Z2347⟩,⟨Z3434,Z6734,Z3434,Z3434⟩⟩,⟨⟨(R Z488 u78 78),(R Z4798 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1584,(R Z5264 u117 117),Z1584,Z1584⟩,⟨(R Z2556 u117 117),Z6068,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,Z6848,Z3642,Z3642⟩⟩,⟨⟨Z776,(R (R (R Z4933 u14 14) u78 78) u117 117),Z776,Z776⟩,⟨Z1765,(R Z5397 u90 90),Z1765,Z1765⟩,⟨(R u57 Z2939 57),Z6284,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3859,(R Z7057 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7266 u75 75),(R u1 Z45 1)⟩,⟨Z1023,(R (R (R Z5038 u14 14) u78 78) u117 117),Z1023,Z1023⟩,⟨Z2145,Z5646,Z2145,Z2145⟩,⟨(R Z3235 u64 64),(R Z6548 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4530,(R (R Z7633 u28 28) u88 88),(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),(R Z5155 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R Z5910 u88 88),Z2401,Z2401⟩,⟨Z3512,(R Z6756 u75 75),Z3512,Z3512⟩⟩,⟨⟨Z557,(R Z4841 u100 100),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6120,Z2626,Z2626⟩,⟨Z3677,Z6892,Z3677,Z3677⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4952 u14 14) u78 78) u93 93),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1879,(R (R Z5427 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6328,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3881,Z7099,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4162 u84 84),(R Z7413 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5060 u84 84),Z1088,Z1088⟩,⟨(R u107 Z2226 107),(R Z5707 u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,Z6620,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),Z4732,(R Z7756 u28 28),(R u7 Z340 7)⟩,⟨(R Z1393 u75 75),(R Z5193 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2439 107),Z5978,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3550,Z6787,Z3550,Z3550⟩⟩,⟨⟨Z618,Z4888,Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R Z5339 u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2694 116),(R Z6182 u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3760,(R (R Z6916 u75 75) u119 119),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4971 u14 14) u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u40 40),(R Z5484 u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6380,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4022,(R Z7131 u28 28),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4067 u14 14) u78 78) u93 93),(R Z7199 u75 75),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4996 u14 14) u78 78) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5534 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6446 u119 119),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R Z7491 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1194,(R Z5096 u84 84),Z1194,Z1194⟩,⟨Z2310,Z5777,Z2310,Z2310⟩,⟨Z3386,Z6718,Z3386,Z3386⟩⟩,⟨⟨(R Z436 u75 75),(R Z4758 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5229 u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u57 Z2509 57),(R Z6036 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,(R (R Z6829 u28 28) u88 88),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R (R Z5369 u90 90) u117 117),Z1744,Z1744⟩,⟨(R u62 Z2790 62),Z6236,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3817,(R Z6993 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4092 u14 14) u78 78),(R (R Z7240 u75 75) u88 88),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R (R Z5016 u14 14) u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5580 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3198 126),(R Z6506 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4422 u100 100),(R Z7581 u88 88),(R Z298 u78 78)⟩,⟨Z1296,(R (R Z5127 u84 84) u100 100),Z1296,Z1296⟩,⟨(R u62 Z2356 62),Z5845,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,Z6740,Z3445,Z3445⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4812,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1589,(R Z5273 u117 117),Z1589,Z1589⟩,⟨Z2579,Z6080,Z2579,Z2579⟩,⟨Z3649,Z6857,Z3649,Z3649⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1787 u43 43),(R (R Z5408 u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2943 57),Z6300,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3863,(R Z7072 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4115 u14 14) u78 78),(R Z7297 u28 28),(R u65 Z65 65)⟩,⟨(R Z1047 u23 23),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2161,(R Z5658 u100 100),Z2161,Z2161⟩,⟨(R Z3260 u128 128),(R (R Z6568 u28 28) u119 119),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4572,(R (R Z7690 u28 28) u88 88),(R u71 Z327 71)⟩,⟨(R Z1366 u28 28),(R (R Z5168 u84 84) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2415,Z5942,Z2415,Z2415⟩,⟨Z3521,(R (R Z6763 u75 75) u119 119),Z3521,Z3521⟩⟩,⟨⟨Z584,(R Z4848 u100 100),Z584,Z584⟩,⟨Z1638,(R Z5320 u90 90),Z1638,Z1638⟩,⟨(R Z2634 u52 52),(R Z6132 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,Z6898,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4956 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1893,Z5436,Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R Z6348 u119 119),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3886,(R Z7106 u119 119),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z141,(R Z4184 u84 84),Z7427,Z141⟩,⟨(R Z1101 u30 30),(R Z5065 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5715,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3339,Z6632,Z3339,Z3339⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4736 u14 14) u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1439,(R Z5197 u90 90),Z1439,Z1439⟩,⟨(R u107 Z2446 107),(R Z5988 u88 88),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3568,Z6794,Z3568,Z3568⟩⟩,⟨⟨Z625,(R Z4894 u117 117),Z625,Z625⟩,⟨(R u65 Z1701 65),(R Z5344 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2722,(R (R Z6190 u75 75) u88 88),Z2722,Z2722⟩,⟨Z3765,(R Z6936 u28 28),Z3765,Z3765⟩⟩,⟨⟨Z864,(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),Z864,Z864⟩,⟨(R u104 Z1954 104),(R Z5495 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3020 57),Z6404,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4034 u117 117),Z7146,(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4072 u14 14) u78 78),(R (R Z7205 u28 28) u75 75),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5001 u14 14) u78 78) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5544 u93 93),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6456 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4356 u117 117),(R Z7502 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R Z5104 u84 84) u93 93),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2320,Z5821,Z2320,Z2320⟩,⟨Z3413,Z6723,Z3413,Z3413⟩⟩,⟨⟨Z460,(R Z4768 u90 90),Z460,Z460⟩,⟨Z1560,Z5241,Z1560,Z1560⟩,⟨(R u57 Z2521 57),Z6048,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R Z6833 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4924 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z5375 u90 90),Z1757,Z1757⟩,⟨Z2837,(R Z6252 u88 88),Z2837,Z2837⟩,⟨Z3824,(R Z7040 u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4097 u14 14) u78 78),(R (R Z7248 u28 28) u75 75),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5029 u14 14) u78 78),Z969,Z969⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5602,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3209 126),(R Z6522 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4464,(R Z7591 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5138 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2370 u14 14),(R Z5859 u117 117),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3471,(R Z6747 u119 119),Z3471,Z3471⟩⟩,⟨⟨(R Z515 u43 43),(R Z4825 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1601 u93 93),(R Z5288 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2585,(R Z6102 u75 75),Z2585,Z2585⟩,⟨Z3661,(R Z6884 u75 75),Z3661,Z3661⟩⟩,⟨⟨Z791,(R (R (R Z4942 u14 14) u78 78) u90 90),Z791,Z791⟩,⟨(R u107 Z1805 107),(R Z5418 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2947 57),(R Z6310 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3873,Z7079,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4121 u84 84),(R Z7356 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5049 u14 14) u78 78),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 Z2175 108),(R Z5670 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3320,Z6580,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z331 71),Z4654,(R Z7709 u88 88),(R u71 Z331 71)⟩,⟨Z1374,(R (R Z5174 u84 84) u117 117),Z1374,Z1374⟩,⟨(R Z2427 u43 43),(R Z5962 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3528,Z6779,Z3528,Z3528⟩⟩,⟨⟨(R u108 Z588 108),Z4857,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1658 u88 88) u128 128),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u116 Z2642 116),Z6148,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3735,(R Z6904 u75 75),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4961 u14 14) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,Z5441,Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z6356,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3931,(R (R Z7118 u28 28) u88 88),Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z161,Z4216,(R Z7444 u28 28),Z161⟩,⟨Z1110,(R (R Z5069 u84 84) u117 117),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5732,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3353,(R Z6652 u119 119),Z3353,Z3353⟩⟩,⟨⟨Z387,(R (R Z4740 u14 14) u78 78),Z387,Z387⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z5998,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3574,Z6799,Z3574,Z3574⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,(R (R Z5348 u90 90) u117 117),Z1712,Z1712⟩,⟨Z2731,(R (R Z6196 u28 28) u75 75),Z2731,Z2731⟩,⟨Z3782,(R Z6948 u88 88),Z3782,Z3782⟩⟩,⟨⟨Z875,(R (R Z4981 u14 14) u78 78),Z875,Z875⟩,⟨(R u104 Z1965 104),(R Z5505 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3033 57),(R Z6410 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4046,Z7155,Z4046,Z4046⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4056 u14 14) u78 78),(R Z7180 u75 75),(R u1 Z7 1)⟩,⟨Z882,(R (R (R Z4987 u14 14) u78 78) u117 117),Z882,Z882⟩,⟨(R u7 Z1993 7),(R Z5516 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6420,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z189 u100 100),Z4250,(R (R Z7452 u28 28) u119 119),(R Z189 u100 100)⟩,⟨(R Z1127 u118 118),(R (R Z5075 u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2295,Z5746,Z2295,Z2295⟩,⟨Z3373,(R Z6706 u119 119),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4746 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5216,Z1461,Z1461⟩,⟨(R u108 Z2487 108),Z6018,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3589,Z6810,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R (R Z5357 u90 90) u100 100),Z1724,Z1724⟩,⟨Z2743,(R Z6208 u75 75),Z2743,Z2743⟩,⟨Z3789,Z6964,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4081 u14 14) u78 78),(R Z7219 u75 75),(R u65 Z26 65)⟩,⟨(R Z938 u23 23),(R (R Z5007 u14 14) u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5565 u93 93),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6484,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z270,(R Z4378 u93 93),(R Z7523 u28 28),Z270⟩,⟨(R u57 Z1244 57),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2344,Z5830,Z2344,Z2344⟩,⟨Z3427,(R Z6731 u75 75),Z3427,Z3427⟩⟩,⟨⟨Z470,(R Z4793 u90 90),Z470,Z470⟩,⟨(R Z1577 u23 23),Z5258,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u121 Z2542 121),(R Z6058 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z6842 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z765,(R (R Z4930 u14 14) u78 78),Z765,Z765⟩,⟨(R Z1762 u100 100),(R Z5391 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6268,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3850,(R Z7047 u75 75),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4102 u14 14) u78 78),(R (R (R Z7256 u28 28) u75 75) u119 119),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5035 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2136,Z5637,Z2136,Z2136⟩,⟨(R Z3232 u64 64),(R Z6536 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4514,Z7609,(R u71 Z319 71)⟩,⟨Z1358,(R Z5150 u84 84),Z1358,Z1358⟩,⟨(R u126 Z2388 126),Z5898,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,(R Z6752 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z547,Z4837,Z547,Z547⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z6114,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3670,Z6889,Z3670,Z3670⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5424 u93 93),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2952 121),Z6320,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3878,Z7095,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u84 84),Z7403,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5057 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5696 u100 100),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3325,Z6606,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z336 7),(R Z4714 u117 117),(R (R Z7747 u28 28) u119 119),(R u7 Z336 7)⟩,⟨(R Z1390 u75 75),(R (R Z5183 u84 84) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2435,Z5972,Z2435,Z2435⟩,⟨Z3546,Z6784,Z3546,Z3546⟩⟩,⟨⟨(R Z593 u75 75),Z4884,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u1 Z1672 1),(R (R Z5335 u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z6176 u75 75),Z2659,Z2659⟩,⟨Z3756,(R Z6910 u75 75),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),Z5463,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6368,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z3979 u84 84),(R Z7128 u28 28),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R (R Z7192 u28 28) u75 75),(R u1 Z13 1)⟩,⟨Z897,(R (R (R Z4992 u14 14) u78 78) u100 100),Z897,Z897⟩,⟨(R Z1998 u40 40),(R (R Z5524 u93 93) u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z3059 121),Z6428,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z194,(R Z4291 u90 90),(R Z7467 u119 119),Z194⟩,⟨(R u71 Z1172 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2304,Z5767,Z2304,Z2304⟩,⟨Z3382,Z6715,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R Z4751 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),(R Z5222 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u104 Z2495 104),Z6030,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3595,(R Z6819 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R Z5365 u90 90),Z1735,Z1735⟩,⟨(R u62 Z2780 62),(R Z6224 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3806,(R Z6984 u88 88),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4089 u14 14) u78 78),(R (R Z7228 u28 28) u75 75),(R u65 Z30 65)⟩,⟨Z956,(R (R Z5013 u14 14) u78 78),Z956,Z956⟩,⟨(R u57 Z2100 57),(R (R Z5573 u93 93) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3181 62),(R Z6500 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4416 u93 93),(R Z7568 u28 28),(R Z295 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5119 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,(R Z5839 u117 117),Z2348,Z2348⟩,⟨Z3437,Z6735,Z3437,Z3437⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4799 u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1585,Z5266,Z1585,Z1585⟩,⟨Z2560,Z6070,Z2560,Z2560⟩,⟨Z3644,Z6850,Z3644,Z3644⟩⟩,⟨⟨Z777,(R (R Z4935 u14 14) u78 78),Z777,Z777⟩,⟨Z1766,(R (R Z5399 u90 90) u117 117),Z1766,Z1766⟩,⟨(R u57 Z2940 57),(R Z6292 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3860,Z7065,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7269 u75 75),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5040 u14 14) u78 78),Z1032,Z1032⟩,⟨(R Z2157 u44 44),(R Z5648 u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3256,(R Z6558 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z324 71),(R Z4540 u117 117),(R Z7644 u28 28),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z5156 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2403,Z5918,Z2403,Z2403⟩,⟨Z3515,(R Z6757 u75 75),Z3515,Z3515⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4842 u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5309 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2630,Z6124,Z2630,Z2630⟩,⟨Z3680,Z6893,Z3680,Z3680⟩⟩,⟨⟨Z811,(R (R Z4953 u14 14) u78 78),Z811,Z811⟩,⟨Z1882,(R Z5429 u93 93),Z1882,Z1882⟩,⟨(R u121 Z2956 121),Z6338,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3882,Z7100,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4171 u84 84),Z7415,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,(R (R Z5061 u84 84) u100 100),Z1089,Z1089⟩,⟨(R u107 Z2232 107),Z5710,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3333,(R Z6626 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4733 u14 14) u78 78) u84 84),Z7769,(R u7 Z342 7)⟩,⟨Z1426,(R (R Z5194 u90 90) u93 93),Z1426,Z1426⟩,⟨(R u107 Z2440 107),Z5980,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3563,Z6790,Z3563,Z3563⟩⟩,⟨⟨(R Z620 u14 14),(R Z4890 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1695 65),(R (R Z5340 u90 90) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6184 u75 75),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3762,Z6932,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4972 u14 14) u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1950 u40 40),Z5487,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6392,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4026,(R Z7134 u28 28),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4068 u14 14) u78 78) u93 93),(R Z7202 u75 75),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4997 u14 14) u78 78) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5536 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6448 u119 119),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4347,Z7493,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,(R Z5097 u84 84),Z1199,Z1199⟩,⟨Z2313,Z5782,Z2313,Z2313⟩,⟨Z3388,Z6719,Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z4762 u84 84),Z440,Z440⟩,⟨Z1553,(R (R Z5231 u93 93) u117 117),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R Z6830 u88 88),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R Z5371 u90 90),Z1746,Z1746⟩,⟨(R u62 Z2792 62),Z6240,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3818,(R Z6994 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4094 u14 14) u78 78),(R (R Z7241 u75 75) u88 88),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5017 u14 14) u78 78) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),(R Z6508 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4432,(R Z7588 u28 28),(R u7 Z303 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5128 u84 84) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),(R Z5848 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,Z6741,Z3446,Z3446⟩⟩,⟨⟨Z496,(R Z4813 u93 93),Z496,Z496⟩,⟨Z1597,Z5276,Z1597,Z1597⟩,⟨(R Z2581 u52 52),Z6090,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3651,Z6860,Z3651,Z3651⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1788,(R Z5411 u90 90),Z1788,Z1788⟩,⟨(R u57 Z2944 57),Z6304,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3864,Z7074,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4116 u14 14) u78 78),Z7299,(R u65 Z66 65)⟩,⟨(R Z1049 u23 23),(R (R Z5045 u14 14) u78 78),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2162 u44 44),(R (R Z5659 u100 100) u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3317,Z6572,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),Z4624,(R (R Z7691 u28 28) u88 88),(R u71 Z328 71)⟩,⟨Z1368,(R Z5170 u84 84),Z1368,Z1368⟩,⟨Z2417,Z5956,Z2417,Z2417⟩,⟨Z3522,Z6764,Z3522,Z3522⟩⟩,⟨⟨(R u108 Z585 108),Z4849,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5321 u90 90),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2635 u52 52),Z6136,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,(R Z6900 u119 119),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4958 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1894,Z5437,Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6350,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3895,(R Z7107 u88 88),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z157,(R Z4187 u84 84),(R (R Z7434 u28 28) u88 88),Z157⟩,⟨(R Z1102 u30 30),(R Z5066 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5725,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3341,Z6642,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4737 u14 14) u78 78) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5201 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2451,(R Z5990 u28 28),Z2451,Z2451⟩,⟨Z3569,(R Z6795 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4899 u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1703 65),(R Z5345 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2723,(R (R Z6191 u75 75) u88 88),Z2723,Z2723⟩,⟨Z3776,Z6939,Z3776,Z3776⟩⟩,⟨⟨Z866,(R (R (R Z4977 u14 14) u78 78) u93 93),Z866,Z866⟩,⟨Z1957,Z5498,Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6406 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4035 u117 117),Z7149,(R Z4035 u117 117),(R Z4035 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4074 u14 14) u78 78) u100 100),(R Z7207 u75 75),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5002 u14 14) u78 78),Z917,Z917⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5547 u93 93) u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6460,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4364,(R (R Z7512 u28 28) u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5107 u84 84) u93 93),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2325,Z5822,Z2325,Z2325⟩,⟨Z3415,Z6724,Z3415,Z3415⟩⟩,⟨⟨(R Z461 u14 14),Z4777,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1563,(R Z5243 u117 117),Z1563,Z1563⟩,⟨(R u57 Z2522 57),Z6050,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,(R (R Z6838 u88 88) u119 119),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4925 u14 14) u78 78) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z5377 u90 90),Z1758,Z1758⟩,⟨Z2839,(R Z6256 u28 28),Z2839,Z2839⟩,⟨Z3825,(R Z7041 u75 75),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4098 u14 14) u78 78),(R (R Z7249 u28 28) u75 75),(R u1 Z38 1)⟩,⟨Z971,(R (R Z5030 u14 14) u78 78),Z971,Z971⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5606,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6524 u88 88),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z313 7),Z4467,(R Z7594 u28 28),(R u7 Z313 7)⟩,⟨Z1341,(R Z5140 u84 84),Z1341,Z1341⟩,⟨(R u126 Z2377 126),(R Z5871 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z6748 u75 75),Z3472,Z3472⟩⟩,⟨⟨(R Z517 u43 43),(R Z4826 u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1602 u93 93),Z5292,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2586 u52 52),(R Z6104 u75 75),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3663,Z6885,Z3663,Z3663⟩⟩,⟨⟨Z801,(R (R (R Z4944 u14 14) u78 78) u90 90),Z801,Z801⟩,⟨(R u107 Z1808 107),(R (R Z5419 u93 93) u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2948 57),(R Z6311 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3874,(R Z7081 u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4123 u84 84),Z7370,(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5050 u14 14) u78 78),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 Z2177 108),(R (R Z5683 u100 100) u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3321,Z6592,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z332 71),Z4666,(R Z7733 u28 28),(R u71 Z332 71)⟩,⟨Z1376,(R Z5176 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2428 107),(R Z5964 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3530,Z6780,Z3530,Z3530⟩⟩,⟨⟨Z589,Z4858,Z589,Z589⟩,⟨Z1659,(R (R Z5329 u90 90) u93 93),Z1659,Z1659⟩,⟨(R u116 Z2643 116),(R Z6166 u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3737,(R Z6905 u75 75),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1919,Z5442,Z1919,Z1919⟩,⟨(R u121 Z2964 121),(R Z6358 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z3973 u14 14) u78 78),(R Z7120 u88 88),(R (R Z3973 u14 14) u78 78),(R (R Z3973 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z162,(R Z4238 u117 117),(R Z7445 u28 28),Z162⟩,⟨Z1119,(R Z5071 u84 84),Z1119,Z1119⟩,⟨(R u108 Z2281 108),Z5736,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3355,Z6662,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4741 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1445 u84 84),(R Z5206 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6000,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3575,Z6800,Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R (R Z4906 u14 14) u78 78) u84 84),Z705,Z705⟩,⟨Z1714,(R Z5350 u90 90),Z1714,Z1714⟩,⟨Z2732,(R Z6200 u75 75),Z2732,Z2732⟩,⟨Z3783,(R Z6949 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z877,(R (R Z4983 u14 14) u78 78),Z877,Z877⟩,⟨(R Z1975 u118 118),Z5508,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3043 u43 43),(R Z6411 u28 28),(R Z3043 u43 43),(R Z3043 u43 43)⟩,⟨(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z7157 u119 119),(R (R (R Z4050 u14 14) u78 78) u84 84),(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35529 ok35529)
