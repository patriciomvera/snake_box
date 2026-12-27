import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s33946 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422878792) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 123159530176596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 16845832352) (lf 59928551661581) (lf 59928551661581)) (node (lf 1040507) (lf 87970862727188) (lf 1040507) (lf 1040507))) (node (node (lf 79791760605869319544422404) (lf 1117015861950873696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485359) (lf 9371972915721065496640) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364884) (lf 138001461477438) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3424537) (lf 765694405930991638) (lf 3424537) (lf 3424537))) (node (node (lf 10403094675) (lf 12885426216) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 9150621005030519259220) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 7305586267904576503816) (lf 17114587295) (lf 17114587295)) (node (lf 3162443) (lf 107764488863812) (lf 3162443) (lf 3162443))) (node (node (lf 156136825372692) (lf 8412634126500250615852) (lf 156136825372692) (lf 156136825372692)) (node (lf 117111478853827) (lf 76973666074636) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288176133265261609002) (lf 5534689831825006821388) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391869) (lf 909828291207708714) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508196) (lf 139653010145376) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 137999715532836) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 828753600833699860) (lf 2089087) (lf 2089087))) (node (node (lf 1663115) (lf 102264782405656) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 1026930672914874440) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 1103490773510832196) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 855771900465889306) (lf 3260711) (lf 3260711))) (node (node (lf 116558434312338) (lf 1144016568389681192) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953575599) (lf 9371999957110039068772) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 87970057748488) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 828753601907441700) (lf 3440987) (lf 3440987))) (node (node (lf 12819095707) (lf 9371954890327439704108) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 137998641790996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438324327) (lf 7453160222693544607756) (lf 69826438324327) (lf 69826438324327)) (node (lf 837753102634795032) (lf 891820483057057840) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 2483134469) (lf 954873077803057163) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 8265042167208377647162) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695945) (lf 1130507971215212582) (lf 1695945) (lf 1695945)) (node (lf 3252619) (lf 882806691967041556) (lf 3252619) (lf 3252619))) (node (node (lf 647199) (lf 8412616101106624823320) (lf 647199) (lf 647199)) (node (lf 12819161239) (lf 9371981927318366765128) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825608357357895706) (lf 1130525565817438282) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211569) (lf 7453250302382673575962) (lf 3211569) (lf 3211569))) (node (node (lf 1253401) (lf 136347495645224) (lf 1253401) (lf 1253401)) (node (lf 21475369008) (lf 1130488177992351752) (lf 21475369008) (lf 21475369008)) (node (lf 15369789637) (lf 747672310840082440) (lf 15369789637) (lf 15369789637)) (node (lf 3391845) (lf 7305766427282834440228) (lf 3391845) (lf 3391845))) (node (node (lf 8265006124671624741008) (lf 126456320278586) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 48933166964745) (lf 138001058545686) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007699) (lf 738667310608580620) (lf 1007699) (lf 1007699)) (node (lf 327691) (lf 108864000081990) (lf 327691) (lf 327691)))) (node (node (node (lf 1105927) (lf 1008922873824018516) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292772) (lf 8634112156672061128762) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 138000118513706) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 738678309885607958) (lf 3293453) (lf 3293453))) (node (node (lf 7600842271574581133446) (lf 8412724187497681911832) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11585104751532957909034) (lf 9150593979034708475980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123160135106764) (lf 630578720528236552) (lf 123160135106764) (lf 123160135106764)) (node (lf 3506497) (lf 101166076919844) (lf 3506497) (lf 3506497))) (node (node (lf 101715631349897) (lf 139649520484396) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161584323) (lf 1103492968507588616) (lf 14161584323) (lf 14161584323)) (node (lf 16711999717) (lf 101164197281800) (lf 16711999717) (lf 16711999717)) (node (lf 3309935) (lf 882806693175001126) (lf 3309935) (lf 3309935))) (node (node (lf 12013854883) (lf 13422510152) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1130511268944838682) (lf 58829979607107) (lf 58829979607107)) (node (lf 991349) (lf 8191246158425383026700) (lf 991349) (lf 991349)) (node (lf 900814488306286603) (lf 999907975236354118) (lf 900814488306286603) (lf 900814488306286603))))) (node (node (node (node (lf 155659) (lf 14228217940) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601103884) (lf 138001998151750) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2089211) (lf 891800697082265620) (lf 2089211) (lf 2089211))) (node (node (lf 7379382255801213173892) (lf 1117019160754192486) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 8412634141893413404744) (lf 4228243495) (lf 4228243495)) (node (lf 14967005383) (lf 138002266783818) (lf 14967005383) (lf 14967005383)) (node (lf 3244315) (lf 101165136805910) (lf 3244315) (lf 3244315))) (node (node (lf 12013723795) (lf 737320) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244511) (lf 9372062998708729348180) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 6051225685288554807304) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457357) (lf 891817190561988670) (lf 3457357) (lf 3457357))) (node (node (lf 1302559) (lf 8265096202707324796972) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1130507969470382092) (lf 117111747322053) (lf 117111747322053)) (node (lf 129207851638955) (lf 6124985642184786214924) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506557) (lf 7305793452179133595690) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335435) (lf 954865384644313146) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 139653278580836) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1130514568150859812) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 747678907909849108) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 95117487743109) (lf 116558433779736) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466531) (lf 1144024264971337800) (lf 1466531) (lf 1466531)) (node (lf 53332287234073) (lf 138001863344196) (lf 53332287234073) (lf 53332287234073)) (node (lf 3457321) (lf 87971265708058) (lf 3457321) (lf 3457321))) (node (node (lf 1237015) (lf 1026930672914726952) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 137999716098084) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772475619) (lf 738665108900970504) (lf 15772475619) (lf 15772475619)) (node (lf 3244383) (lf 7305676355290286866468) (lf 3244383) (lf 3244383))) (node (node (lf 14966841503) (lf 9150620983040286703660) (lf 14966841503) (lf 14966841503)) (node (lf 12027736542807803314182) (lf 1103489670777962516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438291503) (lf 6272586616372495335436) (lf 69826438291503) (lf 69826438291503)) (node (lf 83571944144920) (lf 108857557303344) (lf 83571944144920) (lf 83571944144920)))) (node (node (node (lf 4630814725) (lf 1026930675532202056) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 8633995063081749282874) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758963857) (lf 1130514568285077542) (lf 13758963857) (lf 13758963857)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251))) (node (node (lf 1302673) (lf 7822338305145354944536) (lf 1302673) (lf 1302673)) (node (lf 104465954029718) (lf 954875277229064268) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869909) (lf 138003608223832) (lf 6241869909) (lf 6241869909)) (node (lf 3391803) (lf 84668301312026) (lf 3391803) (lf 3391803))) (node (node (lf 48929945329673) (lf 1144042956669141032) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624304824) (lf 1130493675550572552) (lf 106115624304824) (lf 106115624304824)) (node (lf 1099004218327990436) (lf 7305676339897124077576) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539301) (lf 882795692824231972) (lf 3539301) (lf 3539301))) (node (node (lf 2885984291) (lf 109964048269376) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 1130514567211335702) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 7305676342096147333132) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 116557292929064) (lf 12348932184) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 581639) (lf 1117009264881107028) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 7822320312737077985344) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 16845832240) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 909815095725998102) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 9150638986443679940632) (lf 3288473609) (lf 3288473609)) (node (lf 105016045559987) (lf 9371981929517390020684) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034719) (lf 6272559592575707807752) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195205) (lf 91270202916902) (lf 3195205) (lf 3195205))) (node (node (lf 828746454143238280) (lf 7527172396562072010796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235342531) (lf 1130525561388253192) (lf 15235342531) (lf 15235342531)) (node (lf 16711999689) (lf 7453340364479616499720) (lf 16711999689) (lf 16711999689)) (node (lf 3391859) (lf 999900283486847014) (lf 3391859) (lf 3391859))) (node (node (lf 8338730055520019054755) (lf 128656283091016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1130525562596212762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 720658413683654676) (lf 2007269) (lf 2007269)) (node (lf 1026915282369413164) (lf 122053173428312) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 548883) (lf 15033491552) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 15435874394) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713566560397) (lf 16845635672) (lf 112713566560397) (lf 112713566560397)) (node (lf 893021) (lf 738671705970737172) (lf 893021) (lf 893021))) (node (node (lf 1138699) (lf 837753097467265048) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 954873078205808712) (lf 12819226795) (lf 12819226795)) (node (lf 14899888326) (lf 16845832302) (lf 14899888326) (lf 14899888326)) (node (lf 3440925) (lf 882787996242837526) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 15704342568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893935505438) (lf 1117021358502264922) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321437) (lf 693629115311538184) (lf 15101321437) (lf 15101321437)) (node (lf 3424597) (lf 909834887606386756) (lf 3424597) (lf 3424597))) (node (node (lf 4228112407) (lf 9371900847131911159852) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1103503963892465676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1126029114627145898) (lf 7010429357724455305228) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3408255) (lf 999892582073565226) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 1053944576715079738) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 136355146301546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 137999716040740) (lf 1827023) (lf 1827023)) (node (lf 14093884496544365527102) (lf 7305676346494193844244) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 918813498284261508) (lf 126454038577176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819308723) (lf 9150593976835685220424) (lf 12819308723) (lf 12819308723)) (node (lf 12691900403601361141784) (lf 138001863524420) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244331) (lf 6272631660065350516762) (lf 3244331) (lf 3244331))) (node (node (lf 1252017190694215686) (lf 1026932871938015272) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 140200551866543) (lf 16845283438) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772442787) (lf 7305649318299359805448) (lf 15772442787) (lf 15772442787)) (node (lf 3342687) (lf 882795691481890852) (lf 3342687) (lf 3342687))) (node (node (lf 106113677861009) (lf 9372062976718496792620) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893181639) (lf 1130525562193559572) (lf 13893181639) (lf 13893181639)) (node (lf 958563) (lf 101165808320524) (lf 958563) (lf 958563)) (node (lf 1035911486239457304) (lf 122052099637296) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 13221568645) (lf 112159514902604) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 8634031091878768312378) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843401) (lf 137999850258470) (lf 1843401) (lf 1843401)) (node (lf 3211529) (lf 7453376399873705295892) (lf 3211529) (lf 3211529))) (node (node (lf 1433739) (lf 8265096191712208519192) (lf 1433739) (lf 1433739)) (node (lf 16711622809) (lf 8634031101774372962380) (lf 16711622809) (lf 16711622809)) (node (lf 6510321741) (lf 5460866824533992112136) (lf 6510321741) (lf 6510321741)) (node (lf 3211583) (lf 855768597501820954) (lf 3211583) (lf 3211583))) (node (node (lf 84122774184073) (lf 112161729380396) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115490054304) (lf 134699301601288) (lf 106115490054304) (lf 106115490054304)) (node (lf 13208400242012121219142) (lf 882780298319101960) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359083) (lf 999889283538681892) (lf 3359083) (lf 3359083))) (node (node (lf 6644097059) (lf 123158187999296) (lf 6644097059) (lf 6644097059)) (node (lf 13490512009) (lf 137999447965722) (lf 13490512009) (lf 13490512009)) (node (lf 2007219) (lf 909804095509233676) (lf 2007219) (lf 2007219)) (node (lf 128651921014824) (lf 909831584239665214) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 1630343) (lf 125351037190155) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 9150485886046581620800) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972254741) (lf 138001997414448) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277077) (lf 7453223278585886048278) (lf 3277077) (lf 3277077))) (node (node (lf 10805715081) (lf 954857684640038952) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276715) (lf 1117009263874228308) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357932668928030) (lf 7453151213295266594824) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211591) (lf 91270203244582) (lf 3211591) (lf 3211591))) (node (node (lf 6107389979) (lf 8412616112101741101100) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 666609718919331852) (lf 1613893) (lf 1613893)) (node (lf 2040009) (lf 8191237149027105013768) (lf 2040009) (lf 2040009)) (node (lf 3424633) (lf 7305793449980110340134) (lf 3424633) (lf 3424633))) (node (node (lf 10773096719422698307588) (lf 13690945612) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634004080183119200394) (lf 134701315784742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800679) (lf 720660612706942996) (lf 8523800679) (lf 8523800679)) (lf 1144008871808172043)))) (node (node (node (node (lf 1138821) (lf 15436144742) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 125359358771296) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738445) (lf 1103473179177041956) (lf 14832738445) (lf 14832738445)) (node (lf 2007261) (lf 7453223277486374420500) (lf 2007261) (lf 2007261))) (node (node (lf 614411) (lf 7822194189957278826520) (lf 614411) (lf 614411)) (node (lf 26941055115281) (lf 8634031099575349706824) (lf 26941055115281) (lf 26941055115281)) (node (lf 122059885166742) (lf 134702925807678) (lf 122059885166742) (lf 122059885166742)) (node (lf 3227941) (lf 82470754779158) (lf 3227941) (lf 3227941))) (node (node (lf 117108257235091) (lf 102260621656104) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575611) (lf 9371981940512506298464) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 101165808287752) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 999907979665588294) (lf 3277145) (lf 3277145))) (node (node (lf 10805829783) (lf 1144008871808548908) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 87970863341588) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315742765) (lf 666609716570521612) (lf 7315742765) (lf 7315742765)) (node (lf 83571943604235) (lf 12348932144) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1409359877) (lf 1144016569262653498) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 9371810782835944980538) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893214409) (lf 101166210785318) (lf 13893214409) (lf 13893214409)) (node (lf 3162371) (lf 882786895388868628) (lf 3162371) (lf 3162371))) (node (node (lf 253969) (lf 7527172385566955733016) (lf 253969) (lf 253969)) (node (lf 12819308695) (lf 9150611991234194735176) (lf 12819308695) (lf 12819308695)) (node (lf 52232909840411) (lf 1130525565549002822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 7453223280784909303834) (lf 3391789) (lf 3391789))) (node (node (lf 10671562903) (lf 1053958868151468072) (lf 10671562903) (lf 10671562903)) (node (lf 9371810785588751483038) (lf 1130484879457419272) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418382426148) (lf 828753600028393480) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490145) (lf 882806693040783396) (lf 3490145) (lf 3490145))) (node (node (lf 864779649745617040) (lf 116560715481146) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8486430125394151096454) (lf 137999447932950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974947) (lf 909815095054909452) (lf 974947) (lf 974947)) (node (lf 94567060045864) (lf 107764488273988) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 11074183301) (lf 1053954470104891403) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1053944574500356154) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008919579920498832) (lf 1130512369530224682) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3326217) (lf 81371243151380) (lf 3326217) (lf 3326217))) (node (node (lf 1695879) (lf 9371900836136794882072) (lf 1695879) (lf 1695879)) (node (lf 34638576115755) (lf 1117004865827717196) (lf 34638576115755) (lf 34638576115755)) (node (lf 761933) (lf 630578717843881992) (lf 761933) (lf 761933)) (node (lf 3350935) (lf 999883785980543002) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 125355869110316) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033746499) (lf 1130507969201946632) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 855785093397463048) (lf 15503777959) (lf 15503777959)) (node (lf 3506539) (lf 891803990382477350) (lf 3506539) (lf 3506539))) (node (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 137999044444186) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 7305766414088694906892) (lf 1859795) (lf 1859795)) (node (lf 139646432772107) (lf 999906875724726340) (lf 139646432772107) (lf 139646432772107)))) (node (node (node (lf 40134926082057) (lf 139646433181707) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 9150539929242110165056) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 16845045808) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))) (node (node (lf 1543675923) (lf 1035922479140667432) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 9371954912317672259668) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321375) (lf 720658412878348296) (lf 15101321375) (lf 15101321375)) (node (lf 3342663) (lf 12349341744) (lf 3342663) (lf 3342663))) (node (node (lf 102265185853578) (lf 9371846803936382615596) (lf 102265185853578) (lf 102265185853578)) (node (lf 55531042086981) (lf 137999447851020) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030211084331) (lf 891787500392595464) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539321) (lf 999890383050309670) (lf 3539321) (lf 3539321))) (node (node (lf 94569074278532) (lf 128656551526476) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 16442982448) (lf 1679437) (lf 1679437)) (node (lf 1693419988264583256) (lf 8191048004439824875540) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12483387450))))) (node (node (node (node (node (lf 155653) (lf 13690830859) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 125358553464916) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601153092) (lf 138001461280830) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007723) (lf 101165808386068) (lf 1007723) (lf 1007723))) (node (node (lf 79791760605869320014209030) (lf 1117015862219309152) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 9371999937318829768768) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 134703329247300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3490073) (lf 909809593067372566) (lf 3490073) (lf 3490073))) (node (node (lf 12013707411) (lf 13422362664) (lf 12013707411) (lf 12013707411)) (node (lf 105565801365676) (lf 9371981933915436531796) (lf 105565801365676) (lf 105565801365676)) (node (lf 1144037465621381278) (lf 7453160220494521352200) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195211) (lf 108864000491590) (lf 3195211) (lf 3195211))) (node (node (lf 156136825372684) (lf 8633995055385167888428) (lf 156136825372684) (lf 156136825372684)) (node (lf 117111747289283) (lf 137998104920076) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261412394) (lf 5682263784414951669772) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3416479) (lf 101166478983210) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 1333088032240467976) (lf 126459138850916) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989323) (lf 134702523777060) (lf 6375989323) (lf 6375989323)) (node (lf 69826975227999) (lf 7231871355800711905300) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681310224) (lf 1035937872303833160) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972287513) (lf 1130512371275055172) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309863) (lf 882793498230161434) (lf 3309863) (lf 3309863))) (node (node (lf 954846693886673028) (lf 918844280247222312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575583) (lf 9372063007504822370404) (lf 12953575583) (lf 12953575583)) (node (lf 15772459235) (lf 87970057928712) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 7305658340891777351716) (lf 3473755) (lf 3473755))) (node (node (lf 14966579355) (lf 8634103141776224976940) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 134702523645972) (lf 1630279) (lf 1630279)) (node (lf 61030076833839) (lf 675616915825278988) (lf 61030076833839) (lf 61030076833839)) (node (lf 900803497418096664) (lf 909834881834975280) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 4630618117) (lf 1008916276754251848) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 8412616119798322495546) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1843407) (lf 1130511269750145062) (lf 1843407) (lf 1843407)) (node (lf 3260675) (lf 909828289731313684) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723245044590002182) (lf 8633977029991542095896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104465954128038) (lf 9150639012831959007304) (lf 104465954128038) (lf 104465954128038)) (node (lf 104576584816600607743361050) (lf 111058527043658) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244337) (lf 765696604954247194) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 139646433181736) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421857) (lf 134700912934920) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789605) (lf 765686706665242632) (lf 15369789605) (lf 15369789605)) (node (lf 3424613) (lf 7453340379872779288612) (lf 3424613) (lf 3424613))) (node (node (lf 1008911880453030032) (lf 128655343566906) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 48933166948361) (lf 1130507970141470742) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091)) (node (lf 102263641554984) (lf 111063023157322) (lf 102263641554984) (lf 102263641554984)))) (node (node (node (lf 73735) (lf 1008922874092453972) (lf 73735) (lf 73735)) (node (lf 11068532857727317475340) (lf 9371981919621785370682) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 747685509140365334) (lf 3162383) (lf 3162383))) (node (node (lf 1187857) (lf 9150593950447406153752) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 8634103159368411021388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 5682263782215928414216) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 891802896910827556) (lf 3522881) (lf 3522881))) (node (node (lf 6789122479188201341064) (lf 837764094731173932) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235326147) (lf 1130514566271811592) (lf 15235326147) (lf 15235326147)) (node (lf 15504023753) (lf 101164197462024) (lf 15504023753) (lf 15504023753)) (node (lf 3342703) (lf 891813892429758502) (lf 3342703) (lf 3342703))) (node (node (lf 15235080355) (lf 123158724870216) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 1130512368456482842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 909804096448970764) (lf 958565) (lf 958565)) (node (lf 918828891312324652) (lf 999907976310145094) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 286731) (lf 1106010) (lf 286731) (lf 286731)) (node (lf 10847144907794660253702) (lf 139652204838996) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980293) (lf 134703731703882) (lf 13758980293) (lf 13758980293)) (node (lf 2056427) (lf 909815095591780372) (lf 2056427) (lf 2056427))) (node (node (lf 900799099506311300) (lf 1117021359777448042) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 8633995070778330677320) (lf 7449468967) (lf 7449468967)) (node (lf 14967005335) (lf 16443179096) (lf 14967005335) (lf 14967005335)) (node (lf 3293467) (lf 7453340372176197894166) (lf 3293467) (lf 3293467))) (node (node (lf 14161207443) (lf 15033172008) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 1053968763756265562) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818524) (lf 828747002958528520) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490125) (lf 909831589071503422) (lf 3490125) (lf 3490125))) (node (node (lf 2080595991) (lf 8412670155297269645356) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1130512367516958732) (lf 125907840344261) (lf 125907840344261)) (node (lf 137454725906634) (lf 6272559594774731063308) (lf 137454725906634) (lf 137454725906634)) (node (lf 3539325) (lf 882798991359115306) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597579) (lf 102260621656075) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 128658296356966) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 134701180977188) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529118) (lf 747678909386244116) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 112711552868493) (lf 10201284632) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 8412724213885960978504) (lf 1466515) (lf 1466515)) (node (lf 66526963769369) (lf 1103503967650562116) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522857) (lf 999887088542007322) (lf 3522857) (lf 3522857))) (node (node (lf 10256524826167014998022) (lf 1053952271081603112) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325103) (lf 16845283376) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 828752500516749320) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 7453250307880231714852) (lf 3277151) (lf 3277151))) (node (node (lf 106113677910169) (lf 9371981911925203976236) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736546106405347334) (lf 1130512368053829652) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13503516619794991923246) (lf 693631311650439180) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1008889888475185176) (lf 999907975236206640) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 9463472261) (lf 1144024264971190283) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 954865381624414266) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843405) (lf 134701315194918) (lf 1843405) (lf 1843405)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 918817892907712536) (lf 1433745) (lf 1433745)) (node (lf 104465551376534) (lf 8265096220299510841420) (lf 104465551376534) (lf 104465551376534)) (node (lf 6241869901) (lf 16442572888) (lf 6241869901) (lf 6241869901)) (node (lf 3506491) (lf 909828290133966874) (lf 3506491) (lf 3506491))) (node (node (lf 1261056275853262868) (lf 102266124582956) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 869299194305118368) (lf 1103473177297993736) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 7453250292487068925960) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 7453376408669798318116) (lf 3359079) (lf 3359079))) (node (node (lf 3422855203) (lf 112163071557696) (lf 3422855203) (lf 3422855203)) (node (lf 13490512069) (lf 134700241453078) (lf 13490512069) (lf 13490512069)) (node (lf 2056437) (lf 7453250294686092181516) (lf 2056437) (lf 2056437)) (node (lf 123154362794024) (lf 7305793463174249873470) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1122439) (lf 1144030862041055243) (lf 1122439) (lf 1122439)) (node (lf 103915460059277) (lf 900825484630753344) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369429) (lf 138001460478000) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293455) (lf 87970997272598) (lf 3293455) (lf 3293455))) (node (node (lf 9731940489) (lf 11543085096) (lf 9731940489) (lf 9731940489)) (node (lf 105016045559979) (lf 9150639015030982262860) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451359) (lf 666607514862911496) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260741) (lf 101166211137574) (lf 3260741) (lf 3260741))) (node (node (lf 828750302635278472) (lf 7822320301741961707564) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14161633475) (lf 137997836992520) (lf 14161633475) (lf 14161633475)) (node (lf 2040037) (lf 855758701897170952) (lf 2040037) (lf 2040037)) (node (lf 3252619) (lf 101166210727974) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 137999044952090) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007253) (lf 6124994653782087483412) (lf 2007253) (lf 2007253)) (lf 1053936879865249836)))) (node (node (node (node (lf 548899) (lf 15033524320) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 15704342618) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 138003608764510) (lf 121509793849485) (lf 121509793849485)) (node (lf 1711434936395595868) (lf 828752501322055700) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 106507) (lf 1116976278524985368) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 8265096218100487585864) (lf 12819226791) (lf 12819226791)) (node (lf 14899888278) (lf 1130511271360757822) (lf 14899888278) (lf 14899888278)) (node (lf 3490077) (lf 891795195497594902) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 16643981352) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608856825886) (lf 1144050653250650202) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321377) (lf 738678308946083848) (lf 15101321377) (lf 15101321377)) (node (lf 3473749) (lf 107762877661252) (lf 3473749) (lf 3473749))) (node (node (lf 6375596055) (lf 1008900880974168108) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 1130525561656688652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1126029114627145898) (lf 7231790286609372577804) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3441023) (lf 93465871056938) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 1116994971229945914) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 139653681234026) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1130496976098770982) (lf 13893198023) (lf 13893198023)) (node (lf 17114808542) (lf 7453250299084138692628) (lf 17114808542) (lf 17114808542))) (node (node (lf 7527046280383705464964) (lf 128653061865496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606375) (lf 9371954905720602493000) (lf 12416606375) (lf 12416606375)) (node (lf 12691900407449987383320) (lf 1130514570432561222) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260715) (lf 738675004505620506) (lf 3260715) (lf 3260715))) (node (node (lf 1252017190627065862) (lf 1117004865827602472) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 140200551866527) (lf 1103458883646619656) (lf 140200551866527) (lf 140200551866527)) (node (lf 8634112179769926238370) (lf 7453223270889304653832) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375457) (lf 891802890870849572) (lf 3375457) (lf 3375457))) (node (node (lf 123705863905425) (lf 105565599039546) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503794375) (lf 137998642298900) (lf 15503794375) (lf 15503794375)) (node (lf 958547) (lf 855771899526365196) (lf 958547) (lf 958547)) (node (lf 1116976279532273688) (lf 909831590682116158) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 10000375941) (lf 1008918476045942860) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 1008908577555562554) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101141137) (lf 138000118186026) (lf 15101141137) (lf 15101141137)) (node (lf 3227913) (lf 8191246162823429537812) (lf 3227913) (lf 3227913))) (node (node (lf 1695883) (lf 8412670144302153367576) (lf 1695883) (lf 1695883)) (node (lf 136902151184537) (lf 9150539935839179931724) (lf 136902151184537) (lf 136902151184537)) (node (lf 794717) (lf 720652915320127496) (lf 794717) (lf 794717)) (node (lf 3244351) (lf 7305793443383040573466) (lf 3244351) (lf 3244351))) (node (node (lf 101715094462613) (lf 116559775957036) (lf 101715094462613) (lf 101715094462613)) (node (lf 1597507) (lf 137997836484616) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 891787497708060680) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 828755801064947750) (lf 3391851) (lf 3391851))) (node (node (lf 3422904355) (lf 125357211287616) (lf 3422904355) (lf 3422904355)) (node (lf 1646789) (lf 1130493676758532122) (lf 1646789) (lf 1646789)) (node (lf 2056419) (lf 76971719917580) (lf 2056419) (lf 2056419)) (node (lf 128652189450280) (lf 999903577189843006) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 1122313) (lf 128649974726667) (lf 1122313) (lf 1122313)) (node (lf 103365704237196) (lf 9150503900445091135552) (lf 103365704237196) (lf 103365704237196)) (node (lf 102762974726248130400632900) (lf 134703730999344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293461) (lf 738672808166719510) (lf 3293461) (lf 3293461))) (node (node (lf 1187977) (lf 94564040146984) (lf 1187977) (lf 1187977)) (node (lf 105015911211163) (lf 1144030862041104468) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357382577569822) (lf 666607517547266056) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227975) (lf 891806195445710890) (lf 3227975) (lf 3227975))) (node (node (lf 50031738740763) (lf 8486403088396713525292) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 1130484879725854732) (lf 46734412161093) (lf 46734412161093)) (node (lf 136354878750920) (lf 882780301137838088) (lf 136354878750920) (lf 136354878750920)) (node (lf 3449251) (lf 882796792335859750) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 123158993305676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053955576194228362) (lf 137999850668070) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2039929) (lf 7231817312605183361044) (lf 2039929) (lf 2039929)) (lf 1144008872681259052)))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 126458870415456) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 1130494776941264932) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007229) (lf 738671708655091732) (lf 2007229) (lf 2007229))) (node (node (lf 1155211) (lf 8264916047727113371672) (lf 1155211) (lf 1155211)) (node (lf 35737416572945) (lf 9150539933640156676168) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287332425) (lf 138001460691006) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 747685509408800794) (lf 3162407) (lf 3162407))) (node (node (lf 117108257235077) (lf 1008908577555300392) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405487) (lf 9372063005305799114848) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913040483) (lf 882793497022201864) (lf 6913040483) (lf 6913040483)) (node (lf 3342681) (lf 108862389469254) (lf 3342681) (lf 3342681))) (node (node (lf 12819112095) (lf 8412724198492798189612) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 137999447916564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693645) (lf 8191020978444014092300) (lf 7315693645) (lf 7315693645)) (node (lf 774702701744422923) (lf 891817184522125360) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 2483101701) (lf 105559156588555) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 7527172404258653405242) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101190349) (lf 134702523793446) (lf 15101190349) (lf 15101190349)) (node (lf 3187075) (lf 891794094777827348) (lf 3187075) (lf 3187075))) (node (node (lf 647185) (lf 7822320290746845429784) (lf 647185) (lf 647185)) (node (lf 12416508055) (lf 9371972920119112007752) (lf 12416508055) (lf 12416508055)) (node (lf 50033349713947) (lf 138001997742150) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 828753601236353050) (lf 3457325) (lf 3457325))) (node (node (lf 1253527) (lf 1144030862041055272) (lf 1253527) (lf 1253527)) (node (lf 1581121) (lf 1103464381204840456) (lf 1581121) (lf 1581121)) (node (lf 13134604253569890156580) (lf 7231871349203642138632) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3514795) (lf 891813892295540772) (lf 3514795) (lf 3514795))) (node (node (lf 1008894837821472912) (lf 12482986042) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646665) (lf 1130494776001740822) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 87970326183948) (lf 974931) (lf 974931)) (node (lf 94560953106443) (lf 107764488454212) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 13221666949) (lf 1053954472319729740) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 1144016568389943354) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 1103492970789290026) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 720660612841160726) (lf 3178765) (lf 3178765))) (node (node (lf 1433759) (lf 1053925882802683928) (lf 1433759) (lf 1433759)) (node (lf 34638576115739) (lf 1144026463994593356) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 828739306377019400) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 84669778034714) (lf 3375425) (lf 3375425))) (node (node (lf 88520954912905) (lf 126455380754476) (lf 88520954912905) (lf 88520954912905)) (node (lf 5570617411) (lf 1130511267736879112) (lf 5570617411) (lf 5570617411)) (node (lf 127008828350631) (lf 882806691161735176) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539307) (lf 909818389160394790) (lf 3539307) (lf 3539307))) (node (node (lf 12013838499) (lf 139650862661696) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 138001058578458) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859763) (lf 7453340366678639755276) (lf 1859763) (lf 1859763)) (node (lf 11543085067) (lf 107759522218052) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 79790579942186610048679940) (lf 139647305891930) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 8486511185782886891584) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 134705073340464) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 7453232285785140805654) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 1053936877918584872) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 8634103163766457532500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862863) (lf 6124994647185017716744) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424585) (lf 108862389141552) (lf 3424585) (lf 3424585))) (node (node (lf 102264984453258) (lf 7822338316140471222316) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926090784102505085681668) (lf 1130493675819008012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930564976683) (lf 909801897425715208) (lf 59930564976683) (lf 59930564976683)) (node (lf 3187075) (lf 891806189405732906) (lf 3187075) (lf 3187075))) (node (node (lf 125355869642914) (lf 136353133035596) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710789) (lf 16845635632) (lf 59928551710789) (lf 59928551710789)) (node (lf 206716307144792) (lf 738678309751390228) (lf 206716307144792) (lf 206716307144792)) (lf 12886007872))))) (node (node (node (node (node (lf 286725) (lf 14228185172) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 134703329050692) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007707) (lf 855771900063236116) (lf 1007707) (lf 1007707))) (node (node (lf 110511187370117) (lf 1053967664244621323) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243499) (lf 7822338331533634011208) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 134703463465030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522841) (lf 82469278056470) (lf 3522841) (lf 3522841))) (node (node (lf 14161191059) (lf 13690830888) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 9150639019429028773972) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 675614716802023432) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 111063023747146) (lf 3244363) (lf 3244363))) (node (node (lf 1279072873453092876) (lf 9150503889449974857772) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907840311491) (lf 134702523580428) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288167125515646877738) (lf 720657313635139596) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441021) (lf 7453340383171314171946) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597575) (lf 17046683655) (lf 1597575) (lf 1597575)) (node (lf 1333091880732491784) (lf 128658162139236) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 138001058660388) (lf 7449731147) (lf 7449731147)) (node (lf 69826975227967) (lf 7305658332095684329492) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5167751181) (lf 109961363914776) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 1053952271081750600) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 1130514570298343492) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326247) (lf 891800697484918810) (lf 3326247) (lf 3326247))) (node (node (lf 116558232961156) (lf 954873077803057192) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114341567) (lf 9372063010803357253738) (lf 17114341567) (lf 17114341567)) (node (lf 15369789635) (lf 6125057697579801018376) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 7453232293481722200100) (lf 3490139) (lf 3490139))) (node (node (lf 12819095703) (lf 9150611975841031946284) (lf 12819095703) (lf 12819095703)) (node (lf 12027628456416746422278) (lf 138001058529300) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438324303) (lf 720660612170072076) (lf 69826438324303) (lf 69826438324303)) (node (lf 900803497686532120) (lf 107758045659184) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 2483200005) (lf 1008916274136809483) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 9150485882748046737466) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101173961) (lf 1130512369261789222) (lf 15101173961) (lf 15101173961)) (node (lf 3318163) (lf 7453340371076686266388) (lf 3318163) (lf 3318163))) (node (node (lf 1187979) (lf 9150485864056349065240) (lf 1187979) (lf 1187979)) (node (lf 104465954128022) (lf 9371999941716876279880) (lf 104465954128022) (lf 104465954128022)) (node (lf 1810525) (lf 138002266177610) (lf 1810525) (lf 1810525)) (node (lf 3309873) (lf 891797393312710682) (lf 3309873) (lf 3309873))) (node (node (lf 48929945346069) (lf 1053968763756265512) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389089) (lf 137999447818248) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 828755799051681800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457381) (lf 855774095059959844) (lf 3457381) (lf 3457381))) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (node (lf 1477229061188665352) (lf 1103489670912180246) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 811059) (lf 7305658327697637818380) (lf 811059) (lf 811059)) (node (lf 109960223064104) (lf 111063023337546) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 188423) (lf 1026937269984591883) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 9371999934020294885434) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728707) (lf 138000118693930) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 101165808402454) (lf 3211535) (lf 3211535))) (node (node (lf 1140957193) (lf 9371954879332323426328) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957843482) (lf 9150611993433217990732) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690034767) (lf 720657313366704136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 909817295420342308) (lf 3547567) (lf 3547567))) (node (node (lf 720660063086346376) (lf 8633913990591875072044) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624729795) (lf 134699301928968) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 7231979435594699227144) (lf 2040039) (lf 2040039)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 12013887651) (lf 125357748158536) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1130514567479771162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958549) (lf 999876089399148556) (lf 958549) (lf 958549)) (node (lf 954857684640038923) (lf 999910174259609674) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 548875) (lf 737291) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 15033172058) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738507) (lf 138002266587210) (lf 14832738507) (lf 14832738507)) (node (lf 2056379) (lf 87970863054868) (lf 2056379) (lf 2056379))) (node (node (lf 900803497552822404) (lf 1144050654123114616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600047) (lf 9150503904843137646664) (lf 7449600047) (lf 7449600047)) (node (lf 14161600663) (lf 138003608961118) (lf 14161600663) (lf 14161600663)) (node (lf 3375389) (lf 855766398478565398) (lf 3375389) (lf 3375389))) (node (node (lf 12013756563) (lf 15301640232) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 1117019159478976602) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818520) (lf 7305604282303086018568) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375445) (lf 104464342777918) (lf 3375445) (lf 3375445))) (node (node (lf 4228112411) (lf 8634031084182186917932) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 1130514566540247052) (lf 125908377215173) (lf 125908377215173)) (node (lf 137454725906602) (lf 666609713886167052) (lf 137454725906602) (lf 137454725906602)) (node (lf 3359103) (lf 891806190613872682) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 102263910252602) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 136354877866086) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695947) (lf 1103503965503078436) (lf 1695947) (lf 1695947)) (node (lf 14093884496544902529086) (lf 765693303735009300) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 112711552835717) (lf 123155503644696) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 8486511190180933402696) (lf 12550824099) (lf 12550824099)) (node (lf 66526426767385) (lf 1130525565414785092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162411) (lf 87971265888282) (lf 3162411) (lf 3162411))) (node (node (lf 10256524826167014998022) (lf 1117002666804314152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325087) (lf 138002266234954) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 7010501413119470108680) (lf 15504007331) (lf 15504007331)) (node (lf 3293535) (lf 765702102512386084) (lf 3293535) (lf 3293535))) (node (node (lf 123705863954585) (lf 9150638997438796218412) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 1130514567077117972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503584176538449985582) (lf 7453178237092054122508) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 1008889888743620632) (lf 108859033698352) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 10000343173) (lf 1144024265844047944) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 8265096210403906191418) (lf 1417261) (lf 1417261)) (node (lf 15101173905) (lf 137999850078246) (lf 15101173905) (lf 15101173905)) (node (lf 3383707) (lf 882786896731209748) (lf 3383707) (lf 3383707))) (node (node (lf 1695889) (lf 9150503878454858579992) (lf 1695889) (lf 1695889)) (node (lf 12953526425) (lf 8412670172889455689804) (lf 12953526425) (lf 12953526425)) (node (lf 761947) (lf 16845226072) (lf 761947) (lf 761947)) (node (lf 3522875) (lf 101165405241370) (lf 3522875) (lf 3522875))) (node (node (lf 1261056275853246472) (lf 105564659515436) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115624304800) (lf 1130494775062216712) (lf 106115624304800) (lf 106115624304800)) (node (lf 65428391780423) (lf 765686709349597192) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424615) (lf 891802892078989348) (lf 3424615) (lf 3424615))) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (node (lf 1646791) (lf 1130525562327777302) (lf 1646791) (lf 1646791)) (node (lf 2007267) (lf 765688908372852748) (lf 2007267) (lf 2007267)) (node (lf 126452897726504) (lf 882809986475393086) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1237127) (lf 1144030862913814612) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 8265042170506912530496) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 134703328297008) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 738672805482364950) (lf 3326223) (lf 3326223))) (node (node (lf 10805715085) (lf 837764092583575592) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559963) (lf 9372062994310682837068) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913153249393756454942) (lf 828743704423596040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342661) (lf 891803996422455334) (lf 3342661) (lf 3342661))) (node (node (lf 828750302635262088) (lf 900814489514475564) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235375299) (lf 666609718516678668) (lf 15235375299) (lf 15235375299)) (node (lf 1876169) (lf 7305793433487435923464) (lf 1876169) (lf 1876169)) (node (lf 3375481) (lf 7453340380972290916390) (lf 3375481) (lf 3375481))) (node (node (lf 55528088969251) (lf 139651399532616) (lf 55528088969251) (lf 55528088969251)) (node (lf 129206375243971) (lf 134701181567012) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523817079) (lf 7231799298206673846292) (lf 8523817079) (lf 8523817079)) (lf 1053936880133685292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 16643981402) (lf 15503581351) (lf 15503581351)) (node (lf 14832738501) (lf 10738376814) (lf 14832738501) (lf 14832738501)) (node (lf 2056413) (lf 7231862348601457147924) (lf 2056413) (lf 2056413))) (node (node (lf 221195) (lf 94568200896536) (lf 221195) (lf 221195)) (node (lf 104465350082726) (lf 8412670170690432434248) (lf 104465350082726) (lf 104465350082726)) (node (lf 14094483606) (lf 1130512370872401982) (lf 14094483606) (lf 14094483606)) (node (lf 3522845) (lf 909809594007109654) (lf 3522845) (lf 3522845))) (node (node (lf 5704458261) (lf 17046683688) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719620923834398) (lf 9371972933313251541088) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101304993) (lf 747685508200841224) (lf 15101304993) (lf 15101304993)) (node (lf 3490133) (lf 909835987118014534) (lf 3490133) (lf 3490133))) (node (node (lf 6375858207) (lf 1035922479141044268) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 137998105427980) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742821) (lf 7305577262904345001996) (lf 7315742821) (lf 7315742821)) (node (lf 3506559) (lf 111063023042608) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 1116994971498381370) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 139654620758136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 134701314867238) (lf 14966972619) (lf 14966972619)) (node (lf 17114808510) (lf 765693306419363860) (lf 17114808510) (lf 17114808510))) (node (node (lf 918828891648401546) (lf 136349643374616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416606359) (lf 8486529204579442917448) (lf 12416606359) (lf 12416606359)) (node (lf 51133398212635) (lf 134703462678598) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309867) (lf 828752501724708890) (lf 3309867) (lf 3309867))) (node (node (lf 10268893331) (lf 1026937269984591912) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 1130480481410842632) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 738665111585325064) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 909817289648767012) (lf 3408225) (lf 3408225))) (node (node (lf 123708011454617) (lf 109963645616186) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503777987) (lf 1130488178931875862) (lf 15503777987) (lf 15503777987)) (node (lf 958515) (lf 882793497290637324) (lf 958515) (lf 958515)) (node (lf 1143997877296545816) (lf 104465953390654) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 11074117765) (lf 1026932871938015243) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1026922976333479994) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646737) (lf 138001058709546) (lf 1646737) (lf 1646737)) (node (lf 3260681) (lf 909808494495481876) (lf 3260681) (lf 3260681))) (node (node (lf 1302663) (lf 8634031073187070640152) (lf 1302663) (lf 1302663)) (node (lf 136352328261784) (lf 9371900864724097204300) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241820749) (lf 6051162634893771505672) (lf 6241820749) (lf 6241820749)) (node (lf 3277119) (lf 891797394520850458) (lf 3277119) (lf 3277119))) (node (node (lf 88520954929289) (lf 11543461932) (lf 88520954929289) (lf 88520954929289)) (node (lf 4765294659) (lf 134702523547656) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 909801896485978120) (lf 15504007367) (lf 15504007367)) (node (lf 3441003) (lf 7453250308979743342630) (lf 3441003) (lf 3441003))) (node (node (lf 6644129827) (lf 126456722931776) (lf 6644129827) (lf 6644129827)) (node (lf 13490495625) (lf 1130494776270176282) (lf 13490495625) (lf 13490495625)) (node (lf 2056403) (lf 909828289194442764) (lf 2056403) (lf 2056403)) (node (lf 136348502523944) (lf 7453376426261984362564) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 40133852274697) (lf 128652189450330) (lf 40133852274697) (lf 40133852274697)) (node (lf 846771849111306380) (lf 8265096213702441074752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 138002265882672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162391) (lf 747680004737122326) (lf 3162391) (lf 3162391))) (node (node (lf 1319057) (lf 1008900880973791272) (lf 1319057) (lf 1319057)) (node (lf 9224227824150620029098) (lf 8412724220483030745172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321423) (lf 8191020976244990836744) (lf 15101321423) (lf 15101321423)) (node (lf 3260743) (lf 909820593955225642) (lf 3260743) (lf 3260743))) (node (node (lf 85232590957989897410068490) (lf 8633977040986658373676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 87970326421516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 7453376393276635529224) (lf 1925227) (lf 1925227)) (node (lf 3473785) (lf 891803991590617126) (lf 3473785) (lf 3473785))) (node (node (lf 125905692565667) (lf 125358016593996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053954476615417994) (lf 93469226737706) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1693419988264583256) (lf 7453178241490100633620) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 15436177510) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 128657893703776) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 1130496975964553252) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1810621) (lf 6272640663966070390804) (lf 1810621) (lf 1810621))) (node (node (lf 1269899) (lf 9150359763266782461976) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 9371900862525073948744) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 1130525565012131902) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 765699907918315546) (lf 3211559) (lf 3211559))) (node (node (lf 83572884127876) (lf 1035930175722176552) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691405471) (lf 9371981942711529554020) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181475939) (lf 891800696276959240) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 111061412544586) (lf 3359067) (lf 3359067))) (node (node (lf 14966595743) (lf 8634085127377715462188) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 1103472078591655956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693613) (lf 666609718046916620) (lf 7315693613) (lf 7315693613)) (node (lf 10201653272) (lf 909831583300042800) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 4630585349) (lf 1053947873035026443) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 7822320309438543102010) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695949) (lf 101166210834470) (lf 1695949) (lf 1695949)) (node (lf 3195139) (lf 909808493555744788) (lf 3195139) (lf 3195139))) (node (node (lf 253963) (lf 900803494398197784) (lf 253963) (lf 253963)) (node (lf 12819259559) (lf 8634112164368642523208) (lf 12819259559) (lf 12819259559)) (node (lf 104576584825608357357961290) (lf 134703731114058) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522861) (lf 7453232287984164061210) (lf 3522861) (lf 3522861))) (node (node (lf 1237139) (lf 126450683035688) (lf 1237139) (lf 1237139)) (node (lf 175926223028272) (lf 1130485978969063432) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076771388835266596) (lf 7305658325498614562824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539297) (lf 909828290805055524) (lf 3539297) (lf 3539297))) (node (node (lf 1008911880453079192) (lf 123157785346106) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 48933166964805) (lf 1130496975025029142) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 828752500785184780) (lf 974899) (lf 974899)) (node (lf 94567328481320) (lf 108863999901766) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 13221798021) (lf 1144026464867303500) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 8634103149472806371386) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7453178242589612261398) (lf 3195149) (lf 3195149))) (node (node (lf 1695903) (lf 1116976278525394968) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 8412724216084984234060) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 7305541231908302716936) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 747687708834709540) (lf 3408193) (lf 3408193))) (node (node (lf 101715631349909) (lf 128654404042796) (lf 101715631349909) (lf 101715631349909)) (node (lf 13356277955) (lf 1103490769484300296) (lf 13356277955) (lf 13356277955)) (node (lf 127008761233574) (lf 891813890416492552) (lf 127008761233574) (lf 127008761233574)) (node (lf 3162479) (lf 91265371078694) (lf 3162479) (lf 3162479))) (node (node (lf 15235063971) (lf 112163608428616) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1130507970409906202) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 855760900920426508) (lf 1728691) (lf 1728691)) (node (lf 11543863340) (lf 8191264204709729747014) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 79791760533807327459983364) (lf 1026943867054456843) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 8634085138372831739968) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 138003608223792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293463) (lf 747680007421476886) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 1144008871808172072) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 9150611997831264501844) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862815) (lf 828744803935240200) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457353) (lf 111061412429872) (lf 3457353) (lf 3457353))) (node (node (lf 837756402512576650) (lf 918828888023990316) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115941660810297348) (lf 1130494775330652172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030076604459) (lf 999873890375893000) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 909820588183650346) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 139651667968076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 16443179168) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712106168) (lf 747685509006147604) (lf 16712106168) (lf 16712106168)) (lf 12885426187))))) (node (node (node (node (node (lf 548869) (lf 14227767307) (lf 548869) (lf 548869)) (node (lf 10846892702916925472774) (lf 128657088397396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 100344827939107644646129676) (lf 138001863934020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007675) (lf 882793497827508244) (lf 1007675) (lf 1007675))) (node (node (lf 684626317392527492) (lf 1144039658134208523) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468971) (lf 918844281186779208) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653250196) (lf 134703731900490) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195163) (lf 909828289865531414) (lf 3195163) (lf 3195163))) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 9371999948313946046548) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457348696) (lf 720660611901636616) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293515) (lf 12349341784) (lf 3293515) (lf 3293515))) (node (node (lf 156136825323532) (lf 9371864818334892130348) (lf 156136825323532) (lf 156136825323532)) (node (lf 125908377182403) (lf 138001058463756) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176132714901618730) (lf 6051198665889813790732) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473789) (lf 855777393594843178) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204363) (lf 17046683659) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1130507971080994852) (lf 6375989319) (lf 6375989319)) (node (lf 69826975096895) (lf 7453232284685629177876) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 81000834017446539126980612) (lf 112160387203096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1532083) (lf 1117002666804461640) (lf 1532083) (lf 1532083)) (node (lf 66526963769417) (lf 134703328460868) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408169) (lf 909815095994433562) (lf 3408169) (lf 3408169))) (node (node (lf 116558434312324) (lf 109957203165224) (lf 116558434312324) (lf 116558434312324)) (node (lf 140200686117039) (lf 137998105485324) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 747687704002871332) (lf 3539291) (lf 3539291))) (node (node (lf 14966579351) (lf 9371972904725949218860) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1130507970007253012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 6051225687487578062860) (lf 69826438291535) (lf 69826438291535)) (node (lf 954846692946640920) (lf 909835981346619440) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 4630683653) (lf 1008916277022687304) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 8412634134196832010298) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1679561) (lf 1103492970520854566) (lf 1679561) (lf 1679561)) (node (lf 3350935) (lf 855765298966937620) (lf 3350935) (lf 3350935))) (node (node (lf 1187975) (lf 9371846792941266337816) (lf 1187975) (lf 1187975)) (node (lf 101167016493206) (lf 9372062992111659581512) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510321755) (lf 134705073340504) (lf 6510321755) (lf 6510321755)) (node (lf 3359035) (lf 909811792090628122) (lf 3359035) (lf 3359035))) (node (node (lf 48929945346057) (lf 1117021358502264872) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171361) (lf 1103472077786349576) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369543845) (lf 7231889363602151653384) (lf 15369543845) (lf 15369543845)) (node (lf 3506533) (lf 7305793448880598712356) (lf 3506533) (lf 3506533))) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (node (lf 1477229061188648968) (lf 1130512368188047382) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987)) (node (lf 112159246352424) (lf 122058139484248) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 319495) (lf 1053958868151468043) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 9372062984415078187066) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 16443179056) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 891800697216483350) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 9371972893730832941080) (lf 3288473613) (lf 3288473613)) (node (lf 11585104749883086422042) (lf 9371972922318135263308) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 6124985639985762959368) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178821) (lf 90170691616804) (lf 3178821) (lf 3178821))) (node (node (lf 828750302635278484) (lf 9371783753541599313964) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14161600707) (lf 137997836812296) (lf 14161600707) (lf 14161600707)) (node (lf 1892553) (lf 7305766411889671651336) (lf 1892553) (lf 1892553)) (node (lf 3359091) (lf 101166210547750) (lf 3359091) (lf 3359091))) (node (node (lf 15235113123) (lf 126457259802696) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 137999044771866) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040053) (lf 76973196640268) (lf 2040053) (lf 2040053)) (node (lf 1008900880973791243) (lf 111058057101386) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 286739) (lf 1138778) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 15301640282) (lf 11745419427) (lf 11745419427)) (node (lf 13758980237) (lf 16442982488) (lf 13758980237) (lf 13758980237)) (node (lf 1007725) (lf 87970863235092) (lf 1007725) (lf 1007725))) (node (node (lf 900803498022609030) (lf 10200875032) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452199) (lf 9371864833728054919240) (lf 11745452199) (lf 11745452199)) (node (lf 14966907031) (lf 16443179118) (lf 14966907031) (lf 14966907031)) (node (lf 3391773) (lf 7305793441184017317910) (lf 3391773) (lf 3391773))) (node (node (lf 14161240211) (lf 15435874344) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705567) (lf 1144040757645852762) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520556802136) (lf 7453178234893030866952) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391829) (lf 891820489096872004) (lf 3391829) (lf 3391829))) (node (node (lf 6375596059) (lf 9150539918246993887276) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 134699570364428) (lf 117111478853765) (lf 117111478853765)) (node (lf 137454725709994) (lf 828743704692031500) (lf 137454725709994) (lf 137454725709994)) (node (lf 3383707) (lf 909820589123387434) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 1053944574500093963) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 139653412798566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 1130525563267301412) (lf 1695943) (lf 1695943)) (node (lf 14093884496544902398014) (lf 7231889370199221420052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 774698310208405636) (lf 125354526933016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 8634085142770878251080) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210304249880) (lf 134703328641092) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195179) (lf 6125057707475405668378) (lf 3195179) (lf 3195179))) (node (node (lf 1252013892092182534) (lf 954875276826345512) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 17114325179) (lf 138003608412254) (lf 17114325179) (lf 17114325179)) (node (lf 15772442819) (lf 7231862342004387381256) (lf 15772442819) (lf 15772442819)) (node (lf 3318163) (lf 101166076002340) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 9371999926323713490988) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512067) (lf 134700107235348) (lf 13490512067) (lf 13490512067)) (node (lf 13503584176538181550126) (lf 765699906978791436) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1026904284635267083) (lf 111056580591664) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 11074084997) (lf 954875280517398604) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 8412670162993851039802) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679505) (lf 1130525563401519142) (lf 1679505) (lf 1679505)) (node (lf 3178761) (lf 882786898207604756) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 954846689926742040) (lf 1302667) (lf 1302667)) (node (lf 16711688377) (lf 8486457149184428113996) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 138003608354910) (lf 6510321749) (lf 6510321749)) (node (lf 3162431) (lf 7453340374375221149722) (lf 3162431) (lf 3162431))) (node (node (lf 88520954929301) (lf 109962706092076) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624272032) (lf 1130496974085505032) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808136231) (lf 101164196954120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 909817290588504100) (lf 3457383) (lf 3457383))) (node (node (lf 3422871587) (lf 12885639232) (lf 3422871587) (lf 3422871587)) (node (lf 13490512009) (lf 137998776516630) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 891789696731316236) (lf 2007251) (lf 2007251)) (node (lf 126450682626059) (lf 891817185730150462) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 1368199) (lf 123154631229530) (lf 1368199) (lf 1368199)) (node (lf 103365704237220) (lf 8412616123096857378880) (lf 103365704237220) (lf 103365704237220)) (node (lf 51133264076821) (lf 138001863180336) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195157) (lf 7305649325995941199894) (lf 3195157) (lf 3195157))) (node (node (lf 1187981) (lf 918828887084204072) (lf 1187981) (lf 1187981)) (node (lf 103916399583387) (lf 1008922871206723668) (lf 103916399583387) (lf 103916399583387)) (node (lf 105785658228184424664121374) (lf 7305577260705321746440) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162439) (lf 909818394931970086) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 8265042159511796252716) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 1103463281961631756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711983305) (lf 882780299661443080) (lf 16711983305) (lf 16711983305)) (node (lf 3408249) (lf 855775194571587622) (lf 3408249) (lf 3408249))) (node (node (lf 55528357437477) (lf 116561923440716) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 137999716450340) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 675621313871790100) (lf 8121147495) (lf 8121147495)) (lf 1116987274916986924)))) (node (node (node (node (lf 1106053) (lf 15301959780) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 17046683738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931085) (lf 16845635694) (lf 13758931085) (lf 13758931085)) (node (lf 2056381) (lf 7305649324896429572116) (lf 2056381) (lf 2056381))) (node (node (lf 352267) (lf 7379472332187444281368) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 8486457146985404858440) (lf 35737416605737) (lf 35737416605737)) (node (lf 14899789974) (lf 1130514569895690302) (lf 14899789974) (lf 14899789974)) (node (lf 3195173) (lf 999881586957287446) (lf 3195173) (lf 3195173))) (node (node (lf 10182981044251920580612) (lf 954865381221548072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11732696719070832476190) (lf 9150621011627589025888) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709958095008) (lf 87970057420808) (lf 123709958095008) (lf 123709958095008)) (node (lf 3539285) (lf 108862389289030) (lf 3539285) (lf 3539285))) (node (node (lf 10805829787) (lf 1053936877918961708) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 1130488178797658132) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742797) (lf 7453151215494289850380) (lf 7315742797) (lf 7315742797)) (node (lf 3539327) (lf 12348751920) (lf 3539327) (lf 3539327)))) (node (node (node (lf 872488965) (lf 1144016568994218042) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 8633941019886220738618) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 137999849750566) (lf 14966972615) (lf 14966972615)) (node (lf 140204511576254) (lf 101165002260500) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 918828891447050372) (lf 139648178307096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819308711) (lf 8634103157169387765832) (lf 12819308711) (lf 12819308711)) (node (lf 52232909905995) (lf 1103503967784779846) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326251) (lf 7305649328194964455450) (lf 3326251) (lf 3326251))) (node (node (lf 10671562903) (lf 1035944469373550632) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 1103463281693196296) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426180) (lf 8191093033839028895752) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440993) (lf 90165859450916) (lf 3440993) (lf 3440993))) (node (node (lf 123708011454609) (lf 112162668904506) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 134700913049622) (lf 15503843527) (lf 15503843527)) (node (lf 1007735) (lf 891800696545394700) (lf 1007735) (lf 1007735)) (node (lf 94560953106439) (lf 891820490707484740) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 13221601413) (lf 1026932874555457612) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 1035930175722438714) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843345) (lf 1130507971483648042) (lf 1843345) (lf 1843345)) (node (lf 3293449) (lf 999880487445659668) (lf 3293449) (lf 3293449))) (node (node (lf 1433735) (lf 9150539907251877609496) (lf 1433735) (lf 1433735)) (node (lf 1531963) (lf 1053954470105006156) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 6272523563778688778248) (lf 761941) (lf 761941)) (node (lf 3309887) (lf 909811793030365210) (lf 3309887) (lf 3309887))) (node (node (lf 101715631349911) (lf 123156845821996) (lf 101715631349911) (lf 101715631349911)) (node (lf 5033730115) (lf 138001058430984) (lf 5033730115) (lf 5033730115)) (node (lf 15504007335) (lf 74772696662024) (lf 15504007335) (lf 15504007335)) (node (lf 3457387) (lf 101166210220070) (lf 3457387) (lf 3457387))) (node (node (lf 11208532131) (lf 128655746220096) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 1130496975293464602) (lf 1646729) (lf 1646729)) (node (lf 2056371) (lf 101164465717260) (lf 2056371) (lf 2056371)) (node (lf 136348770959400) (lf 8191246189211708604484) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 40134926016521) (lf 139646433181703) (lf 40134926016521) (lf 40134926016521)) (node (lf 103365704188044) (lf 8412670166292385923136) (lf 103365704188044) (lf 103365704188044)) (node (lf 102762974726246480931749908) (lf 16442392624) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543))) (node (node (lf 1204243) (lf 1026915279751708712) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 9150593983432754987092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603743) (lf 666607519023661064) (lf 17114603743) (lf 17114603743)) (node (lf 3293511) (lf 93469226500138) (lf 3293511) (lf 3293511))) (node (node (lf 86871821664394) (lf 9150485875051465343020) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042054213) (lf 134700912967692) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030211084363) (lf 891787498916200456) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506553) (lf 909818390100131878) (lf 3506553) (lf 3506553))) (node (node (lf 125905692565637) (lf 126457528238156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053955576127045770) (lf 138000119103530) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 206716307161204) (lf 693635712381304852) (lf 206716307161204) (lf 206716307161204)) (lf 12482723851)))) (node (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 136354475212896) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 134701180649508) (lf 1695823) (lf 1695823)) (node (lf 137455329837244) (lf 747678905225494548) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1400971) (lf 9371720692151699734552) (lf 1400971) (lf 1400971)) (node (lf 11215841098488869093392) (lf 1008916274136957000) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332377) (lf 138001460871230) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227943) (lf 101165808435226) (lf 3227943) (lf 3227943))) (node (node (lf 954846693886673028) (lf 1053944574500093992) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117051) (lf 9150639028225121796196) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181492323) (lf 909815094786473992) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 10738319448) (lf 3391835) (lf 3391835))) (node (node (lf 10671579287) (lf 9150593961442522431532) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 1130496974890811412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315497005) (lf 7305586270103599759372) (lf 7315497005) (lf 7315497005)) (node (lf 10201686040) (lf 104459510726704) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 1409392645) (lf 954873081225707592) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 900822186095870010) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101190345) (lf 138001058676774) (lf 15101190345) (lf 15101190345)) (node (lf 3227907) (lf 81369766428692) (lf 3227907) (lf 3227907))) (node (node (lf 385055) (lf 8265042148516679974936) (lf 385055) (lf 385055)) (node (lf 12819259543) (lf 9150620998433449492552) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825608357357961242) (lf 138002265997386) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178801) (lf 747682206444732442) (lf 3178801) (lf 3178801))) (node (node (lf 1302679) (lf 128649974726696) (lf 1302679) (lf 1302679)) (node (lf 21475369022) (lf 1103466580228128776) (lf 21475369022) (lf 21475369022)) (node (lf 13134604257418382180388) (lf 7453232278088559411208) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375461) (lf 101166076510244) (lf 3375461) (lf 3375461))) (node (node (lf 1008911880453079184) (lf 125356808634426) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 137998776008726) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007715) (lf 7453223273088327909388) (lf 1007715) (lf 1007715)) (node (lf 1105960) (lf 999907981276201030) (lf 1105960) (lf 1105960)))) (node (node (node (lf 7231862348606289805445) (lf 116557292978260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 9371972912422530613306) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 134701583630378) (lf 1745107) (lf 1745107)) (node (lf 3244301) (lf 693636811892932630) (lf 3244301) (lf 3244301))) (node (node (lf 1695919) (lf 1143997876692271128) (lf 1695919) (lf 1695919)) (node (lf 32439015923739) (lf 8634085144969901506636) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 7453115184498247565320) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 90170691289124) (lf 3440961) (lf 3440961))) (node (node (lf 101715094446217) (lf 136350985551916) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 1130512367248523272) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 909828288926007304) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 855785095410728998) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 116561655005256) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1103489671180615706) (lf 58829979639883) (lf 58829979639883)) (node (lf 1126034062429536434) (lf 7453376395475658784780) (lf 1126034062429536434) (lf 1126034062429536434)) (node (lf 837764092583575559) (lf 909835983762571334) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 79791760605864921497911300) (lf 1035951068658057312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 9150593972437638709312) (lf 4228259887) (lf 4228259887)) (node (lf 1098999269653364932) (lf 16845226032) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326231) (lf 7453250300183650320406) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 12482723880) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 9371972926716181774420) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 7231799291609604079624) (lf 17114587343) (lf 17114587343)) (node (lf 3490121) (lf 10738139184) (lf 3490121) (lf 3490121))) (node (node (lf 1812111373) (lf 8265060173910305767468) (lf 1812111373) (lf 1812111373)) (node (lf 97926681115943859833552900) (lf 1130496974353940492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 109412288176133265261609034) (lf 74774173384712) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375485) (lf 93464394334250) (lf 3375485) (lf 3375485))) (node (node (lf 125355399856260) (lf 14227816532) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710733) (lf 12349341819) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056315) (lf 765699907515662356) (lf 2056315) (lf 2056315)) (lf 12886040640))))))
set_option maxRecDepth 524288 in
private def p33946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c30b860d0c12175c2ea826f21ea43cc19c833b056e0b043a580e1216e43b4854811121f631545e08c6917b60a1c0c5903ea1ff16844ad503f812a107c04d85d50ba6019485780e916ae012c216842f016640fc20b836ea1fb2f5c0c58bbca1f731a487d8c24a153026c85450fb849e3152877c77b0ce943b615b90ef009643b2879c19b21e62fba87cc04b015d43ce0cd90f317f5433603290cca1ef050404350ab80f6030c855864ea1e7080c149809b21d643dc0cd81a10352037430b826f049e026c30590f3206e303287bc2b718a943d600e90eea1e7182c2be899717a243c625c8c12a1df185c149809b21d609bc15b874b015d43b66128c69043e2d5a3a5c6170c1a182406480ed0e9524863068609045224842d0891c91fb182c30488fb11fa168447c50eb8c1a182c0ef824aa0af0f241ce4c918676438a3dbd0570539080e3db82030c2e09bc1488c17219e324286ec27d00ce427e06190958cce190434f82068f6f427c84a90b717d64374101826918ca324460b834505722f3c0c587b68cdf19bc34d5095a1ba31fc02a909518a208745b58c912056305a874c18b0255439e14982c6a1cb18ec33a812ca1c70a7482b8206a1c31dec34d50df80d6021a86ed0d90405436e3be8686a1b3185c306860b04e609dc04f829121a9435e13b90d583b2092a869c77b0ddd43463be86648407080c64849a98c2e183430489a88407080c60b90cf8c1a18240cd83450671433607e90cb8186199c864c6410cf204b2863c055013603ac05750c583422cc2101c2032132319406580d118fe093c1288c31172a430e02a80aea17f057c04350b98cf61d7c35050a1825601ec33a866f8ef6193a2a8c77d0cdd080e6488c7f040615440fd8c3104320adc628509f8336305a84cc60d0c16424e04f9092a06f103c1f947b78f6e03dc07e909e8f7b028481b47b780ca1834304833904f20a4c0998c510cfa0734103822d8c8a1a8a101c60b0baa23cc84c8203035206846678beb09723314115d0610931080e84c860b11f6183447687bd21723194115822d0aa225642ca851d0f6e1ee43dd88f30c1223f410185d7060a428419c80cb052631441638c7f040e1a7c3208667217e030c07380e9172a305c5b590c182c2012c04350bf8bfe429c1ef86310afe42f63c887538f061d4a84cc60d11da1ef447981a52162426285dc6a30186191433550b18c1a42c285cc60d0c16424e1488246840742e45f5818b21262f3a0fdc1fb003a080a85cc189216f18340bcc09d02f142d604e90b0a167073410350b1820e05f2857c29d215b030c35f90ab8ef6198a854c053015d429e30584270846429665d90611989428e2ea8492a14332441a28c16811b01ac04649b180de0a4c0eb82169353032c3a5c351067115463a5860b0ad615444d64649803e00c40fc45518e9615b4666860912ee26c42af89a90be2147c85087930c921d342a883c1077a2dac658900f80a2403a850c609136217fc182862ca13f2cc45f5509d8c5a19363c6864d0eff1dfc309474ba1261d2a84dc0f1010d2cc63068999813a05f23a5c3051662182c30485ff0baa3fc44d7899912f2158c4d5851f0bde17dc3b6864d0e9615441d18494933318244cc860d12ce1fcc66686150baa172c25684a1113e2644240811902f642660b88bea9fe317b47f850978baa0ee421b8492a12b0adc648509385723242848c5eb0712137c23f45fd8bd617f20f1c1e103c6177a2fcc4750e2a17e4325c64b0eed423e2698508a11b04ec163508b8bde17d2844c1710301421e2f6907aa0fb184c285907d0f0142162f382cf0bf9420e39c864b0dc20cfa840d03b006541fe387907d8f061cd283dc6010c5d41e634887118ee61c4231ac6090c691a0e3258682a0ef01640fe46cb8e4a1cec365471d8f1e1c7283ac02d005e14ca839c291048541c61478244a0df141c836c7710ee61cda835c01b005e0e6a834c1db03b2414a833c1d904ce090a832c48f09120442831c1030239406e1b2901aa0c30284219836507ed417e0a7905d81fe047282dc11d005a07fa82cc29f20af1a6c82ac77b0d7d0be630682ff05f1414e30682f88d9f1dec36750518c12413e180861ea09b033406e81baa09701ac078815b0111412637a90478ebe19ea822c0710866410e1dc90418aaa177a81fc0d301b200ca81ec6130e861dcc3c2503b83b607742ef50398142182c5b49037886a0fda81ac15d023940ce078819902aa06e2818c5d9092540be273850aa05b03c40cc8155037540ae078806b02c2021a814c15d024d409e06381c381aa06fa0dec1c3019206f2812c06b20470f5c04550218bce17f280fc0db037d4076304860b0c1a299280dc0a108660fba80cc5150c3d405e288861ea02b2d8c25c8b68a00b02841af9004a02710bc808c07107920d741dc500f80d603cc1ea808aa01b0674289900b8862140a804c06b085e0f3c1dc500780d603cc1ea8088a00b102c21683eea007122c0b35001899618141ee85971fff12f4309871d1ffb1e3c3bf4ffb83be090a2c1c6050b2e0f742c14ff98bc217dc29c8ff78ede1d063c187408d77184c35d87650f0d3fd626e861e9fe7181426583dd0985114e26384be887f10fc22980e09fe317dc316876d1fdf1e3c3c64fed821e05da7f5c5e1094e17ea231c46108c600ca2fac5e10be9) (ReplayFast.packedGroup 6 0x22cc5ed830b17ba0ae48b3513da272182c5ed88b3227a2f4c5ec821917aa0aec8b3cbb5028a2f9a89ed16b16822f6c89e9166a2db077c147824aa2cf185c8b3902b069945ae5ed91390c1622cc0a18bb5057645a65ea821d17b1459e08986150b96182c2ea805d090a45964598115140d458e1df8be0a2c317dc8afc6130ede1e0c3c046a98eca1aa28aec5d50921456e04e90a8a2972ee40a38b448bf3178422e84a5099217e2325c64b0e29451e2f685f6a19343243584091812230da38fc7830e3d44f61a28bd08ee31dcc3b8513b8cd6030a387c7830e1d44e63058910a0ab092c62b46ad8d5a415414e51238bae0b2a887cc97084a327a867c197216d31a60cf8c68a18f027430690a9820205ea81cc0ed21511e363c7878d210d02f605e88eaa02b2f5c2be8be4817b1d2c05e8c3f043208746128b57221226a606480f113512f060788155010d2cc680a8b4089d705cc2758be88f7701946318bc1032604ca05ec0bd012118fe07586f68b4b182430682cd067102f62d28189017a01ac3dd8b31003623f42d280bd0f760624598802f013a18fc10190990c162fdc2be8c0d085a0fda3ddc1890f762fbe0b0914691fb058484d47bb8572307231fc60b12b902f62d280bd031209f403390990c12182c30687bb132e23ec4b289af043a45240b984eb169e2d040e68b31046200b400d802f01ee040435881fd20722ce43b5854716c618fc5ad8357008e00523ddc5a50312080c13e820500ce42642e9860b0f762fdc2be88fd183a2cc4016801b03f245245f74c1da2722ee247ec203213216943dd8bf70afa062410285d318d230740c78c13168a123c10e88fc983b08142e9860b16822f9410e906111fb157447e47bb8b4a080c84c82b9219e034406f87bb227643f23ddc27d040a019c2e9860b0afa1eec10e8bef91fa152c59ec55d20c2448a3ddc1890c162cf45b1818b07ee2d040178b308b4b080c13e806721320ae44a28141183a169410e87bb02c2057459e8b4f1672025c0e680f9025619ec3af86b317de08c48a1914aa18b04ac07e80f9172d2fbe03386690d42030c2d3820c8f77169410c821d128a18345a290c517de057c5cd90c703f22de4014802d02f6443a2d2c945183a080c13e820500ce174c30588fd11f61eec2ae85a520c242b48a5913d02c215f460650d18186434435751598ef61ab260ec60912c12dee60e8b7b16fd455e0758086a2ab01ac079915387ae023a8a0c60b18ba418462c464180ce0a0406186670c821a7c85949458122019c10182810e96182c2e9914122a644fc5a2821d22aa3034830855d181210a42a787cf128a43745fb89212159455603382810132109406186670c821a7c8aa8bf721bb027c148860d0c16092c0e290dca2ab019c14090b2a2a7066c8678345019606e2105c0672166082c2a78c58a2a31dac34f514f81fa43028a6c0e901ce2cd28a5c0e9227a15f45b15149843208745a44c1d84b2094460e5141a282066c8a3c34501e206e28a0c06b218a03cc04350c58036012c02690c5226f2de45cd910f82fe2f42329c76b0ca544063058b6320c22d7a5bec067043a44da048c2b90e9602445be8609177644040c98bf3201a313a048c60d0c16024404a809717aa30cc0d0910e96fb038c0748bf3169a01ac5be51018e962eec8a0820322020a04860514580ca04b2880c60b084a10a4624906118894306032910096fb03a40738b4d21822df28a0c0f701fa4502363c78f0d8d450e07480e70cda2cd28a0d0c517a92e2e30580a120c20fcc2078b8aa27f03a45a2513da132038c07480e717ee2d3c5bf819b068a01ac0b0804b0112026c0598445038144ee0d090b6a273062c5e851058d5e441414f4b7b849e2dea825c04d209544de01c807aa26b175c86782c6a26731242a78cb2a263441c053465d8efa1972856d0ad053d3ff63058bd517ca153c8308be28c9b17243098ffd0ecd18be326862ea24f02648938067091e318c0c7912fa25e030a893c06d01c603a40738bf7169e449c5bf512f8cce190434f820aa25b025c03381cd222a08c4895c69d22531df4357512782aa012c1e78088a24b019c88a512398922d8c88a80e920b143e6331877b0cb543b6073903784b20a7a37bc09b21f119b621690368c8f10942148cb28c8b1be406186470cd918ee34d86a30c76191432786f721d9448633380c2a23f030c33186670c76190432786f321db43b403f511d8ed61bca88dc06700d2311288cc1c50495445e15c8c8ca22b073410451118a9e444281bc09b0c1640da889c5d7058d44461ac83aca21f2cc4148802d049544363058425085242c663a906118e131a604e90b0970f418465c474b8e96436484c82b7170e3152600c609085640346314bc181ee03f48628bd6970f0adc6008c6904061d2c15b90d90526066c1608bc1170d442e03d8003800604aa884c04f20492f065e0806f2212062c07e806501ce09441438097221603d4070841f2201442e30580a10fda15f46445109a16e2f6a883c65d220b1df43604c69856e31a2881c0a121eb10b4070474b856e1d2c0cd8c00a07f1dac33c474b85261d2c81f81d7013601bc07082c1042e156487a51018186199c87dc6410cf204ca87ac5d508621262362c6450d8943ce0c5818f179943b600383a6a1d7025404b8bd6a07f0a4c04d90eb00de)) (q (ReplayFast.packedGroup 6 0x182c30690a70daa030c18a866717a22fdc1a6876b05ba28e451b86f30afa301a36ac425234d0c560ce8bb90e9645b48c0822b214e04ac875818900c6030c334875f0daa0c54314919721ca318a18ac12b177245b4875874b2302062403180c30cd21d7c36a822b0629429e0958bb922da43ac0c48063182e45ec0ce8ccf214e030c33482538ebe1b54188422b977245b43a59181025643ac0c480dd019e018c30591a104562fac60b917b033206745e78ccf01fa429c06186650cce1df43b586870de605d425c8cc520c20fdc65d835306be0e941df8cb08457018c0958bb90e9645b48c091a121d6062406e80cf0c16094c115857d234e030c333876b0de6301c8d18be520c20fdc5f1914b86a60d7c8b183a4980f469c06e80cf00c6182c31485a122960674606906107ee30241a9835f074e0efc603514b81ba033c031860b198241841fb8cb906a60d7c8a551a78c16415421591a6a3470b740958bb922da43ac0c480631803030c334875f0daa0c5a4b3c24f12cd08ae87581890c1617545fb8bd7180206640ce80c318c619a43af872b233608aa129d0eb03122e5c1298bf71802066480ed14f1779094e0c480c9019e182c16e901d0c4a18a412991a30d5e1df433280c320aa469e214819d170d468e305860d04660a5c48f42538c16183452c85ff084a12d425d80c30cca1df43578703046a08cc00981d503a60934128825307ca19341fc80b5164d46868b690eb217746846018bdd193a06645e180fd031242ec86046478c8e32ec2108cc4a31f198c0615181a32a09fc62b5119a1d62f5c0e68c12a177182c2118427192e418464a4bb9a17606945dc909fa13e0a2c1468c40a13f31441448c9e977342ec0cc8c17230242ec0d28bb90256182c84f8c4f193a2fa488c8c6305ba463c2128429170f2e1c660518fa232318c0e6812b17d202540c480dd019e018c30580c30cca199c3be876b0d5e1bcc11a857d198241841fb8cb906a60d7c2a7914ba31e32b288cc12b17d202540c480dd01b6035406780630c1618341258031038a07641fb8c2f1982086c01d84251826030c2a5854f0cc632e43bd919ea13f460485d81992296468c5f980db2232427c10e821b21a944660cc80db019e182c3069118a13f10ac0c48063012a427a8d2c24d053d468e85d819902562f428a5d0bb033204ac8a58bd0a33f193c8cf519b8c5212e4279518b8c12315c62e862909722c3a8a5c42b2302062403180950186199c3b586f3217606640d280dd019e182c8a5906107ee0d4c1af806317e63024603854f231d452e305860d2296300a8c2c57d14b1460685d8199230d452e60682dd0afa12e452c50bb9772428a609d0bb04112ee660981a7033a2ee282ac60b084a10a48c24c13a336462c60991810256304c5ee9055231544d62be8c569827036c09491a11826462c89a914b02562f4404a818917f603a460b8bfb085643743208bf6a34306740d48c02a33f0ee41dd807e8ed31e0c3b485c8a0ab415407e818900c6467c8ced19d040d467e13e8c6aa33b1a8c397867d0265304e64e91351825466e09485d7060a0b2a330c6610d45466610e8c7ca32f2fa40ce8bd0a31704a406d85d717e644d4165510d80c6086c01d807aa1cb0b7418850cfa1ca193a82ac0db019e182c30681c5039a41525e9c3c319352e6e8868c7e82572e6c0d18c6922da433c5e9918902552f4e30585d5012e0264115c22b18b904ae8b6819717ee065c6348bd3232e462c0d08189019e018c306817b01ee04ac33d875f0cd246540615197832e461e0399186a32b0a1413d8c6aa19f065c0d18c1297372e6c8675193989215f46285191851a31928c7c3bf074d463631485aea31731a45cd8bbb22da2ef40b78be701ba033c305860d179e15f45e483f7005e05ea5cdcc691736065c5dc4b9b832e01cc5cd9187a27e2fea5cdc1971736452e10e8bfa9737065c6348189019e18348c382892142452c5cd5119a2322fda850c06322161cbc3518207001e0014850510b80c6195c33e910aa31310ac85351878342065c6015185981a418460451838ebe1b528c0c21d18d545fe335822f22fb1cbc35a50d58c1618346108c53013e43528bdcbeb05ba31928bcd05f059540d602c9034a2ef07641395175869a0b5237cc6d90df143e687c80c2a2e7015413481d903f145c633280c2a19f433c5f9516f98a60b74635516d813e426a8b5d1670681452e0a18bb89823452c608516982fe2e2232fc6530cbd451e07e812aa27b0b741175139812e08ba863c5e1228d2f9e5cb90cf172e31a40398be7218e0592862c297068142a630b8276a137182c306916c973742a45cd50298f221b263c186c897cf2e5c30588b318d22f4e5dc8143218e2e6a5cbcbd117ce43145cb8bd3168201ac026909a97a72f648628b97227218542e585d5043e08745ed8bd317aa01640eb81ff0a8e11fc8144be7a18a2e5c5f3815d17b52f9e89c90c5172e05045ec813b176a307403281310cea1dec327913d1682087c10e8bd317aa01640eb8be703fe45ac2a3803d17c144f60af8bda8cc31cbc33050c5a272044c89e814117b62f440ab8161176a2d045f38065007245a45ee91230322431433a877b0c9e2f648b5c0e900fa0f041e18be317c215648095169856e45a28b3c7710dbd44f689e86090c1618344e18a3313ae) (ReplayFast.packedGroup 6 0x17fc48f81d5165a0f841ad83a487c30f0465f435b8d5e0254009835b046a13342bc8ffe83ab0b74142818d012a17fc304860b0c1a12ec25a83e10afa0f9411a8831046629941fc859f039207540e9824d0c4a02943268b271652015405b491f998a08ac1428095031a018c06186670ed61bcc332877d0d5e1a1c1f0891e8457063427580950c16183451b83d90142418421a83f307ee0fe4018835f0456298484d8249049a310c6038c4518e2328c10e803d171644c48794c438c1641842148cb1214a329401e865f014d2986304900d17ed08ae21a80a10c160fdc1af835320c20c14031822b2136427c06186630cce1dec3b5864f0de6329453091111889298603183a5075a0efc2a78c42845710d4050860b07ee0d4c1ec80632282429c379876b0cce08ac0614a3789d6182451b8a61084a31868068c0c94c328dc146818d09d6025403180c30cce1dac379867914c245b462e911718b2123c5de80fd025a051c6305117a2da0d64853c063074a0f046304a61946e13ac53090a709d60634146809500c6030c333876b0cf2445c5ddc063188a123c5dd80fd025a051c6265117813e0a3403180c30cce1dac33c86630ef61afc305860d2222123c5df821d222e469412451178cce1dac34f8063233d2efe0318c79177e051c0985111813e199c3b5869f0cc61dec35f828d00c6182c3068c71043a4684879c28d053d429e1468095031a018c06186670ed61a7c37983a3214e31248998c75043a082400983aca14f025403180c30cce1dac3798359185e429c1d24c1b813e198c3bd864f00c6182c306824b03b2306c01d821f00fe429e1e08c4c985f0d6403180c30cce1dac37991b094c30a3404a818d00c6030c333876b0de631746198a6118b2123c80e4a6180c6444251bc4eb060a175c6328cc5013e426c51b8647091e0b2a51bcc65013e426c182909f031a025403180c30cce1dac3798a371976123c8a78bce946f0d6448fc91f0782333248fc063074920de13f8289186d13ae305883709d6418465c8a37185e298464e891f222e43ca48fcccf123e0a1c214809500c607342a79199182529866178095031a2982617c0e5214d298666782870c16418465c84290142018c06186630ef6196c63e866d085a2ee45c94a37906e333c30584eb20c232e421480a1012a318c84d8c4f0516153c51b869b193a06345304a37906e28da530c0a12136313c530860b20c232e48cc831494c3182c8308cb9077e401465644eb906e13ac51bc0e918f925262a78a6089d720dc6678cc1084a28dc64e869b18c615f4275891f8e96313a275c837199e1a6c631809502de1824305860d18fa08744a4864109d6247a34dc12b00c61824305860d013e426c1489099189e092c19c824d051607140ec833b185e086c103869b0ef61afc14e8c7c946f20dc6678425012a018c0c6828d018619943be86870d5e1c0c8d7916d146e318a8d7c837199e109404a818d00c60a3406186650efa1abc62791af18c615f416e81cd046946be41b8c4f199e109404a818d00c631f410e91aea363153c1d651af813e0a348d5c0c30cce1dac34f860b0c1a46a685691a1849a09248cfc1c5040d2ee61288bb9180145760488c3e993f080c64f47bb8cf21eec5de82b918a920de305883720c24572652c06318a232ec63f8cb1043a00f41df807e980300dc0534837897246240c78095198a20dc6528c5d1802325c14991ad2355300625c8ca518ba20dc13c8cc52312063c04a806305ba18a463a80e9180142560ab81b8994b462404a818f106e09e403184b918ea03a406186630ef6193c068909b189208746628291192e18a4335854b2266404c652803d00fe0f0c65f466b818619ac39787610b5d20de25c8cc52312063c04a812b00c6425462e8287233e20dc64b91ad0186199c3b5869f0e9646a241bcc5d0c12183416e8629107220dc8d080e0a33f10bc8ae5095897233148c4818f012a46b484a919ea35b03a463a51ab989231d410e8640a3530a1c8d48c48a33f018c305860d013e426c1258c49004600c40e281d9051630a4061821b0076198c609877b0a96467c89951a980c642cc10e8c74a12b034c25c8cc52312063c04a80630c16183484d824b189207140ec828b1852030c10d9094a34f194c35851a381d203945c150bba176030a8cbc60b0c1a027c1258023232d468607a8c0ca32f185c305860d013e091c12580e103b2447a8c8c0110749461e12780bca2c7113c070511f81de09da85dc6670ca601fa095c12b033a066485150a78cda2e4a852c66d172904ae8c3812aa02b2f3c64f80fd05ba05d2597cbc317920f841f44a37899a0b742ff86090c1618342be84b909760f845328233046a0f945978625146d301e30590a489e718a42794bb987f20fca5cdc0ff02492cae5d8817f172528e65f386d5a02a2faa1f4c57d07d108ae142919082572ee4115812b0e9631aa095c22b17362ee48b6822b18a60a140958bd905ba2cac875818900c617fc304860b0c1a030c332877d0d0e1abc38186d518e2418463a83e118fe15f45328a59046a08cc1f28625096a12ec51bc1d503a6167c32643e1850a0b74008801302ea0f8411a46d584562fec1d185d50332067424c431580c6447a115c12b177245b4875874b230242ec1158bb922da1d2c8c0812b21d6062403186170c12))) (q (q (ReplayFast.packedGroup 6 0x3a400183e104562ca463e43e780ee0f3455243e1800604b40748609234608ac6358c7f18a6026c63e909b0c522c3c6388943025a000c3048077079a2aa2105c25112c504b609686092312082c214842507c2403482a43e18c162e1a105c609199e403460b412d800604b410582030e9617fc1f08bbf00c601cc2e986090c16183448c8943127e1684114857d167a24f21f0c20b0e9617fc101812d000602540b7812b00c6174c304860b07c22c2c619821d128624fc2d0893d0aba0e8c8a0912721fa44ba1f0c20b0e9617fc101809500c610c41f080c3031e16921f0c12b0c12082c30680df06720cec096842f08621d2c2ff86670ed61eec151883118890a8e031821d14c1082e0968003012a018c3058641041645b48c080c30cca1df434386af0e060a8c32d83e1193e32548308c9707e615f41f483e700260fe4118824d04a22e2407780b487c325148c08641012a182c30682dd14b220b40ba800f01f603f4117824d04a2093c5c583e1165e2c9c2be891d091e32ca32dc2a30c820254031812d041645b48c080c30cca1df438186630ef6196c001860b14ae327c34d8c97014219b42168bb91711295e1518641012a018c096820b22da460406186670ed61bcc332877d0d5e1a1c00186090c16183416e8a5914b620b40ba8011001e03ec117824d04a2093c1f085a107590f865d98b95186201645e442a3841645b462a820b22da1904096918122da025415d901c841719040968003012a018c305909f01861994333877d0ed61a1c35787030d3e082c15183e1192a310464f9061043a325c88a83e90a960d5c8098c9287c3000c1138945213e190404a860b0c1a0b7452c8175001e08bc1288b8b2326018c10e90b28547082c320809500c6427c06186630ef6193c09682a3192a310462b821d07c2404c649803d17a601fa1f0c09f0c1618342a583e08547082c320809500c6427c06186690ebe1cac333876b0cf2000c1518c5117762cb2151c20b0c820254031909f0186198c3bd86bf025a000c304821d225e152c52b89430c1618342d08a5906160a8a52bc12d043a025403180c30cc61dec3278cbb177a404c03f8cb107863332105c641012a018c84f80c30cce1dac34f86650efa1abc34386630ef6193c09683a30416295c16e8c41193e08742a7911494af174c2ae8003012a1824305860d14b2296c416817514ae003c07d85a1045e2ecc652824d04a2016c5ca8bc981de02ba1f0cc13038a092412690ac8417190404a8063213e030c333876b0de604b41058c51186620c41f04b2d89e6313a418c0df1835082e320809500c6427c06186670ed61a7c096860b0c1a0874105809f2351082e1d1820b18c919060c688310c8104b6001812b0c1604b463f899518e22f0c2178b0b18a615f45094b0b8522465a4cac74b186e31fc30b85d30c1618341d1854f0aba2c2c52b893d04362cb4113857d045231d44ca866d04e52cb6629829121a904b604a806318d6063463f828d0186199c334876b0ebe19e4395812d18e231ac63f818d00062cb42798c7c825b31ac0c6809500c631fc14680c30cce1dac3798003179245b4629812d078231e25e4cc7f161e10c41f04bc38c1642c25dfc21d22b92ef6002809500c6030c333876b0d3e08741034b2d891e2efa587c3a30ba615743048c6b186e31fc63e86290a9e2c3a096c09500c6465406186670ed61bcc332877d0d0e089c001916f02592ca66358b2718fd17fe84f85ff0405298606f80d30c1618341258247038a093487146ef80fe193c3bd86ef07492516218894514c22ca4593891c965310bc64a4b278c12183416e862914b529862178cba928b10bc62c491d8c16183465c8c63199e418416e918519811a6e1ac83e88c8306340c78c9c8c4b001403d45a58d36318a275c28321650fce305809f226a21d21adc77d0e0505ce05083f2825b46440ba409180c6030c331877b0c9e01fc0028c12800713ac1ad80030e96000c8b68173025a182c64a8c6b20c246048878624800705cc275860902de01cc530891d0bfe4034604848f183a444c608809120aa025403180c30cc6199c3bd876b0c9e19e42d2829104560874320807b00062ef22d2c12b0b4a2514115491d82e604b43058c95123a41848874a61825a327a48ed09f0c4b05cc275812d012a018c64a848f1786326c07e818b028e432a0b9c4eb025a05cc3a58830800f030c33186670ef61dac32786f300fa001c1d241738746189409684eb012a018c2e986090c1a327c2ae842907c217fc379876b0cce030c0b9822b201a2fcc2a7821d123920c6304900d18050f8621483a300c620c41a98359146e44cc1f083aa946f182c48fc0a107ed20c62148063074a0eb41e0854f1899189621884ea8bff0a041458c36825b13ac096835b81d208ae304900d17f504b609684eb086a182409585030c16028421a844b07e507561e083bf195104b6275860918c213ac115812d0c1204ac20f850305ba182c30683db07be112c524412d84560a140c684eb012a018c06186650cce1df43b586870d5e1c0c33c835b0bfe0754659848f179203f40968147197d17fe1ad822b050a02540c680630186199c3b5867909d6018c2ff80fd025a051c66645ff9976123c5e7435b84560a1404a818d00c6030c333876b0de619943be87030d5e1a1c16e84eb09c6) (ReplayFast.packedGroup 6 0x175c25c86290cc60b2c0cc81572066025410580ed0371082e30488770536453406580c3038219a4282875f0e5613ba095c22f07b602fc096860b0c1a172c0958c6305ba15f4338820a825708bc05f812d0bae12e4593866318660a8c09545cb80062d3c5988b2716d10f6e1ed86650cc504b641b818d0006175c5b58c7f18a2333c0788067231212e433181610cce0b2c6188199038e08640e082070a0a1a8c397872d09d902fe1178837031a0254001861706760d2405f8b63189231d4660806b0cce019c8c48c2904321a6c0968b8c818330a463a86170c12183462e826f05ba259a05fc617069208bc0018609017e03043688b4d189e01ac25c862910ee04b42e546d18182199403385cb0daa000c5988b690c5218244a191732291172e2128665013e20dc0c680950c2e182c306829b01ae032c2e581610cce09dc124801d010d1a6e12c80e7215d172e0018b3116d2453406186690ebe1cac27940c18cca0cec41b818d012a000c5b58ccf00d6058433391890b9603045ca45cb9862039c12c85ca8ccb027c001860b0c1a2d4c07881610cce1994343c01d009642a412446658006437c5a940bf8c2e0d24117800307b61994343812b169a30cc627820b017e2c9a343c22f0bae0a8e0cc82ca825708bc1ed86650bae04ac165412d80961a6a095c22f084a04ac076809b052a182c306806d01c20a8c09682dd0afa19c605f8a58854710bc151412b80ce08bc1ed8837031a0254891820b16fe039c09580c28ccb000c30b860d16d631948bd8ccf0cce12e41378c31049e258a1edc7bb18a508be606822f0bae0f6c0d382ca8b9731446188067043242ba1edc3db0ddd08be606822f07b70f6c37b85fe87b70a6c06b80cb0bfe198c89b804d217d0a6e04f86170c16183486b8246845f0a5437785ff00d608bc04d80eb07ed08be5f98837045d02fe3dd82dd01ea18248068837031a025425c8c4f00ce02fc3be86650d3a1b441ed80c30b960a6c85945cb831a43921edc609201a332430a85cb0c1618342ea842107be0f6c65c8a49079e105c8258cad090a2ec42388a50817f025434386af0cb602fa105c2dd106e063404a86170c161834139820b0ce2094407389630fbe259425c83df189e030c0e6917e8417000c3068b3104162cd23ddc2dd01ea182480680030c2e18342ea8b5318fa01ac25c8663105a0584333826f1842258c12a8b83009602cc81c8089200e42445d08c6f18f211c452546d5809640aa117c067031a025430b860b0c1a09cc5fb82dd039a2fec36a8b7904a2039c4b2822f07be4342381c66901851bbe2ff86ef0def012c03585d70cc60b2c379c15922ad1bbe30b827317ee0b745fd90f10dab18344b1825116f11a6e0b091568ce3185c139860d17062e4c25c896316f6198c333c04f2055198e2eb82c28cb7093437b46478332124a2ffc00316890a8e1518c6287ef10c407043e9a1f2029a1f3c04d009644da1f0c6d5172d04b600185d30c1618345a68b5916c62dac16e857d14b22cc4247855d12922d7a095cc5d18ca109461980670cce19a43b5875f0de61cac095812d18c504ae62e8c65084a04ac5eb42a398ca174c62c855d07c2462a0bec151010d04b62478c5906b20f841d6412ba336315a060c04b22ad02fe117800f039a05d462484b9189d000e001874b0181000e1f4817d014204b405c80bf0182000c09586090c1618345ea8bd907ce2f5c148833904960cec01882a307ed0f9e0018bd917aa0874305817d20c20f640608be70ba6080c2ae8ffd124223e433690d882fb0fa40be41d58ebe19c20bec12d017202fc06080030256018c304860b0c1a2f545ec821d07ce027c84c82910496093419c81c5192104b609590b7018205f40ea83e9025a182c83080c10006018c2e98bd517c62f6410e827d04061574214854f22321f3c86e412d825642dc060812d03ab0adc0018bda825b04b40bec3e901d2000c5ec412d87d20304182800317b22f945ea812d084a327a096c21d00062f9404c80c121ba0f9a060c00301820fa45ee40c1800604ac304860b0c8e4184060916d07e605f409684350a0617fc634851317a105f630590610142000c095860d0baa05f43818be282fb182c83080a1025618342ea81d50d36000c031817c83ab000c0318c6902fb2f648758beb01d210a406186670ed61bcc216914b146d0306305864720c2000c031817d017203040968435146e17fc1a9835f18d22f845ec8be317aa075401e821d0ddd05f641b860b0c8e418405083d9000604ac306866317862f8c62280e918d205f410e81010cb5198e323860b20c20284095860d0baa198c381cc690d3705f401783f7086a1262331c83707b2000c0318beb17b22f547fe842901d208742168a3706be2f841df80910c76002c10446478cc6427c32383e900062fac1f38bd917ca2f8c5ea8099084a1a6c0c8812d091e2ed234dc21d01d2027c03191aa8c8f191c331d16d07d20f9a323d09f07d20e8c32380030c122fac5f28bd50cc604b48068bd08cc702640018bd901d230ba32dcbc71756050c85045ff8baa12522d2c3dd124d0fce8ca918118a50fa609590b687cf000c51c43e198ca153c619422ba1a6193a096c191032a2f346348be8800704ac3058003025a03a411591a30cda46b4101899518e210bc5858c530afa0f9c49f422b825a)) (q (ReplayFast.packedGroup 6 0x2cc203fc06300fd01ee031807a8103018c040407d80c601f2041c0630105161e30185868b0b180c2c245818c0616022bfc6030afd130630284c0897b181425e453b8bc614ea29ec5e30a79081e0338206814f024c0534231812e08c20bac09502e90ea603483a8874f01a41d343e581320f921d2c06907490eb603483ac875701a41d5420d80ce0832104c067041104ce0328132825f0194097413180ca04c21f1c09907c511e62f2847888ef179423b44758bca11d211ac097046917de2f085f68c57180431542e18c0e0b82261c605098512fe30284be88a7181422942e78c0e0b9a172c60705c90b8e30382e28bf717842fd44738bca11ca316c6010c5918c630086308467025c119453f8bc614fa29bc5e30a6d14e62f1853882fb01b40be474d8ee61d3237dc7730df51a063b986808e871dcc3a1475d8f061e0235cc7830d711a3e3c1868e8d331dac34c473b8ef6463a31cc77b0c711c063bd875c8dcb1dec38046e38dca1b8a366c6e50d991af637286bc8d571b9435546958dca1a52342c6e50d091ce639d87388e4b1cec39247158e761c52385c73b0e151bfe39d86fe8d271cec34947578eca1d5a3a7c7650e9d1c263b287088dfb1d9437e47458eca1d122e4c78f0b911d463c787508db31b643b147318db21cc238dc6d90e351bb636c86ec8e5f1cbc3b0472b8ebe1caa38cc75f0e3118f63be863c8dd31df437446978efa1a5a309c78b0c251e163c486128f031e0430947678f0e184a321c7850c2517263b385c8802b190c00a463d8c7a005231cc63900290c4616e818d050a0c42275c06709d52cae07e8b2980ca43a2593c0eb0096437a587c06b17812c2e0cd8bee94c3027c8384a59813e41ca52bc05920c5294604f906687df02841f740b7813602da059c09b01650fc605083f087eb02841fa458d8c16163210bc06f042d092e04f824a8487027c1214245813e0912123c09f048d292604f8ffa8493027c12442f78c1a0bda319c6090c6518de3048636890317ac24043b980e20ee2044c06b0111023e035808e8163026c05840af813602ba05ac09b016915262f48548890f17ac24344838bd6120a23fc5eb08fd12162f584848b1f182c2c745938c16164a2c5c60b0b15022e035808a85f7183417d42f58c1a0bd251cc09d1fd905de04e817682f702740bd4995800644024b3c0f3221125960018b6a92c7000c5b4494980062d9a4a2c00316c5250e0018b5e927f000c5ad493d80062d4a493c003169d24860018b4c923b000c5a4491980062ce247ec003166923e60018b408d5b1ab411848f399e205fc66f48779b8e20de0bf8e268b230bec2c848318a5e00ca3efc1571f011f3e0748b7c8f7703b404d80af03721bcc396c30104dd1646076809b05ba02c405781bb03721374180861f0b9a16444e146f782ae3d92379c0ed013602c405781bb0ddf09b47fa46d784a23752369cdb902fe382a351c6a31e091abe11886af0efa1b0414e833b03711b46128824f1b7d1ad67b286a3809601b4379465b81d6196a34fc69f1bb61a8c7a1804f20563eca351c27d012a073412882310d5e1df436080e704320a7a34fc06b009623f47d9468b80ce071c10c919c8d0f073404b806704fe172c6d6825104621ac43b5869f21660864343804f1d71172e0c881cd012e019c13f82dd0b95021e0358ebd1b8e05fc7778e2701e201340ad80868cf319c433c804b1dea40ac7c046798cf21a2a34dc04b01d601ac87b468b9d4e012c343c06b11fa3b2a33cc1cd012e09fc16e82350d621dac33c804b01d601ac87b867b1d0e1b54734467b831a019c8a346718ce23af233ac065219119c602580eb00d643dc73d80fd00ca06347aa82dd01d609fc864864c8cd303f40c5866581d2019c8678b7c8c9b025c04d82350466072412690c31e491896326818d01d2018c16e809704fe451c33a867b0cf21dec3af876b0c9e189435986d304660a5c872462580c6025c885872f0d6a189411a466380a60472326c1471eed172e07e823521f61ac2277d0a10977051c7c744b58e5e1b5a1f9c61d06910f867ca821d1abd05f6026817c854731a42ea82a2817f02fc1f081a318d2428a1f0d0b7017d0f6e0018b56854742dc0d18492817f02fc8b683e107b632041ed80bf0546000c5ac80f100de0584043804d009645a45d343db854602fc03785d7096a0f6c1f9903305890fce078816122a50f6e15184b501e20f6c05f916d07e60634875806f0c2e0cec1a48161010e013402582bb21ca1b5c397868b09762eb40bf8b8c89771824806818d165612e45939014896b0a8c05f916d000618245b5900d0b950f6e15180bf22da01bc62a8003169e03c40b083db010d0f9e0cc80e087b701340258b9f02fe2dfa151c0bf0bfe0f9c079806f2045082e0eb81fe825b0ecc24a40c3818619a43af872b09d902fe05f812d07c22f6c001829b168104b65e880bf8c1202fc64b812d201a310464e84b904163202117c051200d082e635800316b2199c6138219053631ac613861718ae09bc12788f2825b02fc601412b80d6013c04540bf8c1208bc80680be818312ec25a864c817f08bc00180bf16c63314660862901820a6c64440c180062d8c0608667191102fe05f822f000604b41ed812b04162da4646829b81e201ac04f860b0c1a05843338687010d082e2128837031a) (q (ReplayFast.packedGroup 6 0x321c37946d78d663cf434dc0e904f6093c43b465b8336196a0adc087039a09ec0ad869b0f1e2d340738cdf1baa073413d86670da21b5a5a6c1cd04f62d6c0a080f1169a013c86f469b82b62d7c34d8d1e96bf056c01a869b1abe1a8e076819b0282196e1a281b882b700d435180e702b636e466f80e7161637520adc6a30172021c0ad8d1f0cb61ab64b38ee48cb7073413d824f04621ac4782903f164e057c0ac8e0b0d5a39a20adc0e3010e056c5af80550cb62d9e12680ae8cb700d4043815b16be02e407181cd04f608c4358903f0cb6357a5b1d019037d196e5b0894503360d1435a8cf101f6196c5ab901903812d7e0e6827b1a66093c36b465b82ae4514681415b806a066c071804b0cb6412c0ad80b1088a06ea32dc65b010e073413d82310d6240fc05c8b2702aa05847218e870d5b03ec8a246a3810e073413d80350d461ab43c7c78f1b711ab60e6827b0d5a2d6e66f878f84a21b5e11886b122a2081a356c5cb169a199c35681551baa09440e6827b0f1d1ab633380f10336073404b81b906761b5c3564b4d839a1b445a7478f84621ac481f8b4c8d47021c01a86a30f1e347c593815f1e091e3e0e68097033603b481c824d0d5a0cec0dc815b02ba357a351c087039a1a8c68f865b169d1b560e6827b049e1e3a351c0870daa1a8a5acc35d07960e7a5abc05501da09b405746a381da2d4c126824f0d4634ca5a9c1cd169f09ec3c746d58cb61b52594d03d0a792c3e27590b916551b5604381cd04f608c4358903f0daa012c72180fb161e2ca47434b4d9c863a1c07d8b28810f021c7774b498a8e0e7a5a2c71d09792d0620c861e967b1d9452b811d0a862ce608285de966b09ec04b829d0d5a1b0c002865300f52cc620b80b2965f0d741cf4b2d80a6198a43bc1c9007620de11891a700f519d633a8230810f00d40438dc71eca21dc0ae883690ef0d140cd80f503711f7e07a81ba8f7709ec0e4878fa20a08c2377c6130dc60cfa35fc4dd037d1a2e1b183610bbd021e01a8c49188e021c69f868b043e3c947b2834500aa03b40cd80af01621bbc0df468b9eca021c69f80e9006a066c6248c470d16389c35ac15d0d691a2e35981570d1639ea359c34501da066c0dc469f89ee18ca345c03901f6062c0a1864d80f60c4632790ef2289021e36a8f64806b021c01a83111d8e3df46e88efd1f3a07340bf8e3d050a0b7411a86b122a2081c2e583e11aaa057410d8f3500b2295c8bc45cb81e213be0ad804d21bd0c4627783111de916463c287390a0d0c462778ea7010e073413e80350b221ac48a88207043a0864359918309de347c7828f0b06220cec3698ee502be01343b282d50ade02322c8c2310b2209446d644ef810e172c2778219043a3cac7c086671a9513be04385cb1d8200d46e584ef0c9a3e02343c0f508b11936343864d01ce438435f827d206d1a1e13e8207038e1936795817f0c9a38ca277cf85031a0b2473f80fd0d0e352c10e80e704fa063407e868709de352a099c6a1208e04ca343c27d0cce1a2c79545cb810e09f401a81cd0b961a1c6d6825104621ac48a882070432087475c8ecb0cce343a343c1cd04fa164435886b322a2460c1038219043a1a1c6b48f43009e2c3a343c21d04320c4419d90331a660f84479864d81fe40d22e5c087039a09f401a82c90b963b3c6d68e5d04a21a1c1188d0f0d620874312d15109d5172e0e6827d0b221ac481f9151040e08742e5869f1ad1172e10e8219031a172c3268d028b97199c2e58e708b2308d411882dd04a2376a01ac0870c4a00d42c88efc8f1703fc338c153023916466aa8f7d039a3e741428ec705ba08d43589151040e086c79a80551f2a02fc338819902ae0ad42c84671831a3df416e8285039a08d4358903f0c9a3a0a01ac625010e19c47608d4b006a3bd2331c0ef015d00d6074821d04fa198c3ef827d043a03a4331819918b602fc01a81c71e561bde02a86f2806b316c0cc86b51c66087413e8207045a195c01a81491f1d1ad602987ba806b03a410e8c5b00f600d43dd46639f0a063473f90a10282050c719866305560b2a338c0870c4a19c478586b5043a347a35ac1cd04fa13ac34e9129046a0b747534671839a09f43388d69043a13ac34e822d2252195c118824d207239143e781491fa119c605f867103321ad410c821d1a660f845b0805502ae1eea35ac0ed039a09f4275869d225208d411882dd049a093c75c86a380aa02ba338c1cd04fa19c410e8d0f1a060b740c680fd046a1ac433cd03f026519c60e6827d09d61a741169129046a08c416e824d1a1e397481c80e90322442c0a18df48c4b189477e86250d46021c33c8e8b1f0a3b3c338821912ce3d0a338c4eb0d42411c34d8b2a8c4b012c8158b0f0591021e75e8f6d1eaa3d6c16e8285031a18946e3887704a2039c11986b1225240fc3608eef1eca021c69f864d1cf603fc81a8f25043e0a7a326c0fd026518967b68f551eb619c469f8eef1d7a189473d86f71d7a189473d8199031a0b7407682850372193419d825384a61aca338cf6d1eb61ad4338478988564632356c27b0d590fa604983e88f0f019c609478380ce44ba317c6010c5d1e0603890428c7701a431d477d86ca41123bdc097227913ce21584f28ee701c484b476b8c023fc23b2c05920b51d8e0498c008ec30a0c896475f8006) (ReplayFast.packedGroup 6 0x85a31cc067038e18e2638c42506b2153c1d64c6f8a9e0eaa635c09908461cea634c1a105e62662632c5f10c59318e0ce80e098c3076412142df8c0e0b7c3b44c5d809e02223c6c78d0ed9316e7fb85f6989f01b46274c598a3a14f262bcc4101c202748294b5b96b60e9262ace350afa3962629cd99028e3602628c14302923a12627c071092d313613e82811c55312625c83e2988f01640914c458e721e12621c57d0b59310604f829101c130de2c6906098670d5c31e865098631b7419f4c2f80ca432a614c251039a44e2613c05d1843151c0ff4c1d80ba00ca60dc0df019a085c00e808a980710cc6014c1785e62962609c581060a089c17a4c1186320a9c17a4c0d836a0d42605c51b0a71302626d861e980f136c23f412782022662090c12700360482601c36507710e863a1875487330e6400f83a098031c543c24bfb89ce131c2844b9f8b2a2e7a5fbc70f0e8214dc2e1847297e70c2c1724bef872212125f4c13b09312f9e1c68be188be120a5eec7670eae16125edc45f09012f661c8854897a704ec1624bd1847a0be25e7c5230b152f3618282f697931a4c3c24bc78276124a5e1d06d0be92f0627384c0977f1c543bb85f4977b17b42fa4bbb85220ce25dcc76f0be92ed639a87370e1e1dc423a85bb0be92ece293852500652ec617f861e96ff13245bf4bada2ce0cfa5d5c7570ecd2e9e182833e974308f42c64b9f8132025c5c14b95a2be17d25c9c4d3171b0254049818297171c843b885f4971310c45c3c45701c12e0e28e858496ff11742614b7d813603b40704b7b803607e25bcc05701612dae02c81fe8d3b03d434e4b69874e08ac03f4b63833a03d41fb4b618a52162a5afc0e707fa010c1f44b5b845601f25abcb531f520f0c7d04b53877e0f047d24b4f89ba05dc00d80b0969b012c0584b3d804205da59ac19f21692cc60c891448d5f03a410e8283039a1aba3ddc24f0f7520c62988830961f14cc2ef4b0b81b606e2479c2b506cf0da41b385de90ef1cac2784837885e0ee23c7c3d7011d1e2e22f847e8cdf071c886866f040d1d8603681a501c11bde28981c08da713dc31b46d180b21e2a35ac4c70c850f9e03683e68cf71ac481f867a8d5b037c22c469d8a2606fa34dc2a720a50c7618e80e08cd314a42c9464d88be4242043c355074900d601a8f95006a021c7c042bf857e177a1f0c5230b25021e01a83e11d9502067f3842b1fc900d601a8081010e3d6c77e8ec71ba22c2c6aa80e5006e05fc71e82b91d06062c334864d028e3eba334c15d18e631d410d8f3500b22cf2333c303203112ee079902481f7137c2404087810e020401a80fb1d8236b475381cd04a2039c5858d0f043a2d3a07dc087010200d41f08dcb1dea2c2c6a580fb0976199a07dcb0b1a96087407380fb0ccf0ae473f40fb806e01ec32790ef1655020601a8667128a03ec7ad8d5501023bf2332c03103fd193607e864c862340ec0ff40819d8e31cc0cd80ed068a1a6c3328e831c7a050c01c8081043619a479a4081831603f434e831101011a7635680570d391ab607680b1082e1a767d783c31f45056e217845881f7199c4a2803502b63d5462d8d4b01f638cc77a866583361ad207dcef51d8203ec34d8e7f0316050c332469b868a03b40cd909482b7199c04380ef02b6086410e8d3300aa196c02a8b61128a02bc136861e8cb703bc20c80b082b703bc0ad865a8403080433ac0310739056e0a080870cce056c6878ea70d36057475c86f700aa2d9a32dc03502b6196c7534667809603ac8124087810e3af21f0c087006a056c10c821d0cea0f846068c0b1a3e3b94782804f0da6057c59e43e1843a073413d869d0b960f8433382b90462340c3588679831603f433c469d8d3a37540bf8e428d3b2c2c479466784a21b443338cde8ceb087410c86750d5a347a33ac6750d391ace0a081b88d3b08641f089671e7919d61a2821d04321acc0b08d3301da066c4a28b610cd32d5c5b1415b810e07340ad80e90cea19a434e8db88dab1364377466981ea19a234ec251169d19a633a815b01d2021c0e6827b006a19a434e814102ba3754357c251006e20da34ec19b039a1abc34e8dd5057236840a38de28d3b07340cd86af1baa0ae45878da08cd319d40ad80870daa050434e814102ae1bdc1288d970cd2368237bc1cd04f61d84118854b0d62194c43b46d5806a066c33a815b010e07343578d9709d608b432b87cf1baa050c15c8da08d5f03a413d809704a21aba34ec1cd04f6375472182510f9e469c118467582b603a4043869d0cea1b547058b53049a2cb236ac1491e3919d634e815b010e00d4782869b1dca0154074827b057239a40c580fd0cea093407782b91cd202cc07e818b082e3c4401e864c8ceb073433a46a389be187a34ec15b010e00d434e86a30282066c0748003190e1b5437b8f3c8de740ec10046d786ba0ee234ec19b01d21b5c3798b570d3a1e3c81c824d166a0cec0768003190e2d8a3c7c6d70d3a1bcc02a80ed039a09ec7218b4d0f9d1a76379805501da073413d815d16b61a7411691290cae08c43c7824d16612d6e07681cd04f644942a58877169b193c8ac8b67046121de07487cf01061e3c72a83c120263942379c69b1e7a1a6c0ae81571c3219a473846d783361acc37986d68f1f03a43e7807b007a392a379c0550006))))) (q (q (q (ReplayFast.packedGroup 6 0x2c270ac45f180d33d6225850c99bf009400b85eb0bd20e7a626c025002e105423e839a90ff461c49347eb8992337a3e5c3bf00de3dcc3e58b528d5f137c3c5450d8a1a20420e8c07103a2394c35780710a263822357c50d03a201ac0388cef00de38943e58e3a83a307441e083bf077621fc3f5806b12321aba3e5c21d0f9521fe0e883c11cae144c70641d180d633d40e88c4d0f7d0746286806b19ea074443f806d00d6144c0b2487f80d601bc673807100da33dc2a7887f1bd737b42ae41d183a231343d584ad11013136035851319c907460358cf2839f07440e785c88a1b01ac2828c4d1bd614346794e0f8dea4474823912100124512286c5050a1937ae28287bf1bd5382e28e85950a71143662687bf1bd601ac28687370ee21a040a68e0b1ac205746904e0b9fd61eca6f6c5d90929313662683c1203a37b2700c51b0a6d37fe14490a09bfb151c5b54ded8f7e207a626c7bf189a37ae253881e989b1efc038806f1eea3ea410e8c4c98ab137c5ed4c4da03a1f523f5c025002e17ac2f4839f17511abe06c80c708b20fe4037801700461abc7118e4f1c7203a410e87eb18aa392c206840f0c3e39446c982ff204e313412c81f91c2931560378e230a9e0a2c214806d1bda0364063845907f2035c06a80610042008c04c83590b5615d42be8e2f048a0934856818b02ee37ca3f5c06f1c46393c2a7828b08520fe406b80230fd6392c1ac85ab0aea15f41258e2e8fd701bc7118e39043a03a4727828b07f2035c011840d081e187c6c98deb048638bc12891250cc21d8a357c3f90816105c20a861f1bfa1fac72a8dfd01ae008c6f582431bfe3d6c0a08e3f1b3231543578e349bd70354063824d060206fc7008c4d81d2087413e829f0d8219743b18d848fd70354063806f00da01840108e1f1bd6389c6c480e9189a108401b87eb049a0c041f48999037e062c74d47eb80de38ac71380d70046090c2c78e1d04a215f43f54dfd81aa031c03782ff05fa06fc6fe8dff9c1e382c2a7828b0852035c01183590b5615d42be82451bfd40762fd8f559eaa1dda5a4c025002e2d225b3cb67053d3c2e2a38f0aa02b3a940bf8db6a00f01c40368e67028638225f7c45f09be2fba7fec5ed0c55191632283ac9ff70c2c8434ff18042005c08e4fed86b20f8a7ddc18b21992cf606a8b3c9f673394669ccd302fe341a7d2c013000a2da26d5c59d1b553df609181bb1ef93e8e32790d307493e867d08f27043e3d727d0c21b1f3b087479b4f9580e201bc0358d3d1f0b3c8c10f8f5899f701c403684948f7f408416887be907f086410d8d568f7f1e742b5908501aa031c0e0806b002e008c0ff8cfb107e3b9c690821b0f7d20fe7c08571107d33ee00b80211f2a3e1467d4f9580de3bc27c2cf81024533ee037806d00d63e1467d81491bd53e16037806b028e05146734f8180e201b4421c45f092920fe41f84a3093e210a41fc861095220fa7bec06d1eda01ac68c4f6d9c06050c7324133826608327adc0d5018e06ea7aac739211d3d0e19e8f3d8dc61e5a79ac2fd06993cbe0388f029e57087410d8f2e9e4b004c1d64f0b802e008c0ff4efd86ce402231dc63b04113bd61538eef85fe0bda772c355077a0e92767c1c71d970a2c1044ec7809603ac0444ec1803e0094015803108c6120a2d5c3e50b561cbc3834ebd897205d275cc065032644ea758c46506da177a753c01d02391b66141820c8d6f03ac045429980d2153c04c857d039a0a6410486a58db21a9214cc29904621adc36cc6d90b550a6614c8d0f9a1e16aa74ec39700b21522745cbad0bf53a1e29485bd0b762d842c683d9044e12f436582e09d071d9c3ab857e9cff1d5c3914c1185fa304273dc8af022a280a738c025002e1144734c44b073939763b787410a6d394630682fd0c3d391622f85de9beb166c6fa4e43809a023271ec3771c33147429b4df586ea14da6f1c19b188111b62e1846d0a79100e201870b0e8d37762918ddb846e1632384c59f014a1d9c38484089bab131c27384bc9ba316740f7829704c9371e02b80b68cd3028404f86689b7f3eec6b183bf1f8136e669c8f61077e3d8a6d9cf531eca15f47b54daf81ca00dc1f44dad89c6142a6d5c1ef0a7d36a638a847290af167c42b4da18eba35a63b785fa9aab0c1431a47ed8bc245823f4c0a1013e166c2cb87e907c21fb26a5c09b0032027c01481ff04e934fe180885a9a67136c5ed4d0f8e5e44ea681c5e90c3d32ce04f8cb31a0605fc6ff4d038136027c6d74ccd8136027c04e8171014a33346d5824f1b51215e050809f0b32167442b4cdf88ba11d2404c79f022a2022667c3dd0b09333604d809f013a369c75882511d65332625f8cc589c618ca660c03700f532fe27184be99770b4c8104cb98ece1d1429b4cb3813e027474e4cb18eae1602656c5210bbd32a600c802903fd2eae5d5858090b7026c04f827290af216c1f08856994b181c3ae4ca38142027c2c74c9f8136027464ecc971d41326e723817f1bb9325e702817f1b65325627b85169927139c25f4c91806e01f432f8762991b0c041a84c89980211ca643c17f1b7524d62cd9160925f0a3c0ef82168167015c0594925926a24bc1ba8924990304ec22f847f0926125421b901098ff10dc3c04c7d8efe1b1c1704c7983ca079c2ef4c758e3e1cd42844c7383ae) (ReplayFast.packedGroup 6 0x10841ac818b228a19dc33f863d0df20eb42f881cf1de1029e16983c1077e3f648028d0d014d16be6148002814f0b4c0e88039078201bc7bc8de51fca3ec404983590f9e193c31c8f0b1ea1000e16985af038607440a180a7022601b403587bf0f6605943d583bb07820efc3e3800301b2031c22c861f059a1afa3d5c0d5018e1f222d7c3bb05a6070c1e083bf0f8e07440a18003014e044c06c80d5018e01b403584590b5e1eac3e58165082a187c3e4c347037d19be269850e8b5f07440e1814305a60efc1e080f900de1f245a98f731fb61f3c13e84290a9e193c87787010cde2cc469185ae8f930b4c0e183c10bf61ddc39c83bb01b2031c22c81d1022610545ed806f16923e843e487b1899e143a286c3bb004a005c3d88f810735070e0e881c305a6044c2868c290776036406384590f6331543df886109361284440450d828a044c036806b02ca14346868b3d00d6334a286c3bd022601bc0358be11a761e9c25087b30aca38943d841c380d634840538c2903860b347ad41c3818e30a40e142ef8bba0b2a176c0d5018e06e2053c1d100d6029c1768143028a3582176c2d300da01ac67e83c11d11029e035850d05a6029c3e68d60814f0744035806d0a1a33f407c8b5507b60b4c6868cdb007e21a41fc840b082a357c2108359014e19dc5988b5d1ab2062c68582ed0c3d029e037806b1a72035c030802306b6197417783e51a8a15d4122824d014e039c6a74b5d8a1a01ac0e8806d10be33f2434c1d102260eec06c80c7004a005c635450d90d201ac0e8811300da1432434c2d307823c1a42fc0f9228919be0c9914485a7074403682d316ba01ac089850d82d230a47ad42d385a60744036850d182e31440388d0d1b9e0394038806f1eb23c2c0bf885f1e663b14434866e982f14345ae81d105a6343464083bb022603640638025002e305c635c4591a660e6a60bcc171e16217a60bc40b07f203e40a180e9007201c406a807b0c9e1944877865d1e16371413e8b31182e376463583450d39305e0388023014e05fc67a824d04a2340475b8c171e5131ae03880611bc2377c0c98c6a990303a401c8071077601bc0368017004639e4749821d029201ec32886570cba1b146868d9f1b6e0fe4053824d04b232047374db780da01c40378e7904fa009400b839d0a8e0a7c12c8e6e9a1b031c00b841701613406038806d1cde3d0407c8b308a1b2d74169850d03a130a62898c4e8a1b01c42868c29068a0d1c038806b12860354063806f00da40640dd814116ae03a468083c31d1e3dc46348fca9a0303a4038806f00da3a4c7ba8fcf18d3087413e8e1e985301c4035894300de01b45ab850d18d23a4c7ba814301f21f3c32790ef16623f3c81390190a260bb47f08c291da931a6038806f00da05241e18e8f1ee203e43e7864f21de409c038806d1d1e2cc47e5806b1286406428982ed1fae3b4c614c18f22892d9e0c88dfe8d7f035406386be96bb01c477d81d100e201b473380f900de3bb408982d3200e035401087cf04fa193c8ac90ef16623c245ae8db7202a31a44cc8ef305ae30a25aec1d105a601c4089900700de3bb43e786570d8a09f410e80e9018e005c5b3486980e2008413e828905063e6c6348f7a90bf389c0388f95062f086c79942d380d601c40e882d31ab90bbe04b81cd0c790b4e038806b1aee01ac038806d1a020eec06a80c7004a005c0a2885f08d2126c23884a11ada0e6c6fe82ef09ba06fc0dd82d311010bbe035807116ba250c30f806b00e201b468080f900de34f406a80211b92451433b867d225212d411688691a1a266417682d705de359c6a48289062e073411a820d0b4235e2434c06b00e2009400b839b02fe105c66e485f80d601c406a802110be05dc686485f80d601c4089886919ba2d744a180c7002e02c4057841918aa217c0b88bb1105137f603580711a3921a60358071167a05fc686486190c2129c43442ed81aa00841764dc980d601c40368d0101aa00840c8818b1ace3434176c2ed1331356e2ec84849a37137c2434cf584b2029a66fc4ed0e6219fa640c54703f9081e0e38206989b192c2fd47d18f9a35741e18fb68f9b0f041de8d5a83a307443dcc4e3189d1b0630f83470a2d143665a83c3194107460e8850d0d821ee41e083bf0fa21f347894787839a1e1a3e6c1d10a1a1b043dc83c10fa23bfc0e8850d0d821ee41e087d100de1f3477847d18a26346c7e347cd8d821ee410e8cf507820eec0128017073a157c3e6854f1e3d1f1e66f8ca68f870a0c89247b98d8201c43dc850d03a231342898f168f7314340e886c1189a144c79786c1078614340e88c4d0a2614441dd8025002e112c71587b90f8639c41cd855f0ad6320416a47c38a2601c478747b980e23c3c225800301ae01c40118cdf1bfa39c470e8e51209e389c2a082430f861ee43e3858d014a1f441148dc89c5701c477d4dc59c4e03a4038806f1e46371401d82590ec6197c03d4e27843a3e52626c3bb00e23f847df83c31fae313468d85169c3f06448504d238f1a431a68dc15d1fe11b062868c4f19ea144c037806b1a2a387c289807100d6346c6918d1c8d2f1a5c3604d238776005c012839d0a26157c40c806b0a9e348a712c54f1ae5346e2898d1a9c470ef46a94d1b80d6346c0358071077a347270fc51300d6348270ec0c7002e)) (q (ReplayFast.packedGroup 6 0x1b8c86246818dbe1a040a650638ad6257a82dc56b146932262f28c888d0b1c5c342814c93ab27544ed50559d06190c3a190550ace17947918c2920b607bc481505b92be15c44a75055a0aa416c2d08a2d0ae230a44f3505b945e2cf448a5055a1fe2582224c5950892112c51085a1143511262f284d70c861dc424e8449204b135c2f29024a0973d6c4fb4ae389ae2b8a822c6030fd937262f08dc8880f0de42cb85e50f0a190c680870b0e86101c12a8880a0871d9c3ab9038930316544c040618062007c03050398a3e16842bf50378b32165c4a8503586f21afa817c3790a3a180c2f2902b8c861d0c35f50278e86159c61489dca04b127467e44058f0a1c2c2024ae389b227ba4d1c2fd054e0c6417b4983934616742cd89829347268c2cf8ae2930316642cb898084c71aec13150238bca257451289f90b3e0de4803c0a50f0a1c2c203406186da0d7c0304fe18a9215b41cd4acb89ae134c26c8aca9fb701540584fd789b22b427dfc5951b913ede2cb859513e93e962de85f69f4301545ea49d58b4227527cdc69505fe0be40b78183014609ca7cac5970b2a2b927c2c5a11d053d6e2f785f6926b18042f689348cc3166c3304c01980211e27acc36508660fc234dc1770d353d062ca875c9e5f05bc2604f2985ea06840bb4f238c0614742ca8f0ba07a14e22c3c58705fe103c1394e838c0614742ca8e82976318345d84ed58c12177a769c64d0ae537e626f845f1bf133fe26f8cfe838718040e14ecf8b7641ea765cbc30a111d563aa87431c313af6080811c9c7717842f18a269bf3102c23f4cff872211fa67ac0f30115336e017801f024511268458a2e81b311240704025804a036264dc46500652e0e2ca8b8296bb04ec24b4723a2d617d206cc0d9123d16c619786368b0f38ec39185868b0b2d742d885b30b0a2f7673f84c296bb1dfc5ee871d16b924660b88ecc8e4717a46ac906107f209342b68ebd0196036c06f8279052205e448f802f003e0db41af8125011615241348267081a187c47c891912c6446c49e88fd22864624320803f07d1161e6ac822707b233fc2f28cf50c66326c68089bf141e28a40b88b7f0e461c9c3ab86cd05ca0b9c182830b0b8a0a944e9858705860b2c31482cd166a048473d8df89937270c5098ecb02e21c9c34a86cd19b60b9464d830506020d241668181022a22ca67ac5e5190e1dfc38e8ecb1a0233d44df8171141d3b2e4e18a1302e22dfa75ec24b00623ade21e891e9bc337843c9419f833e3a6e08381769d2318046e44e8f8ee217ea73ccbc9030d38ee21e8e3a9ce311746ea4e6f80660abc72ec4670bbd0e862ca851d074230a2729c5d9027a0442727c13d08ce0442725c05d03fd38ee17f860d1c7608e448f801f03fe0bfc20782769c8b139c6914e3d8682459c2fb4e3b8bd2029a399c71d0e6517e608a85f89c73007c0ff4e2f8bce187a715c05904ed389e83685fa9c4b41b428743a1874216123c6c78d0be9387e28f85a10b0d38760ec85489bfb07dc2a44de18ee2431a6ecc5e10bca28226e7c19701c137263ae876f218d37161e6849697bb180c5ee4db78ede2ef267ac6130ece1b343ab8cf49b3f126c24e8ab89003000c4004d5f8bc634026acc1df051e092a6a2c197037d3436814862c99ff280c5038c870bc633fa680c60319ff165428e8bdc99fb18042f68b9499eb16142e2851d05ce26fa66dc9c317e628ca64dc9d70b2a274a643c6070c06270a640c49b093a27aa637c6010c0628ca635c49d093e22d22d5c4250b550a6613d82988e1313643844c5989563a2a440c595110131460208cf4988b063c75e4c298b2a38f25f5c5eb1c892f962148c6e9783131c5e0477b850a1dea279c19509e51dae2f0876a97c7131c8174bd7834605da5eac0ef01611a760ce869c8ec703943b14b5b812a182c04c8be520c22f8c04b8bd722da2f545f585d316b51fa62cf87e88d6f012c35b4c17834628e232dc0530cb529261478a489097159c425463b8a9e18ea5aec5c309852d6e2a7855d103521e6300860510f12d4e3b885f6969b0a9c1614b49864a18d259ec1ef0b3a302a598c1ef0b3a088c60586a78e821a9a003c02d003607fa000c007000200345ad4a6181d218ea491c5dd058d0ea61aa83a8919f03bc05a463b9f4a18ea36cc1cd0db1232e02c812491030de462c486999363b42430cc871d511f3e26d84808f9b1f2c26484d511951f2e26688ce8f930de41bb892281d703ac5a6411f809a03fc0a8811e824f068c09347c7899a42223dcc5df0d161ed629680328f67077c53043179f0a087418b47ab8a5e0fb42c547a9803e04723ccc23d04dd1da682781b88d7f166c29b46618bde146c72e85f68a1b166c7fc42d38a3617dc3b787410ed2183c29b41d18a9e3b2a001c0d9018e01bc03683bb03a20b4c001850d078200e41df8e7d1d2234346d18e8501ca087435f845907f23a642a78f0b1ce633d43308ece8d7f01b400182d303a214341e087b91d2e144c735450d80da01ac0898d05077a33fc2868c4f00da01ac2898cf88c73137c24245af8992117423941cf822634ca0e1cc450a1d029e206861e80c307e42a44003800607440e1814305a60efc01c83c101f2044c037806d00d601842d781650f321ee40538d3309ee1e9c3da87a90bca117430084c908e61c3438e84bd097e) (q (ReplayFast.packedGroup 6 0xad424a4d4f938a08a45184a9385522a4a686c06f01ae45fa58dc977133e126c4c74ac7958e353a549c2ab00651f1621884588007000c3e248bf917e22ec2558a92917f129424e88be95630b541ed4a7d89a2143a471cab111c6448c57b4a7b94fa168453d4b17861641ec81482e493ab27544eb4ac7843e086469c4ab388ce0aac2ef4a75958e2acc53a4b0d82762f1c24b8465077118c63188c65161a139c58b4a7f82760b2253cc4910bba0b0a536c30b1a1a0b92534ca6914e229e424d8a7e94d329a4250849d14d92b1e5638b0909362c6a559c4a1093a2aca8c2c30b05c1353e7ab8f2b1a9d000603480008247016c0914b3982062ce28c1c0cd01ba07028c0c19b067145fe03680d506720b228bdc4f922f304fc24c5173861623fa8b7c5f7218e43da81ccde11ff90c7618d831c95b7237c2518aa892d72b6c81c489792d61284252889692d725ac2568898a2d745ac25084a5118545ae54c84ad11a945a61bb909aa2c314746fa4c578886115c62b515d865e18d28acc32f0da5453e1bc914ea21b44343bf5131a26209928abcf3d0c592bc657884c909962b4a578caf109aa2b628a9cb3d226237428a7c377151939fe1ba8daa889b0de41bb8a868877113421d80e08aff15fc73f84c09fe7180c2658ff28f6b177c295c52b0f6945361c1848484030174100514b8b8e12fa203c76f0eda1c7c7f78407097d409e28e8595204d1e362f6878ca28f017437951438d721b724d6c59d0b2a26b227fc4ff0c6526362ce859513192d165a2873ea283044c5ed50cb854e432c5a650bda26a42f4318513d852e098289bc5bb08a544d628e8580a2670b44810509b8c06426a898c6bd0e9144be0f7888e9963126c1bb85ae88731d9c28e8cb081b310e406c512da21643f2852c37713b91bfe3a386ff078d260e24d90a4930326044c14f238bc63c8a440c6030bca40f444051278926125421b8502a24b014c091512389522a6a88cc0dd08b1445e25189e2a22b1b748624ed588ca3b5267ec5e119f9444e8338612a22310d40b9510f88ca177a886c71d097d442e39087110b5d442615b82f4a20b1d743c8862aa20318043018b24a1ff1d743c88630a1d71dd43a7855295a3138c31b497b92f6167c2cb898c92f72b442cc897aa06f40dc875895ca1fb117422950fb82760b2a87cc31916990e6e00e8031073532b62dd8c88992717a46564adf88ba324a4bfcadf0b2e16644bf4adf95be167c4ce4ab19562238a57cc49d0942129445f4ab1893e128c5584a7595f2129c54e4a6994d229d287bc5ef145d0cf614b833c990332044f58a1f09362822640d0f71902129c4ef50f793c612845004a69894e29a2471c8e3118a126c46b47a380061e8a157c2af05e943ce0b984350c6543c63028603142543ae2cf89f8a1d3117c76a42af855a0abc0194eb79d6e107218fc31f0c693fce3bf871d1fe5304e28f85a1182631927a1cf430c594396153832f05ed438e153832f05e941563029054a1bf0d7c1fa50dd88be1242012c0252111435e30085ed21ab166c3f650d189a6060285ac60d2169433e29685dea19b01e40a650cb8f660bd285cc5d9217143262f08da0a187134c2668a0ca17f17ac26f8e50a173084c2ae4b958bc22e527dfc5e10c063efa85bc5db05e942d61538bea9fef3fdc2fa50b380b60e72574c5ed0bde2ba26fcc4d3143d00966fc8024a16313642698ae095bb134c26c8adc9f0b134c26c89f2979b13644fa475580ba0164242458789ce1c843c98bc1080f421c0b78bcc804b101c50385870ad6161c2b284070eaa27fc266842d1406281401285e307b23e1450547558b0e15ac2c384070ea940e657984cb15a91d562b2863307b215c43aa4fb78bce183415385de8eab282c50189ef1f6e28144ef903906ea1d5270ece1d048942be2cc875ca15303740bb4aef899a134c577506f8bde4582797d06f1779340615382fa98b7165462d8e188b0f408c319840713fe280426383d91416139c68090a90b0e254c2cc8f2ea1530f644f785971e5f157c8548a049a03101c50089ff1416139c50485ed098e376430183d9140616543178d010f0a0c1411382a70e4a3cbc17d50a9a07242f483150a78b3a1d72852c3771b523862851c377185236a66d48746866318740bb9052804b0094050863706620ccc8b144078c66101a84dd03d1c3138762938e1ca12f126c1bb8472a04710b48114adb8992135456d50958e861b7a848c05d073d418e2d085f10c55415622e8c88a05f0de45fb502783de3fe2812c49d153d101e8129091080d408e2258172880f101c81284d70bca0f645098c6f146628944ae90230b3a1dfc38e8e7108962872812c4d70b0e4222224c115116d101e26b84072112161c22490950c0617941ec9054889316648319070880f180c26b85e507b242542ca84070c861d0c61484490d3640942b3844b13c51a6e2b389ec8893135c30185e508923a0a203c5950a6a180c26b85e507b205cc1fa80dd005e425c113869b05fe40bc741864312a2409c203509789ae357a84ac60309ae17941ec90890b0e42543bf871d2122283c5148e710896286284ad07121230184216891ea11310b40b9502389ae31bc81144078c0642242d089f7080e288a844c60313fa28a4203c4d5080d41ce28d85ef1ff141c62ca859912b141b624e8a1aa0cf) (ReplayFast.packedGroup 6 0x349e050809f0b25335e66b8d2704b2350a6adc4df0722356c5ec52358c06165c26c875ca46718248674a4b899a135c52552298c12187a529c4cd09a6294a901c52317410f8604f80a107c137f61cb8dfca2af149c0fa8bd89d370c2c8ab918a99f7134c3ae4bfd8bde22c232fc65f0ec52cee59d8a0897f3066c1624b3b86f227ea169cb3b05a6173c1e684949677179c59d922897e303e4097478f8f1e280a59dc2d31676173c289849285a704ec1694b3b85a6044c59d8bed827605925dbca27122607bc4af4b77921628640f789568ccb0174332839e967f480c03e4b3b85a62cec23885e90bd6173c5fe8c0502b201445ac849496770b4c2f485e70b9e2cec5fe8159092a0f4435b85730ab22fc45bb81eb0c3617ac5fc827704b208644784b3b96760b4a16dc5e9009e07fc0ec81fb0c360b6a59dc5e90b9e2ff45f6815903f6013c0ff81d9092a186c1e882db8d6e09ca169c61b0bce0b4c0a282db17fa2edc16a82b906990b6e20382da8f1f07bc4a9446f8bd62802203c0f10f1d0b6e1698149028a2cec5aa82db094a06642f382d50bd627fc74d89a3167e05c44dc42db822a33ea169c2d30bce22d2169c5e90ba2186c2f385eb115231ac45788ad08e211ac23784a10d3e229445b92310bda138c45585671162431c69182d30ede101c38f88a105b612fa918c5cf079a1242115c22b048548be11e8c10841309f410440ab815609da916c41716f147be28d8cb8a13706b427c851697bb165484d46478c8e2f742e791ef01c148ae2f392298bd632028f2c5e90bd62cba323c5cf033a191a67dc5e70bd628225eec5cf19f5000607480008b07011c8f2457f8afe0f742c185c317b915fe2cb83dd099615fa5fbc1ef1c152ee65fb8bb8857b177c15e855c8ceb007433a522780a602da90ad21517b546fe8df80328a03140431b5225886a2d826e6c1a31b991a5e30b826f10fd0a760c58cf883e303a413d81c90076093c10f829d0d2e07c2911c06301d209ec381522183ae2daa90fc45f243b04ec24a4ffd89ce3ff290dd19306be02fa338c45f17b619c423f521988be2f1a5a2c4c908ba14741bc86bf07ba2d127fbcc2909423fda90bcd3309b6485602d847ea42704ec0b4520d8a52163289bd20d1b61416612c80e720b118ee214863a8c57139c7f7871d226e18aa908c0f50a2d483e2f284d70eb936d6751817f1b6948360bf8e9e80f700ec03d4005843a0012905c02d02394826015839ca40f40ec5b5467181fe016c3384a5998f22962902c521202501ee10f807a91f30a8c47c52038caa1c642574037806e01f2900c01b005e0e72805c1a7201547fe026905ca3fb04ec0b551fb89ae045423c46858d0a11e28fcc633131310d41f7489b8bba124a44cc9891136127444c499f931e267c24f889c931312ac2528988a3ef10b42c551f583560c8c1a7513988ce125216cc4cd0eb9094e2f084d91d21074e16c81d304a644e289ac51d0e8a1d5c89a8538a3e70c041a64da18bc213646d044398bc610e2530c27d14c147c67ca858b15d72c7c2cd8aeaa3df2d8c2178490a1eb065c04e80f521e901261ab8049002942ee03190baa3db156480851eb8326217a8f4c4271dc90fde079806b03520fda123c09f051e0382121c42106b20e920f3c2470486079c2c551e7820e2f5a1a1c3430c3d47961aa83bd08e20dea8f1c0ef085a103c058801f07dd4786291858c95a30c1456851df81d201fa8eec5291741476e268875ca3b30f642c551d7899e12747655135a26a07ac113826ea16f2e8411e90b6a3ab0b2c2ee8494a26b165489a4e198c12340a577c4d715dd383e2ca8e188f330bfc3cc4c5181ce314252dc60114b529963008a648f130a343c442d38bc60b4a350c0651c1d0016350865500f600141044fbb812a3eea853c5e3214d30062f28c00a3a7132c321507982e212fa5d6cbad0bed13ee27d863288eb133422e811508ea41e43e351d186520c9c07051cf80a202328e6c58d149215728e5c09b014210728e4c13d1bd9471e09e91c5892a470e8c68492a38304f416351bf9526397282ac13b178e1a262ee82c48cf319e43444847899241523d6c30b13691e963d684a709561e923d6c7ad095a211a8dec5db058946ee1ae8a92a373065c4cc51b782e602fa7f0c5271fc146d688c8502a36728042d78a0ca217442c73851b183f2075c84651af845209827b6cf6d1a3102f649e80bd11f92996303860314c9296e302860714b546861c3846109093e0e2de907a9eff027404f90529e5b3e0c7cb82511bad374e05091a09b9b06a417b4dc19b823dfc6e982551e6d37066e0824f04b237326e0cdc104a23cb28d6c30b05c521fe49e80bf10fe24728d5c2c321f60b521f8c06107e144660649118a3530a5c11240bda13202f41288926a34f076412446ad81961ab28d2c1a113312dee0168b7aa3473ddc6bd821d1f5d46861af8032a33f0d7c8c3c42d07dd29361f78435092d29068c38a41094229328c3c49d230d46761fa852506be15227f0c01d00623f828cdce0d1cd6050c690519984de0d348cbc291049546566a7895e90ff182c849887ea32728dc05f436b86d60fba8c8c13b211a0b148c7c293042d463621b83b8a3170c2c19f51899526177a795cbcf04912b1e5638d2b1e563c828c3c4a7147945fe0d48496a247032c0648338a053)))) (q (q (ReplayFast.packedGroup 6 0x111c7ac421196e62dbc1088d950ab220dc1b4910f0566363a108c01119a208446ce8d8d001a363a108c00f1b3a10a41478d8d03c20044668854b0aae084418a8d970c8a364c01e8355077e08d45b44645a41a499a18acd9d1b16004466883d90afa164c11a892b077e364c6138d8704e2093c47d42358022334410f8d871b1e309c6c983a71b31003e0378d8d03c2004466880630016440c6cb8099001e365411a842106b2087c6c38d8f1b3a31cc15b82bb0502152c6c88d8103221912007c06f001610bc070802b0ab2003a11ac06f00160f6411a8d9b0862091c0708d8b1b3a15f42c787d2846b0044668925f084202646c681e1002233446ce8281046a0c5485d854b007631cc6c3422b807608ac03f46a180e2038401583b889e7078c10b44078116306c92742358326065493941d187863662085cd810322498a006c4291b320a040f083c1001a362c04b810b1b1249a431d410b9b320f0415b8d910576360462981910d41003614081e1001a24bc9348d8882130f34601883706d2162a06cc3c1078636548098d9280cf148c2a4400d878218ec4764005801a001489c4013988249d2007c42f04690016217801b079a001467a8cd0800b36340f0802f079a0ee42a5800d001e314c0099047000a2242009c00d1b0203dc629812e801b36746c6800d24da3622006d26903c2004c6cd842b001a101c03381071b0602540079121223a44ec11680d91b2a153c79281d081b3101c0838d83012a003c06c80df021604240178b7316de02441dd87808123024485d854b007a1e22009d06503c200342038067020e360c04a800f2242123c6ca925f0025101e06c81071b06003c05c818f031a366c6c28d91080e0a4c6ce8cd11b1a362410e848f1b2a497c31d4235879a0ee20fec0f51b0904ce1e6878081b303646c882b91b1d03660838d8324da362401080270016367406c80e301c210bc218842d1b2a366c6cb84b918e204cc27940d99b3a041c6c1818d24da36240338095001e07f4832870322421cac88e813501b2365457a8be51b260eec8e7926081b3041c6c1802f0042009c005848f1b3613cc25c8d97106e036480d41fd8a9636740838d83031a0c149368d8900ce042c084800f005e006c0168b7316de177c29485211bfe362c17d81cd05ba42e43bd8235049a15f46cb90650f0e07f46c387bd03de366c31b862914bd41960848107085610a46cd90651b2942e604a800f225245c421484251b2a41846cb4dff84963bbc122455b8ab6177a007c00f22fe36725b8c2a92172433a5b6c21d23bd0e9e1d38d8924d236321d3c03d06aa10a41de854b074e1be432c8d8d01d201f448dc2bb18a523b64978d88912315646c44289851200223c4d0111b25002e005800c87570564047400b801636440cd8d8480ef10ac6ce400f9b1209f46c6400b80ee003c0058d8924ba002c6c481891bfe03a46c6425798f2092a0f0c0e9001901ee074807a801b0044668400b8016004400641df8ab2085a006cd8119a2003c6c2819b1b2206746cd81971b06036c00682170a963674595867d0e5e1e22006cd85033636440cb8d83001a2db45b881e103ae077c6c38d8b05f60b7444881ad1236134c0c386950c26095c13888ec801b0044668800f001900462038d84801b036c668800d18e600446c3400d801a01de0058d80801b36742ac8d95085200346684011843e3632006cd951b3a152c0c481310cfe1be41d583ad00ee00340088c2f22ff0a349358d90a18306948bf420d8cfe1be41d541338e561bd2007cc53001706646c2400983220194004912121824544007820c801300240058132a4eb367421484251b2a365c9069060a4e736041608d9095f32be4804527187a2156460d83b8a4df025c1429120983b1a2c60e4407880e05846c7526d8576363a935c2b71b1d1e1e04b8786a4d3086410e8d8712ce3342009c54f085244748a883a700260742933c40b21bd49966c0848f1b35498e6c08c5321414986668925f8782366292ec21d1b192be600f84ba95eb153c1aa84290759238e27f80e091a3238c45fc8bf15f212b425388d08c6318b42f68630930f16742cd898694ef12942558af4927724ec1858916949f29dc1858a4e9ccb3c1c68c81471cc937a60a381491bd10be617f82f8933f22644cf525b8892236292cca93058904e609c8168a4af04fc2495255912a04544a95137a26e380a921d2431915494e0268124a4a317a4105524f803e0ee25cecc2b05a62e72926c67722521dea925c2d3191549262f3924899230394648524985aa320a923c05b024949160298124a4870b4c5d1524196ca0b4c59b523f85aa0b1291ec05723c9310e1438c428d4330bc350801107490be617c81a105e948ee28a8686a47306b428b5237834605e280ac471077a22ea669c14919a53fce2cd89689d0701440454acf89ae13645674cd98b2e3fca431c0cf018a34fc0df486190c23832427c4d709b2134c427844b10c5214e26f8391239520b630286071059214666c8853098e214266cc4cb09a221ba66bc38d0f1532ce06780c5037e32ca66ac2fd1efd1b4e19286d2999b178c7414409814a102243dc4d30ddd21761538f7e9073027c04e82a705f1095680a8e0884a3335c1288cd5049e3362128c25104aa34a23f9c83910f6217466687f29a87027c04e832f1a01) (ReplayFast.packedGroup 6 0x1c2450e84a7095236dc51843ab89c628cc2f683aa9bff24bc17a4dcd86ee24d608a868487571c2450e8a331bfe28ac49a8a310ae215ac4f48a2512223a9c1829133116601e4254908513ae0c2c4e182a71dba257417f82f51b9a24bc28182cb169a03348c183ab1a413b7659e909521893a9e5198dff126a28c42b8907b0f2a1ce44f48709143a44cc45984a9211d24d675389e90ada28942f08a2b0e1228745198edd093a281c32689f91f0a24d276ec709143a3d548454ea78e12287451984a71d4e281c2678f2e9d4f1c2450e84a71456422c3bb8739184e27e41dd85f3002615ca748c70909a628726ffc709143a159c2b289e91462134c2538f2e9b6f32ec45941e9842607a26cecf3d20f5366e26681712219366626a902e9b2f0ecc86e4d918bc23a426c5ce8b13ad1c2634f8d9714623644459845113d21c246c584a12432281a6cbc44b13f2136463784511b2e27a26c8cc6f089627e422889e909b236445188d978ad615945128a2b1b2b178c28d859b207a37d26c8c45113d212b46c5cd8b1b221c246ca8a071a66117c90b851720be124a6caca1308a227a41b98a330b5e1c3c6db4d9188a227a438484db09ba281c4fc8a1309420dcc2d787150eee18cc6ca4c098bd630225cbc60d05462e5c4e18171142536368b3918a9b1315b451247099426112c4fc845113d21c2450383731b22363451885af0e2a1ddc6c44d95977a28ca6c9c3350c691c262f5851109f234cc22f847f06e23634518844b13f2284c8788d910a2614442f080090e1225745d889c302e23aa26c8c45113d2112c4fc85111b1a28c42f084e30942281c27b84f91a66117c2f590f1142628cc004847f09960dc4384895d1762270c0b88b97124a413c18589d69b1b13d481085651b1a281c26d845f0f1640446c7c671092936362b58a25122215c44f48a1308ba13241bb9133116601e425184730e261bf41e34d8b889627e26c4cbbd09ee28ca6c3c301069136160ee854316d5360e80781649b03086482c46bb8a3e16842a94265814a136435d82649a2f178c2f28a9499ff137c23f44f396f6232a162c2c5058e0a4c2794cd18a3640d215ac45f17b611fc02d839d06c60d7c1ae849505720ad405f8bea99370c641538bd298eb04ec3248211152646c218ac305062931c628c858c98c712ac5de4c5383f645dc0ff4c499062164a613c4d10a0d306e085853320ea3a9a5f2c59522d1249684387910d921c7c8a582e283a310d40e847c98f9224944984b8780b6336c1cf4b0b81962c2a5b9c9e5125327741bc89de924b24943e4837312511f263e4892496df281408a88b096db03b405a40bb8de219441d280bb00f92da61e6815a95eb0fec2c84af38846312252fc063043a09f4855467b839a19ec3bd491f818a033c0df491b8c8616fc29b48ed820a326a448c4f5085e125a3e9c59b0b2e2c823e1cbc90f8d1ee60298bd48f5304040cb81768f1303b43c3c0530161100e2cb83750a3a100c6fa4783837a3c1a382c4c709ce31d425f470180621eac12446a5893a2e52322c6450d4a345c10d8ee88d4b087c10c8d148c8b3b7c689821d1db918ee027808c8a7344c429c4639835218d21b6c36d07e9189626f8e2e8873165421c45ad941e24244aa8b3d1421041e4d18c110632041c49782ca89f7182c30f43a7872618e21a9c5bf1ff10d2e304845f17b6487c23f811b02320ed454987b8862b089c17042c3941a078634f81e084c711941da8494846b187484d421180b2013c0b441fd8942301c57941e18bda285a0e8c35f123d042e01787a881b304544ff4091814210d4631408385fa0d2a03fcd7d1afe18a46b5407789f62e1a009c45f19fd00462cf9006801f167c05284d904c5003611e85928017176c1614009820205da002c1fd001e36542178071002233446c6800d1b120874005808300fe31046c580050c4a1c12002c077001e365421780910a960ee41a980091b2e36740058071010601fc6208d8b0afa004c00283e507f2056c06c8d9b031e05dc6c140d98a263612048c0091b2e36740078d95085e002c038808300fe31046c5857d001a36240098d8d04fa0044668821d0d4a1f0a041c0091b2e02640418d8d001a362413e81e10012365c04c801119a2004c0078d95085e0874048854b01b23662041c0131b1a00346c4827d0022334410e81e10f0501fe6c88191032a499203bc00f046900260078d9500ee003c6ca854b076601fc6c8800f1b2a004c6c681e1001a362413e80091b0212341b2842f16e62dbc3c082b51b1d01fe0078d95085e01c40088cd11b1a00346c4821d001631046c583cd1806152c32287c31b26438401e864f03a22db2009c00f1b2a004c6ce84251b2e01de1e68c028027002c0078d9500e2107c6c6800d1b1209f40f0801119a2087403b810b0026364203bc00f1b2a123c03b8d9a801f0044668925f1b1a00346c4827d0022334410e81e10c763672006c00f1b3a36340088cd1042201fc6c783cd07a636546cc8d93074e003203fc2791b3a0a3c6c582931b2201fc1dd80df03c2004466883150b5a193c041891b1b1d16b604b81e100223344031800b0e021cec2d681951b0a18846cd85130a050c566ce8429046b0f346ca407f802233440f083bb012e018c2ba857d1b2e499c6c9803d00fe193c6c782bb1b02064439d84291b2a)) (q (ReplayFast.packedGroup 6 0x31a47bc40f781ce09fc0c68247186e03dc093817f1cad049e04a84b90846030c7dd80631a0903de74a80811f75012613f81411bca375c0ab81611b4633840748fbb0856379a01dc65d0076375c31381270a2600ec3b1816b02da04d4922403b8cba144c04a81270c4e05040248063025236ec70691e304d609b49228af51e3a3bdc7738eff01ee3c4c0e4803b186601ea094c07302262fb2024c6270a26197402481291a42056473541298226144c313812902ca21a43b1c0eb088a1ada024c1410ec62cac82380491386057c670826b04da35340e48d3493870014135826d1c6a072470d40498ec603f403280950092057c4e1404999c2478c1368af51af634d40248d6e938702540b7886123c609b457a8e551c360124726465d8a26049c313824d0cba3c1a3b1c76302a6057c68247639bde0564679465d8146144c0b788610282054c0af8e6b1a422cac33b90470cba19543b1803707f20eec46d8f1307fa0efc78e901b1e2d236e835924690d305bc43041e3a1ce4962093c62705fe187412692190a26049c3388f06824f385469992190a26049c699815f2432144c78341278c36185c09381e3243d19ee0728cc083c7117c038901306ba270c0b58141056221a479281e318f219ea434c09f056619ee7358f0d1dee19ec7784127824e3aa2313d0e10c42189c5dc8d33023a03fc080886911b63aa2434c6271a662ee408e80ff1fe24384310824d11b621a24e1c45f17d6155424a48dba01a42ea434cd331772047407f80271c2a187430d86170a2e13e4802822f15ea21a48098b390a42275c1fc843b04f239ac78e8d211b7601940c5911d1b5d21a66998bb9023a03fc42140d981b222aa313c2ff0c4e13e40bc812121c21884180886922462eec0dc886123c6163c70688b31d5205c406c88db1dee3c7c2be8f1c90d3189c27c90e10c4221a2459d14d114121a617f81790242403443091e304d6163c7548f0d1e3a3bdc78f82dd0afa270a313c12121c20bfc180861d2136145c86781990336189c723809511663a34434806501fa2cac8f1826b04da2bd48238fd11f0e3d147e681c9009122ce18082ff21c2426c30e8517219e06640cd86271c8e40c40908c451fd2395c0bf8de523c609ac7f2858b1f2215f44594c458c52396474c817f01f22fc46f3867723c609ac86d8fe71f260b746224e479db23b443148eda8c4f187428b90cf033604847238ed91da237dc3138629022a453474d89cc9c8f187428b90cf03360484898817101b2391a898d14d1c8f44c4723514d822a26e2898ce570c52396288ec4251e3d438617f90e109f213dc0bc8a17138e05c42898ea8a1c30bfc180861d0c2e145c86781990336140444d9031142e22dc4e3847517d6282a867d2110372145a85ec555202142ee22f8492a1730c1474550ab942e11d445b509b8c3a186c30b92110a2e065c3b44fed916a04545044de19bc23fb284bc1e321f542560518270a1031b1c2de91ac9f070c2c7c191aca0cb2eec138502f8c36185c817505f9fde319282cc5db0589415e2f88e9a87d3039c1f44d8d8c36185c2ad82ca949f293c57f4a839b1a2ef2540ca810b2a2a0a817c55b058d40762ca83aa9b1f363c2fe500796f209c23c6c30b0f193fb64de89d11ff628827aac5d10bae177412b4f2f821a05ea792c119023600ca6ccc59b1b311aee2f886ba820f0aac0834c43884a310a267c4cf212d3ba62cc91ae8d2f183434b4ea7812e488a37bc19d0ded3a4626981829b9b10847f64d8b89be453205ed0d9017905460a891fe806f039401b4d89828a47aa123c06f048d318e16691f49773117c90b4af581de48b22c2c6050b092b7e2ca90bc9307133c4c148818b362202519c3270c690a66214829890ff183443f4a31860209da50ec4c915bd284e15490ce940f03b45bc49f98bc228521e4c3c902b527a602c90808823057c721435f80ae0d7c208839c8cd70654314866a93af0d7482b495d89a20de424e8bb88e13178424e8708922312ac80e470988ba1e14423872515ea12f237fd18b22ce318a1d5c91114621c2450e86ff13ae362418283ab13d2129c74543ab922228c43848a1d0756281c24e8d89060a1bfc6c543ab9b120c141d58a33122228c42f08709143a1bfc4eb864d08be27e426890f1142631644598bc7065e138c4e1817112ba184c6cd86cd1b6f171c1714d89875618d4519495d93f2166c6c443ab8e12287431083ab12ba36da1d5c91114620eac3848a1d093a12ac5039219116536de4888ee9146132b62678cad0d49289615a85fc92231bfc3849133037a24442b889e9116628945cbc0791a4228ae079808e944b1c2450e90f11426131c2b8856b0aca40844f48a251456126c503845f1b2a27e426f8cff070619c48e246ff969228cc37f8a250ad628c43848a1d0ada27a42538e9112ba3cba37fcb490dfe3a9c4f4857114621c2450e849d140e19344fc859b0bc63a44637875d0ede431c51946ff96921c2450e86ff146228cc792895d89ce284a37fccbb12221594515851b12ba3a44459857113d201e437f89f9217e3734503495d8aca28ac6438e910ae227a44ae8d9513f125764e18c8712ba281c7aa8db692bb24442f18b971d221894180895d0b3a40f459e4f5588ea284a792ca331dd33a443848f2f14393b7e62982768dff37d41ba86fe9d4f) (q (ReplayFast.packedGroup 6 0x49c180861b0c2e144c22584510d4220dc00f836717aa404c70a8451106e19742258af902ca3a7c16a82b10ad60a5411387fb16de20a4419ccd324b520a62f88b168ff737cc67183c316e51e8617f878109f205e4217851302620acc74f46a188ae114435047818926114423288368ef7403c8fe476382e22852398c33f22ce431a395c019004e03440928339193d1ca617f830120c91b6627a81311bda1b642a4896702c91ac69238d8286c70f8c15583628ca70c2c19f86dd0db61a3c7f790870c4f1f1c50a44f189ee22dc50584a5146913b627b84498892282a222c17101b102060cd889b247d012e17f86170c36187401a804b226602042228571114226e425189b4888b44cc810845f177234cc70a8f810ce2124c6c7810b079613d45498780887f04845dc811c84ff37a467241318c36185c24483cd06ce1e02040c2ff0ff1012e17f87f905fe2714025813b06020bfc01a8081026213dc276827f09ea186c30b843f02ca360c07980e1088a13c431385db1bda148477e462785fe13c42a480f308a204aa222c0f3027608dc313859323c6035c13884450255189e09d861b0c2e176c6f685291df910fe025830105fe00d4040813109ee13b427a861b0c2e189c21f8bb91c2a487c0c68529202510fe17f8035026213dc0258301010213b427a86270cba04ec3298ded0a520ee4222843f230e08dc2c7465389ea162c6ed843b01ad189e09d82ff0c36185c27886270ca6114432e86d90772148455986b08db312546f684670d63232c2a4465d805e007c0924653a48e119c55992050929189e5dc8e1502322ecc0c644f1938e13c44dd83ab099a3efa278ca5514ba13346c885970896291a025c30105aa012a276cf81105220cc06184a50f410f7e2ed8e5284ff0c0434e8130841f083c147803303ee401c2a4413185fe020402581270602187430d86172422313c098889b2062125c3b1842f2176038434f910f1496376452d827f05960c1422883b90dde0cfc36f87710896157c8f890c7138d09fe10a8451106d020602583010c3a13e491c82d48097187402584f9027e145c44d8bf88097012c17f83010c3a186c30b90cf09ee3434040845f177234cc70a810b023a063454980ff239240bc16240818c3a0c0402590cf05fe22cc09085131c05012e17f83010c36185c11a813b07be09fc01d83630bba0aac44d849507c613dc27a808101c2012c0b4403b802e0084035803a87c704ec0b3925323f90f7e0d980f323f90d8e5e9908d05261a7c19c427f8276117c5dc8d331c2a3e0408c818d0a5641620c6cab317d604740c68a9284db089c9064233a31a37b2093c3010c2e186c09387ff0ff638546998bb9046609b4559811c84db1ffc3fd8bb9243e46ec5f542339c2a34cc5dc8363046603fc2288bb31cd108ce70a845f092637b40f1c4f5217906361ae921e8263145c0ab8199219d04a62cb8252824f00d41808127139a04a44ec84a5114504a645184a30ae22722093c301139a44cc180803508a2272425089d881ef05c4266892481af406c1b58494818704ec037807101ae125419c85dd21f5021624a86890526248a025c04b003e0ebc045404b82760bfc18080c304220214025918d042a419416440c381a22a4c0f1408186020bfc0ae80c306722eec149908d05560202061c15d0276186c30b91bd14fe2acc1238081a48a232c138404980ba151c5ac403b824a05a201ac2ff0c4e08d40bc80351d923b3401d827f04fa3b4415b8ebe80770bfc313823502f200d401d82ff0c4e08d40bc80350276397c7648141060203a40248ed1056e3afc10e8ea921421a740c98ed880930bfc313823502f200d409d8e5f00ca0504180830503223aa409881b30d3a40fc6278ed9092e226c818842f05961d8c1238ed71d86108c937403b9a22058425d815f0096218201ac6270c3a00ec28b80350092055c7cb4049806a189c30e803b2472313c90881410a0a125c81887631f623ebc0618e84806b189c30e803b2472313c28b921102de050428282ff0602012409d8497206203dc21787631fca3a546f1818f16563e3c33e867f045a1cc434f833905263ddc01a80811fce1b642d084f081ef313c0a08497085e378c07b81291d2e063c21181270e563a9c27641298282313c24b842f1bc603dc13d824d03162cac33b867f208e44a43988127025206347538d7d02c23f1a0c6c3df02e208ca094c129084a3fa2094cb2b0cee0d6c823818b04f63eec75380e71afa37940758af507f23f641ab83e281ef3e4474080c3831e1972024c6270c3a00ec28b81410a0a0c04126804923c609ac13680f7031a030c09486b10ca63e4432e8e808d633d44739865d8972108c66f8b2a8ca705040e4877b0d62194c81f807b165613b668281611d1104a67c78f4f1d2a07249268b2a8187055c0aa8fc304fe06346b0806301d23f1c04a84b90846030a07bcfd31fa23e1c0c784b9084613b4394872b207e3a9c5958d6b20663a32024c6270c3a00ec91c8c4f0a2e48440a0850500923f4c0c780f71d1a125c8188b2b0ec619fc7e88731024f12e421184ec81ef055c7da40498c4e187401d851700924154073827f031a189c30e803b2472313c28b9211028214140ae815702c2125c818842f01ee04a4093865d0ec7440c6ed90608cbb468c74a8d7b16ce3dda094ce971afa) (ReplayFast.packedGroup 6 0x280408a88ac86c70c2400090c30602030c2f0836309da100c2788a0108d611c40b886531eb6286c2b183b314322d742fb8bdd09c616f41d584bf0d9608d2329c76f0e3e3322278c49d139a35540b8833f0dba1b7c36487711f4a0b8a276ca0d093a27fa201c403093a2734025ca0b0616012c07b440393a209c4510436386120c0400080c3080628044e88a0d06c62a0c51044038002430c1d0ce250bf50d8e09d80012186030c0b8831588ba181c86485fb0ede1b2438f84bf16fe138c1ec863720620c1417282270af6164c1d54309822618745ed41a19e5e05e40cf80dd034645e40d08d8d07710b7e54980330a622faa16ec5e117b90a6600c920884ff16ec2fb427186161cc2123cc4d099d08d631a831524190856273878c841f17ec3bb87391d162b4428440c3822618745ed80c283fb1cdc3b88fea82630bfc00089bd1376228417f891109c6139c31989c681a32e9c31b40c385fe0c044d98001137a26ec0618a5301a226fc2af89c10bde3b2c74584e309ce0c14093c637138d034617f89b91376117400089bd018603444da84cf0e2a1c3c3bb8735177a423c66289c681a30bfc0008a53018626f44dd89b9116604ec068859b088e26da068c6050bc2211c321859106ee1dc427189b52116125c1d989c08187187417f800102262f6c4dc849d137902161c580668097280427389fe806b0f642c7400185fe0c0400085650d3e00d406a8d0d01860b5201ac0010aca03446ec804b024e00d4185869f08a2115c22584430c0e02140fe8235041e04ec5e380d7092a138c289816501d604ac2af8130841f1594180861d041e433c07084e3042a157c04782d50732348c7f68e411c6e3884676821d0f9108d627c9256841f0bfc180861d0c36185c06787690e5507f62258443000215940688dd90096049c01a830b0c0e0dac2ec85650abe1cc457891f10ddd0216068803500021a7c22b844b0886044c09087b9010a08d40fe85dd08ce049446580190e52038410a82ca83fb0004225844301a219741f7855f024208d422b80350f72044c04285651bb2012c093830b0d3e181c30d861714262f1c24a84e316d604c63948d8d0aaa09c41528d23044e2bc48f88c7c81a300d4000845708962ee46998e1517aa044c04288430103157c4eb4035800211442258035177234cc70a855f073a275c90f810a806b1a7c22884570896110c01a80010aca0c0430e81fd01a2145c040813b0262035c818858a81032c2c0dc83e7010104c601a8c4f0002159422881fd089625ac6ec84570886012c3038127046a04ec070889b042a27b4165855f060a28d425086ef0fa62b52068c0350002159422881fd0896110c17f830109f2144c278820f01860d8c06b8b611712034410a82b1026237aa0fec84d10da128444640d18a26138c228844b0aca2e2410a82cb052a177415582270abe1ac40fe80d116122c945768b1316460f741d041fd953a2aa455d8a8f168a2b12068c96b094207f456a8aff160e0f74201400188ae000409d813d087e34cc30e8301006a04fc86784f509c60bfc59a806d0096049c30d86170ed21144225820f01a2026c1358ec701c2091c3298fed088a0c2c13f81491a0d09fe3e689251155091e81082bb05720a52107c61d08a200d409d813d087e0c0409f90cf09ee0bfc59a804b041e37c4123817115b5091e6998a0a841f04ec09e843f1a661874180813f09da433a068c001027604f421f8d330c3a0c0409f90cf09c6012c093830b010a2dbc2f8907b0f221b2438f844501b213348a591ac810b012c093813b0c3604fc30e86170ed20c0486784e305fe2cd409d813d087e0c2c329902105723272000c08509f213d40008e152022210a042c781092d000630e83010002034434e90ce80030bfc180861d192a145c44884f908ae00043508339092a177416582471051000601a88910c3a112c06b84570a2e13e42288c9501a20484042804b024e0bfc180800104fe12542ee82cb177611141078de9011e33c4674829d19de33ac673829919ed09fe30e844b08ae114464a812102de186c30b8837003e0d9c5ea808905ba20cc13f817111bd0b76090816f05ba0ac489b42dd8616325a000c279006a224430e844b01ae115c28b84f908a20344042804b024e0c041238293011e163c0008e65041f05c445540018c3a114422b808f0a2e13e444882470896035c271812105660b54098856b092a116c10782df1c0a0c2416e8ce91c6638c47168de900010b7e30e8c950891083e090830b1c0a2dbc8b28e7b0be2147c2d0906315be178c16f8790800310841e0800081a30214068820f0f02138c27b91330096049c3b18171142e462c79e8ffa841f0c0434e849681a3114410780d10929083e41b8af90cba0592068c61d08a2145c89985dd08ce0342042c7a11086125c24a85dd08ce144c22880852266034635886d90ae502163d08495092e144c60b8843024237c43d0849709f213dc18082ff092a177404280d1059613d46f6844b01ae2eec2c98513182e210c5b791651d5a16842244085892a1a24042833881a31e8424b84f909ea125427b8457048e01bc228844b0a26305c23284671bda210c0258127056e20a4068820f0ae644cc0908df11d420c2c224482980de2e2463987fb813609c23d0c7a105fe00d43c084f902f213dc271842f0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x630e852b00960ad418082ff02ae09ac0008477137a26ec4dc8571136a126c22e856b137e133c38b870f0dc61cd409344778c3a14ac02582b502ae05c44ff913308ed0ad62b8856b056911de025857102ae05c44f08001141a22ac2548301037a11a408a840382423832135c9cf02e226ca0abc04b0a56000417f830102ae44cc30e84e308ee15c4087826b0806228445588a51152139c24d8633215511de22f84ec880706f430e857109c6043c135856b1d520ad4171c4a9093e277a135d133037a22b42b889e30ad63aa415a81a1894628020abc04b0ae214ac00082ff0c3a100c0ab856b141e0ad44f28a03093608520abc30105fe0004295804b0ae2055c0878eab226606f2087c17b02f2067c087802f01ba0ee424c41578c3a14ac02582ff0002100c17187bf009615c430e852b0a6a0ad400082ff0602186c30b902108ee055c601918d006200ac017801f06ce07fc0bd8c49056609ac899841d037a023475186450f91055e0ab8495182e44cc0d081bd02423a8c72d8ea51be205141de88a482af408459a81571d463a9475483bd13be127c285d133114911de30d861708ee1194345835d205111de1cc83f90a560bfc180824d231a0e7c00d805b015a01440bd869d1b4a341c7548df108ee0524648415782ae06f223bcea51a0e0f0475442b588be1e2c6c785fd0ce211dc15a44038c3a15c486189bd141a278c50d86070ad628646ca89f30806117c3c58d8f0bfa19c423bc3832385100e500845d06ee12fc390871108ee44cc20142e38ae2430c64383ab05c626f450689e30a1615ac50c450b8bc616545f287c322822802171c3ab190e0b8c2b58a0f0bc6165483e42e385c6142a2bdc5e317b90b8e364871f21fa114c26085b30b8e0f743ae85950af60b9c4dc89b7002626fa025c00100960bfc30e8a1f142a27140b882e30b6a1a3c38f862721fa044c5ed8a088b6b012c00090c3143e0b8c285c7350a150b8e180800109c6012c50a8a1f09ce28d431b830513b2430c1718c30862b004c64042e385fe27140b886c90e3e0b8c17285b50b8e089c65284c307b20c52295c04b0002159450f8a150a56138c2738633146914ae025856505fe271450a8171060227640008a1f0a56154661886c90e3e0b8c2e384528a5727144ec8305061618d451a44f18c0e1f0a276c5fd0ce2124a235c3d916c1068689981a1037a3aa21ffc4a92199061622f818487c70d7427f83b8830b11fc90f8185243109fe09d816707c600b42338103025a46420c6cc51220e43b20c2c35d231904c616a8e028187117c5ed921f1e4a0d7423f404b8186178400082ff0602187430d8617218604c402589bd13661fd44dd87f90c0a06144dc845f17b6046423f818d094e26d43268cd7070226dc4df8f250b36184c34a818713d231e484a418d84fe0cfc3708739031a486213fc7f90fea09fa0c6c4e3211d061624e8309176a423c5fd871709c6271c37180d08097000486185f301861784303804b141a05c40c68a0108ba0ffc346870d0efe06143f584771902100422389f287ff093430e82ff0002030c098804b031a11ac5068a0108ba05c486185e10e3a2dfc25f83d909c613b43b7868f194a061405183ff083a27ca276c4f109da2d72278c5f319022ef43198a2089db0ecc276446b941a280422e81710c0e050486185f30bc20dc423b870d0e2e1c5438e86950f0a2dfc25f818507fe138c23584f102f637dc64084a119220f5467144f188ce04d4249446ba48e119c222c0ff09250636000804b141a05c440988110262430c30e861b0c2e117c5ed811908fe046c222846b0ede063440988110a5613b67ad8a1a88d71b2438f82e30b8e32fc5e344459026204413fc30504fd012e09880010602187430d86170096111423589e1094e13c2235c45f08fe0dc45ed880f1016193466b838113e2283c792866114262842222c3010096273c00090c309da11aa025c1310002430c18080c3009509fe08d845f243e06341ae85db212e3c92025c7c70d221a3434a86930ee21c4438e873d0dc20c2402589cd0a16138c90c404b82e20cfc182804b09c609fa025d2190c6e012a13fc27f097d04c600090c30602030c17f8131114222ac45688a302e2434434a86930e7a1b848c5833f116e083e1828dad0c6d049e19f908f17f60c142718126826304c400090c30602030c2f08607041e274450681710f8e1f0c34686930e3a1b1c370833f23160c14510863709c612fc26085c707b20b9c11383158af6163c1d5420f8002430c18080c309560c544e786ff041d0d8e2f78a10862b12ac3e38e8f0d210c2624e87ea842b43f4399908e81ef0c2c07b412f81e204aa061c3090002030c2f982ff0602085464081a1025e06f42228ea8825f085409d82ff034200042f9830919020c0406190c30c3a13c40978918834305ec087802f034104be0b881411d52397c0b080f9025e344433b80390aa2045c22e836313a21c1418a89da86c705c45418363062a28821b1c1710c0e0c541b144f1a186273c506846b9506083e1078a1686c743242fd876f0d1e1c3c38f85af16fe28741b883fb07b227f474880a308390856184836308d6085406c446b80020c241b184032186030c18089cd11521bfc255820f14150856000830906c6100c86180c30be60c0463581151146085410790aa8807) (ReplayFast.packedGroup 6 0x1364543495d89a6278a495c0cb203d249606680dd037124666898ee7028e3982476d03b1c951cce27f87328db31384717400380061b6204ec00301391b2e00186ca8d63000c35840c38006030a16fc00305bd238e00189e891bf000c792486d800631d2434c00318910d2e001834a8123000c048484d800623b23dac0030f6901de00180768e67000c39948478006440a419c003183920c600192589053000c471481f8006462240cc003176520460018e6e855f000c157480b800643d2402c0031ba50c76001831c8877000c21d48018006315a3fac00315251f360018de28f87000c620479d80062df2384c00316c5038600180e08067000c01944638006118a00bd15d002d1afe2cd89dc8ca708f403686328b4b1694495463989921354543450b83d63c8a25ec59d1fe511362cd85951515085626a83790f8616e42dd8da90d7d055e252879c802f277c00b84bd136a27844f181570a150086266877f0d8e05c4319863509c60c146db8020802f277c68b89b5097a005c10a86530c7216742269025154d08565778d1700d60854550896d153e16746628590842b345c384844d0b3a08544b74709955608560b88cc5042918e66cf8aaa802f26d400b89e513c2000c68b844d0b2a0eac65187090f9a113c206858f0c6608dc31c88e28f9b16541d58721800213ea384c0031946173431a86330b1a47dc0d4829122c51ace12582910c691a965b085728b8f16742ca8974897b112c00b444d88ba01ac22643fb87f6382a226c63309c6366a00bc01713b90fee390874885d7000c5c442c1852218240f382ed14b1005e4ef80171a2e279416082eb0f462a92175c3790b3613543e682eb0aca2af2160c4d5041a26d41fd82c113c10fee1bc859b1c02279a160c45d0c66138c39f871d20f101b62c7806d0b19005e68b8017150a2a1c22e8a89147601ac2b9863309c6083454585951b35083600186330c6a06a4304852916c24834912901b05da0fbc620855d239a0af400f92510c36447a00bcb49002e2a845488aa70b361134035869f153e127465640179a2e01ac26583fb0b36005c1068a9915360f743c287250c66138c25e85bb0fd9083631984e30b362d1431984e3099601ac56187090d3e2aba00bc3fb0b36132c3598d1700d6083454d86130d9a0b0454b863316c218d490684e307b20c1411380170b8e0b82160c06b20dd08361fd83990c120de4352854b0a5218cc5b086351312406c17681a9005e157415e8999058232bc9248bc519422f7c214814101fa062c10646a587f6345c1bc859b099601ac3218743206a38042dc8abf0f861a7c55643fb8d66345c54a845d07f62adc662900087f72ae422e84cb0fea0fec55a863316c218d427183d9060a12f47438b8a87f7132c2f783fb0d491fd66cf87f487f71174265908b0ede1c3c38f85af07f6331425e46a580d61a943fac69f15551ace5218a45147e28f41bc859b0d66211a3e6ccc516891e8e1bc84d517b91e766cc8d688d671a7c52042ed8e0a18ca175c06b23dd03561cb8e9d090901ae300806b13d9031e54d914f157101c631a82eb241901be2ef8003106101ae8ae806a80db14bc4c4406b8c0e26d201dd0830a1d0086266910c802f18147ff40039002000c038801680071e7422888111f02000c3fa880502ae202a001c00300de01b415383190595005e22880d5018e008400b803b02823e047be403b9f0200ec3ce402384322d2a001c02305da000c03586b31a6a20cc6ab46b38d66000c10e88188d670bb4001806f1e4e20cc7ae42ed8f9a0bb435940238046200400b882903fd1ace40087a30f9a1acc0118869109a207a434c00300de01ac322484d96d615bc16a48198f46000c0378819028e3cdc10d8f5c903301bc0368e6d043639d23d1c8190f9a15c43d148298ade20663e682d50d651f562f490188007206400187d4903f01b403581459bd233e40a28ce4800715c400148198d6617cc16a87cd8d6601c6168881f0f9a17bc038806d092e487c27188291022475c40247cd8f9a2062419c06f00d6087c10c8d409053114440047f998b60eaa3e9c5970fd91f362b388008f9318148e940b9817201f23e1c59b12b91e9e2cd851b20551ace35987c30f923e043d347c99f0200ea3e1c6b30f3a11a401dc06d00751ace036806b1cca035406386b28f431e8479d47bf9aa2388c6ab47a18a9e3cfa3c6cf5b0a3643aa3c0c4cd19491da610f8d408e7b0a447aa4737925e2d32280c3370a011cce8e886348e570134045409d813a373a394c61b06a11c8635e8ee88ca7194c58d471788660daa386c00104ed1c1621a836a8dff0bfc17a46d988c61212365d10f237d1ac6792848286fb11c4023837c841b08348a246a3809e07fa350c10511951a462b282b48d13232c9238548850701540ff42318c02181c53341cd839a0a0c118429d853a341a338c531047708ec2c64661828e3bc2203c2ff047a09ca1e8c3d124e2156401884070196085a32ec5eb0d4508ce11990308ca7128424e896e8c4f364450f45b5922a16ce0f789608a7318046ca452ba1a2134c5e444ed8b3a0a5c0f78538899f133c572859f1349133e2ce859b130911de4d689a50b322c7a23ac51b1be90b8e2f884e720f509ae0738c2e82af127c23a4127824e0b8c88b8a00824f2294456849b1151012e30286071375)) (q (ReplayFast.packedGroup 6 0x2c062cd861295cf2b9c2cf89a695fb178c8f74ac395862a341ee8aa690af137c27d41e79806215c0f34ae595fa2b946224afd9f9635941e08fcc95cb0f0c1de8d6695a734646268f008e032c1458085a116110dbe2ee836e88db1d9c6008c890e8a11b21f6c52f0e020fb242bc52f0b1520d63009104874b10a41d247e9906a2b4c57e47e390ae1fa43f14ad386e60ddc572483586ea0ddc56942298fde08a441a4c4f8a363122626c3bf1e0531262f18f0a83cf0ee460180df03cd31166b583bf1f9d1f2e26b87ca87db0fb42c94c4186ce12524a3c45d214501c62508071188125064a089469053182c2948828931f09547d983bf1b6a263a414ce5d105200ca4c7ce07077e382244ec60b0a522faa34bd1970d2d225e44b898f09462272620cd91093130de017839e98672a4c2a44c31a2922482617c5270a91307626f841c97a7136c82741479ece051c73b47d18fa22f4a41fcd3d077a34ea3b4c769107e3e7469a47699eba1da47934c1780b60e7a3efd0190fbd2fe60728db097db35047b983bf1ee92f9606580db037513c62f284f097bf0f0c1e08b57043e3d1a1b7c5db06dd250649983dd12812f4e5e98fb897bb178c5f24bd39ac20efc7de4bc9a31e0b1a5e2c5e50ece1d141bb85370b863222038c7cb095a01c25dac819152d000e6ad88530722137c8d08eb700aa000c8ab86629767229c26588aa959348d456440779b2601da46cc4d911b12eae26b84cd13fd2e9e2f785ed15d907f625381fd14f92e2e1b886ae923717dc3b787710e82246a3d8c49d0f6109d604f809b04e91cf639e863480130bfc0044b218c062c8211cc6030bc23d02004c2ad0472414c17c800897130dc42bd4b7d8ada22ba5b9c8a9093a22b25b5c52117d52d9e3b787410f56383a3dec7bd00492d8e26e8bb096b30ed42b94b4d81963d541374b4b89a643225a2c60321912c9648081ef12992aa65548a209647005c54e4b218b3233ea549c5211525085624e821486a716dc1a946f781ea1bda39ec2f10e7911862308d8a963709f46c04b198c062eaa1a5c5eb0695246e2f1891a902318344084a5f89a63e6a52cc0e914bd004626c80108c1f0c048cc44398c0610e21a9c60f06a515fe265857e8c8f426452c428581ea191a0e9c28503a5298610e8a60930716544c1488189aa220246cc4cd13e1126625084ad11b1074605f906103a2126258bc4a7095a22b2589c4e31b2d2c0e485849d120d2b262668ac895f7135c7eb4af1943212745014a9f86022a7c3964a5d89ae2972576cb03093a2c6253bd06d1409234e53b88d28cd710ac335498d8b322c82157c2fd055d262e4c6898b0b322bea545c135152525d6076827292d32a2c4b4859712e92a2e2cc859f15152b7e0778272934b17ac4d24adb87ba08a40528dca8c5b17b43164ad1817a486a566c2ff157f2a7c1374abd925e09ba55dc0331032443a55cc467238d291e1c38a46956f15143654ab5972a33f487b4a478a420e5c5234aafa38e04723b0c45708861d82164c2c909252ab62f4860b0a462aca555c1a90a052aa64de830b13a12a96497858c859306a48934137859a0c8c09b82c89543165c1d54a9f9fb609ca54cc397152f1fd45f54a9588be1202549c52504652a26227843d01c10cde06680dd037d083e19b820e950f165c1ee904291c341d455948d391c212744694a7f8b36476a537c2a71bfe43ea533c92f18e609ba52ec4d91599079e0f3858e82d7059c0b5804d19e9296e06480cd0a0529561808ede866b0cdc19a8440890317ac2ef86150901294e0b88cd8948f17ac231881e8883110422a80e0948b014c13b4a4386560cb4070448789be121c240847f0706237a243c4df08c2118c46f8393090d0a0e137828304e5290622180e0947f41c41d54a3d894a12844524639894218e251dc5ed098e139c76549e997720e7470a49b38352038216fc60b05bd09962cf826481070c6404149738c0242724b8c6010c062c82460c32301c10ece1d9921e90930bfc85b482988ca1ed218ec4d709b22a12157c31d055d1eae1b88e148dab005c4f645c789b6145a2a8c595226912f6113872c80e3135c2668a90802f01c48428016865301745f043278c6a0c9c194844f1051113663c824885d30a9c37f8eef125e0b060cf82ca856b178c65c40178582005c0388565056a1874226869f13ca27242f189b280db01b431a42c1802e01c4160856505d227242f1806b13ba166c6aa86d485d3137c15a42c18c66138c31a830514de1a7c5558a43154205c42a8420f89fa18da038cb49004327ac4e4802113d2184422682ff0582167425e85c7089625bc107807112e5083e7ad87770ef21ce4371820f067d0b0601089e9089a0bfc30e8017058217ac42488c112e2167c2cc8a89156e1eac22f863517b60ba42b9923311bd113600b86090cba28ec25e8653089928ee00b86090cba2a242cf859712e2194c55b49e98d3e17844d949d789a61fb24d9c06b13ae278a010c0170c12279401089e9136612f24f4c59b0c121afc4ee49d79aaa21ea4e1c44b1309008603585e1136a00844f049b38606197235fc0010cb90b064f5869f12ba1a7c00b89e5139218244d980010582197435f49b3858216744b78635060a3162160c5e100d63554377406d858201b24d6c2290755269622f87b49333118c2404985899a) (ReplayFast.packedGroup 6 0x4361826f21d242d47aa427b87c2019c55681e883e31b4c195800b0ada113422f80e700be1e9430a861d098a09ec2a484830a4a471c40c80530e6e36440f889ec8e6f09dc0f246d3801615b4307432b801615b400285f30c1e039c19546c38002174c34cc56d04de027c13d463988be1ac2307c4db030a020a226c5230016182c1f08a9900cd0fce17f832f0e6e438a005c44d0002002c31c800b089a2b9c1f980050be62e9c2fb87790dc6183c36983050ada0cfc534463989c238621f9c00507e6002c2f9832b85aa1e0a005c44d00023f841f98ae7157a17cc00282d50656000413b809b01d60f6c00585490c721b0a005c001157a1a64005432b854e20e44be82c706561d8223cc4790b5e0362369c001157a43ec53785db169a09dc5bc85488d8717a42a480570d951a668cb826e8c732d345bc460f8ada2342226cc9107e615b43078c6b22d6180c22685ef1479183e81b8c9687e715b41f9448d8bda43da226c5e10bee1fb43b78afb0c722b221f9c00502760f7c2a488db201e404c0b2869d16b90d462ef82ed85da162a150c31718b234c2002c56d000909fe16681b504fd00165a4800483e3129c0f8427b88be0e1c8e381e883e312b447241e9872e0e1c5da40e7a432487c09d918d15260e1c2a4407186460d22002c071192200142af82a0800b01c40028c9103d211343d281f101ce017c30e827b07e60d42073c52101ce15221f9c45f0abe09ec02f861d069a0c8c15c912683e3183415382fd07e62dac0f8444d83d23244038844d1a662ee470a8083023a009c073444d89b60bf418c89a3069a06bc51c87cf242a3af20f4c07118c607a40f941e592fe129c4b4407180e20c041378005192217cc0f288d1089a0c048ce8fe10c1e465c05f87d4889b0c0413b831906922d3c1a641e5860209dc07588c719b20792038c5f3000a3204648800518d607a424c8d9100e20c720f4c2cd03d10fce17e831921950e6e1668c9a83cb0f7c2a440058abe0012073d1cf0a4217a486f887f148e039c0f241e9836a04ec0b541e5855207a2073d0930f66092422681e516e212341654005800a324407382a187360a841f9830104de361c5038c2f232d0fce166830104ee09ec3078af5185d0a8618088c70105039e00280e705420fcc13d83510c3a017a1f9c00501060a8607380050542318c00281f309b60612150c32507e606120f9c45f0276449a0f8c2a703e1039e5a48c9101ce17a416681f314ca40dc7c290c880bf117c5ed921500bd09ee826868683e7183417e831913460d340e4c1970fbd039e1668005010734cc5dc845f00bf042c55740418632465a002c05f1922020c002830104de0724073804083930b34020cfe10c1e2f9412540059922020c020800501cf3f848c885db05561524344813b201e05a2020c2cd000b32447f082490676233c09085351b8249540028e1b1c6a38fc02081c904f6039c15086c30d3207ca041c08307370bf418c82a7157a25f2041c9a318220c6415387b30581017e0418c910bd215242e985db0a4e0e6c02f830104de413c8cb851506990f7e09d8a9280bf17a404185490bb6174c2ec83df058a04f404185490ba617a42ec85db07be0b1409d805e87bf020c2a485db07360b34090805f07be05e427c810e80bf020c2a485db07361b4c09085490a4a149c4678457011e017c019884f0fc633f43f9439b85fa0c641cd8348918f0b34606439b85fa07c64bd8cd28107115c5bc8a310a82324484488db20d60e6c19d88cf118e020c7958bbd239e07c25dec1b502cf04ec0b348c799221b4c46785e92112236c1cd837106760b348e7887f118e0a9c79581f0918f31bc2ef845b118e25ac51785ef0bea1dbc38784731415231e2f68bbd0ede1c3c46341f19b82495471f8cf31c3607c471a4a99870e2a6266cc8d111b60b349094a07860209dc50383508107268c04181af02ed335e192834899a70a9c664c3190582268a662d0450755325e5718c96998336444f64cbf95ea28c2657c4a108e532b624e8b4a993f32944dc4c9d93de16bc4f84c97968a0eaa648c067233e2f3a644c8d90fd928f651e8a04969f17a47288301140e06bc0db83450a922d3c2ed82f698fb27cc25389dc98eb279c2538a1a8cf705c4172465f8cbe19ea5a9c61d04ed03c674180f102cd2b9e634806695af16dc5a94a9d8bbe125415c80be932f09bc3c380cb049525f61608eee92f724bc88448c795ce2b5c4bd85af12fa165c4cb449989322a7425288c698d725a4250897a98d340145e7499d894216ba477c59b0b3a23ba498c8f70b3e24c2037c60b00dd266e4ce8595133515562aa8dec89d713ac89581cc91bb23741ee88cc98b728e40cf849298b30c5c69e82191aa5315e220857287d70fac070433d84c2450c19e42f985f205da587d03b161d2bae7ca8aea8aff05c42bf4c51888e15ca626c0cb05222afc20c827295b313642668ad8989307bc62447a786f21e9a068d08f09c60342622cbe506992b5e4bd859f0b3216bc56b4a339466318257bcaf706f22b823f4c3950a91031e3f480c6980303740bc4b298bc62ca25cac6750d1614ca596d0930c6921362c6858f0a5e0fba222c033109a1112584cb2d1d6d2b3e57385ef159d2b9e2f08b950bea2bec26b8ac90edd261e4c38ae6960b16e462445538a36154a036c06d0c65))) (q (q (ReplayFast.packedGroup 6 0x120a29ec52f046511b623685bf0b8236a429e4a4798f209ba331c66318390fae2c6823f07d6162a51ec2a70f6916f630585bc81e303c40b44a1d833a449a508c64d09be0612503c0071195265e64681b1153d00ae00c802b073e472a4c9c6350c6606a454449899e460eaa3fdc09f0ff5261e47288e292f72dcc25284ab14010e861d08cb491cb00c471c48c783f6028a448c59d1891213e0b88a1c839b45f40e64817a1861fb23e7d0c30f9d1f7e2f985350ae51f3e2f1804b80961d723e3d1d91ba91c8626684d31325164e22389e2889b0ddc4ce42f19816417c39f42ed847a297a010c077000a00844fa427b8bb20bb20f8c3d9044e164a03bc1f100ee00840028bcd11de1c8450c83ab0c060bc46d088e5094e0ecc4f241f184f611343e38021000a2b740f847c78042001440b844d0be6167c4ac8799137e1f1c3cc8d930a02083462b427b8d3e1f3c0028021179a09ea3e7c077000a0084305859f12b21b7e0008c0880ef1f3c03b8021000a297436f83ab15e22d123e7c021000a297439080770dbf008400288ee80ef0014010844d14ba01dc0f8c6df04f604c66aa833e80ef0014010844d00ee07c45788e8b0bf60c143bc86350dc628a43cc80d7a31626fa03bc59f089a01dc09d800500422564507869f0f3228a44df80f709c6224422880d716c22c3203bc0050042048473d80a30be601dc0de813080ef1134002802114ba01dc390cd910d3e28a203bc0050042167c3908799137e01dc3e3c27114511c86002802112b1113605180050042274a1f9c0010605083e4cb8276804311341f98021041e3e146c8915d13f91b7e2f086dd0dbe2b5c3ae444d87e61654463844c87e70fcc0518021041e272c4fe8635060a0cfc74586df18fa1dc42b3904a87e7008405187c6841f00844bd820f203a213a107c84f0042083c26d85eb0e420fca107c021041e1f3c4f783ab13e6180c2ca8cac8f9f1f7c10780210146272c3e789ef13e6127440fd0b90c691f7e1078acb0042028c6c8859d130e1f1e86387790dc6272c11ad18b136d083e010823512f501de1078ca300ed08d6863876f0e1e008411a89ef193a114425089dc846b27bc22890a482af02946e840218042457426c8021054e00140ab859b1b2217842db83750daa1dec3f685bb0bde28bc6cb889d142e138c80083aa804308d405180050756321c3e387df11b2166c2f985e10af61fb430990c906e20dd42dd85ef0d2a00844c4869f1422207c50684ab076622aa4c4c9bb1382207e58990008fbf166c2f08ae30af61fb41bc85bb1372294c4ff45bd8a52207a11ac8d90f8e166c05180050be617842db837106f20dd401087df1312181c3f686130b7a1a5436682351421262602587ed0bde27045f083b31b2e2d8408589888fbf16dc2f08c9f0ede3d6c2b387de8f8f166c503815709b2181c2f08d910b6e184c1b8869517c21f1c50b4a118bde28445f087c782261f1a0abc59b15c636440ab85b6940f094c4e349878f3225424bfc2272309246e30289088b6f178448d85b90b6e32e24bdc69f13f909b613683aa92630c6453748ef954227d2472c8af0956286246dc1ab03e5231e3cc83aa8ef7181450b427f8ef638520b5c1b5027609fc0b54857967a2252427c8d91b2118de31b8513069d1ece29a87b2903300bc55c48018bd6215a3d5c603150d0b2622f82c881930324566466b851a19aa361c5211515091e24e82468b6706c41a743a1877e329a051cb4901450bc666285ef144500d61138034842b0b3418c8d8682af0de450540a38146001451489fd09b2055c5108215116e12ac1d04215842a282c26c859b05e20e6c4e342f18bc2181c6528b4b0ede129c8b783b313d9055e05189fd09b2001451485b30d860eac17888b702ae282c3d5857a8da730c449e46c393fa001451482f1116e055c50585518bd61b0a178c301118d028e2d980a305e21b4c1d590c70ede1d4c3a0877506021cb42a882270b422e0c40089f313e227dc51d856718f920068b083dd13c2159c50846d385e23e1451880eb21ae24144f989f10da6139c1668911114d0bc6180872d146203ac17885eb0d8630241d5916d127a247449085950432094c48242f18602231c57185ed21ae27bc45385f913e104a61788800814716cc00289f5025200144fa80a3103228644868a3101d6283c36984e7059a244445748198bd61b0c094c1290755028e00289f51406135448690c70ede1a3c1298597075628c405180eb0da60b3473d81868da728c43968d87191a2b1c07687cd125e155c8fb46c38c162f4a34dc353160a1fb22d9c0050da61b0c48a85b306a627f44b089870bc2136481e8c0b1cfe1a6c51746c38da61b0c863876f0c021fce46c90a68d8725442cd86c28fbf27dc1bc8a048da70014514800512b217b430086d3179a1fb23e7ca0b13fa085451047b386f20dd459147a59a560efc79d478386f214fa39bcf851b211b4e2cf89f48d87364426c8950889b16742cd895087e716744a8432b91de24c213dcd91145107c62cd859f12b10796305827a800b157c00240e7827a119c893400b827a0b12002c1e50656002c0f8869f000a17cc2b680e7037a017c26282d517fe1fb42f78c7483cb0cac0f8800b0c1209ec34f80050be615b407381e50002113416a8c2f17c209dc1f98996889b364c304827b0bd2) (ReplayFast.packedGroup 6 0x193c86983d30bfe3d9c7b091e916d23d8a059c42d0086388401c81470bfe30ec61f840f081a102c6e18f61078601f4327817f0d9e43bc7758ebb1b1202746a28e7704f20cec1a18b351ebe0b5c0ca83130c523daa040cd3900f614147b380431c4200e40a38f61078611c459f407b9a72020479081470bfe112c7ab8ac71ed603a4140807b0cae1b14876829f1b860934059408187a6010c2ff805d0a8e110c225808107320a6433a89988103105422c84db0731010e0408043026638540808e7701fe02047b08f67023e34e41e181248267040473b80811ec23d9c0218505028e195438c8e15023e34e41e184b30102040473b80431c2a03fc465810588960082080c1011ec630ec61f817d005e040c082842f026505f60408f611ece17fc0be83bb07860f220beceeb0de63aec7b380430a0a051c2ff8b2b0cfe411c38d8655095e11a409284ef1a7104960a383888203010c08080811c290406080844b008504062ff87871b860e8c021817d1cee0404092842682fb3d9c0408f61077a010c0a3811f1a7200dc32790d323d23da4092c5131dd504067b380811ec20ef40218505028e021c37a90470e322cac2598ebb00420404465408181023d8c7b3900f1a720f048078d3915ea370c02d8147006e193c32a90ef0e3205f4234812501fe040447c8e7682fb3d9c0218505028e12ba040c0430896404c02d80808087010c2ff817d081e1e1a0bec17d1a720f5c32d417d82fa370a1d2cf571ed60a04876417d8dda3d8432d83cd1ec60d541dd8147006e193c86983a51ed5010e2ff872b02fa34e47b2865b0776051c1e68f63087e014c0218b9b0e573d9432d83bb028e39dc1e68f6304861bd48238b2b1d761bce3d48eea8ddb0f4c32d443f887e370a32dc043204232047b343c98e5634e21c4c037248a370a021c5ff0712010c0ad87c521b9010e1e486f31eca0eec7b0835708d2051c3c5865b1b86010c1fe837b0dce1bb48698659048600dc7b183cf1a711bce7b383890bfe10b422c83c906d6406c23f865b1b863d8c1dd8f61028e0f5c69c8f6b006e10a432790d31dc90f261e983890bfe0f247b18f6700b6051c88c86ad108e3d945ea8dc30e0e022c69c43898bfe30ec61f83f90d5e105c1c4805b08f60e446e1865d00021bcc04589259e42051c69c8f57158e23f612c865e91f32cac75d4707878210fe1ac84211f4600da0a3c5ff02823bac3838d39028e06640dd87071a72051c7b381491c42050407f843e8e0f0f5c383474b9952261a383c1410bfe023a336c17f1d7519061798f528bff03d477543e994ca0d221f3cd9301c104464928b0b013a0f9c08842698286197a101c0bd017d073630a860b0c1a0fe412681cd1ab2080c0fa854704d2465c20e909f07b241844b38995223624fc47c893d11fa259421480430c820fa2101c6170ba6152420b8276839b185c137861704e6151c30483f9049a17fc3368967201a02fc49f88f9124e25144b1874b06ae2bcc10189210e0e15f40e645ff92ce17fa5f4c16f1de92f5e22e898297a713ec8db861e977b47647384b798ad6005a4d9c5e10ada157c5bc896922bd10c621889b296e717642ed81108f1b17bc3c642f5803a482a120c9a3182208fc18c82fd0482202c1a6424185fa304412082a716c20bd466443eb8a46162c917806107d6033422783ee87d7182c17e8d03245e01841538cd507d6037420683ee87d7148c1f58b72934f16d4514498d931a269a566c1a90f852aee2f48aba893f127c56646ff854e1bfa5d3c5e313c91f566948f3307823cda360c6872476144c36087d084cf385424c402596e618d42b6855f180617a42ee85d7004a05cc8f082670faa12425bcc5f7218e2e9a3ead017236903de4f089ed139203dc4da402581422dcc0fb87f50ad615b4012855f180610d43ea8b78974f17bc5604b79819a3f6c2ee8be902160b54492913696e701848c347d58ada422418091f30c1610b43ea8686804b150c5b98b79005e05ec9018bd700492de61fa83ef174230025b9c64916f642a41f747ad8f5a27225b8c1f703ea00ca5b6c967201e1522573cae723e52d3e0768fda9637157c2b68c02841309f410c8206838f071c58d821904112c9659289d294b7296c24b4a6180ba28f602b827690bb183442e8a3c92ff153c53047ab8c5235ca006cbd10bb600322e2c5c512fe31c2265c4cb0f552d2e3b7871f0f8d05160a2919a968b35347c683bf1f150cf614b833c95f72f7c57d83bd1aa12c9e7898f17077e3482589c01b186d2c3675883ee960b2c9c13b446388c6120a57dcc591e652bc603180691ab91e963d28f38884f3d8c2138f68845308a4445426592ee0a5c132479d8f3a09da065c92f042e032c55f42f5925e463c17a4ae7860225d2005c7f5001600ca56ec52703ea152256bc10b1d8125d64ba8abe959b2fec83f87ea95970a9c3654ac98556393a0b5c1b502d515fe50a895f13f627141d58d4f0afd030e26d80c28c7f07ac033427f8c7e2db413f4ab98b42166441a4aaf8a3e2c62550cc610b1929262948a490b190e561c283950fe909fe913816c82d709fc0b54a7f8bc629fa54fc30119ad2a6622f8a1301852a2e48481ef12a911b62f1837708d92a1e897889494d30aac8e0446182161182532c27304ee07640204a5d86ee27ba2e0c5e309aa1e9a2dfc0fb073a)) (q (ReplayFast.packedGroup 6 0x5a401cc4f9025e17a42b684570886112c01291110a2202f42af812502fa00142a3896703aa0d3c72891a7016a48dc1758e15052a13cc01c82bb028a1f2c11f8d91131e25a211fc49910c107561908430817b17a42e980bf16da06a405e8147119d06de2af85110ad628b40978025192a06461d585a1146905f60cb8649106d0386288844308ae112c2f480e109f2051e0008bd30f862afa070c56b0ada1444221855f08ae112c2f480e101b620640bb817d028e45541ef8b6c82fb0a4c1478bd31a020fca0a3c0b5028e0c0c30f80bd17a5051e153814681c3115c22180e082d313f46c982ea825f112c28a81910ada04bc0128169036e3f6c11f8d03068e05f401281690ada064409781b71fb608fc09286490bd239448d38d03068e151c2af81d508860ee40da86c112d226146c8897904ce3cb211fd089040507560b485e90ada06442b58649036e3f6c09785470abe110c121883704061b044f54169847e144c0c8856d025e151c2af856b03d600940ea82650c9220dc2d881690fa22d7416a41698ada01ac0b48985136509962f4823f032215b409781d50486080c3334243888600941f841d5847e07b40ea423f9f4206420f6c025204507562f481910ada04bc10180012031072e2b68169063a26ca0c8c56b0321065e41b9013032d07166ec81111459068e1818d02832f0da42a441918a2618cc0c8411193f628d40888a148323009422580050abe28b481189fb146a28541d584cb07ba1684661417f9f323cfc10f8d6282fb18242f486370a2a0d0a012c44b0049038627c80e082f310a42a78d0e82d305a4496416b89b2167c321416980d62a344bb8a71014a0a5c5c08264804b148c30585e90abe15b4634854923c22f3c60191f708ae0dac8bd85df0f8600920adc1eb004105562f88ab8828f290c8d54139976e308a09aca87115d04ce0b8908f1d222dfc27284e9067e0d04183825d16bd02160428004824b17a4827411f859a05aa08bc45d1695044626583aa820305bc1828ef481f315d4075898900022a1a075c4d3089622b2060c79f017102ee45488ab17ae22b205ccd93132502ce3c588a881230c1418588491141021e31680470b020c1445082270dfd02062b588ae80f70d9c248406589ba38ba028c63b1609011e185876a808b198468a40438786404c798403f9a123abc10e8eb280730b344364037819e068c5b98032802b00541e68044802b005469c803f1ec200dc1e18f66806f00fc7b08eeb006e3d940218e211ece2f84238803907fa370c1fc902115362d3c03b4039828e010c01f8be11c423d847b38471117600540b48135027200dc7b280471ed20d5c69c803906f61b9c3728af302ee3aea023c03f1ec2005469c8045008638840a3848f091205a47b3848308e20f0c45d403f802a01142ff803f00f6056a01fc5ff008a48b46e1842f1dd6010c1fc803f0092249400ad00f002900fe62a8d330d0d005602283cf1dd6010c71080151cee05547638dc3033e19b200acf671ec201141e785ff02563c8401f80431c4203e40328471006e3d941ab80470132051c04080510029020601b8f6506ae0ff40218e2108e2011c040837f01f2051c0f681170ce61b141d240818086388407c8471008e051c375805183aa045a022ceeb00a2144c2ff8045033202040dc80430a2a38845ed8a7910120c843b0408182760112028ceeb008a00dc7b28f6306b2010c71081470bfe40b469c80391ece1c1c1e08dc3048602ec57a86f50dd23d8438c858308e20fe42588fdb00ed01160408e77006e3d947b180b90cee0d6c6e680451ed212e475d8eeb032e064c0218e2101f200dc7b284210132051c0bc8f6701663d8457a80511eae09ac6e140459ec600dc7b28359084239dc0408091075a02e433b835b07ca147c6e6867d096a090c1dd80870086388407c8069013217fc61c8c3d1ed636cc2d1854d0aee16840958f21008a18f40e580eb01823aea075c069006e3d9404c80431c4203e41ac80450c7a0714775819d08420d6c1f2857501ca3d7c0c8869d06760c4c16b817881cb0bcc8cb40b99cee010c710814717e102460218e21028e1bd48238bf0810f39dc7b180371eca010c71081471a7200e404380910485021e69c8f6307823d9a040c0431c4239dc01b8f651ec610840a383f901023d841fe8dc301d634e46dc8047010e024637a86f9208e196405c885e81030fe47b18eeb0bfe2bd46e180811a720f5424b80898a261f12040c0371eca051c3838f6680a33dac14682870c823d7a01fc6b71b8500de01b91e31b8500de775803f1a72051c7b380511ec60f0401b86550e321944374864f21a6010c71090051ec211c41aa8ee5075212c41be84290f1901461ec803f01023da40ce85ff012210d4050804306ca014475d9061147205dc0bc91e70036043411f8169055e0442028c04302fe388201fc0431c4230ec01f8365079e402433690610a52202c028858d047e46e2028cc03014200b400d810d1052418201fc03f200a3d8201fcf631ece0f5c0288e77008638840a38c39187a0d541de80b3007e3b942148f6a80a33d9c0218e21028e17fc0aa808900a23d845f09014807f11c401f86f10dea1ba438c837b095e1344200907c8167362482491e8810334e40728f651ece010c7108d390072051c2ff842d010202cc22c83bb00fa) (q (ReplayFast.packedGroup 6 0xa201ec087116e229c070856b00fa00f445840e1810e22a445a8039115e009445680e1114a3fac05dc7770e721ec2043c0bb114e038404340bb916e051c45a80e101d5021e1fc8087115a009426d88af0072289445a4087916e036c45283f9010e22bc05d856b116902ee2f68bc3017503ae01c88af114a049401288ad147622aa05dcc2709ce22aa014c571075615ac01488ae816722b41d580b3115e030445b80db116a17b42fa876d1fde157c45885a11ffa22aa059c0c1116e038406d803901f222d4014845f19fe18948e78948805302ec452400d807222d401488ad01b6038445286010166131426f88ab1152139c1bb8479225a223c885871302de05c41ec87451142003442b40b38a3600e445a85e709f6000444a859d01d60ad45e283710165036e07088a5024a22d42b588af025e049c06d814789be1a42097c44b01c2229409288b50aca22c42b588a7007a136c51241258072129c4578025115903862b888b500722df206dc8ad010f229c26885350c02021c03ec8af0072159445a403d915e00e445a8571114a22a426a8538807317cc03e85f3007a00e445b88950b3a14d40608bb3026a1a6a01ec8ab0c0a00f445b80c1114e2ecc329859b041a2ff43f6403d8be6036c451803d04e2228206dc8ab0a6a2d2445b90c70eee1ce43b7870f0f3e036c18283230642348c22084e7114a22b422685511151036e33883010f3e47cc07a8be3050622b411b81af148102462cd84750e86178c3e488aa810f3654458407d810e22dc03e88b10d3e0eac2f088ad01221dbc2fb85fb0b76129c4bd88a51b2e193427188a7200222aa048c091017b08e41d5409189a61a7c4564087916a01f445883ab0b2a180c2f687f906e2159c4528377115238544eb88ac80fb0eac28e8595116a01f44518f5b0ede1db43a98fef012222dc01c85a1010d02461d5851d0b2a17bc7fc81eb0182008203ec07d169222da03ec8b51eb61dbc3a983ab0a3a16542f78ff903d600e42d084bd0b0100e601c88b4807b22d44518091007a229c2cd91dd1162056c839403d85fe182c69188ab09ce2e8445685cd1fe900e6863876f0c02225485384cd115500a62b288b0804b00941d5844b00fa00f4092855f0072009434f80290c0602f43018ab50b2e2ba44f889ef0bf2036a05ec611159d00a6225807d000a00f401c812f0886115c05e85170c3a0e8c0148a43054e038417b40298052006442d81f8817b00e409785170c3a112c03e80051f42115c34f803d0746049405e856d004a051c0ac81f5232e2afa0acc4c5000a151c5bd84f302f6263c4b48cc0828f00e40978517098a1a7c225807d000a151c01e81250abe02f42b68603028e1f4c1d189dd09420ef41e08ae515aa1eac6b841478bc216ec2f685ef15d207845298a6281b70e8c5ae88a680fb00942b5855f024a01f42258621038901f634f905a807b00f42b6855f024a15ac05e8039089604bc2f48457032e20dc2a1801f08ca02c45e385170c3a300c101910f19b6226c0db82b122e900f601c844b004a00f420f817300f900f62b5855f007a15b401c844b004a408c0a380db1f4e2b0c4a08159125e0c5c2a38b5682b33eb47d58f7b0afa2c4425c80e11d89036e0a38063025e02f406d8025204600f42af856b0072112c78a8f191e3602644a081590502087c10e913b1dc63bb439789b1125e3c247798629188503860cf849681b7036c68e403d807204bc0a381ed00fa00f406dc0e91df501f603e842308563f7a03ecfdd084a3f8a01ec0db089600140f68169028e04bc01c80e10a8e3c3c01e807d02b23c620b4c09301323e846ef407d8282296403e828b1f590566097818f03263a940cf8e6680fb018c0a0873b14b2193c5ab807c81b704bc22580050a8602f44a181250abe17a47768c7301b63e8478182b30bbe1a8451c8254828f02f40978d1c81c304942af856b017a15b401c844b025e009481180e1000a151c7d0815902d235d46bb8d6d19ba051c1fe84a1119105a678a81470fa23c5c24b83c3033e1b446da8e4882b305642568b2682b33c5478b84a522d62a441ee8a8481c303840ac8d751aee35e456184a30d3e1c020accf15158601e44a040e191ae231446680e111260dcc6ba8fa7043e3f542a38f4a828f22f446183dd1171049609780390b8d038646e88e8817b259c01c8b6d0abe15b40cb85d9092102d6153897c807305a427b80b500721444012844b09c603842b58147016a17a4728857e816b112c01281470abe13dc637856b01c2115c05a8159017a07ac2a38e1503963854228856b02fa36fc09282d4817b03840a3844b004a44442af856b08a205642f484f508ae144405e9017000a065c0ea830302fe0b5485a812482ff358c7e08fc51f9205fc1e085a513f5075622580252222051c2af856b08a2065c070815908ae02d4097854103aa0f7c16a41d59ac61f447e08fc51e7e05fc5fc822a82b3115c22580b5025e455457c84bb16da37b40ac804d036f067c89b414788ae13d427c844b0bd214440a341698896009488885e90032026c062856d011605a40008203202d05a6225856b003200a40fc80051045038607080d3019e031400c8029089600942f4856b09ee157c2888169028e07e40024169911222342d0888a824b157c2b6812f103204ec1ef868916da0592070c0e1036e) (ReplayFast.packedGroup 6 0x88e10c8d2e844308bc7218be0840b382c1d541f196ae1efa0f6c4ff0a020f9a0eac2a517d5072e26f846100060e4458441c5898e139c87f41b78b2a37220d0c4a9034106be08a8906833f0dd452e4193822a127a0c7c5290a7903e626c80f8811303d4044417f86ca10cc51b877c82fb178c3d3417b8bc61e8a0b9c465188105a670a82c8821f48dc0874159899213c207cc59f081103ae3c588d081bf0eec44b40c1804a2792059c2ad0505021e0038176808301040a080e1143e01dc04380eb143203040598241217e0eac506844701bd03ae2b680e1143e021c50d85ef0082242c03b89e3095a01e42fa87750d521bf40758b4914420f1c1e285a106e2153c1d5863f044503ae0488077060201040a0805101c2287c4f184ad121601e46bf40878abe038450f8041028201dc5a48a21218e1dbc3a085ed121602441808a19010e03041d584471c16278c0f58ff714621cb4582846f168245b43694041915a03ac04880771026318c16685671b0e03e402040eb915a038450f809100ee05642b680eb1431056645681590083038450f809100ee030416680a3132e28646468d8703ea150c02091f70d0d056604888ad00ee204c63182cd1b0e03e61908a8881d70c0449880b281c3421403b40df93c62bbc5008127128d01de40980df0172038450d80770aca287c506920d044e02448ee89bd14422aa4863876f02e21b2417240df81c2286c07589f30b3602440708a1b00ee037c5108f850aca189a06fd1dd041901de0708a1b01d603e406f8a1f00ee0eaa07cc0df143e03e41d580e1143605642af8a1902d2137c2f589e301c2286c0488813095a3154456800108be046c90c81190696138c42e8de1144105a62ca8603218643220acc9e315de28045ee80ea81bf038406f40f981c2159c50d40e18a9603e40708a1f22de1dd43a78a2113a202440ac83ab0b421aec023876b040a26f418280b482b303e40708a1f144217c44e881591759056e18286fe81f30384510854b0ae2278c2b58a1901f20eac2d0815b02d231943c8874108ea383c5c589f282d3024418282e91551056e4f18aef17ba280207cc56b1432242c2b889e301c227440ac80f915de28041bb91330072049c03c893482b302441828849155103e6048860b067e1b743a0847513e6000431240e181c2182407c80910002204c71780010c6a31344c940f981c202444f980f90c6a15c42b5830513c6286428d8df50e7e1b1c27f8a0d109a194c113867b137903e6070856b1432038448589f30ae244cc4f18039037a0dd403c83ab13e6283487983dd1e2208bc68f40e1943e17842f780e115de28042fb876f0e821b2407c89f319a228640ac83ab0c06165c3ae41598bd2182429191e122ba18d45e78633044e26f4182870505c20a942ef412f8bd218242918350824b165c66740f9902602e2070ca1f0bde204c0708a190a3602e44f9802103d61432070c091143e17847ad876f0d9203844f992350756148c8f08ba1044e26f431a83050cf62832070c0910c121afa048c011143e421407c8011143e15ac50c80e11436255c4858b3d0e921af42ce8b770122274414b8261044e163a07cc011143e15ac50c80e11436255c4858b3d0e921aac0fd8b770ae2278c60180f913a20a5c11082250f4201e416888ac81f303840088a1f0ae215ac48589e31432286c4ab812501f22cc2092c0e10022287c2b88c030ad607ec5bb8a1b059e1e8207cc079197622b2075c55f143103860088565143d037e2b28a1a81230244008856b143d02461d58a1916ee430c79140118022024450c89570b3a037c50d85ef22ba26f4303881681230044409809101c2478418f832714660012070c01122ba024400880df143617bc4ab89bd0606181c07089f31f0a167c3f640e18bd2182406dc0a7179d024606f8a1b0bde255c1d5860301b50046510860101be286c2f78957002228642ce88168023037c4ab80110121036e2cc88168123274450d85ef121617dc8338778802300442f48a210c02037c50d85ef0bc2255c40980db0c16019c5bd864901c226f45e783d90bee1dbc3b8871f012205ac30889f3141a05c42618b7f08b628044718bee81c30fac06d40df8abe28644ab890b16ee037c2ce8b490c6a2744182832f052e0cf44de83fb04d9037e2af8b771216255c50c859d0be628842f690c7204e1dbc1d586b9241a021c113913d13a1036e4ab90c301bd00464ab8a210be600441d5859901b60e2c1c88aef190233f206fc3ab0b32364451040db92ae00441d585990e6e2882008c37112ae288430085e10a46036c4f9800503d6004206dc371144217b42f9838b072232045df91b28023003c0f8801081672d242f980c122de1dbc38780b30b3a16544ab83ab060220045068a01089a164a060c9f30b36287c5a482531441021e50f8b491442431c3b78a190482021c3e740b3937a024650685e10f01021e2ce859b0b2a255c4f983ab1692159c1808a2113c6200450690c71402192c226407793e63e1428580768103148c5e7806107de037c550407d85aa2f2201ecbd9000900e600680c10053229c01488af007222d42b28571116202444524029914e0094456856b116a15b40fe88a4801b22dc04388a9007a00344578025115a036c01488b5016617b42fa8523022e22aa014c081001b00e445a844b001a))))) (q (q (q (ReplayFast.packedGroup 6 0x117c64985eb058a04f40b484db09be03140f48be0818b0314069845882d304dc0008d02826f18542e981cd004e006c22f8a9508fe437c05f80f78f724362045c3db1352022a058c0270036117c2f580b101ee0e441c3838d026e174c2fe856121be02fc54e82b90ee504de07b80b1004e000422f8beb1926151434c40f7a26603dc5ed845f242a02c4088c05f023903de05880270036000422f85eb0c2a11f45f5868b016a15a453085be816b14cc5878a468163009c00d800108be1e2c67f8be10c2a17f48998beb05ea361456b820f016a306c2ab80b10aa902d60008c930ade2af411980b1857202d2013c5db055602c40b48dfd004e2f84899811c804f05a405885db1bfa009c155817e8187323415891f2804f068c05881690186385401382a9054e006c000921909c6157c09780cb03e604dc088848d0bee1ddc02080f70e72129c8474111945a04440c88c14834715b40b4417f823a2f82061c0b105560aa40614179a3e60b520b4c0b105560aa415385d70036000422f85eb0d5e2f843a5820e8187137c8e58169090e047468d40b181860aa41558179013600cc2eb81e911ca0e0c153801b00022d3405841798002030c1548c2104ed030e0008a60804f006c15382a9004e030c0b4c00108be02b471583a68187007c00c800114c218e45f08a57041d009e15582a9004e00cc0b48d330186042a0b4c1690bae000432e82a7003624ac7aa897482d3000415482a7003605a40bc8a9f11b62f947aa81ff04dd05e60b482cd05520a9c2eb801b0002117c2f5828317ca095a0b4c0270bae000432e82ab054e176c00d81e90a922d3c0b482cd17ca09b20b4c5db004e0aac2eb81e90a92000432e8b4f00360fa2013c8630bae1b7a00dc01b05520aac013816902f202840198365243e04720bcc01b0bb6162a0b4c02700b2014c3864027804e0ca4013870d00af015c5f0402780360aa415580270bb620142c5402780360aa4000802704ea118a013c01b0bb6349c013416387022f82013c01b05520aac305802703d207fa013c01b0552118a00dc01b0c162fac29785230a6200045f08027027a392c13a806f947a00ca013c01b08be2f843058beb0a4600042f5818f03da0e3c6a5806e8037182c5f585310a5e006c013402f804206f416a80151e023b8468c8f051b62086c1fe8932804f000422f85eb10b6237c013401b8c162fac291889d000204f402f801b005e0c940b4401b8c162fac291801a805f0b2c9108abc804f216c305810b11c6291408e401b827a00bc013802d08be006c0f686b1025a15c403e401b827a0aac017801b004e00b422f85eb02c61e2c30a91390b7e31fc2224163805e006c22f805f0b7d040e7f68e0280fb04f4155802d00fa48fa02fc1ed00be20640178027003600b4222813d227210dc8f2816308ce16f40818b7b00022bd4532416388ce0aac01791931926481a081c16300be04f489c8819003647940818ec702f2001c2b082d48207017c0b181210206006c013802f08ce04f489c91e5103216f41558f59073a2dac31d82028207006c016839103fd017e0b18467027a00bc00d8027005a02340818c17240217ac26f9139088a017c2de843702fe183430b9193146e465c141887e82ff04f415585eb2272119c26f904100bd05e623382ab14d20f6c2ad41038bd2058c00d808d027a00bc090847d2272017c549810282c700bc00d8027005a237c0bc81ed20d62c4c0b181a302be05fc22241a388ce0aac0168c250345058e00d8027005a058c0e68b7a83db04f41e5913882f300b4013802f11be04f400d81eb02f2057c89c8445079605fe09e9139086e119c155802f0036009c0168b131032479455686c3192620440bf41a3992646420bcc13d14d200bc00d802d004e44e4222843723d9058e2f48395156d04be14580e304ca07b430485e901de058c2a08b49025d058e2a3870c825f18d4559832f03d2182427081a281c7157c6c980e3042e31cc61740e38ada0994145828f01c604bc153832f05820bea097c63504ca0a2c147856d01c604bc0f680f302c60ae430485e90c66122c2ef87d10a862b1c48141638ada0994145828f01c647840978c87064a157c16388190ada15ac31982d515260a3c90f8dd915de138c132828b0ada038c09791e10bd23b542a48b71008240dc6408590825f47840f680f501e618242f485dd0bb60aac2a4863505620afc844836f11c6058c14640e383da03d407780f301c6157c6c986090bd224bc14985750c6a148c8ae8aad025e09ec8d282b1057e00540bc8ad3120505e677c8af1043a09f4685829d1aba358c04a817885273874304870d15ba07dc35982a710322aea147c26503da157c27f856d0c1217a41f183b9163600c400f852506ce15240fc800115be162c39e428d9eda00e2145c26501710a1e1d58599129d09b67aa827284cb2d243ff826504da15ac2b688531902207a136c56b104509966a1826d0ad6157c132882284db1f8c135c00110b50996428882d0fda17bc40e42618a3622420edcba3174a187a0ecc1db03b20be483442558ad62432081c2f5076e117c08e802702062ce4408889d02ff05fc34b919284a728f41cf40af815e00041374243828a00e211fc2f500b6111211cc717149908be5f6883f07860f047b8422b991a0fa42e5878907b61972022c0451cc5) (ReplayFast.packedGroup 6 0x25e16a8121037a040a04ac9fb014a257a049c3ab13f628544e28adb12bd00be5f287088023102c60187d080170384008876f0bee17bc40d855f00160384008876f02a217dc2dc90c7012600bc44384ed0fb100be00580e100221dbc2fb85ef103617ec34f813710fa127425584a710ca1ebc1d9801680170384008876f0bee17bc40d85fb218e002c01787f10d3e1f9c24e84ab094e1f943cd83b30fc100be04a80e100221dbc2fb85ef10361a7c0178567002d025607080110ede17dc2f7881b0bf6431c004886b0942212a005c0e100221dbc8638095104e0384008876f0bee17bc40d856301c200443b780970bf6002c34f8841093a211204bc69f005f0384008876f0bf6129c2508b17005e280204ac0e100221dbc2fb85ef1036431c3f8869f0ac61f9c7f587e08023025c04a868f01c21f6c0088025102a16748ae8162802303845c98010812f002404c40958d92054404a80970fee2fcc1728d55104d05a6012812e82a305443fe80e1218e2d2441341518ffa05a43b780990ede054440a81c903d6068e3a0820482a3182c5a48815034630240a841c98ea6026440a8b9f07562d240e440998e3e02620e4c0e10346200401041a381c20c043ed859d02c7209c0b18d9082f301843de41738bd2268c18c82fd0c1a47cc10a81c882d300940a8c76f00821a3c5c94099812a02640a840e182e603843ed88210ad61f0404981791036454c40a40e181c2058e266880c81c3038404a80990c66138c0b18727098220320b1c695171905464068b7f100d0386413882103a20384012880d02a2208443c85e7012a02640b18169000213ec26d886516fe1c9c34a81a282d3133404c80930bc6166c2024163800220840b480651005054643c80950132025c0a8875b0eb21b3439281dd004a058c26685851abe165c225885482c720842f38163012a026404b883b10e22fcc6af882b098a2ec20a8c82103b205440eec095013221cc5bf800910cd054604c809702a107664108099012e1c9c39286cd004a054441085e702d2058c04a8097107a21cc4428bf3099a178c417878505fe166c7fa885883a3209c04a809917261a3438e8bc1101906a62f18b0083472e4c40a817f804a01020bcc565104105ce0b187fc82d30a8c5ad4115822a00e20b1d0851041054670f8565103504f629a81fa826f167409b81ef218616dc1b881eb218600843578b031236432209bc59d21861a6a087c31b17ca3cd207dc5eb11a2322a07bc321118103961ae90b281a72bd438640b58ec62712058c1eb165102a68bb827680f7465c622824a80df07fc0ee823a804f3dfc0ec80328013117c013800b001200bc03785d30eca1202037c0090bd6006c013800b005e015c037845f11d901be3c58be10c2a01645f58c1b08be417409640578016043c004805700bb017402c8be080af117c2f5805700160c440044057805e0024005801b08be174c30a805700f615740379221090901ee004802f08be1854005863b07b601ec91082b72436121203dc0570ba61572037c5d3019a31741ed855d056e0aec0e840578c2a117c1da83b708fe000442d91930c12015c555845f0ba600bc013823f0901015e22f80090c2a1d5401781111a6500be004800b004e117c90f9219086e00bc02b83b500de182430a9193155611fc86c841713d101be90f83b508be17ac81d8ca9000e20cc31c4057a432487c21b85eb030a0ee430a8366805f486490f84370276002400580270036117c2f5864d025a0ebc58785d3232603dc24040098012487c02b83cb005d015e004813b004e000422f85eb17c211fc30a827504de05cc63c88de805f00bc004921f0016000433a920105320d74037402f801204ec22f864d0d5e03ec1c980d2801300bc02b845f001211fc90a8110801300bc02b864d0016009c00d800108be17ac30a84db17d602a48ae8009016214cc0b9900b00f502c622f812d2016365a02bc00b004e006c000845f0bd62f6c0b18be1152a18541c781ed04ea269405a402f805e002c058800108be015c30a848504ee03947638ab081cb093419d826f04ee45b4763835f124224741ed893d017e082413e8345229244fc3db4057800209bc0008275026e009c5f5855708be17ac509802f003603944d28001005e015c13b40e5827a2b2407282ca826f002c087c0b10ae5041e2f58b9517d500be0008a45021e009c0838beb0016006c22f85eb026e00bc8208532805f00bc013810717d6043c2968232826f00bc421410f804e041c01785eb02e5041e01780d308be185423f40d3800209d4005802708be1254249835d086e46341ce80d30c12464c1378291155606a421d40d388be17ac02f87b48197016c08840a9948e083a017c001148a4172005c027026e2fac2b683df005e000413a80cb027a14945da8bb900160ae409f80b104ee02a40dd81788197009c09b8beb0ada2a4a017c027026e2fac2b6800b0a4a117c64980b105aa00bc0658d3f16e1032e083810f159100be005856d004e04dc5f586d11525002e013813717d6149c22f8c930162006c00085eb001619345f3838d180e0b148c8836d027a054408e85430196014c10790f9005d002e013813717d61494293845f192602c400d80010bd60b148c8813d02d2136c26f836d018a002c0f48b71157a01440698053045600ba069c027026e)) (q (ReplayFast.packedGroup 6 0x10403989dd03ea07dc035817d0012277a039c0c1028e278403989de80cb03040fa856b13ca182c0fb806b0002019460489dd02fa277a039c0c1032601ca0fac0c10ad607dc03589e5120609844a741d18ad603020e6c0c116f227b20e4c61118ca0bc47a1879304321d342a941318aca03064f581310392073403583ab018214d40db86d4839b27ac09881c900d618440e689e501ca1dbc1d581d1241e277a0e8cb6701c9073601281c992ba27ac09881c90bc201ac072876f050e1d720e4c1c9019a27920e4c13113d6178403580e50ee2257480e8642826304c44f581cd039207d42f080e50ee201ac0fb864303fa27942cd81d083fb27ac07287770e7207f44b78be312d907f602089eb01ca1de437181fd1392462c4da41fd93d603943bc82a705d907de4e1895c83eb04c436a41c982621b544f5813113ca07340e4804103ea04c400d81f7059a15cc6c38c8d16c248340d8842d0f9907de4f5813113ca07340e488bf147627820fac9eb026207344a741c9839200e416681b5191a253a0e6c0e50ede27942f0859d02662782098c9eb004a010403089ed01ca1ddc39c8be313c102f600480178d3e04c400b80e5017a1dba098c1690d3e04c4020849d039904c65a480e50ef21b8c09889cc802f17cc03080170c6a328c19a857281a30c148d5401782d21a7c2b38017025e03440e6cb49103e274a068c0d101ca1dbc34f80bd95de02f2068c567002e034407287790dc61ddc39c869f025e2d2402081cd01ca1dbc3a0866906ee091c2e1853b1b2607ac4c9802081a303943bc86e30eee1ce434f8567002e04bc5a4804101a2274a0e6c0d1139904be250812e80972eac025417f8bc2012a0b9c51b0a3e2c7a030c0cd00c104ce30282d881c7389c28440dba122094a066c1330075025e0668a348077025c01d40cd8be227644e281911d35025e04b854303ea07dc2f4860d0449011e90180970a8e0094071803b808e00942b580cd216201ec0bf856d13b2271451a830b0076002464040cd80f605fc2af80470ada03348b787790dc61ddc39c80db1392276c2538a3b139d036e06d918b13d9036e2538a7d231627f2066c9b703fa26d2023c04701b60bfc6ee80cc81b7011c0e685e901b5033604b80470a8629442c64047812e151c01280e302e6009403d8097045607342a181f503ee157c2f4800100122bbc0bd80cd008e0a9442d86ca808f03943b786c90756011c4ea85a10af246144e0422b839a025c2a181f503ee17a41124173839a025c2a181f503ee17a40b9822590722b2a0b9c55f0ad628b403d89d9138a04cc51a819120ad04ce04b80250a8e038a069c56d1031027617f892b066e02740df832d05ed025e04b81cd0bd200045a0870c812f15b4002856b00f6009400480970276034c6194047a072010427389cf008e26ea066c0e50ef21b8c3bb87390ede1c7c387868f15de05ec50b8a0b0082276c4e38825093a04cc2d7407b8ada05cc1808025044a2b7403d86ad045603342168abf179e092a03dc3010bd20734053807b16822f3c16683e8845715b401286870456323203dc22515ba05cc18080250bd207340538b41179e01ec139422b8ada0c0401285e90d0e11648f980ef21b20ac45328b0d179d08962a38cbe842b1adc518420f8c0a1ad2095c12b1d061522030cbcf00c20f848f0863523f20a444c942098fd200120ffc5e118de190a0bdc0e50ede17843ae8d910ef504be2538a0081cb07fc072916f03fe04bc2fd90c70ace2d84334817b093204ec1008209089608e2104cb61243a112c80d420188ca0d9490e417b8c1617ac22f84db1a662ee42de8a9902150396097844b041203940ff90c7025e00942fd820112d6083c5478ac502f62c8a107c4a115aa2c1c3d982dc840300940048e1504020082072c1ff025e00942fd90c713ca12842568aff11ce34cc70a921f08960392104c56722de07fe34f812f8bf604bc0ff80090412129c0484209825e08242fb85ef218e083c0978209218e158c4f6420f8ada2b02104c1ff001217ec2fb85ef218e0824253820f0ace26ac09b8b1c841f279409b897884132c5409b89a083ff17ec2fb85ef218e17cc53a856715d904be0ff8041025e17ec2fb85ef218e12742538b230ace29da0ffc12f0c1217ec22f800903e6010425380170c9a00820f9c5eb03db40ec8a390770905002e005866a83d3002c75c41e180161c0a0eec00b2241076600590ac8393072408241d1889627720e4c7df03d614d40e48b6111ca112c8c341c9828214d400b81a30ede431c2fd849904ce040e6998bb90221026e0cf892880e744cc01c4043a10a026c31080a90a6a15944e7895503f62a2c2d689090e920a5c355822500e63cdc02187d48137040c225809b0a02072204dc53501360284651886f1a9621d430e84d3171210720e4c10302c72a2430485e70c6a0a440008b4104e5040e34f80090c12000436c40a9942e02a4081801702a315c450a41038ada2de455340a9969202a408189e102a215b450741519376181c4f8859b02a20784644415193e2166c7c287ed0ace0d8a081c103088e005a054c0a9020715b44f040a98206005c2f980a88207040c5079159026e2552081c56d12da29ac2af8aa30bde38f414b890281c307ec01040a985fe438c153832f0ace24bc8d540a581521a8a04cc02503f5) (q (ReplayFast.packedGroup 6 0x2c2ef4037801600b455980e7006e40c2074c0011072290c53740df801640a42ef40d98b32258206ac5e113ea23bc3e440bb894e28ec00640a9870e0e5c3fa402f89520192006c02f001a44cc50a408f8ace019202dc46d00c9010e1bb8064801b010c006802103d623644f8859b0d3500be0178038801b112c006402785fe009a017c02f008700340128a0e805f02ec021802f015201940a080e50ede1de434786e3231626ec047864d01b22eac4ff8181030e12940b7805a811f010c01780a9001a1414161860111b243544f84043805e0544032402f811e00bc0898d33001900be00685050086285416184ad0bea1ddc341802f0299016e02d89cf001a141416185f50ef21b8c19f83050e4633f412e8ef512a9023e0218141001a141402d80d9139e28545d582c3095a005c2fa8a170ede1ddc541868f0d0606040a5818b01fa19e40ba4083945633ca021c00d077605044848079004a15945078083175627fc06c837709461a12006c08f0ad6283c02180d52266003206ac08f01aa016c0a081bd121201041dd84a9172d03562b880648177016c4e7408f80b6273c020808f1429000e066817903960e44001811b0cc5023e4fc90c301760eac87880e50ede1d740478595019a283a05dc0bb137603948ae8779142e1b8c3988341060a21244aa8297121102ee50a8271142e02a4253881e80b702ec02d9085142a03945a48a170c021dc44fc804112aa05ac22589f08183002c5b140bb817601ec507844b210a28545a488d913e2166c0bd40bb80b60102047c3ab0b322552043c3e1011d016e2829085142a016c507813712aa00248428a1513fe02ec072405b810e421450a880f048203945a48a170c021dc44fc807b12aa05ac4f8856d07da023c2af807b00ca03943b88b49142e27e4300895502d627c4484880f0eee1a0c02d803901b20ffa047caad0a46117c26f80d505bd021e2829085142a2d2450b85ed0c02430c1d589d7036e1664507807b12a9016e29191f70022113c07b40118a460b3403285b3025600445e740498ada0192017c079121100ae0f791a880470cb4043401580160084306800908be07b2005c00b07ae00ac0058411002a2e7430d800b0d6e005413b80230bd2179c5db8105245500ae0328023001600ac64283bd201e320a015c02b00160f442e8908c8057002c72192428047002c07983d70016023c6458161181d005616d800b801600ac2e7849505722d54633802b0b9e008c24a800b005e0eec0248c8f00b60052005c02308a200ac01785d10bce173c16591ab243a186c1a6800b034e008c22a81ba80b710a44bf404980560ae4642402f8c36008c2b3892f02b609bc228802b0b9e125490e82bb19160304098402b879a008e0118065005e0f0c2f485eb0056112c1cc800b0a263012017c00b0056144c5a1402ba456008e5b2800b0bd217ac0248437005631dc6538399247a0d7436b848f07f22e3c60b909117962ebc01181d1185500ae63b8049001618642f4861b0bd6016c1fc802b0896123c06f8c03081e152c2ac8b8f189608740e38c2b03f6314c12680590cbe05140a0802e81bf002c024805b091e2f2c6658281089e0fe407485e90bce32f41ab8573084a002c21b854b0ab216ac625857d0512317c5668c9880b7002c0448c0e809301942f485eb00b60e64024405b8bd217ac30c802b0016173c22580b920161252005c5cf00161242024c3a107860f04650400b81fe0124918806500b6037c2f485eb00161414225839902720f0c2e7849305a603ec5d4413981d2018c2e78ccb050210ac24982b919320654314887703c1002e07f80df246204e402d8049085e002c2f485e716b1002e03285e70bd6173c1dc84930a96002c1e188d105a6054c5d4400b81d2018c665800b0572326209cc0ff246218642f485eb0732105c809835d07f200ac60b909100462e749158b8f031a09e41428c0e81ff48c403285e90bd631dc0be8399089648aa011c559004501266638c7b2462019406f85e90bd60f0c1e08cab196e0e6420b842f009247b41fc844b172230b4011819281f717ac0a9812080b748c403280ff01be18642f485e70bd6322c28b83c3078203ec6418c8500b605b207fc0df039a03fc63385e90bd6322c0a7806507860f046418c85073210bc02483f9089604e48f68c23158e064e0d088fc829f066407a84510382053c92140ff81fe064c228872901ea186c1a481a5037503fe2f485e70bd601940c980fb08960e6407f8c8a8327186430d81932496076a0e8c25904d103fe1e18c8281bf173c24981d116ca2d4430d85e70bd60b4c59b80ff224a311c5998277168e09644cf80df03a7114403241d196aa054c92041cd8b9e124a0c9c153029e1ca2011c19300462d1c10e8c188047087c011419396a2307c10d8c3482b717a430d81d702b505f65a883c318d9056e14181fa8273320c20b8b84826317a42f381fb027103062f485eb00e7234c09b889880b7016c597406b86161bba032c0650262279a032c06b03ee07d412681cd0be201cc19d80650a3e16844f081d113ca2e9c2ca8439199a1dfc41a8973096e17240ca81d280cb01941d54073839a17c403281f503ee03042b589e5174e146c0be83ab0b2a2c640398973044e056a0bec1cd00ca051e2d083aa80e71eb44b94065839a03042b589e500ca) (ReplayFast.packedGroup 6 0x1de43718234815b03943b780a303d603a2051c04b004100ce02580a3009602b4071859b006503a6071835314fe2802071c04b13dd02b60f58015060214d405682cd181a009c64640ad809603943b780ad00ca038c1bc8567002e2ba401485f90019038e3a0853b0a7e146c2cd856713ed02b600a830101ca1dbc38787410096028c0f580ad029a13140cf853b01c6170c65740e38e8214fc2cd89ee815b03940d1876e81570bfc153823d1e522f42047c0090029012e072808f0156003400a804b0036005c03b87770e7202b43d88a0a815b03943bc86e3007e0c144248a3b093a27348c589b88157023c025860b002a13740a7813107e5023e025860b002a05f4020830110020034047803f14760c144bd82cd1b0d023e0208b4901ca1dbc387853514160c240898449059a009c0b3404b81ca1dbc3a98741002a0eac1028e0f03d60dc405680e300961cb451880ab044e2e0c1ec8419087a03cc07b80be8097012c1d5859501ca1dc4047800c80970eac2ca801509ba04c402540e380020052056c01510b618748e5404b81ca1dbc2f080090095023e2f0820f00ed00fe722800c802b005429a803f01d204da01fc0e307560054120894b0c1603943b786c9015a254c0068171007e4834294822703aa0b9a01fc01501da14d44638241015a254c006864d007e03943bb873903ce019490f860f150e0604020403f802a14d446380e50ede1d042f9803f0a3214a429d8ed3020a254a01fc0150482252c4758535118e07ec2f9808f0c9a03ec006915b02e23ad42088573149200fa047c0150a6a231c4a9808f020b0ddc2238064811f03943b7870f0e8214fc29d86110b86146c239895b0942023a07dc01504821f741f6860b1a360e4c54b40ed802a2d244b08137002a14d4074c44b118d038e00a80e50ede1d045a485351c16269c2f6801501ca1dbc3a08e0b03d6028c2ca860313ae01ce2258040802b03943bc86e301c6141409b876f002a0c0c07480ed0c0e29fc03984df02c203d64a6918b12c103b60718505026e00544a540e981c6141409b80151296038c2828137002e25840718505026e03943bc86e323162532071c0150a6a010418180e309ba03a40a68a3e81d303943b785e102660032071c0e50ee201cc2cd85e101d101ce01081eb06a603943b787f312a1005607690c30a6a038c076813701f6003407287770e72457407a8bfb00e6129c032864d002903d607a889e81f703b404840f58956143a076c0e301da34cc5dc81111c2903b600684cd0c0a03943b780e3214e03943b7925512a61c3c3f584a5007103a63e4800c81c704f4010844b01c6005c07287770e72010400681bb036d038e15380e3027a008444e8a1081c703943b7874101c600840f5820481c7038c32680650896003430280e50eee1ce43b785350bc204dc390875d133616548ae84a717f626ba071c0e50ee202b429a801713162eac0ff40af95c61d72056c0ad01ca1dbc387800d089a074a056c0e50eee1ce423480170082127484781bb001902762cd8782806f281c0104033802e2b8c0bd402d804e144c01381b5178e175401683f301f500b601381ad18b604ec44d921916ba06cc0da80e50ef21b8c3b7870f005a07ec082402d801a000442d8eef14860c141d8833f00ca273422689d2804f00b401381a5027600cc1638923113604b427180e300c900ce01381a1027615648068496805b009c0d0813b02ba0b3401680330bba287444d4033923e24ac8c08263066e464c019801d059600dc0df819d03be125a01bc1df14b500ce13187f5006e0b2c1098032805b009c0d281a1005a0a9c3068aef01ca1dbc38f800d02f628fc2b3852900ca039c071845b037628a43e38040805b0a9c16680f50139009e0d28aef034203943bc86e30eda3fbc2f981af000202b419b802701d229bc0768305080e0cfc006817b1502391453d8630804f009c056892b042e0684056892b2302069457780e50ef21b8c3bb873902760bbc24984e30082069c4dc8a0b23162732013c0ad125606bc0d0801d005a00c415480af03ae43ec0139180815f0aa4056892b066e06bc00080af14ce43ea057c19b0f3902b60d782cd036202b400e82a9211a24bc10580af0e1902b616681af027606ac1088001004202b413b41ab859a06ac1559190835706ac0e081a1027600cc2329126838309ac0d7c1a1035e00340dd8a2909ce01020ddc1370082139c4b041af834a03943bb8739035e01040dbc13715de069c4a941af95de03943bb87390082069c501418784be061a0d3c49d0a11038e577812f01c601020d2c1a10276486422f8a1c834318245a480170012117c34f81f3123e008426f834b14210656273800c832745740c6c30302c1062e36e86db0e3e3fbc7678452830312a45fd417d89ba04aa0bcc47b182d05d60ba817902fa093c7a383c11e9105f67c483c1168905e60ba83c3077e2d141278f4c82eb05e40ba824f1a9a0ef46a441799a5e093c6a341759a620ef469a416d835e223a053c22f0ed20a8457d8bdf077a088a005c00b014d05ae0058a9882c3002c914406d801601b20adc00b11c1054e005905082a3002c479414f80163fd20a6c00b09f5052e00582bc828b002c323413980162ce2098c00b176104ae005904e81ff002c34540fd801640ea07dc00b203103ce005861e81cf)))) (q (q (ReplayFast.packedGroup 6 0x2bbc04f8881016500fe223803f01930334001403f80ca00340488057007e0eac90680bd0a360354019879903d614ec3a3871519620102030c5351bb218145778643056a1c441bb80c9140100fe02b83050aea018201ec03f10f600f2059c0b31401024611e83ab0c06015c18280050122019406b80cd000638ec04e851d009e027c1ba82b481af015c0488065047a0c14030c00d00c200141d58603019a03440018e3b0b2a190c3888041019338ec0018cb1016721ec4e6409f8dde00fa048c4470ace02f411e80cd1c76000c148809f044e015c027809106661102048c3ab0b2a01ee0618aae80af01ec02b82ff026200941378091000e0cc2048c2ff016501ee02b82ff02623134094405785fe0094001860d18120304064823d08a202141d580910af5015638681eb13110016002844b000a015c02a807b010a0e6406b91f31b0e2b9c28a812b053624fa06bc0051a7e110c22b80f6800b035c02a8057060201ec1cc8005010a24fc01140d780aa0014180807b01ae036451888e501b610343528055000a01ec06c8a3103d6015c57789890005036e0a68eb681b310f4180840f0832054c07982a3017e0034555875e81af015c02a830100f6036c00f8af514a903561bb8032800b0c0403d80050429015e02b805581aa0eac02a823701ae03648f98199033a371206cc0d50756115402a823701ae037469f80f681af34fc220405588aa03541d58301029a34fc03d827304de2afc02a8413000e21a206ac44708aa035469f873281ab0c0422a8abf044e1144027856700f6000c21c80bd0aea030a068c0cd0756000c26f878b00c22e22001c003144d031e0018172812f000c04b40938006024a04ac003012902d600180b48187000c0c840bd800628b205dc003176d02be0018228815b000c8ca40a580062cea04ec00315d5026e0018af68123000c56c40858006031a040c003046101de00184ce80e7000c7f6406f80064402030c0031bf1013e00190b08097000c41140498006220a023c00313f500fe0018a72807b000c570403b8006276201bc003138900ce0018a08805b000c3eb402980061fba013c00314690086001895e8037000c4894017800605a423b40158c1a0a9c073400b860a20c2002c6b70149000e00180050066009c00a8017003600dc50180210016288c2f7800d00de17e40278029027600b40b24017802a28a4305801b0002280c0a78017001900ce05e8004804f00140238002802f01240204005800a002c2f98573000a07ec2238020800b000c00b808500ca019c291800b06e200f4030916f0ede1c3c0028a0b133a0032002c003002e0f840028067070a148c10487f5004a002c030916f0122148c305800d01ce116c5a540178006018401280910ada005c0138960802f009404880030a46002c55280610be645bc3bc86e30066005c01d8241054e012c068803e809743144ed403b8ada19240018061001600948b7876f0e3e02445e783d9001a009c4e38171010e2dfc5054027801a01942538a3a802f000c005856d00ca0184012916f0122148c7c28017004e003425387770e72045c2738c2713dd009e0018523216a020200bc9fd0b3e05ea005c00b0abe000c01d8b608017112c013800316c2005c30580010015005e001800d002e483415385dd0abe01040a285670c6a01942538a3b0135009e2af80e1002e0a9c001820d004d00ee01088e5230d009e0018017004e0a9c07287790dc6157c00a8a2901ae274a013cb610ace10b434380c2802f000c01385290c162fac073845b00e6000c294800d002e03942af8015169628a2013c0030c1614a407380030a522d848fb836a8007000c013807b001a03943b785e1026600ec0138013206d00ee001802700f603943b7809d15de012c2f0803b075631bc857896080770eac020807b01ca1dbc2f08b2112a601240064003804e012c07287790dc602b4001803b0756166407a894a800702b404e80270096000c066800d00ee0eac02480d88007009c06680e50ef21b8c3bb87390096027401980af0ada000c032800d025e273450090c517f62642057c027019a40dc056c04b02f6430c04ec025004f02b4051802700960272056c0a3004e28fc6c840a3899a003204ec0e50ee200544b885e1131a190a013c04b004e026e00a8a28804f0eac013809d0896431c3b78015179a026c0bf409d804e431c3b880150182035400640278082012c04e800d09ce3914024891100720c1400a8009004e47cc527409da18e1db47f787710bda012c00a897105fe0a9c0068ffd0b0e15dc4eb409b802a23ba025c169002e1824025844b00421b7c0fd404b8082005c00480e50ee21784006820f02d2005c5a4898109be064a019c04b02d200cc48a4049893a28ea019c04b009202ec019408f909e0032025c015121900ce0208015004a2432011c4e101e500560478015014607ac02589ef06a603943b7804b0bc2166c057401581ca1dbc3a080a303d6005c025809d13fa03943b78033014607ac3a08e0b015a027407186c900960eac00a89b70b8a14ec228809a802b005429a82a71092008c5e840e38096272a056c0e50ede1d0405181eb0066012c056809d1396012c05181eb01ca1dbc3a080ad013a005c4fe804b014607ac072876f0e8202b404e8e0b002a1de407182a700820bb41d540e381ca) (ReplayFast.packedGroup 6 0x6f401880170ae2088401c80410bc618140178ee71a4216d403c84e706561642018c031001e002c899908509be003426d84c50c2a002422f80170aca01dc0408fb7054e015c2994081930206f43028249008228a4273907d17ea25644d689be80ef002c00791330ae2088430a845f001207cc2fe908509be136c04080e7031e0aec03b40818bb6037c80d858a80af03fc56b4031801e44cc22f801d00620bd402b4077837a1914486400f8016002430a845f03e6002c26f800900ee38ec0068605098a003c0b787850d2602540c1403d87363044120810f0489003e00584df0012003c6e3922717c1003e00480bb0016137c004800d09b6187401080771c7618140408037054e0bdc4d19053060a089c007803c810305c404a8da680af15c42df400b97b6002c3c591330195013e09d878b243e0d74418808b009d002e051809f17b6015c040878b243204ec90f811b06e2138c1ae800b17b600240fd815f01762474025804e81032f6c0658e1500ae03ac04f80170102028c00480030042429c39a866f0081002e00b80811c76012c013800b0139015e04f80170102000c5ed878b01960ecc05e851b06e2002432680770146015a04fcbdb08be005404f8e15019648640f1921e813f38ec5ed845f002e027c3c592150702017c06583b3243202f427180090146012c010802705be05541d5409f8c1a38ec008804b0082013c01c802f0146005c02081c3004d027600180110ece1d1431785b90a6d026e273918b061605c40c5408588a2073c8428025000a000c05d80210b3a112c042853f0e8e1c2c07c8046806b00d405d4093812a2dd2043c6010efe1c745de403f807e024c02380870042028c00b8025004e000c30081a90d7a055c00d40938896021e0438601002e009a043c03f004201040088cfb0dba021a032c3c700c902461df8064811b0f04032407580ea0192044c3c300c901e603c806480c3128c032405589360192024c201021500fe00b8035806a00fc024403580aa001401d8027006e0c2c0668e3b0c020044051877f0e3a1b1c0048033001a02d422e82e5006a130a02ac0550756030c05e80a30022009c30080cd1c761d9c3a280cd0006002401985671852019202ac0050076033471d802700aa010403080370616180400880a30efe25cc05a908080c3033400180270c02004430682ff0092477409880c1181202f42628799014a146c0584055801a131c002803b019a38ec0138601002207143bf8305061618ac5f480368023015400280210b3e011c00b80270b3a000c0128041032a18442b683150a0e005c0138055000a00842ce80030b3e011c030802500821cd438f8bcf001a00441ec90bf1ce200ca02ac017004e00ec02a80210b3a167c0018047004a15b40208195062a423c39c86e1010f431400d405580c2015401fc03f1091015600b80270023003401b80b500aa0014010859d0b32167c00183ab008e00941f68041032a00444278087006500462af80bd0be215b403287250e3e1e5439a907b03020c14008803880ab00dc01d80550e4e01b6371918a80ab0154030c3ab0b321654064802080ab00ec1f98055044e47842c7800307b216745bf8021001200ca02ac60b006e0c2c308860105ca1b343cb806100aa41ec2738041004a053c00181a9008d015630885bb0c460152030c30b0c2229b463285bb017a11ac2614055897e1c9c39286cd0f2a3e0a027c16b030901261d5860305fe183400b80cd004e000c71d85950a3a028c3ae87670e6a1d5c02482270872030c05e800d024a011c0a780d100822fec2b38c80809300fc37f402d8a56040443d402984aa006a011c37500c9005e0118635065e005c5a4818c802f00b40118169098a005c2b883ab00aa000a00bc017005213fc1dc8169003e1824016815b0d3e15cc8999085204204740de808d02a2090a00bc61d0c12018432e8633004600b4014850102d2013c8728b2d001a019434f8635002e44cc81081fb22aa0ae415b84150092125200bc635060a2d24016802302d200a434f801680c318d4036869f09c2487c011861d0c1200a4280802d02d2013c87288cf00c2176c60d810717c101860168023165a18245f582b10bfa024a00bc0bd0006031c00b806080db028401680b921e500b60118d93194645744c9806c8047008c06680890059008e34f8609001200040114089819a1a7c3048009000214047178d4b02c61382037c90d12b2444c4e9405781762ca2027c17714720434027405581763c8a024c45b0912029c0f881750091013e83a80e6809323c447d88f5130623da016cc510053157c0148635005a159401f820d0052157c0168565009218cc34f85670f8a03bc02a800280931a7c027402d805a1594025402d8ace00b401486350c661a7c02486ad07ed01262b280bb005207ec31a8633011234ac032860900362b1c03c85570ab200e40a587a506c205e4801402d805215942b3863500360adc6c981fb0c6602241fb8644805315942af80030a0210f431a844f0f8648341d5851d0c061a7c6c98a89009232a401687fb001a00a42638890807f002417f809104de0cbc01f809100ae01bc066809d0006026c2cd8046813b1804013409b8006376490680bd0a3607ac5778b290c26026c5d085db14bd01be02b800503d600fc18283ab019a01bc04e80031bb2)) (q (ReplayFast.packedGroup 6 0x3c008801900c200942a5810903f600740018049007e011c69689190c5200cc69b4025804a00243c7400f8022002c0a380030a96003c00c813503f6009c0848f4c804f152c2a7802f1e4d003e0a3800f003a01e42a58109004d003e0a3801d0a9604240138075001600640fd81470c16000c2d085a70b5217c401e8031007e00ec01a854f012239f47b98143001e38a201ac1fb1e9a3dd47498035040e08b419f81e91b3900f60318147001600640fd85a70b52152c314803d1e9a00d418681dd22a2081c0178f74807b000c2a5854f005e3de40198ef08063152c7e78f450a9e3e7c7b787bb125e3e1a005c1470a9604240a3801d009e00442a5800b00f2012c013cd770a9e00bc6a0400b809e00440058061004b0024483400b8a96051c008800b0b52169c01780270a9e0092017c047031e2a92012c06905ae00740278011049a000c3108d4100ea3d740ec8189061e3dbc01d8031004a0112013c00b0b52169c2d08147003a013c008824d1aee018c03a802f004e3dd2017c03f1f9e3ea418781d8804f0b5c126862109d63e3411b8fa903b2062418780271f9d0076001915480170134008854b028e162c6018ba1154a1634027860b000618840048001001600f4028802f003a23fc4dc807900c201fa026c147009e0044001854b009a163c497823d001200040c78051007623fc4dc807900c2350403f854f091e35da026c6710b120132027c0030071013600c80010505012e004806100090126692854f1a61002e06f800a808f0aec00540038006002a01fc2b7001500ee15c800a803b122c177401380261a7c01c8047007e0934090803b003200440fd801d000a2454030860109ae012c0248e1a8097135c026401d849a00640fd80110072011c01f8121052e01e470881ef1406018434090c48027011c01f812100762bbc006801900962e6412681fb1bf6431400e86dd00261a3c0c3404b80962bbc5cc804d86821b74853890c809709340fd8aef00762e646fd804984b6096473c4047807200b401f81210046004403c8061010500fe01f801516de00640b68edd1cf500fe08a802c807b430409f91d480771794002400f80122e1c2a0800e806f005c48a4013802601ba01ac013164900ce00986f68063004c891402f80262eea001c2d1000500b600989cc804f004c19c4025802606e2011c0131201008600989d2803f004c4a6401b80c2010c032400d802606f2002c0a3000a0064501400580362804001800d0c0a15c42b28a05000a112c4f7401b8036005c505401b802618044e6801b120e254c00ed0a72229006e0098003003a006c30089cd0bc624e4899859502da01ac0168916803b000c00d8505003a15c400185e30c0216543c287390a0a44cc006812717f5007600180130ae2000489981bd0242014446a91650039006e00d8003002614d40008571139a44cc02880130a0a06f400680070136007a003c0ab000e1e6200fc121007222cc00ec07919c9006e00980030aca18844e6800d00360cfc36d8fef05c624da00dc013060a2734424893a803315ac00140158aca000a009d085000500462b88002801f04e4091400ba042000a002c59b0009000e0048002800b008c57e40038016000c00282cd00e5001600580050022003c01b803302b20032001c0a30016001400780190016001404c8019002600740f580150abe000a009cdd90016001400b8011017a007c009801a803f02f400b80270c0200640f58011189e000a009c033002e009c6ec8011002500760058005003215b40fd401b875602b403d4019802e009c3008019008200cc5778dd900221e14392801b011e00da00dc00b000a003a00cc017004a00d400580851c260014090844b04fe02546de401580660044640805a8017002c01d4013801a009429180870081003e00880a30012376400b80270c021dfc3a88fef001e0bf400983ab002a02f41538c12802b028c0098017004e180400880091bb21d9c3a280210036157c1d58bf70005004e120800f80760024005cdd9007d0026005856b0012486490f8437001e0b3408f8b4900261e2c30e80710a05004e004800f1692002c08f9219243e10dc166813b071a0e5c078847d009e033c281400980160024009801500320e341c88387239e00746e380c5003e0fd4101401f8016117c054854101cd0076081801988be00240058013003215242908be10026002c069811c80332dec0fc811d01fa185424240158016002422f860b03ca03f40fc4013801615b45dc800b072e00740078009007a0174009805317c1004e1cb801d0072019c1248a2b003601e41288020801f002c009801d0032007c1cb8bb90c7200540268059001e06f41cb855f05aa3c0468c819701223c0a00ac01300160e5c5f04013801600545f78d33002600e40078009014606f405b80170042011c02080270b3e00bc04981c2802b002c004801500be00c42908b7b0a9100c600a801300f9005608e801380260464018401388be003c005813b1526005490f8013001234cc5f08a95203602a42c580af196500c600b845f001e002c09d8a93002a487c90c84370012004c05b80310c161854888847f017e2b448918e828063003c005813b1526117c00a804b176a0124131858b012e02f2007c56d0017002422f800b0c2a131426d800d09be003c842913303e6) (q (ReplayFast.packedGroup 4 0x2c632806d0f2d001e0278009000a18040018141002a00a4483890f000e004c2e088eb01822412003c00900060504006816d0805001601b80038022002400380050032000c01c80791cf6048404140078012001400c8a03000600e40088060800b002400b8015002200145058a2f0086146c00380030072018400787130e8a14dc30884490d09003e004801723f6282a003c011000601e401c40058012004400a8001000600e403c8005001e254c50280071679003e0028011000600e403c80150002010c030800f12b6146c00d85370c220074342401b800600e43a3871523f5003e6d580078d4e00aa002c011000600e403c8015000a028c0048003007228140218061000214d42bd83ab000e2dbc00789c0800b00240088003007201e4000801f00360c1418580050012000c01c804300c215ec1d5884911661a1200dc0090022002c63287930df6000c01c80790036001200fc00b0be2000400f830b0391007e00484c50262292a000c0090002007c001801280030064001800900720084011802d0022010c03c8061000201444a48d6f01e619941cc841b16a5009648a917300450076004801324a9003e340918a8017000c01c854b028e002c008800f021200640fd800300c2009400e81490112023470b8f4700122e1a00ec00b028e) (ReplayFast.packedGroup 1 0x5400380090002001430080110006241c02a8029008217042258904800f000c4874001800e000400286210006009447f8015121e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33946 : (runProg 6 (evenMask 217) (s33946,get4 s33946 0) p33946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h109 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33946 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4266 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R (R Z5375 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1943,(R (R Z6312 u16 16) u28 28),Z1943,Z1943⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7071 u16 16) u88 88),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z165,Z4666,Z165,Z165⟩,⟨(R u7 Z1139 7),Z5642,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u108 108),(R Z6536 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3434,(R Z7234 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),Z5781,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2446 107),Z6757,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3661,(R (R Z7445 u16 16) u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z5262,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1740,(R Z6057 u88 88),Z1740,Z1740⟩,⟨Z2741,Z6884,Z2741,Z2741⟩,⟨Z3874,(R Z7646 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4307 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5402 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z6360 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,(R Z7097 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4785 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5681 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2256,Z6602,Z2256,Z2256⟩,⟨Z3503,(R Z7298 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5114 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u91 Z1584 91),Z5859,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2535 121),(R (R Z6789 u16 16) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z7491 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z745 71),Z5297,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R Z6128 u88 88),Z1764,Z1764⟩,⟨Z2836,Z6911,Z2836,Z2836⟩,⟨Z3994,(R Z7705 u88 88),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4475,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z5525,Z1067,Z1067⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6416,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3322,(R Z7129 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z315 7),Z4843,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1384 91),Z5701,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2319,Z6664,Z2319,Z2319⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩,⟨⟨Z546,(R (R Z5170 u84 84) u109 109),Z546,Z546⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5968,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R Z6814 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3776,Z7532,Z3776,Z3776⟩⟩,⟨⟨Z809,(R (R Z5335 u26 26) u90 90),Z809,Z809⟩,⟨Z1827,(R Z6196 u28 28),Z1827,Z1827⟩,⟨(R u57 Z2943 57),(R Z6955 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z7753 u28 28) u119 119),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4562,Z88,Z88⟩,⟨(R Z1098 u30 30),Z5577,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6480 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R Z7188 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z333 71),Z4883,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1469 u30 30),Z5736,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2396 u78 78) u109 109),(R Z6727 u108 108),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3618,(R (R Z7401 u16 16) u28 28),Z3618,Z3618⟩⟩,⟨⟨Z589,(R (R Z5207 u26 26) u90 90),Z589,Z589⟩,⟨(R u65 Z1694 65),Z6006,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2694 116),(R (R Z6844 u28 28) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3824,(R Z7589 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z6264,Z1888,Z1888⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7019,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4207,(R Z7827 u108 108),Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4276 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R Z5380 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1950 u40 40),(R Z6324 u16 16),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7075 u16 16),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z189,Z4704,Z189,Z189⟩,⟨(R u7 Z1146 7),Z5657,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2226 107),(R Z6548 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3445,(R (R Z7253 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1556,Z5788,Z1556,Z1556⟩,⟨(R (R Z2477 u16 16) u64 64),Z6765,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3675,(R Z7454 u16 16),Z3675,Z3675⟩⟩,⟨⟨Z705,Z5270,Z705,Z705⟩,⟨Z1749,Z6068,Z1749,Z1749⟩,⟨Z2764,Z6888,Z2764,Z2764⟩,⟨Z3878,Z7660,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5407 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6380,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z7103 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z285,(R (R Z4789 u26 26) u90 90),Z285,Z285⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5686 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2260,(R Z6616 u108 108),Z2260,Z2260⟩,⟨Z3512,(R (R Z7303 u16 16) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z493,(R Z5132 u84 84),Z493,Z493⟩,⟨Z1589,Z5898,Z1589,Z1589⟩,⟨(R u121 Z2544 121),(R Z6795 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3753,Z7505,Z3753,Z3753⟩⟩,⟨⟨(R u71 Z751 71),Z5305,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1789 u43 43),Z6138,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2843,Z6920,Z2843,Z2843⟩,⟨(R Z4018 u109 109),(R (R Z7714 u88 88) u108 108),(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,Z5538,Z1074,Z1074⟩,⟨(R u104 Z2069 104),Z6428,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3333,Z7145,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z320 71),Z4849,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5709 u109 109),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u62 Z2354 62),(R Z6692 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3591,(R (R Z7349 u88 88) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z561,(R Z5189 u84 84),Z561,Z561⟩,⟨(R (R Z1654 u88 88) u128 128),Z5976,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2611 u118 118),Z6822,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3783,(R Z7542 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5340 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1845 104),Z6212,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2948 57),Z6975,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4150 u84 84),(R (R (R Z7765 u28 28) u108 108) u119 119),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5588,Z1108,Z1108⟩,⟨Z2136,(R (R Z6496 u28 28) u88 88),Z2136,Z2136⟩,⟨Z3386,(R Z7196 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),Z4899,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1474,Z5746,Z1474,Z1474⟩,⟨Z2405,Z6736,Z2405,Z2405⟩,⟨Z3633,(R (R Z7412 u16 16) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z596 u108 108),Z5247,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1701 65),Z6020,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2700 116),Z6850,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3835,(R Z7594 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z859,(R (R Z5359 u26 26) u90 90),Z859,Z859⟩,⟨Z1897,Z6284,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7038 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4232,(R (R Z7850 u108 108) u119 119),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4286 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,(R (R (R Z5392 u26 26) u90 90) u109 109),Z956,Z956⟩,⟨Z1957,(R (R Z6336 u16 16) u108 108),Z1957,Z1957⟩,⟨(R u62 Z3191 62),(R Z7084 u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z194,(R Z4754 u84 84),Z194,Z194⟩,⟨(R u71 Z1169 71),(R Z5664 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z6568 u28 28) u119 119),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3454,(R Z7268 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z436,(R (R (R Z5084 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨(R Z1574 u27 27),(R Z5833 u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u104 Z2482 104),(R Z6775 u108 108),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3710,(R Z7462 u16 16),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z722 7),Z5276,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z6090,Z1755,Z1755⟩,⟨(R Z2770 u118 118),Z6892,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3882,(R Z7682 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4408,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R (R Z5413 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6400 u119 119),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3235 u64 64),Z7111,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4794 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1368 91),Z5691,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2266 u43 43),(R Z6628 u119 119),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3521,Z7308,Z3521,Z3521⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5142 u84 84),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1594,(R Z5950 u119 119),Z1594,Z1594⟩,⟨(R u121 Z2551 121),Z6799,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3757,(R Z7514 u88 88),Z3757,Z3757⟩⟩,⟨⟨Z801,Z5312,Z801,Z801⟩,⟨(R u107 Z1796 107),Z6160,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u57 Z2935 57),(R (R Z6936 u16 16) u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4030,(R (R Z7727 u88 88) u108 108),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4524 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z5547,Z1079,Z1079⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6448 u119 119),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3352,Z7152,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z325 71),Z4861,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1430 91),Z5713,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u62 Z2362 62),Z6713,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3608,(R Z7366 u108 108),Z3608,Z3608⟩⟩,⟨⟨Z574,(R (R Z5197 u26 26) u90 90),Z574,Z574⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5986 u88 88),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R Z2634 u52 52),(R Z6831 u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3801,(R Z7561 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5345 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1854 116),(R Z6236 u16 16),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2953 121),(R Z6986 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4174 u84 84),(R Z7783 u108 108),(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4627 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5596,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2151,(R Z6508 u88 88),Z2151,Z2151⟩,⟨Z3417,Z7209,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z365 71),(R Z5063 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1484,(R Z5766 u109 109),Z1484,Z1484⟩,⟨(R Z2426 u43 43),Z6742,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3644,(R (R Z7419 u16 16) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u14 Z609 14),Z5252,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1712,Z6031,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6860,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3860,Z7605,Z3860,Z3860⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5365 u26 26) u90 90) u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1920,(R Z6298 u16 16),Z1920,Z1920⟩,⟨(R u57 Z3029 57),(R Z7053 u16 16),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4294 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R (R Z5397 u26 26) u90 90),Z971,Z971⟩,⟨(R u104 Z1965 104),Z6350,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3205 126),Z7089,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4774,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1194,Z5668,Z1194,Z1194⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6586 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3491,(R (R Z7289 u108 108) u119 119),Z3491,Z3491⟩⟩,⟨⟨Z470,(R (R Z5107 u84 84) u109 109),Z470,Z470⟩,⟨(R u91 Z1580 91),Z5846,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2507,(R (R Z6783 u16 16) u28 28),Z2507,Z2507⟩,⟨Z3729,(R Z7471 u16 16),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z736 71),(R Z5291 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,(R Z6111 u16 16),Z1759,Z1759⟩,⟨(R u62 Z2781 62),(R Z6897 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3895,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4420,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z5520,Z1054,Z1054⟩,⟨(R u104 Z2057 104),(R Z6409 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3317,(R Z7120 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z304 7),Z4838,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1373 91),Z5696,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2310,Z6644,Z2310,Z2310⟩,⟨Z3528,Z7314,Z3528,Z3528⟩⟩,⟨⟨(R u107 Z526 107),(R Z5153 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1603,Z5960,Z1603,Z1603⟩,⟨(R Z2582 u52 52),(R Z6808 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3762,(R Z7523 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z5330 u26 26) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1814,(R Z6176 u16 16),Z1814,Z1814⟩,⟨(R u57 Z2939 57),(R Z6940 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4122 u84 84),(R (R Z7744 u28 28) u108 108),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4539,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5562 u109 109),Z1088,Z1088⟩,⟨(R u104 Z2078 104),Z6468,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3359,(R (R Z7169 u108 108) u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z329 71),Z4867,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1458,(R Z5730 u109 109),Z1458,Z1458⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6720 u88 88),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3613,(R Z7392 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z580,(R (R Z5202 u26 26) u90 90),Z580,Z580⟩,⟨(R u1 Z1672 1),Z5996,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),(R Z6839 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3808,(R Z7581 u88 88),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5350 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z6252 u88 88),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z7002,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4187 u84 84),(R Z7812 u108 108),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨Z161,(R Z4647 u109 109),Z161,Z161⟩,⟨Z1129,Z5615,Z1129,Z1129⟩,⟨Z2162,(R (R Z6520 u88 88) u108 108),Z2162,Z2162⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z389 1),(R Z5068 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,Z5773,Z1498,Z1498⟩,⟨(R u107 Z2434 107),(R Z6749 u16 16),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3651,(R (R (R Z7434 u16 16) u28 28) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5257,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1729,(R Z6044 u16 16),Z1729,Z1729⟩,⟨Z2723,(R Z6868 u119 119),Z2723,Z2723⟩,⟨Z3864,(R Z7627 u108 108),Z3864,Z3864⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5369 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R (R Z6306 u16 16) u88 88),Z1924,Z1924⟩,⟨(R (R Z3094 u28 28) u64 64),Z7065,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4271 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5376 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),(R Z6316 u16 16),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7072 u16 16) u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z166,Z4668,Z166,Z166⟩,⟨(R u7 Z1141 7),Z5649,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u108 108),(R Z6538 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3437,(R Z7242 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5782,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2451 u109 109),Z6758,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3663,(R (R Z7446 u16 16) u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z5264,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1743,(R Z6060 u88 88),Z1743,Z1743⟩,⟨Z2743,Z6885,Z2743,Z2743⟩,⟨Z3875,(R (R Z7648 u28 28) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4308 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5403 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z6362 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3228,Z7099,Z3228,Z3228⟩⟩,⟨⟨Z247,(R (R Z4786 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1207 u56 56),(R Z5682 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2257,Z6604,Z2257,Z2257⟩,⟨Z3505,(R Z7299 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R Z490 u90 90),(R Z5127 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1585 91),Z5862,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2538 121),(R (R Z6792 u16 16) u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,Z7494,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z746 71),Z5299,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z6130 u28 28),Z1765,Z1765⟩,⟨Z2838,(R Z6913 u108 108),Z2838,Z2838⟩,⟨Z4002,(R Z7706 u88 88),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4486,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,Z5526,Z1070,Z1070⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6420,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3323,(R Z7131 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z317 7),Z4845,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5703,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2320,(R Z6669 u119 119),Z2320,Z2320⟩,⟨Z3547,(R Z7339 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z548,(R (R Z5171 u84 84) u109 109),Z548,Z548⟩,⟨Z1635,(R Z5970 u16 16),Z1635,Z1635⟩,⟨(R u116 Z2590 116),(R Z6818 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3778,Z7533,Z3778,Z3778⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5336 u26 26) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1833,Z6200,Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4134 u84 84),(R (R Z7755 u28 28) u108 108),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),Z5580,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,(R Z7189 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z334,Z4887,Z334,Z334⟩,⟨(R Z1470 u30 30),Z5739,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z6732,Z2401,Z2401⟩,⟨Z3619,(R Z7404 u16 16),Z3619,Z3619⟩⟩,⟨⟨Z593,(R Z5227 u109 109),Z593,Z593⟩,⟨(R u65 Z1695 65),Z6008,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2695 116),(R (R Z6847 u28 28) u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3825,(R Z7590 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5356 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z6268,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7023 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4212,(R Z7831 u119 119),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u27 27),(R (R Z5381 u26 26) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z1951 104),(R Z6326 u16 16),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7076 u16 16),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z190 u84 84),Z4716,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),Z5659,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2228 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3447,Z7259,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,(R Z5828 u109 109),Z1557,Z1557⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R Z6769 u28 28),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3677,(R Z7455 u16 16),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z716 7),Z5271,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,Z6076,Z1750,Z1750⟩,⟨(R (R Z2766 u118 118) u119 119),Z6889,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3879,(R Z7663 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4391 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z5408 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z6386 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3232 u64 64),(R Z7106 u119 119),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z289,(R (R (R Z4791 u26 26) u90 90) u109 109),Z289,Z289⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5687,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2261,Z6618,Z2261,Z2261⟩,⟨Z3515,(R Z7304 u16 16),Z3515,Z3515⟩⟩,⟨⟨(R Z514 u27 27),(R Z5134 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1590 91),(R Z5910 u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2547 121),(R Z6796 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z7506,Z3754,Z3754⟩⟩,⟨⟨Z790,Z5306,Z790,Z790⟩,⟨(R Z1790 u43 43),Z6144,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2848 u56 56),(R Z6921 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4022,(R Z7715 u88 88),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4511,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5543 u109 109),Z1075,Z1075⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6434 u108 108),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),(R Z4851 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5710,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u62 Z2356 62),(R (R Z6698 u108 108) u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3595,(R Z7356 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5194 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1655 u128 128),Z5978,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2613,Z6823,Z2613,Z2613⟩,⟨Z3784,Z7546,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5341 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 Z1847 116),(R Z6218 u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2950 121),Z6976,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4162 u84 84),Z7769,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4587,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,(R Z5590 u109 109),Z1110,Z1110⟩,⟨Z2140,(R Z6500 u88 88),Z2140,Z2140⟩,⟨Z3388,(R (R Z7198 u16 16) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1475,Z5748,Z1475,Z1475⟩,⟨Z2417,(R Z6737 u88 88),Z2417,Z2417⟩,⟨Z3637,(R (R Z7413 u16 16) u28 28),Z3637,Z3637⟩⟩,⟨⟨(R Z597 u108 108),Z5248,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1703 65),(R Z6028 u119 119),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6852 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3854,(R (R Z7596 u28 28) u119 119),Z3854,Z3854⟩⟩,⟨⟨Z864,(R (R Z5361 u26 26) u90 90),Z864,Z864⟩,⟨Z1900,(R Z6292 u119 119),Z1900,Z1900⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7040,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4288 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5393 u26 26) u90 90) u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1959,(R Z6340 u16 16),Z1959,Z1959⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7085 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4766 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5665,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6572,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3456,(R Z7274 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z440,(R (R (R Z5086 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨Z1577,(R Z5837 u109 109),Z1577,Z1577⟩,⟨(R u104 Z2489 104),(R Z6779 u16 16),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3712,(R (R Z7464 u16 16) u108 108),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z723 7),(R Z5285 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z6092,Z1756,Z1756⟩,⟨(R Z2771 u119 119),Z6893,(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3883,(R (R Z7684 u108 108) u119 119),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4414,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1047,(R (R Z5414 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z6404,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3258 u119 119) u123 123) u128 128),Z7112,(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R (R Z3258 u119 119) u123 123) u128 128)⟩⟩,⟨⟨Z296,(R (R Z4795 u26 26) u90 90),Z296,Z296⟩,⟨(R u91 Z1369 91),Z5692,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2267 u43 43),Z6632,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3522,(R Z7309 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5146 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1595,Z5954,Z1595,Z1595⟩,⟨Z2556,Z6800,Z2556,Z2556⟩,⟨Z3758,(R Z7515 u88 88),Z3758,Z3758⟩⟩,⟨⟨Z802,(R (R Z5327 u26 26) u90 90),Z802,Z802⟩,⟨(R u107 Z1799 107),(R Z6168 u119 119),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2936 57),(R Z6937 u16 16),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4042,(R Z7735 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4528,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1080,(R Z5559 u109 109),Z1080,Z1080⟩,⟨(R u104 Z2074 104),(R Z6452 u88 88),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3353,Z7155,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z326 71),Z4862,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1439,Z5715,Z1439,Z1439⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6716 u16 16),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3609,Z7370,Z3609,Z3609⟩⟩,⟨⟨Z575,(R (R Z5198 u26 26) u90 90),Z575,Z575⟩,⟨Z1659,(R Z5988 u88 88),Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R Z6832 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,(R Z7568 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5346 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6240,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2958 121),(R (R Z6988 u88 88) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4176 u84 84),(R Z7791 u108 108),(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4635 u109 109),Z141,Z141⟩,⟨(R (R Z1126 u88 88) u118 118),Z5606,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2157,(R Z6510 u88 88),Z2157,Z2157⟩,⟨Z3418,(R Z7211 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5065 u84 84) u109 109),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1487,(R Z5767 u109 109),Z1487,Z1487⟩,⟨(R Z2427 u43 43),(R Z6744 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3645,(R Z7427 u16 16),Z3645,Z3645⟩⟩,⟨⟨Z615,Z5253,Z615,Z615⟩,⟨Z1723,Z6032,Z1723,Z1723⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6862 u119 119),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3861,(R Z7608 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5366 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1921 u109 109),(R Z6300 u16 16),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z3071,Z7060,Z3071,Z3071⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4295 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R (R Z5398 u26 26) u90 90),Z973,Z973⟩,⟨Z1968,Z6352,Z1968,Z1968⟩,⟨(R u126 Z3206 126),(R Z7091 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4777,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1199,Z5670,Z1199,Z1199⟩,⟨Z2253,(R Z6588 u108 108),Z2253,Z2253⟩,⟨Z3498,(R Z7294 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z481,(R Z5108 u84 84),Z481,Z481⟩,⟨Z1581,Z5852,Z1581,Z1581⟩,⟨(R u57 Z2509 57),(R Z6785 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3732,(R (R Z7473 u16 16) u119 119),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z739 71),Z5292,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,(R Z6112 u16 16),Z1760,Z1760⟩,⟨(R u62 Z2789 62),Z6898,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3983,(R Z7698 u88 88),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4439 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,Z5521,Z1056,Z1056⟩,⟨(R u104 Z2058 104),(R Z6410 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3318,(R Z7121 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z306 7),Z4839,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1375 91),Z5697,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2313,(R Z6652 u119 119),Z2313,Z2313⟩,⟨Z3531,(R Z7322 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5156 u84 84),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨(R Z2584 u52 52),Z6810,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3763,(R Z7524 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5332 u26 26) u90 90) u109 109),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,⟨(R u57 Z2940 57),(R (R Z6942 u16 16) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4123 u84 84),(R (R Z7747 u28 28) u119 119),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,(R Z5565 u109 109),Z1089,Z1089⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨Z3372,(R Z7173 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z330 71),(R Z4879 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1459,(R Z5731 u109 109),Z1459,Z1459⟩,⟨(R u126 Z2386 126),(R Z6721 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3614,(R (R Z7394 u108 108) u119 119),Z3614,Z3614⟩⟩,⟨⟨Z583,(R (R Z5203 u26 26) u90 90),Z583,Z583⟩,⟨(R u1 Z1674 1),Z6000,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2655,(R Z6840 u28 28),Z2655,Z2655⟩,⟨Z3809,(R Z7582 u88 88),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5351 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,(R Z6256 u28 28),Z1873,Z1873⟩,⟨(R u121 Z2962 121),Z7003,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4191 u26 26) u90 90),(R (R Z7814 u108 108) u119 119),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z162,(R Z4648 u109 109),Z162,Z162⟩,⟨(R u7 Z1132 7),Z5633,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z6522 u88 88),Z2171,Z2171⟩,⟨Z3427,Z7221,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R Z5069 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,Z5775,Z1499,Z1499⟩,⟨Z2435,Z6751,Z2435,Z2435⟩,⟨Z3654,(R (R Z7437 u16 16) u88 88),Z3654,Z3654⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5258,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1734,Z6048,Z1734,Z1734⟩,⟨Z2729,(R Z6870 u108 108),Z2729,Z2729⟩,⟨Z3866,(R Z7636 u88 88),Z3866,Z3866⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5371 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1930,(R (R Z6308 u16 16) u88 88),Z1930,Z1930⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7068 u16 16),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4274 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5377 u26 26) u90 90),Z917,Z917⟩,⟨(R Z1948 u40 40),(R Z6318 u16 16),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7073 u16 16),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z182,Z4679,Z182,Z182⟩,⟨(R u7 Z1143 7),Z5653,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R Z6542 u28 28),Z2187,Z2187⟩,⟨Z3439,(R (R Z7244 u88 88) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z5784,Z1553,Z1553⟩,⟨Z2454,(R Z6760 u108 108),Z2454,Z2454⟩,⟨Z3665,(R (R Z7447 u16 16) u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5266,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1744,(R Z6062 u28 28),Z1744,Z1744⟩,⟨Z2744,(R Z6886 u16 16),Z2744,Z2744⟩,⟨Z3876,Z7654,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4309 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5404 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z6364 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3229,Z7100,Z3229,Z3229⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4787 u26 26) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1235,(R Z5683 u109 109),Z1235,Z1235⟩,⟨Z2258,Z6608,Z2258,Z2258⟩,⟨Z3506,(R Z7300 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5128 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u91 Z1586 91),Z5871,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2541 121),Z6793,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,Z7495,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z748 71),Z5301,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u43 43),(R Z6132 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2839,(R Z6917 u16 16),Z2839,Z2839⟩,⟨Z4004,(R (R Z7708 u88 88) u108 108),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4487,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,Z5530,Z1072,Z1072⟩,⟨(R u104 Z2067 104),Z6424,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3326,Z7139,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z318 71),Z4847,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5704,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2348,(R Z6672 u119 119),Z2348,Z2348⟩,⟨Z3550,(R Z7346 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z550,(R Z5183 u84 84),Z550,Z550⟩,⟨Z1638,(R Z5972 u16 16),Z1638,Z1638⟩,⟨Z2596,(R Z6819 u28 28),Z2596,Z2596⟩,⟨Z3780,(R Z7535 u108 108),Z3780,Z3780⟩⟩,⟨⟨Z811,(R (R Z5338 u26 26) u90 90),Z811,Z811⟩,⟨(R (R Z1843 u40 40) u52 52),Z6202,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z2946 57),Z6964,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4142 u84 84),(R (R Z7758 u28 28) u119 119),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4567,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),Z5583,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6492 u119 119),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3384,(R (R Z7192 u16 16) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z335 7),Z4888,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1471 u30 30),Z5741,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2403,(R Z6733 u16 16),Z2403,Z2403⟩,⟨Z3620,(R Z7405 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R Z594 u108 108),Z5231,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1698 65),(R Z6014 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6848,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3830,(R Z7591 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5357 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z6272,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7031 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4215,(R Z7837 u108 108),Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u27 27),(R (R (R Z5390 u26 26) u90 90) u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1952 104),(R Z6328 u16 16),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7078 u16 16) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z191 u84 84),Z4732,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1149 7),Z5661,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2230 107),(R Z6560 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3451,(R Z7261 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1563,(R Z5830 u109 109),Z1563,Z1563⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z6772,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3707,(R (R Z7457 u16 16) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z719 7),Z5273,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,Z6080,Z1752,Z1752⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6890 u88 88),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3880,(R Z7669 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4392 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,(R (R Z5410 u26 26) u90 90),Z1041,Z1041⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6390,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z3233 u64 64),(R Z7107 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z292,(R (R Z4792 u26 26) u90 90),Z292,Z292⟩,⟨(R u121 Z1279 121),Z5688,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2262,Z6620,Z2262,Z2262⟩,⟨Z3517,(R (R Z7306 u16 16) u119 119),Z3517,Z3517⟩⟩,⟨⟨(R Z515 u43 43),(R Z5136 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 Z1591 91),Z5930,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2548 121),Z6797,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3755,(R Z7508 u108 108),Z3755,Z3755⟩⟩,⟨⟨Z791,Z5308,Z791,Z791⟩,⟨(R Z1791 u43 43),Z6148,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2849 u56 56),Z6926,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4024,(R (R Z7717 u88 88) u119 119),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4512,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5544,Z1076,Z1076⟩,⟨(R u104 Z2071 104),(R Z6436 u108 108),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3341,(R Z7148 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z322 71),Z4857,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1426 91),Z5711,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z6700 u108 108) u119 119),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3596,(R (R Z7358 u28 28) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5195 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5980,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2630,(R Z6825 u108 108),Z2630,Z2630⟩,⟨Z3787,(R Z7548 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5342 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6224,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 Z2951 121),(R Z6978 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4170 u84 84),(R Z7772 u108 108),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4588,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,Z5591,Z1119,Z1119⟩,⟨Z2145,(R Z6502 u88 88),Z2145,Z2145⟩,⟨Z3390,(R Z7204 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z362 71),(R Z5059 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1476,Z5752,Z1476,Z1476⟩,⟨(R Z2423 u43 43),(R Z6738 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3641,(R Z7416 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R Z598 u108 108),(R Z5250 u109 109),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1704 65),Z6029,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6856,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3858,Z7599,Z3858,Z3858⟩⟩,⟨⟨Z868,(R (R Z5362 u26 26) u90 90),Z868,Z868⟩,⟨Z1903,(R Z6294 u16 16),Z1903,Z1903⟩,⟨(R u57 Z3019 57),Z7045,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4291 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z961 91),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z1961 104),(R (R Z6345 u16 16) u119 119),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3198 126),Z7087,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4768 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5666,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6576,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3458,(R Z7279 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1578 u27 27),Z5842,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u104 Z2495 104),(R Z6780 u16 16),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3713,(R Z7468 u16 16),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z725 7),(R Z5287 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z6100 u119 119),Z1757,Z1757⟩,⟨(R u62 Z2777 62),Z6894,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3885,(R (R Z7691 u28 28) u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,Z4416,Z35,Z35⟩,⟨Z1049,(R (R Z5417 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z6406 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),(R Z7114 u108 108),(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4797 u26 26) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1370 91),Z5693,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2304,(R Z6638 u108 108),Z2304,Z2304⟩,⟨Z3524,(R Z7310 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u107 Z523 107),(R Z5151 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u91 Z1597 91),Z5956,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,(R Z6802 u108 108),Z2560,Z2560⟩,⟨Z3759,(R Z7516 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z803,(R (R Z5328 u26 26) u90 90),Z803,Z803⟩,⟨(R u107 Z1805 107),Z6172,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2937 57),(R Z6938 u16 16),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4046,(R (R Z7737 u28 28) u108 108),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5560 u109 109),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6456 u28 28),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3355,(R Z7159 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z327 71),Z4864,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5716,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2365 62),Z6717,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3610,(R Z7379 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z577,(R (R (R Z5200 u26 26) u90 90) u109 109),Z577,Z577⟩,⟨(R u1 Z1663 1),(R Z5990 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2642 116),(R Z6833 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3805,Z7572,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5347 u26 26) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1857 104),Z6244,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2959 121),(R Z6995 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4182 u84 84),Z7797,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨Z159,(R Z4636 u109 109),Z159,Z159⟩,⟨(R Z1127 u118 118),Z5610,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2159,(R Z6512 u88 88),Z2159,Z2159⟩,⟨Z3422,(R Z7216 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5066 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1495,Z5768,Z1495,Z1495⟩,⟨(R u107 Z2432 107),Z6745,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3647,(R Z7428 u16 16),Z3647,Z3647⟩⟩,⟨⟨Z625,Z5254,Z625,Z625⟩,⟨Z1724,(R Z6041 u16 16),Z1724,Z1724⟩,⟨Z2719,Z6863,Z2719,Z2719⟩,⟨Z3862,(R Z7614 u108 108),Z3862,Z3862⟩⟩,⟨⟨Z897,(R (R Z5367 u26 26) u90 90),Z897,Z897⟩,⟨(R Z1922 u109 109),(R Z6301 u16 16),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7062,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4296 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R (R Z5399 u26 26) u90 90),Z976,Z976⟩,⟨(R Z1975 u118 118),Z6356,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3209 126),Z7095,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4782,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,Z5671,Z1203,Z1203⟩,⟨Z2254,Z6592,Z2254,Z2254⟩,⟨Z3500,(R Z7295 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5110 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1582,Z5856,Z1582,Z1582⟩,⟨(R u57 Z2512 57),(R Z6786 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,(R (R Z7475 u16 16) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z740 71),Z5294,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,Z6114,Z1761,Z1761⟩,⟨(R u62 Z2790 62),(R Z6900 u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R Z3986 u26 26) u90 90),(R Z7699 u88 88),(R (R Z3986 u26 26) u90 90),(R (R Z3986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,Z5522,Z1058,Z1058⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6411 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3319,(R Z7122 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z308 7),(R Z4841 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1378 91),Z5698,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2316,(R Z6658 u108 108),Z2316,Z2316⟩,⟨Z3534,Z7326,Z3534,Z3534⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5167 u84 84) u109 109),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5964,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z6811,Z2585,Z2585⟩,⟨Z3764,(R Z7525 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z5333 u26 26) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1820,Z6188,Z1820,Z1820⟩,⟨(R u57 Z2941 57),(R Z6949 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4124 u84 84),(R (R Z7750 u28 28) u108 108),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4552,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1092,Z5573,Z1092,Z1092⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z331 71),(R Z4881 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,Z5732,Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6724,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3615,(R Z7398 u16 16),Z3615,Z3615⟩⟩,⟨⟨Z584,(R (R Z5204 u26 26) u90 90),Z584,Z584⟩,⟨(R u65 Z1689 65),Z6002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2665 u119 119) u123 123),(R Z6841 u28 28),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,⟨Z3818,(R (R Z7584 u88 88) u108 108),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5352 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z6260,Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z7005 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4192 u26 26) u90 90),Z7820,(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z163,Z4651,Z163,Z163⟩,⟨(R u7 Z1135 7),Z5634,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R Z6524 u88 88),Z2180,Z2180⟩,⟨Z3428,(R Z7223 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R Z5072 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),Z5777,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2437,(R Z6754 u28 28),Z2437,Z2437⟩,⟨Z3656,(R (R Z7438 u16 16) u88 88),Z3656,Z3656⟩⟩,⟨⟨(R Z651 u109 109),(R Z5260 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1736,Z6052,Z1736,Z1736⟩,⟨Z2735,(R Z6878 u108 108),Z2735,Z2735⟩,⟨Z3868,(R Z7637 u88 88),Z3868,Z3868⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5372 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R (R Z6310 u16 16) u28 28),Z1931,Z1931⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z7069 u16 16),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4275 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u27 27),(R (R Z5378 u26 26) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1949,(R Z6320 u16 16),Z1949,Z1949⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7074 u16 16),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z188 u84 84),Z4691,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5655 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u108 108),(R Z6546 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3443,(R Z7251 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1555,Z5785,Z1555,Z1555⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6764 u16 16),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3668,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z5267,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1746,(R Z6064 u28 28),Z1746,Z1746⟩,⟨Z2745,Z6887,Z2745,Z2745⟩,⟨Z3877,(R Z7656 u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4311 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5406 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6368,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3230,Z7101,Z3230,Z3230⟩⟩,⟨⟨Z270,(R (R Z4788 u26 26) u90 90),Z270,Z270⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5685 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2259,(R Z6614 u108 108),Z2259,Z2259⟩,⟨Z3509,(R Z7301 u16 16),Z3509,Z3509⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5130 u84 84) u109 109),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1588,Z5878,Z1588,Z1588⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7497 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z749 71),Z5302,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨Z2842,Z6918,Z2842,Z2842⟩,⟨Z4010,(R Z7712 u88 88),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1073,Z5536,Z1073,Z1073⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6426,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3328,(R Z7141 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z319 71),Z4848,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5707,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u62 Z2351 62),(R Z6690 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3589,(R Z7347 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z555,(R Z5188 u84 84),Z555,Z555⟩,⟨Z1644,Z5974,Z1644,Z1644⟩,⟨(R u116 Z2602 116),Z6821,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3782,Z7539,Z3782,Z3782⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5339 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6208,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4146 u84 84),(R (R Z7763 u28 28) u108 108),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,Z5586,Z1107,Z1107⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6494 u28 28) u88 88),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3385,(R Z7195 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),Z4893,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1472 u30 30),Z5742,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,Z6735,Z2404,Z2404⟩,⟨Z3632,(R (R Z7407 u16 16) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z595 u108 108),Z5234,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1700 65),(R Z6016 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6849,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3833,(R (R Z7593 u28 28) u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5358 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,(R Z6280 u108 108),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7033 u108 108) u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4227,(R (R Z7839 u108 108) u119 119),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u104 Z1954 104),(R (R Z6334 u16 16) u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 Z3181 62),(R (R Z7081 u16 16) u119 119),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1167 71),Z5662,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2233 107),(R (R Z6566 u28 28) u119 119),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3452,Z7265,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1569,(R Z5831 u109 109),Z1569,Z1569⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z6773,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3708,(R Z7461 u16 16),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z720 7),Z5275,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R Z6086 u108 108),Z1753,Z1753⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6891 u28 28),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3881,(R Z7674 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4407,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R (R Z5411 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6392,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z3234 u64 64),Z7110,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4793 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1280 121),Z5689,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u43 43),(R Z6626 u119 119),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3519,Z7307,Z3519,Z3519⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5138 u84 84),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1592 91),Z5942,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2550 121),Z6798,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3756,(R (R Z7512 u28 28) u88 88),Z3756,Z3756⟩⟩,⟨⟨Z794,Z5309,Z794,Z794⟩,⟨(R u107 Z1793 107),(R Z6154 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2850 u56 56),(R Z6934 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4027,(R (R Z7719 u88 88) u108 108),Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4516,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z5545,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6440,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3351,(R Z7151 u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R Z4860 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1427 91),Z5712,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2360 62),(R Z6708 u119 119),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3606,Z7364,Z3606,Z3606⟩⟩,⟨⟨Z573,(R (R Z5196 u26 26) u90 90),Z573,Z573⟩,⟨(R (R Z1657 u88 88) u128 128),Z5984,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2632,(R (R Z6829 u28 28) u88 88),Z2632,Z2632⟩,⟨Z3789,(R Z7553 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1851 104),(R Z6232 u119 119),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2952 121),(R Z6985 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4171 u84 84),(R Z7778 u108 108),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4624 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5592,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2149,(R Z6504 u88 88),Z2149,Z2149⟩,⟨Z3413,Z7208,Z3413,Z3413⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5062 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1481,(R Z5761 u109 109),Z1481,Z1481⟩,⟨Z2425,Z6741,Z2425,Z2425⟩,⟨Z3642,(R Z7417 u16 16),Z3642,Z3642⟩⟩,⟨⟨Z599,Z5251,Z599,Z599⟩,⟨Z1706,Z6030,Z1706,Z1706⟩,⟨(R u116 Z2706 116),(R Z6859 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3859,(R Z7601 u108 108),Z3859,Z3859⟩⟩,⟨⟨Z877,(R (R Z5363 u26 26) u90 90),Z877,Z877⟩,⟨(R Z1919 u109 109),(R Z6296 u16 16),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3020 57),(R Z7049 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4292 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5396 u26 26) u90 90) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1963 104),(R (R Z6348 u16 16) u119 119),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3199 126),Z7088,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4772,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,Z5667,Z1193,Z1193⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6580,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3489,(R Z7287 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z464 u26 26),(R Z5105 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1579 u27 27),Z5845,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6782 u16 16) u88 88),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3715,(R (R Z7470 u16 16) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z733 71),(R Z5288 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6108,Z1758,Z1758⟩,⟨(R u62 Z2780 62),Z6895,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3886,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z5517,Z1053,Z1053⟩,⟨(R u71 Z2021 71),(R Z6408 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7118 u28 28) u88 88),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4798 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1372 91),Z5694,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2306,Z6642,Z2306,Z2306⟩,⟨Z3525,Z7313,Z3525,Z3525⟩⟩,⟨⟨(R u91 Z525 91),(R Z5152 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1598 91),Z5958,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2581 u52 52),Z6803,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3760,(R (R Z7518 u88 88) u108 108),Z3760,Z3760⟩⟩,⟨⟨Z804,(R (R Z5329 u26 26) u90 90),Z804,Z804⟩,⟨(R u107 Z1808 107),(R Z6174 u16 16),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2938 57),(R Z6939 u16 16),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4121 u84 84),(R Z7741 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4532,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1083,(R Z5561 u109 109),Z1083,Z1083⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6460,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3357,(R Z7167 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z328 71),Z4866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1447,(R Z5728 u109 109),Z1447,Z1447⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6719,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3611,(R Z7384 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z578,(R (R Z5201 u26 26) u90 90),Z578,Z578⟩,⟨(R u1 Z1666 1),(R Z5992 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2643 116),(R (R Z6835 u88 88) u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3806,(R (R Z7578 u28 28) u88 88),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5348 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6248,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z2960 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4184 u84 84),Z7800,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R Z4645 u109 109),Z160,Z160⟩,⟨(R (R Z1128 u88 88) u118 118),Z5611,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2161,(R (R Z6518 u88 88) u108 108),Z2161,Z2161⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z387,(R Z5067 u84 84),Z387,Z387⟩,⟨Z1496,Z5772,Z1496,Z1496⟩,⟨(R u107 Z2433 107),(R Z6747 u119 119),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3649,(R (R Z7430 u16 16) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5256,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1726,(R Z6042 u16 16),Z1726,Z1726⟩,⟨Z2722,(R Z6865 u108 108),Z2722,Z2722⟩,⟨Z3863,(R Z7619 u108 108),Z3863,Z3863⟩⟩,⟨⟨Z909,(R (R Z5368 u26 26) u90 90),Z909,Z909⟩,⟨(R Z1923 u109 109),(R Z6304 u16 16),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7064 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4306 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R Z5401 u26 26) u90 90),Z982,Z982⟩,⟨Z1977,(R Z6358 u88 88),Z1977,Z1977⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7096 u88 88),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4783,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5680 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2255,(R Z6600 u119 119),Z2255,Z2255⟩,⟨Z3501,(R (R Z7297 u16 16) u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z488 u78 78),(R Z5111 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1583,Z5858,Z1583,Z1583⟩,⟨(R u57 Z2518 57),(R Z6787 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,(R (R (R Z7485 u16 16) u108 108) u119 119),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z742 71),Z5296,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z6124,Z1762,Z1762⟩,⟨(R u62 Z2792 62),Z6910,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R (R Z3988 u26 26) u90 90),(R (R Z7701 u88 88) u108 108),(R (R Z3988 u26 26) u90 90),(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4474,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,(R Z5524 u109 109),Z1064,Z1064⟩,⟨(R u104 Z2061 104),(R Z6412 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3321,(R (R Z7124 u88 88) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z314 7),Z4842,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1379 91),Z5700,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2318,(R Z6660 u108 108),Z2318,Z2318⟩,⟨Z3545,(R Z7328 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z5168 u84 84) u109 109),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5966,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u52 52),Z6812,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3775,(R (R Z7530 u28 28) u119 119),Z3775,Z3775⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5334 u26 26) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1822,(R Z6192 u88 88),Z1822,Z1822⟩,⟨(R u57 Z2942 57),Z6953,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7751 u28 28),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z87,(R Z4558 u109 109),Z87,Z87⟩,⟨Z1095,Z5576,Z1095,Z1095⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6478 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3375,(R Z7184 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z332 71),(R Z4882 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1464,Z5734,Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z6725,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3616,(R (R Z7400 u16 16) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z586,(R (R Z5206 u26 26) u90 90),Z586,Z586⟩,⟨(R u65 Z1692 65),Z6004,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6842 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3823,(R Z7588 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5353 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z6262,Z1885,Z1885⟩,⟨(R (R u121 Z2964 121) u123 123),Z7016,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,⟨Z4197,(R Z7822 u119 119),Z4197,Z4197⟩⟩⟩,⟨⟨⟨Z164,Z4654,Z164,Z164⟩,⟨(R u7 Z1137 7),Z5636,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u108 108),(R (R Z6532 u88 88) u119 119),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3430,Z7232,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),Z5778,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2444 107),Z6756,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3658,(R (R (R Z7440 u16 16) u88 88) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u14 Z657 14),Z5261,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1737,Z6056,Z1737,Z1737⟩,⟨Z2740,(R (R Z6880 u108 108) u119 119),Z2740,Z2740⟩,⟨Z3873,(R (R Z7639 u88 88) u108 108),Z3873,Z3873⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5374 u26 26) u90 90) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1934,(R (R Z6311 u16 16) u28 28),Z1934,Z1934⟩,⟨Z3124,(R Z7070 u16 16),Z3124,Z3124⟩,(R (R Z4264 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33946 ok33946)
