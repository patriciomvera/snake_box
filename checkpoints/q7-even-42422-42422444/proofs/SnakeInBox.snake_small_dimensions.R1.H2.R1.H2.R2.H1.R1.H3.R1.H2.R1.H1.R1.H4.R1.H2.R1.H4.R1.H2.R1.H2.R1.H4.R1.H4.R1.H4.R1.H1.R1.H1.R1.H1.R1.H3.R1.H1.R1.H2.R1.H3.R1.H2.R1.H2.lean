import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s23266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080980466318344216) (lf 155653) (lf 155653)) (node (lf 11068262641749675245580) (lf 963886875604074580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9076770979996205891734) (lf 8191327236412815376420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 106507) (lf 1144019866924613672) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 1103503967650562116) (lf 101717107859607) (lf 101717107859607)) (lf 17114587351) (lf 3375437)) (node (node (lf 84022336846697872777953286) (lf 136351656640566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 8191237149027105013768) (lf 13624729795) (lf 13624729795)) (lf 16108011748) (lf 94567060045848)) (node (node (lf 2885984291) (lf 139653278580836) (lf 2885984291) (lf 2885984291)) (node (lf 14832738445) (lf 891813891221798932) (lf 14832738445) (lf 14832738445)) (lf 2023543) (lf 1117009264881107028))) (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 8412724221582542372950) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332377) (lf 8781505954281794551846) (lf 53332287332377) (lf 53332287332377)) (lf 3195163)) (node (node (lf 112711552966797) (lf 1080981565829988392) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 6272559592575707807752) (lf 136352328261814) (lf 136352328261814)) (lf 1843421) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 116561118134336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1026937276964839618) (lf 7305577262904345001996) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129856929895) (lf 123154362794024)) (node (node (lf 10773348923200854310916) (lf 1144014369366540342) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728595) (lf 828753600967917590) (lf 1728595) (lf 1728595)) (lf 17114783959) (lf 10469212184))) (node (node (node (lf 2483200005) (lf 11543085096) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 1103490769484300296) (lf 16040452263) (lf 16040452263)) (node (lf 123159866687700) (lf 7969885249331675054128) (lf 123159866687700) (lf 123159866687700)) (lf 3195179)) (node (node (lf 3288473613) (lf 126455380754476) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 7305586267904576503816) (lf 69823350956091) (lf 69823350956091)) (lf 195719848296484) (lf 3539307)) (node (node (lf 10537312397) (lf 16107044936) (lf 10537312397) (lf 10537312397)) (node (lf 126457193447558) (lf 828753600296828940) (lf 126457193447558) (lf 126457193447558)) (lf 131957436235950) (lf 1138746)) (node (node (lf 127005875364007) (lf 1144040757645852730) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531272257522401300) (lf 7969849206241004863510) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16376496348) (lf 12214255640))) (node (node (node (lf 581639) (lf 15301640232) (lf 581639) (lf 581639)) (node (lf 131953275027628) (lf 1103500666968145956) (lf 131953275027628) (lf 131953275027628)) (node (lf 1810637) (lf 7969885260326791331908) (lf 1810637) (lf 1810637)) (lf 3547567)) (node (node (lf 1220629) (lf 94565114118188) (lf 1220629) (lf 1220629)) (node (lf 1144019871287591070) (lf 6494019600652427411464) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15504007335) (lf 3408249)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (node (lf 112163810721930) (lf 6125057704176870785044) (lf 112163810721930) (lf 112163810721930)) (lf 811091) (lf 16107266160)) (node (node (lf 90067113590792198824411146) (lf 1117009263874179144) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106488855) (lf 7010528450110397169700) (lf 48934106488855) (lf 48934106488855)) (lf 3449251) (lf 105557411708952)))) (node (node (node (node (lf 286731) (lf 1026938369496236056) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 1008922871877861460) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 828759099599880230) (lf 53332287348821) (lf 53332287348821)) (lf 3326223)) (node (node (lf 1155211) (lf 125351037042728) (lf 1155211) (lf 1155211)) (node (lf 100617327796375) (lf 1103503968992739416) (lf 100617327796375) (lf 100617327796375)) (lf 1144037465621446814) (lf 3391829)) (node (node (lf 84023517546408279781031942) (lf 13690830906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 8781541966586139164680) (lf 15235375299) (lf 15235375299)) (lf 61030076604459) (lf 9060286488)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 7969876226739257507860) (lf 5302214727) (lf 5302214727)) (lf 8121147447) (lf 1117010364392734806))) (node (node (node (lf 1597579) (lf 117658213859356) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 9150611998930776129622) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 8781623047872106397734) (lf 66526963769417) (lf 66526963769417)) (lf 3195173)) (node (node (lf 918828892453707914) (lf 1080990361923141672) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228341803) (lf 7231790284410349322248) (lf 4228341803) (lf 4228341803)) (lf 7181475939) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 126456722931776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276964839556) (lf 8781316788803793485836) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 61030076833839) (lf 136348770959400)) (node (node (lf 125355869642914) (lf 8412679167994082541622) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916739) (lf 8781397859094644441110) (lf 14295916739) (lf 14295916739)) (lf 16577650871) (lf 327704))) (node (node (node (lf 11074084997) (lf 1035922479140667432) (lf 11074084997) (lf 11074084997)) (node (lf 62125695672361) (lf 1103500665357533196) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354476007636) (lf 891817192172601406) (lf 136354476007636) (lf 136354476007636)) (lf 3522861)) (node (node (lf 1812111379) (lf 139649520484396) (lf 1812111379) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 6272631650169745866760) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906676933) (lf 3342703)) (node (node (lf 990878240020267148) (lf 123158993305676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 828759097855049740) (lf 40136939708425) (lf 40136939708425)) (lf 24696987758) (lf 13690830859)) (node (node (lf 1035927981531652230) (lf 1026926275271098432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510599237829) (lf 8781623039076013375510) (lf 121510599237829) (lf 121510599237829)) (lf 1720444884563640382) (lf 13690830872))) (node (node (node (lf 1630343) (lf 16643981352) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 1103500667102363686) (lf 3959873587) (lf 3959873587)) (node (lf 15101304989) (lf 8781623064364780814404) (lf 15101304989) (lf 15101304989)) (lf 3227975)) (node (node (lf 117108525670547) (lf 8855473077860397006892) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575609) (lf 7231916385199915925512) (lf 12953575609) (lf 12953575609)) (lf 16577781959) (lf 3506553)) (node (node (lf 14966579351) (lf 131955757547606) (lf 14966579351) (lf 14966579351)) (node (lf 182524098150412) (lf 7969732111551181389844) (lf 182524098150412) (lf 182524098150412)) (lf 2007251) (lf 100064887128118)) (node (node (lf 783720904639398026) (lf 1117010363385823304) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311441748119) (lf 8781415881189735350308) (lf 119311441748119) (lf 119311441748119)) (lf 3383707) (lf 105560230330392)))) (node (node (node (node (lf 548899) (lf 1117024657037197336) (lf 548899) (lf 548899)) (node (lf 792728653582860428) (lf 1035944469642133588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348809) (lf 882806693175001126) (lf 53332287348809) (lf 53332287348809)) (lf 3211543)) (node (node (lf 1155085) (lf 1026932871938015272) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 6272523563778688778248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556818520) (lf 3277145)) (node (node (lf 963857191810515078) (lf 15301640250) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042054213) (lf 5682263784414951669772) (lf 55531042054213) (lf 55531042054213)) (lf 1630361895557480490) (lf 136348502523928)) (node (node (lf 12013854883) (lf 100060390441014) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 6125012669280108625942) (lf 7449731143) (lf 7449731143)) (lf 7986798679) (lf 1117015861950873696))) (node (node (node (lf 7158066364012550996100) (lf 10469851164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 1103458883646619656) (lf 11879702699) (lf 11879702699)) (node (lf 103971162662587912732344344) (lf 7969885246033140170794) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227943)) (node (node (lf 81605370723245044590002182) (lf 11543199788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532539) (lf 5682272789415183171592) (lf 532539) (lf 532539)) (lf 15369789603) (lf 3424615)) (node (node (lf 10537361555) (lf 139650862661696) (lf 10537361555) (lf 10537361555)) (node (lf 56630687883331) (lf 828744804203675660) (lf 56630687883331) (lf 56630687883331)) (lf 110621361578709332299202606) (lf 864785695783780396)) (node (node (lf 56627600613411) (lf 954868679756480570) (lf 56627600613411) (lf 56627600613411)) (node (lf 14430134419) (lf 828759098526138390) (lf 14430134419) (lf 14430134419)) (lf 206716307161176) (lf 116553870016536))) (node (node (node (lf 13221601413) (lf 12214255656) (lf 13221601413) (lf 13221601413)) (node (lf 91882494582086001678942224) (lf 1103500665894404116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14966939803) (lf 972885284000301124) (lf 14966939803) (lf 14966939803)) (lf 3309873)) (node (node (lf 12013707411) (lf 864785691287486508) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 7305649318299359805448) (lf 140200686117047) (lf 140200686117047)) (lf 1892455) (lf 3457393)) (node (node (lf 6375596059) (lf 131955086458956) (lf 6375596059) (lf 6375596059)) (node (lf 12101460469257547055112) (lf 7969885229540465754124) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1974511) (lf 14362001419)) (node (node (lf 26940786663433) (lf 9372026958916594040896) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002018649834406084) (lf 7305658335394219212826) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204243271870) (lf 15301640216))) (node (node (node (lf 40134926016521) (lf 954863182198259752) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 1103500667773452336) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3408201)) (node (node (lf 116558702747794) (lf 12214403126) (lf 116558702747794) (lf 116558702747794)) (node (lf 1597507) (lf 882806691161735176) (lf 1597507) (lf 1597507)) (lf 131407143297191) (lf 3359103)) (node (node (lf 15101075613) (lf 15033253984) (lf 15101075613) (lf 15101075613)) (node (lf 13758980237) (lf 7969741118750436147220) (lf 13758980237) (lf 13758980237)) (lf 2023603) (lf 963875882433953856)) (node (node (lf 1417261) (lf 1117018059967332424) (lf 1417261) (lf 1417261)) (node (lf 135804250415255) (lf 7453277329477995986980) (lf 135804250415255) (lf 135804250415255)) (lf 3260681) (lf 117653516124184)))) (node (node (node (node (lf 1204357) (lf 1144000075715117084) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 1117009263874359380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106505241) (lf 999900283486847014) (lf 48934106505241) (lf 48934106505241)) (lf 3326231)) (node (node (lf 81000834017446539126980612) (lf 1026937269984591912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653868811560468630) (lf 7305541231908302716936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321433) (lf 3375457)) (node (node (lf 13745439023113) (lf 16643981370) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 6493920523659648335884) (lf 125908377182403) (lf 125908377182403)) (lf 15906676941) (lf 327691)) (node (node (lf 8338730055520019054755) (lf 864791188845625398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1835212) (lf 6493992586751244533782) (lf 1835212) (lf 1835212)) (lf 16712130791) (lf 1117019160754192486))) (node (node (node (lf 2483101701) (lf 85766739279900) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 1103473177297993736) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043093) (lf 972878686393663536) (lf 136903762043093) (lf 136903762043093)) (lf 3375401)) (node (node (lf 1433735) (lf 116559775957036) (lf 1433735) (lf 1433735)) (node (lf 532509) (lf 6493929528659879837704) (lf 532509) (lf 532509)) (lf 1876069) (lf 3391851)) (node (node (lf 1946329101) (lf 15033172040) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821735768226848774) (lf 6493992581253686394892) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 140203907735727) (lf 1144008872681259052)) (node (node (lf 88859811120685952419553286) (lf 117653516124218) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 891813891356016662) (lf 48933972254741) (lf 48933972254741)) (lf 1121531563521802424) (lf 94562832187416))) (node (node (node (lf 1105927) (lf 13690830888) (lf 1105927) (lf 1105927)) (node (lf 132503030849709) (lf 1103500666028621846) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960373571738) (lf 1071965575314260038) (lf 120960373571738) (lf 120960373571738)) (lf 3391803)) (node (node (lf 14161207443) (lf 918828887084433452) (lf 14161207443) (lf 14161207443)) (node (lf 140200551833759) (lf 7231871349203642138632) (lf 140200551833759) (lf 140200551833759)) (lf 13208400242012121219110) (lf 3391859)) (node (node (lf 1302683) (lf 125358553464916) (lf 1302683) (lf 1302683)) (node (lf 12175202411205714526218) (lf 828744804740546580) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175177905) (lf 15435874315)) (node (node (lf 1333091880732508168) (lf 963886874261880904) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 9003002018649834291348) (lf 7010510435711887654948) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195139) (lf 16643981336))) (node (node (node (lf 79791760605864921497911300) (lf 105557411708968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107957927) (lf 134704671424600) (lf 101717107957927) (lf 101717107957927)) (lf 15101321431) (lf 3195211)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 1071957875511640072) (lf 13356277955) (lf 13356277955)) (lf 16712081639) (lf 3473791)) (node (node (lf 15033958558) (lf 126459138850916) (lf 15033958558) (lf 15033958558)) (node (lf 130305886871693) (lf 828759098391920660) (lf 130305886871693) (lf 130305886871693)) (lf 1108019663920054450) (lf 1008918475777507404)) (node (node (lf 3020251173) (lf 9150539935839179931724) (lf 3020251173) (lf 3020251173)) (node (lf 135804653068439) (lf 891813892295540772) (lf 135804653068439) (lf 135804653068439)) (lf 3195149) (lf 139646433034264))))) (node (node (node (node (node (lf 286725) (lf 1117009263874179096) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 8855401042256591503444) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061472918) (lf 8781623046772594769956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 221195) (lf 112155286896680) (lf 221195) (lf 221195)) (node (lf 135802102669479) (lf 1103500669249847366) (lf 135802102669479) (lf 135802102669479)) (lf 14967038111) (lf 3391821)) (node (node (lf 84023517438318590189256710) (lf 139650191573046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 8781532959386884407304) (lf 14161600707) (lf 14161600707)) (lf 16644882660) (lf 1105944)) (node (node (lf 2886000675) (lf 15435907174) (lf 2886000675) (lf 2886000675)) (node (lf 15906480269) (lf 972878684514615316) (lf 15906480269) (lf 15906480269)) (lf 8523817079) (lf 1008923973335646294))) (node (node (node (lf 1597575) (lf 10469572636) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 1008923971389489238) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 7305793449980110340134) (lf 66526426865737) (lf 66526426865737)) (lf 3244315)) (node (node (lf 774704907278172292) (lf 1117010363385823272) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16644513974) (lf 6493920521460625080328) (lf 16644513974) (lf 16644513974)) (lf 1843417) (lf 3375461)) (node (node (lf 1261056275853262856) (lf 117660629778496) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 954875284410613892) (lf 7453151215494289850380) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826572574827) (lf 9329000488)) (node (node (lf 125905692565667) (lf 7896161326730020814902) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 7010510428015306260502) (lf 5839167571) (lf 5839167571)) (lf 17114783927) (lf 85765799510040))) (node (node (node (lf 4630683653) (lf 94561892663336) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 1103500665089097736) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867454570708) (lf 8191246178216592326704) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260715)) (node (node (lf 3288473609) (lf 11543593004) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 7969669054559328321544) (lf 69823350956087) (lf 69823350956087)) (lf 15369789637) (lf 3162479)) (node (node (lf 14832345237) (lf 16643981384) (lf 14832345237) (lf 14832345237)) (node (lf 126458200121478) (lf 7305658327697637818380) (lf 126458200121478) (lf 126458200121478)) (lf 139654084812974) (lf 12885426187)) (node (node (lf 819750800901554310) (lf 1144019866924679232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307530437) (lf 7305793441184017317910) (lf 119311307530437) (lf 119311307530437)) (lf 2089087) (lf 475160))) (node (node (node (lf 1122439) (lf 15435874344) (lf 1122439) (lf 1122439)) (node (lf 1080969475564880044) (lf 1103503965503078436) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1810589) (lf 8191246189211708604484) (lf 1810589) (lf 1810589)) (lf 3227973)) (node (node (lf 46731190542357) (lf 9150539918246993887276) (lf 46731190542357) (lf 46731190542357)) (node (lf 1144019320927797406) (lf 7969759126551875895304) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16577847527) (lf 3424633)) (node (node (lf 12819095707) (lf 139652204838996) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 6272631656766815633428) (lf 1679437) (lf 1679437)) (lf 811059) (lf 16643981323)) (node (node (lf 90068884478223274941366282) (lf 1144030862041055304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232641372183) (lf 7305676355290286866468) (lf 52232641372183) (lf 52232641372183)) (lf 3482023) (lf 126450682773528)))) (node (node (node (node (lf 548875) (lf 1117010363385823256) (lf 548875) (lf 548875)) (node (lf 130304007577765) (lf 9150593983432754987092) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106603593) (lf 7305703377987562766374) (lf 48934106603593) (lf 48934106603593)) (lf 3178773)) (node (node (lf 1269899) (lf 7114129448) (lf 1269899) (lf 1269899)) (node (lf 135802505322663) (lf 1103512765085892696) (lf 135802505322663) (lf 135802505322663)) (lf 1843297) (lf 3490133)) (node (node (lf 118209782145171) (lf 14227767354) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 8191327221019652587528) (lf 1613893) (lf 1613893)) (lf 1630363545429098570) (lf 117656804573208)) (node (node (lf 12013838499) (lf 16643981418) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 7969885233938512265236) (lf 6375989323) (lf 6375989323)) (lf 8523800679) (lf 1144031962425442390))) (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 9371972927815693402198) (lf 4228243495) (lf 4228243495)) (node (lf 53332287234073) (lf 828759099868315690) (lf 53332287234073) (lf 53332287234073)) (lf 3227941)) (node (node (lf 253969) (lf 131948912394280) (lf 253969) (lf 253969)) (node (lf 34638576115755) (lf 7305577260705321746440) (lf 34638576115755) (lf 34638576115755)) (lf 7181492323) (lf 3506533)) (node (node (lf 10404098780955983101962) (lf 12885770304) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1630279) (lf 6051207673089068548108) (lf 1630279) (lf 1630279)) (lf 69826438324303) (lf 11543085067)) (node (node (lf 1026915284114751620) (lf 9371909859828724056118) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 6494019608349008805910) (lf 14295916691) (lf 14295916691)) (lf 2039929) (lf 3892641816))) (node (node (node (lf 13221568645) (lf 94565113888808) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 1103503963892465676) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967087307) (lf 972881985465417790) (lf 14967087307) (lf 14967087307)) (lf 3178801)) (node (node (lf 1812127763) (lf 7896026213243641315372) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 6493992579054663139336) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15906676901) (lf 3375473)) (node (node (lf 1302559) (lf 125358016593996) (lf 1302559) (lf 1302559)) (node (lf 48933166964745) (lf 7305703363693911605260) (lf 48933166964745) (lf 48933166964745)) (lf 202317723713584) (lf 14228185172)) (node (node (lf 8486322024707295297670) (lf 8855464081656258527296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510599237781) (lf 6272631660065350516762) (lf 121510599237781) (lf 121510599237781)) (lf 1720444884563509310) (lf 14227767320))) (node (node (node (lf 22541666164741) (lf 17046683688) (lf 22541666164741) (lf 22541666164741)) (node (lf 12282388643) (lf 1103500667370799146) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 7969903275824812474438) (lf 14832804045) (lf 14832804045)) (lf 3260743)) (node (node (lf 117108525670533) (lf 9372026947921477763116) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575601) (lf 7305703361494888349704) (lf 12953575601) (lf 12953575601)) (lf 16577781927) (lf 3187075)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (node (lf 13758980293) (lf 6494001592850987663380) (lf 13758980293) (lf 13758980293)) (lf 2007219) (lf 1080963975456096310)) (node (node (lf 95669055742090) (lf 123152416637000) (lf 95669055742090) (lf 95669055742090)) (node (lf 122610110881991) (lf 828759099465662500) (lf 122610110881991) (lf 122610110881991)) (lf 3178761) (lf 1080969471201902616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469310492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907620) (lf 8855473099850629562452) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769431) (lf 891813892429758502) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 42334217805837) (lf 1117004865827602472) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 6493884492663606050824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 23623114840) (lf 3211615)) (node (node (lf 963870385950048390) (lf 15435874362) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 6051198665889813790732) (lf 55531042086981) (lf 55531042086981)) (lf 16175177957) (lf 10470088732)) (node (node (lf 15235080355) (lf 954863182198292534) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 7969687076654419230742) (lf 7449862223) (lf 7449862223)) (lf 7986798647) (lf 1144037459715145824))) (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 1103463281693196296) (lf 11879702695) (lf 11879702695)) (node (lf 103972048106303450790821912) (lf 855785096081817648) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3260711)) (node (node (lf 1302667) (lf 105564659515436) (lf 1302667) (lf 1302667)) (node (lf 483373) (lf 6051207670890045292552) (lf 483373) (lf 483373)) (lf 15504007363) (lf 3457383)) (node (node (lf 711654513434574986) (lf 13690830920) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98530627489893313900199942) (lf 7305586270103599759372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 110621361574202983892762670) (lf 954857688062918700)) (node (node (lf 56628540153895) (lf 963875879145439290) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728707) (lf 7305703369191469744150) (lf 1728707) (lf 1728707)) (lf 25233924184) (lf 131948911853592))) (node (node (node (lf 11074183301) (lf 475176) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645491191824) (lf 134702523662358) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122060556353738) (lf 1071964475802632260) (lf 122060556353738) (lf 122060556353738)) (lf 3359031)) (node (node (lf 14161191059) (lf 7896071249239915102252) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 7969732104954111623176) (lf 140200686117039) (lf 140200686117039)) (lf 61029808136231) (lf 3482023)) (node (node (lf 4228112407) (lf 139651667968076) (lf 4228112407) (lf 4228112407)) (node (lf 1477229061188665352) (lf 8191246158425383026700) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 16175194289) (lf 15033524320)) (node (node (lf 26940786647049) (lf 1008918473160097864) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834406036) (lf 7305703371390492999706) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204243140798) (lf 15435874328))) (node (node (node (lf 40134926082057) (lf 1035927976698888232) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307581975) (lf 1103503966308384816) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701911) (lf 3457353)) (node (node (lf 116558232961156) (lf 112162400469046) (lf 116558232961156) (lf 116558232961156)) (node (lf 4765294659) (lf 891813890416492552) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 12886196380) (lf 131956428636256) (lf 12886196380) (lf 12886196380)) (node (lf 130305886871749) (lf 8781397857995132813332) (lf 130305886871749) (lf 130305886871749)) (lf 1859795) (lf 117656804573256)) (node (node (lf 26941055131685) (lf 1144039658134208584) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609976631495) (lf 7969786163542802956324) (lf 122609976631495) (lf 122609976631495)) (lf 3293449) (lf 123151745351704)))) (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1144030862041235540) (lf 1433647) (lf 1433647)) (node (lf 66526426882073) (lf 1071957877524906022) (lf 66526426882073) (lf 66526426882073)) (lf 3408153)) (node (node (lf 95118293049477) (lf 1117009263874179112) (lf 95118293049477) (lf 95118293049477)) (node (lf 136902151184567) (lf 7969624018563054534664) (lf 136902151184567) (lf 136902151184567)) (lf 15101321433) (lf 3408225)) (node (node (lf 48929945346069) (lf 17046683706) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377247941) (lf 828743704692031500) (lf 125908377247941) (lf 125908377247941)) (lf 15906676909) (lf 1138728)) (node (node (lf 1351717) (lf 7822284278442500816950) (lf 1351717) (lf 1351717)) (node (lf 1966284) (lf 7305649325995941199894) (lf 1966284) (lf 1966284)) (lf 16712130775) (lf 131950724382826))) (node (node (node (lf 4630585349) (lf 954848888547131420) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 1103478674856214536) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930391) (lf 7305766433879904206896) (lf 136904298930391) (lf 136904298930391)) (lf 3408169)) (node (node (lf 1433759) (lf 117659287601196) (lf 1433759) (lf 1433759)) (node (lf 368669) (lf 828744803935240200) (lf 368669) (lf 368669)) (lf 195719848542276) (lf 3441003)) (node (node (lf 10537361557) (lf 15301640264) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768159698950) (lf 828752500785184780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203773452463) (lf 12214255627)) (node (node (lf 88859811120685952352403462) (lf 123151745351738) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531272257522516036) (lf 909828289865531414) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007277) (lf 954857684640038936))) (node (node (node (lf 73735) (lf 14227767336) (lf 73735) (lf 73735)) (node (lf 132504104607919) (lf 1103503964563554326) (lf 132504104607919) (lf 132504104607919)) (node (lf 122059885199514) (lf 999917876880851032) (lf 122059885199514) (lf 122059885199514)) (lf 3277119)) (node (node (lf 12013756563) (lf 954857684640268332) (lf 12013756563) (lf 12013756563)) (node (lf 864796144030826654) (lf 7305658325498614562824) (lf 864796144030826654) (lf 864796144030826654)) (lf 13208400238163494748198) (lf 3473779)) (node (node (lf 1302679) (lf 126458065109076) (lf 1302679) (lf 1302679)) (node (lf 99740291179273090748661770) (lf 7010438369321756573716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175177905) (lf 15436177510)) (node (node (lf 1333091880732491784) (lf 1008922871206674504) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1761367) (lf 7305658340891777351716) (lf 1761367) (lf 1761367)) (lf 3260675) (lf 17046683672))) (node (node (node (lf 79791760605869320014209030) (lf 139646432919592) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101717107957911) (lf 1103500668712976446) (lf 101717107957911) (lf 101717107957911)) (lf 17114603743) (lf 3244363)) (node (node (lf 30238650343447) (lf 125356540198966) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624713411) (lf 7969849198544423469064) (lf 13624713411) (lf 13624713411)) (lf 16712081637) (lf 3506559)) (node (node (lf 15033958556) (lf 15301689444) (lf 15033958556) (lf 15033958556)) (node (lf 14832738501) (lf 7305703368091958116372) (lf 14832738501) (lf 14832738501)) (lf 2040053) (lf 963886877550231636)) (node (node (lf 24741897609229) (lf 9150611993433217990732) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 972878685588357156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301) (lf 963886874261880856))))) (node (node (node (node (node (lf 548869) (lf 1144030862041055256) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 9150548947436481200212) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798001593970114710) (lf 828755801064947750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 352267) (lf 116553870278696) (lf 352267) (lf 352267)) (node (lf 135802102669463) (lf 1103503967784779846) (lf 135802102669463) (lf 135802102669463)) (lf 17114587295) (lf 3490125)) (node (node (lf 84023517546404981246148614) (lf 12885426234) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15235342531) (lf 7969885227341442498568) (lf 15235342531) (lf 15235342531)) (lf 16644964582) (lf 1138712)) (node (node (lf 3422904355) (lf 131956831289446) (lf 3422904355) (lf 3422904355)) (node (lf 121509793800333) (lf 7969849205141493235732) (lf 121509793800333) (lf 121509793800333)) (lf 8121147495) (lf 117657073172566))) (node (node (node (lf 1204363) (lf 112160655638556) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 8855446079352376918102) (lf 3154468903) (lf 3154468903)) (node (lf 48933972287513) (lf 7969876236634862157862) (lf 48933972287513) (lf 48933972287513)) (lf 3277083)) (node (node (lf 918820095354028164) (lf 1117015860944044072) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 136352328261814) (lf 828743704423596040) (lf 136352328261814) (lf 136352328261814)) (lf 1859683) (lf 3391845)) (node (node (lf 1261056275853246472) (lf 123158187999296) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1026932878448541828) (lf 7969660049559096819724) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826572574823) (lf 131950724382760)) (node (node (lf 125905692565637) (lf 8265096208204882935862) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430150867) (lf 7305658333195195957270) (lf 14430150867) (lf 14430150867)) (lf 16577781975) (lf 864776894657298456))) (node (node (node (lf 9463472261) (lf 94562832187432) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 1103503963624030216) (lf 1450033) (lf 1450033)) (node (lf 136354006221012) (lf 8781623053369664536624) (lf 136354006221012) (lf 136354006221012)) (lf 3309867)) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 8191029983444245594120) (lf 69823350956063) (lf 69823350956063)) (lf 15369789605) (lf 3285391)) (node (node (lf 14832345229) (lf 17046683720) (lf 14832345229) (lf 14832345229)) (node (lf 1035945575395639430) (lf 828755799320117260) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1144046262788341934) (lf 1105992)) (node (node (lf 1035923583015338118) (lf 8855401031261475225664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530389) (lf 7969876227838769135638) (lf 119311307530389) (lf 119311307530389)) (lf 69826438225983) (lf 12885426200))) (node (node (node (lf 1237127) (lf 868392) (lf 1237127) (lf 1237127)) (node (lf 131954281685166) (lf 1103478676869480486) (lf 131954281685166) (lf 131954281685166)) (node (lf 15101305045) (lf 8781541999571487998020) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 10182728842672787832836) (lf 8855401020266358947884) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 8781415865796572561416) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3449251)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 6493992585651732906004) (lf 42336231399437) (lf 42336231399437)) (lf 1666396739890462770) (lf 17046683659)) (node (node (lf 90068884532267569981440010) (lf 1008923970718318664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 65426780905495) (lf 7453250307880231714852) (lf 65426780905495) (lf 65426780905495)) (lf 3514795) (lf 7114014744)))) (node (node (node (node (lf 286739) (lf 1026943867054456856) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 9371954912317672259668) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 7969786164642314584102) (lf 66526426882133) (lf 66526426882133)) (lf 3195157)) (node (node (lf 1400971) (lf 139646433034280) (lf 1400971) (lf 1400971)) (node (lf 135802505322647) (lf 5460866824533992112136) (lf 135802505322647) (lf 135802505322647)) (lf 193520556818520) (lf 3359063)) (node (node (lf 118209782210711) (lf 14362001466) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412161093) (lf 8781623031379431981064) (lf 46734412161093) (lf 46734412161093)) (lf 1630363545429098538) (lf 123154362794008)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 8191246162823429537812) (lf 7449731147) (lf 7449731147)) (lf 8523800663) (lf 1026943869403299936))) (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 1117015860944126048) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769369) (lf 7969786166841337839658) (lf 66526963769369) (lf 66526963769369)) (lf 3162407)) (node (node (lf 647185) (lf 1144046255204073512) (lf 647185) (lf 647185)) (node (lf 34638576050203) (lf 7969660047360073564168) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 3359079)) (node (node (lf 10404224882845061103626) (lf 131954281152576) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 56629748359235) (lf 6272568601973985820684) (lf 56629748359235) (lf 56629748359235)) (lf 110620845065368920025317422) (lf 11543863340)) (node (node (lf 125355399856260) (lf 9371981917422762115126) (lf 125355399856260) (lf 125355399856260)) (node (lf 1761491) (lf 828755799991205910) (lf 1761491) (lf 1761491)) (lf 206716307161176) (lf 105557411561496))) (node (node (node (lf 10000375941) (lf 1116987273641295912) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446953) (lf 1103489670777962516) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967005387) (lf 1071961177267748926) (lf 14967005387) (lf 14967005387)) (lf 3211569)) (node (node (lf 10134659219) (lf 963864884029112364) (lf 10134659219) (lf 10134659219)) (node (lf 96114251522628260181950494) (lf 828752500516749320) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15369543845) (lf 3408241)) (node (node (lf 2080595991) (lf 126457528238156) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 7969786150348663422988) (lf 48933166948361) (lf 48933166948361)) (lf 202317723713584) (lf 14228217940)) (node (node (lf 26940786663461) (lf 8855473088855513284672) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307415701) (lf 6493992588950267789338) (lf 119311307415701) (lf 119311307415701)) (lf 140203773386943) (lf 14362001432))) (node (node (node (lf 22541666230281) (lf 100059450884136) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282388627) (lf 1103489672657010736) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 8191327255104513048646) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 85771907383428) (lf 12214288438) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526449) (lf 7969786148149640167432) (lf 12953526449) (lf 12953526449)) (lf 15503777959) (lf 3219847)) (node (node (lf 12953313437) (lf 125359358771296) (lf 12953313437) (lf 12953313437)) (node (lf 14832738507) (lf 828753600833699860) (lf 14832738507) (lf 14832738507)) (lf 2023651) (lf 1116992772475125814)) (node (node (lf 94569476931722) (lf 1117015860944044104) (lf 94569476931722) (lf 94569476931722)) (node (lf 122610110881943) (lf 7010555471708161441828) (lf 122610110881943) (lf 122610110881943)) (lf 3211529) (lf 1116998268757737496)))) (node (node (node (node (lf 1106053) (lf 954848888546983964) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 9371981933915436531796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348761) (lf 909828290939273254) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)) (node (node (lf 80999653353768227677749252) (lf 963886874261880872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 828739306377019400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321437) (lf 3277151)) (node (node (lf 963870386419851398) (lf 868410) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926681079912863791333380) (lf 6124985642184786214924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175177933) (lf 10469212171)) (node (node (lf 12013887651) (lf 963870381587251254) (lf 12013887651) (lf 12013887651)) (node (lf 16175079629) (lf 6125057705276382412822) (lf 16175079629) (lf 16175079629)) (lf 7986667575) (lf 1080990363735162982))) (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 1103464381204840456) (lf 12819243183) (lf 12819243183)) (node (lf 103972048137830297584074776) (lf 882806693846089776) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3309863)) (node (node (lf 1433739) (lf 11543314476) (lf 1433739) (lf 1433739)) (node (lf 483357) (lf 6124994647185017716744) (lf 483357) (lf 483357)) (lf 15504007331) (lf 3539303)) (node (node (lf 1286173) (lf 14227767368) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 7969669056758351577100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203907735783) (lf 963864887317676076)) (node (node (lf 88858040197222780681601030) (lf 1035933474257109050) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728659) (lf 7969786155846221561878) (lf 1728659) (lf 1728659)) (lf 16712130777) (lf 11543085080))) (node (node (node (lf 13221666949) (lf 12885426216) (lf 13221666949) (lf 13221666949)) (node (lf 91882494649641645491159056) (lf 1103489670912180246) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122060556353690) (lf 972886383511928902) (lf 122060556353690) (lf 122060556353690)) (lf 3424567)) (node (node (lf 10403111059) (lf 8486367059599694495788) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117023) (lf 828753600028393480) (lf 140200686117023) (lf 140200686117023)) (lf 65427854647335) (lf 3506545)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188648968) (lf 6124994653782087483412) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 16175194289) (lf 15301640203)) (node (node (lf 1333091880732508196) (lf 1117004865827602504) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 9002984002601856041108) (lf 6272640672762163413028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140203706269886) (lf 868376))) (node (node (node (lf 79790579942186610048679940) (lf 100062672109608) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11437512784544503578662) (lf 134703329247300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12913153249393488019486) (lf 3490121)) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033730115) (lf 972878683709308936) (lf 5033730115) (lf 5033730115)) (lf 16175128805) (lf 3408255)) (node (node (lf 15033680028) (lf 136354475212896) (lf 15033680028) (lf 15033680028)) (node (lf 112713566560397) (lf 6494019607249497178132) (lf 112713566560397) (lf 112713566560397)) (lf 1859763) (lf 123154362794056)) (node (node (lf 3288703019) (lf 136347495776328) (lf 3288703019) (lf 3288703019)) (node (lf 118211661586583) (lf 855785095276511268) (lf 118211661586583) (lf 118211661586583)) (lf 3326217) (lf 131948912115736)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 9372026969911710318676) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 7305766428382346068006) (lf 53332287332425) (lf 53332287332425)) (lf 3490073)) (node (node (lf 112710479093893) (lf 1144030862041055272) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886417590) (lf 6051198663690790535176) (lf 12886417590) (lf 12886417590)) (lf 1843423) (lf 3440993)) (node (node (lf 48929945346057) (lf 12885491776) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289221) (lf 7010429357724455305228) (lf 117111747289221) (lf 117111747289221)) (lf 15906480301) (lf 116557292929064)) (node (node (lf 55528357437477) (lf 7896071254737473241142) (lf 55528357437477) (lf 55528357437477)) (node (lf 16107962572) (lf 7969732112650693017622) (lf 16107962572) (lf 16107962572)) (lf 16712130743) (lf 136348770959466))) (node (node (node (lf 2483134469) (lf 7822284264148849655836) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 134702523547656) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930389) (lf 7305793455477668479024) (lf 136904298930389) (lf 136904298930389)) (lf 3457321)) (node (node (lf 95668115947654) (lf 123156845821996) (lf 95668115947654) (lf 95668115947654)) (node (lf 1564735) (lf 7010438362724686807048) (lf 1564735) (lf 1564735)) (lf 195719848542244) (lf 3457387)) (node (node (lf 10537361549) (lf 15435874376) (lf 10537361549) (lf 10537361549)) (node (lf 127008023044291) (lf 7453223273088327909388) (lf 127008023044291) (lf 127008023044291)) (lf 139654084813030) (lf 12214951990)) (node (node (lf 127005338427555) (lf 139646433034298) (lf 127005338427555) (lf 127005338427555)) (node (lf 1531272257522515988) (lf 972878684648833046) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007261) (lf 1080958476085461016))) (node (node (node (lf 188423) (lf 14362001448) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 1103473179177041956) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843421) (lf 7969876249829001691198) (lf 1843421) (lf 1843421)) (lf 3309887)) (node (node (lf 14161240211) (lf 963864884029227052) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656622) (lf 7969741112153366380552) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16040911075) (lf 3252619)) (node (node (lf 1564831) (lf 14227947604) (lf 1564831) (lf 1564831)) (node (lf 12175328513094859710474) (lf 7305586274501646270484) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1974449) (lf 868363)) (node (node (lf 1400875) (lf 116555346772040) (lf 1400875) (lf 1400875)) (node (lf 52232775721031) (lf 7969741127546529169444) (lf 52232775721031) (lf 52232775721031)) (lf 3293443) (lf 918834384642424856))) (node (node (node (lf 9195012228) (lf 963875879145439272) (lf 9195012228) (lf 9195012228)) (node (lf 105015777091751) (lf 1103490773510832196) (lf 105015777091751) (lf 105015777091751)) (lf 140202833862871) (lf 3293515)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161584323) (lf 7305793433487435923464) (lf 14161584323) (lf 14161584323)) (lf 136355549855972) (lf 117656804573195)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (node (lf 15906480325) (lf 7969786154746709934100) (lf 15906480325) (lf 15906480325)) (lf 2007269) (lf 1008922873824018516)) (node (node (lf 3288703013) (lf 8265105231896812109908) (lf 3288703013) (lf 3288703013)) (node (lf 8191327264458147414166) (lf 7305766427282834440228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453) (lf 1008922871206674456))))) (node (node (node (node (node (lf 155659) (lf 1008923970718318616) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 8412724220483030745172) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 8781415882289246978086) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 614411) (lf 123151745351720) (lf 614411) (lf 614411)) (node (lf 105015642841239) (lf 1103500669518282826) (lf 105015642841239) (lf 105015642841239)) (lf 140202699579551) (lf 3375445)) (node (node (lf 84023517546408279848181766) (lf 589882) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (lf 16644964580) (lf 105562176487448)) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (node (lf 8707854107422429315212) (lf 7305793440084505690132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147479) (lf 1080981567373705302))) (node (node (node (lf 1335435) (lf 116558702215196) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 9150593984532266614870) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865689) (lf 7969885243834116915238) (lf 66526426865689) (lf 66526426865689)) (lf 3293467)) (node (node (lf 918828891447050372) (lf 126450951569448) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16644571321) (lf 7010429355525432049672) (lf 16644571321) (lf 16644571321)) (lf 6913040483) (lf 3424613)) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 8191020978444014092300) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438324327) (lf 136348502523944)) (node (node (lf 94569074278532) (lf 8265105215404137693238) (lf 94569074278532) (lf 94569074278532)) (node (lf 1745107) (lf 7969741119849947774998) (lf 1745107) (lf 1745107)) (lf 16577781943) (lf 94560953106456))) (node (node (node (lf 10000343173) (lf 963864884028997672) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605737) (lf 1103463281961631756) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007638) (lf 882809992917844030) (lf 136354476007638) (lf 136354476007638)) (lf 3326251)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 7969687068957837836296) (lf 69823216705591) (lf 69823216705591)) (lf 125909316706469) (lf 3309935)) (node (node (lf 121506572181645) (lf 116561923440716) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 7969759128750899150860) (lf 48933166964805) (lf 48933166964805)) (lf 1974385) (lf 589835)) (node (node (lf 1035927981061849222) (lf 9371909865326282195008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117112149942421) (lf 7969885235038023893014) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563640414) (lf 589848))) (node (node (node (lf 1368199) (lf 16107044904) (lf 1368199) (lf 1368199)) (node (lf 131954281685164) (lf 134702523793446) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101305037) (lf 8191327254005001420868) (lf 15101305037) (lf 15101305037)) (lf 3211591)) (node (node (lf 83418980732527781374738436) (lf 9371909854331165917228) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691389105) (lf 828759097586614280) (lf 106115691389105) (lf 106115691389105)) (lf 16040911015) (lf 3473785)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (node (lf 1495237412451287052) (lf 828752501322055700) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023669) (lf 1035927979182309430)) (node (node (lf 783720904639398026) (lf 117654858416200) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511432038939215151126) (lf 7969759141945038684196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567) (lf 136347495383064)))) (node (node (node (node (lf 548883) (lf 136347495776280) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 9150611997831264501844) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603545) (lf 855785095410728998) (lf 48934106603545) (lf 48934106603545)) (lf 3162391)) (node (node (lf 1663115) (lf 954875276826345512) (lf 1663115) (lf 1663115)) (node (lf 7010591510958326464662) (lf 6051162634893771505672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 193520556818520) (lf 3178841)) (node (node (lf 819742003734659206) (lf 15033172026) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505183301) (lf 5534689831825006821388) (lf 55530505183301) (lf 55530505183301)) (lf 1630363545428901930) (lf 131950455947288)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 8191327227616722354196) (lf 6375989319) (lf 6375989319)) (lf 8523800631) (lf 1035951068658057312))) (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 9372063005305799114848) (lf 7449600047) (lf 7449600047)) (node (lf 66526426767385) (lf 882806693443436586) (lf 66526426767385) (lf 66526426767385)) (lf 3211559)) (node (node (lf 647199) (lf 100067101294636) (lf 647199) (lf 647199)) (node (lf 11584834533905444192282) (lf 8191020976244990836744) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15369789635) (lf 3408231)) (node (node (lf 10671595675) (lf 136352327729216) (lf 10671595675) (lf 10671595675)) (node (lf 56630687899719) (lf 6493929530858903093260) (lf 56630687899719) (lf 56630687899719)) (lf 110621361578709332567638062) (lf 94567328596012)) (node (node (lf 125355869642884) (lf 105557948629050) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430134467) (lf 7969759134248457289750) (lf 14430134467) (lf 14430134467)) (lf 25233924214) (lf 4832165912))) (node (node (node (lf 11074117765) (lf 1144008871808172072) (lf 11074117765) (lf 11074117765)) (node (lf 91880723694654925561987088) (lf 1103490770289606676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967005339) (lf 891820490707484740) (lf 14967005339) (lf 14967005339)) (lf 3244337)) (node (node (lf 10403094675) (lf 1080958476085575724) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372719) (lf 7010501413119470108680) (lf 106115691372719) (lf 106115691372719)) (lf 9003074083391570215076) (lf 3441009)) (node (node (lf 4228112411) (lf 13691076684) (lf 4228112411) (lf 4228112411)) (node (lf 1477229061188665412) (lf 7453376395475658784780) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 24696987696) (lf 14362402902)) (node (node (lf 22542605918217) (lf 9371981922920320254016) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330671253) (lf 828753601236353050) (lf 121510330671253) (lf 121510330671253)) (lf 140204243271902) (lf 15033171992))) (node (node (node (lf 40133852274697) (lf 864791188308672552) (lf 40133852274697) (lf 40133852274697)) (node (lf 100067571941522) (lf 1103490772168654896) (lf 100067571941522) (lf 100067571941522)) (lf 14832738461) (lf 3342663)) (node (node (lf 954848892909928580) (lf 105565330604086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624272048) (lf 855785093397463048) (lf 106115624272048) (lf 106115624272048)) (lf 131407143526599) (lf 3416479)) (node (node (lf 15100797085) (lf 126458870415456) (lf 15100797085) (lf 15100797085)) (node (lf 15906480331) (lf 7305658332095684329492) (lf 15906480331) (lf 15906480331)) (lf 2023635) (lf 954868683179196480)) (node (node (lf 95668988559498) (lf 1144037459110920264) (lf 95668988559498) (lf 95668988559498)) (node (lf 119311441649815) (lf 7305703376888051138596) (lf 119311441649815) (lf 119311441649815)) (lf 3227913) (lf 116553870278680)))) (node (node (node (node (lf 1138821) (lf 1116978477548240924) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 1080980466318524500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882121) (lf 972878685722574886) (lf 66526426882121) (lf 66526426882121)) (lf 3293463)) (node (node (lf 81000833945388945089052676) (lf 1008922871206674472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651826838) (lf 7231754255613330292744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321437) (lf 3318163)) (node (node (lf 7896026205551422750854) (lf 16107044922) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289283) (lf 6272559594774731063308) (lf 117111747289283) (lf 117111747289283)) (lf 16175177901) (lf 10470121500)) (node (node (lf 15235113123) (lf 1035927976698921014) (lf 15235113123) (lf 15235113123)) (node (lf 16107962572) (lf 6272631657866327261206) (lf 16107962572) (lf 16107962572)) (lf 17114800375) (lf 1117019160485757030))) (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 1103472077786349576) (lf 16040468655) (lf 16040468655)) (node (lf 123709622509781) (lf 891813893100847152) (lf 123709622509781) (lf 123709622509781)) (lf 3326247)) (node (node (lf 1302663) (lf 112161729380396) (lf 1302663) (lf 1302663)) (node (lf 532525) (lf 6272568599774962565128) (lf 532525) (lf 532525)) (lf 1035953273856082082) (lf 3359083)) (node (node (lf 15944730714125) (lf 14362001480) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 6051225687487578062860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507192058031) (lf 1026915282100977708)) (node (node (lf 88859811084653856798556166) (lf 116553870278714) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1744981) (lf 882806692101259286) (lf 1744981) (lf 1744981)) (lf 16711884985) (lf 864785690750451736))) (node (node (node (lf 13221798021) (lf 589864) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 1103490770423824406) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060556288154) (lf 999907981276201030) (lf 122060556288154) (lf 122060556288154)) (lf 3522871)) (node (node (lf 12013723795) (lf 9371810775139363586092) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833775) (lf 7010510420318724866056) (lf 140200551833775) (lf 140200551833775)) (lf 13208400242012121219142) (lf 3359091)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 6493929535256949604372) (lf 1663051) (lf 1663051)) (lf 1974509) (lf 15301959780)) (node (node (lf 1333088032240467976) (lf 1144026463994478664) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 9003002017000365523092) (lf 828753601907441700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075) (lf 16107044888))) (node (node (node (lf 79791760533807327459983364) (lf 1144014369366392872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512784544503578646) (lf 134703463465030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 105785658228184424395685918) (lf 3162443)) (node (node (lf 116558702747780) (lf 117659958689846) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033746499) (lf 999900281473581064) (lf 5033746499) (lf 5033746499)) (lf 16711999717) (lf 3441023)) (node (node (lf 123158188507292) (lf 139653010145376) (lf 123158188507292) (lf 123158188507292)) (node (lf 121509793849485) (lf 7969759133148945661972) (lf 121509793849485) (lf 121509793849485)) (lf 1728691) (lf 9329000520)) (node (node (lf 26941055131661) (lf 1144050653250650184) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976533143) (lf 882806693040783396) (lf 122609976533143) (lf 122609976533143)) (lf 3178765) (lf 136347495497752)))) (node (node (node (node (lf 1204359) (lf 10469457948) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 9372062998708729348180) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 7969849215037097885734) (lf 66526963769429) (lf 66526963769429)) (lf 3162395)) (node (node (lf 112711552835717) (lf 1008923970718318632) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261814) (lf 6124985639985762959368) (lf 136352328261814) (lf 136352328261814)) (lf 15101305049) (lf 3490145)) (node (node (lf 48929945329673) (lf 112163071557696) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182341) (lf 7231790286609372577804) (lf 125908377182341) (lf 125908377182341)) (lf 1957999) (lf 117656804573224)) (node (node (lf 10773096719422698307588) (lf 8486367065097252634678) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1966304) (lf 6494001593950499291158) (lf 1966304) (lf 1966304)) (lf 17114783975) (lf 139647305891946))) (node (node (node (lf 4630618117) (lf 963856087936204828) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 1103489669972656136) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454570708) (lf 7969876242132420296752) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162411)) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 7231799291609604079624) (lf 35738356244535) (lf 35738356244535)) (lf 1603336999258325028) (lf 3506539)) (node (node (lf 14832345243) (lf 868424) (lf 14832345243) (lf 14832345243)) (node (lf 117661100425350) (lf 7969732107153134878732) (lf 117661100425350) (lf 117661100425350)) (lf 1144046262788341934) (lf 475147)) (node (node (lf 127005875298467) (lf 1144031961552699450) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531270608053633044) (lf 1071957876451164182) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1941725) (lf 1116987273641295896))) (node (node (node (lf 319495) (lf 15033172008) (lf 319495) (lf 319495)) (node (lf 105564995961004) (lf 1103478676735262756) (lf 105564995961004) (lf 105564995961004)) (node (lf 1810645) (lf 7969885257028256448574) (lf 1810645) (lf 1810645)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 1008900880974020652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287656606) (lf 8781397851398063046664) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15504007367) (lf 3375481)) (node (node (lf 1826975) (lf 131955623329876) (lf 1826975) (lf 1826975)) (node (lf 12175328513094792527882) (lf 7969669061156398088212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 974931) (lf 16107044875)) (node (node (lf 58827831877675) (lf 1080980466318344264) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775720983) (lf 828755800930730020) (lf 52232775720983) (lf 52232775720983)) (lf 3318163) (lf 954863182198259736))) (node (node (node (lf 1122438) (lf 1035933474257109032) (lf 1122438) (lf 1122438)) (node (lf 105015777091735) (lf 1103500669115629636) (lf 105015777091735) (lf 105015777091735)) (lf 140202833862815) (lf 3342667)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235326147) (lf 7969876220142187741192) (lf 15235326147) (lf 15235326147)) (lf 136355549855972) (lf 9060024344)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (node (lf 13758931085) (lf 882806691967041556) (lf 13758931085) (lf 13758931085)) (lf 2007253) (lf 1080980467862077524)) (node (node (lf 26941055082509) (lf 8412679184486756958292) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571222) (lf 7969849213937586257956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383) (lf 1026937269984591896))))))
set_option maxRecDepth 524288 in
private def p23266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c6714cf98196017467c4d3180ce34c266ec59b19b9079e04681e69963014c65840a78112029a0e1c06703850d8604783608397019c0e541c780ce071a0e2c0670389072603381c883df02340f741e9811a07a20f6c08d03d90f4e2bf83d2821f0194087411580ca045208bc065022d029604480a48147022405140a9811202a2089c065022504460328110899f15f426743d98afe0f621eac57f07a90f462bf83d087af15fc1eb45b98af616e2099c08b02650d0e03483429a7f023469f4d8986023292638c06718e1361e0ad8cf180ca33c268fc0c31a3d36161c18c929b0706ac6c0c5190b8134be0328d2e9a1b147410946419a1a19021a0c01f005a0d026bfc5511afb128c1cf4d7b893605ea1a2c069068935e624483ad08b1197634b865c8cff197c33f4d77846a0b9c69b461f8dd6187a6abc2ed1a6d3406033815b0502043a642c15b017918160468c8481631814058407f816e01fa309cd010131180e02d80b100b6180c36e86131aae04026bac08b017935ce12080bc9ae319942f54d5b80ce356a6b7c5470735359611d8d648db31b643574601816219e43004d5985ee3562682cd050161338e1128ce29ac7199c33cc6ed0cf1341e1188d628bff016c05885ff0dd617ac03c80031aa122ae0588d07020522a645488ab0a4e22b26b6c067046602f26b5c14f010635aa677c27319dd35ae0658d6984e634926b3c035013135766ae80b09acb02340f780211ac7023405e4d61848602f26afc08d047a02f26aec6030bde01e26adc4ed0685182630480b09ab314241af4d5784e2070a6aac5ff0161354e2ae839e9aa307ac0db4d398b6e0a8236cc6ef0db2159231acd390c6921b6160886c9a23016c0e7803900e90b2e0a580bb0b8a14c4165854705ca0992677c05b1a221a5c31a81b5001a000c6774d1180b617cc30b8d109a0b34140dc465b8d8a196a322c6970c89351e0c48d468cc71b743314d4f83120852337c65f0cdd35362a982649a9705046574d019a0202c26a4c601016134d60468d349a8f023410181ec99fb061c67e45fb8bde17ea0f0c2ad03c1351604281e09a870ac448a47e98fd224526a0c2b3122934fe11881ee8fd30ac449546598dde19623f2c7e505621fa269ec2ed052534ee2ae82609a731a5c2fe4d378aba099269ac18f047207ba699c7d512ba038c41845dd8c8a004c34b85dc9a6308cc0e1463d8da618f2697c15b021d34b62c185ae8dc71b9437146078c0e02c2344c6ef0d11172e2c684730b9533560b182e28de31bcc3788cd48c1b183437685ec99cb01940b38ce48c7f1bac31f4d2b80c601fa694c16b0179349e0c184d3037518c636e86308bdf1b742f74d1f80be074468f4d2580ba02c468381089a47128c0bc4d21808e01f268fc03700e917e637685f899d3159467486a29a2b021402f81831a2a078c3178d1d8dda1902682cd050c61346e02f8d149a0317fc37585f68c5b03040ff82508bbf011402381488baf18b431a85d70bbe17ac3368d009a33180c0584d019a0201e2334c6dd0cd1345e31a86970cd934560c181b69a270bdc1f1833a9a2301d400081008093012403e4d0f812a093c2fc8d0d8dda1932685c08f0179340e68180b09a131b743094d078c26341636e86029a07181465581008ca3177c3284d01800a0cd267fc15d01791b4604481410da1183e375860e99fb08fc033827d03851896362862499f7011403e4ced99da18b267cc14d020133de375862c8c431bb43104cf5842a0864046823b031207ba332c6eb0cc933ce05886210dda1802678c0cd021d185630a86c50c6533be08080750c1e33b637585ea99d71bb43064ce98de61b5a0d7c08d035d339e2ef86348d731bbc35c4ce584fe043a0f5c6350162177c30341af847607aa0d4c1a9003606ba671c1830369338612780b10c961bac2ff46d1809a028a2f1c5e30da117a62c185e90b9131e600e802f034d012e025807c85bf160c63c42dd85be02ec16e4cdf8a6a174232bc4291981179e2f3865699bb15fc21c85b899b706440c9857899b3333c2f4c5e90de1335e2c285ac99ab160c2e545e98bd21b7c2d84cd38b3a15ec14d85b899a3160c2d84ccf8b1e172a329c6f30ca5333623085c084ef03fc13b461d8b2e17422f2c5e50c39332e0398419158517862f0865504ed3326343868d8de61a32663c25b017933162ca841501fe0f9a0f3c23b03cd330e2e385490de21bcc3654cc18b5a32fe2468cbd8dc61b9434e4cbb881632e61d183ba996f00640168322996b0fdc1f980de9967119c0bd817502ba0bba658c0d101d932be06680ec995b03b401581ac867f01a41a085a5067d32ae3628614995301a41a084e989be13a42bc418b831606342bc43fd8b4a0ff4653c06906813296034833e994716dc2244ca182b605ca64fc15b02e903be06680ee993b14742e04c9b8af6165c2dc4c99893a0e7a64bc2ed04c932562cb859f09f9151611b85448807100c2b783fc992712842e04c9182be05d424bc4970b81323e03482f9068101f6031807c991b162421685b099171474644c569190f11bc2e04c85847a07aa641c5af097a320637086a58dde1a9263fc56918fb147463dc4670b8131e62d785c918ef1b7c63ac6f30de131ce2c485b087570ea41d5803098e3063c11c81ca98df104463741d583660752637c32f069d) (q (ReplayFast.packedGroup 6 0x5c439e87410e362cdc0d3872d159e06743ab8bcd17ab118c2e04bcd8a32144c1ce4acf811a2b3a59bc2ed011a38fc00b80271cfe146c0d64acf966e2f341568bd9159e07445f64bcd97c22e5c1398bd4979710e42bd83a50b3632a4200474d811e022c22f8e808e2f1c5c38280e30e990f9e38b82b50e8109de2ca8276877b165407f840f01c60f9c66483bc966f0224046808b166e2f2c0fb8bcc9d030e9c22c4e7f8112023417682109cfb00d403a4e7b89ba15e23cfc51704291da63b482c70f3d17862f086f69cf30094059810e9cef166c2dc4e75816a0982739c239031e071244cc2331cdd223e02880a6910b2264447830f1109065e0ca81970af139c6042821d0c0d39be0c381c486bf0e2417b833b1ac60d7a736c49b091139ae1c682f709a60cea734c36108c203da733c08707161a82732c1630265398e2c585c89cc3157417682669c0b15741cd420384063812378c6f10dbd397e64085ae9c9f01947274e5d895212fa729ce530549396e2a58e598bc61b9a729c59b02ba394a72bcb25023a2c3a729ce5302f1395608c811f1769394e21d8e51853a16e2727c0690805393602980f2839713c40e54e4b8bf602526c6c0431b1914be284852e9c93023411d80bc81cf0d341dc80e700ed183606380cb1621039e30680e6915701744554e4780ae13340d646418966169c2bc424f843a093c3208d4483c708740c081f303c539160b080d5022d390e1f583429c83058c11d82da8abf123434d869d0d121b8c1de855f0b5938fe1098215041f05141074cd9858e336271ec23505c538ee63a85c6907720ec15c89b09c73129c25e4e37874610241de4e358d5a1a8a247c48f0df71a7c37d4e3388ca1702718c46507a103de1d6845481e303dc00c80f09c5f148c2e44e2d874e0f42715c301194d38a628b85008d031a9c35d43298d020d9a190c321003a0ca2713c45f074e0f4a712c6890d4a12ec2b083ba9c4715f42e04e21874e0f5a70fc31b07ad3876341869a9c370e941ea4e19874a0f4a70bc31b099d3856291850e8d031adc3404e138d1211cc708c69b09190b8611d82e09c1f12c425780309c1b107c2494e0b874e114a704c5390179381e0b780bc9c0b06240f44e01810e02147004e038b5a1b8c35d4e018952144266ac23b19a919b602f866d0cd2339c68c8009036d37fe043838d0d4137f604480bc9bf700640d34df988c211626fbc2f919491b6636c84d89beb014405242cd855a0b326f9c053035937c619a8d7100f137be0af80bc9bdb183c2fb4deb8afa06b2309c0c106ca00fc3094de99bce31041a68c3c9bcf0d241a58c3e9bcb01140524de38a3a0e1a6f0c5a10ba1377e0b0810e8203054c13981009bbb0eb422e847908a5376e06781591bb304ec0994dd785f237561fb8ca49ba7324c0bd4dd1893e17026a6c2371a99373e25b8578841b1b440a0804d041a029407b8dcd88d6372e2bf85c09b9302240a44dc788da17026e2c15d02e5370e18283030af11a561c08145014911de34a84769aab08346aa4dc1846a0bac12f4ced82fe344467681b49b7f0be41f78ca49b7b01940b380bc9b7712740bc4db98b4211f42e94db780ee36d62fd8096995f014c6574db382d2043a6d8c2e705b536be00c807c9b5b08dc2a98260990b0194642455b8ab617026d5c3990736156c6494da98a2a17026d3c4a3194504a6156814f0251369628b82169a5308d46944d6182d635826d1c2f3066536861ed81109b3f0bf4193428d851a0a1c2bc4d9d87ee0d0a6cdc4c50af1366623583d29b2f062c0d64013820632ac0094297852e36562ab85c0828f051c1c080a49b2700bc1924d918af617026c7c3e3021136361dc80e69ab3356416d4d8587da04526b5c18319ee06d413882da841f083c2e04d6788d617026acc2430b9d35561c180a69aa316842e74d27899a0c9a68ac2f90649344e1bf80a69a1f0be41934d05828a1702659c46702ed0bf617f82fd0af132b62d0847d0b9d1bce060803d03fe1bba14bc39f1b0a0e6a147c28f0ae20a5a321cd1706690b26321865b0591180e033860285970e4c16546ef8102343a309c0810c251bb602f8d508dd7017c68245d780c2175a1fec3fd07fd078604281e08dcb021c6ac46dd845635aa36dc0611a4d1b5e1c58d128da711bc65946c980a632b2363c06901791b160408d668d87089468a407980b601e203ac05b00e901de02d807680f7016c03d4129810604a20dac05f03690266040809883c702140f1412b810604aa096c08302590cde0308336866b018419a4095810202521adc08706b50cce03083328677018419d433980c20ce20ddc05f037506de02f81b68373017c0dc410980ba0422081c05d0205041602e8104820f0174083410180ba04021acc08706b10d76043835c812f020404b41e5810a07921afc08706bd1ac637286b08cab1b9432a46a78dca1a9a341c6ef0d0518ae36e862a8d431bac6aa46778dd61b0a330c6eb0ced192633086488d3f1a8434f468b8d421a2a342c6a10d0919d635086748d7b1b4c35e46b38da61aca339c6d30ce51aa636986a88bb71bcc2ed46b78de61ada356c6f30d59197e32f86c88d2f1a5c36346958d8a1a52348c6c50d21176637685d88c531bb431445658db615922edc6d70ac9004e2ed80128bb317640094d8b855a053c11382c899c7) (ReplayFast.packedGroup 6 0x16b41858eee89ab3ab43c8832f09aa134c3c185ad1d921b7c71d879296f711ac1cc478d8abe3ab43c8806700c61df42118b7b15ba32fc57f8311171e1e3265fc55f1d5a1e443be842316f6008c00a832700ce018c56e8b8f873e3a2c27a8eb50f1d2dee2af8ead0f221df42118779004600545578327064615f428c8712955f0d240338c25073e15747698de68ef3157c756879100d2019c03187790efa108c7678b05184e0e7c2ae8ed318811de65578727171e0f2c2bf8b7b0abe3ab4034806315fa32fc3c6830f0ef236a42834cbf873e0f2c2bf8cc8971f2dec5c6c39908d638b25bdc55f1d5a1e443938b7b0efa108c224839f00d2018c582806700421c867748ee30e412dee1cc837b197d2dbe2af8ead1acd2abe2af8b8e8e4f01a43938b8d093a157c393806300d22aac0338b6f073e15747698b7a8e4f1c9c1a48aaf1d553b4e0e88720971f1c340398720955f1c9c1a5849d09462e3a393c063155e1c9c24e8eac8e4f018c557855f0e4e12746b3c70d085e1e42393c063155a12640318ed28abf018c24587271d5a359c2af8ed39da62ab276cc66b0cd232ac68c800702053b4e1cc8ea500c628cc76d455f8916157a6b3c48b1d5a101c214841d0f02389c2afcead1da6157c3938ead1db2018c00f8a4315a60e647528d671c993bce00f801508d611bc07a456d8ae615b4200455f873e3ab42af84490afe3bc61e58d948abf1c9c1cf855d1d5a3bac2af8429083a1e022afc06700c62b7457681cd0abd3bbe1aa8eed8cea1ba2775c39908d632fa3c4c5070a0a12b426747278f121c9c772cead1db311241e58cbf8afe3aa2393ced9069632fc3934ee18cf218ba3cbc22b19dd1c9e1cf8ed906960d243c48ead00ce008477287971dc23b9c3938ee9899a37ca773ce8b18d13b96033802109ea37cc393c7271dc73b8c0e781d30aba3032771cbdd03a215745f94ee186960d2403384d314d23b746124ed99d5a3b4c756806900ce309c1cf855d1db23102759c5a51d653b761cc8ea50e253b6e6b384488f133ab476d839f07323b742038429083a10443c087891dbf11ac70c4edd80ce01a45b7855d16f63b660e88ed89db70d24755ced71d553b6665f87269daf008c00a857f0afa0c9c5264e9d86f63652693c023002a349a38ece9b1d39157e393855f0e393b5603480671826157474c4e97899a3a5a70fc3a508d6387a769c42908561c42768c2e902f13b3e75684489d9b008c00a85150a260c9265fccbf0b650f0e1e1843e9d970bdc1ac4ec98b423aca763c45f0b813b1628a83609d8700440018df09d83129c25d4ebf8046005426483269d7b146c2e04b9587c22e5275dc06900ce018c56d8eb997b6074c6054eb7839a073c5764eb580d2018c58684d316091dd60e8811f16c91dce55c811b15451c2638487750f0610ac3b94775882a10643ba47098e1a1c24208870a9d6701a403283a508013ac608e870a9d5f06ec30a81089d5b15ec755c399199b3a946664ea99d4a1702753c3cb0b813a961cf851507313a8e1cf83990aba1b4c6ca4ea189f20e7a74ace9519893a7e23781748e270dec2e047038e261c0a749c39f1d260e6274ec06700c62b5460481d317ad3a6e0e881cf17d53a66034806315e6074461b4e97802a00840d64e118ec2384274ac68d0d313a4e28a8d669d2301f400d81c29d0b087c37645d78bae06da0ccc5730aee066273cc2f3068e0cca629c17f045b08b40db4c218b46174260fc35b0a5a1a5c33e4c1d829a032c0844309861215e25e8c22503752e8e02a83249723054c08444ef86120d82143c47d195a36e421b8be11d0a361c14383a50afe0fec1e88c8f09de15e23a5c7d1105a038c4ac47138e26038c3a5479d80ce071401380bc8f371b8435284ba8f3314d43cac59f0b9d1e2e1d285a90af11e161888777895212ea3b6c5a305a2174a3b5c3ad08a638ac2024769861e12ea3b3c15d1c9114fe121853e8ec310743a0c3111c491cf634286aa8e4b16a41fd471b8a4212ac28546d98a3a028410a41d58e36075439e45b598a62be41a48c5883ab1d6c3a0826907ce1cb40ea87610af602d401381c3011200a4012808d0b2606cc392851b0b6a085c13784cd00921314653857907421d9c29084ab0db11d9e3bb872995aa30441a48c128e4b1c9439645b58e5a1e7c05a854107ce1d040ea8761004e070c73c80b3005202342cd8597068a0b8c2da87670ed21ca42908c068ecf2e8c6108c1d183e14841f087848e53022c16382ad182e1e2c5c883e117a11c963cf850083ab02d401381c30e5a1e7c1f3808f0112023427f851b0a82085410b8245033607543b587250f2a1e6c0d9863d980a30542848c1a83ab02d401381c303aa1e643b687290f3a06cc2908c1a83ab1d9c2d786e70c7a1cf43ad81d50e353a3e35386ce8e5b1cb43a04cdf8b3e337a5a2c1ff16893a360ce84c09d1715441cf4e89804e070a743c43b1ced1cb6159872c9d0b0e9423e85a107fd3a0e63a85c89d03147c2ea4e7f8d160eea71fc089004a005c04580f30291332628985c0959f117456743e787ce0a8a5f6c089002e023401381ad042d1d863b0879f8112023412e879e97c3119421b8e1897b314c434b86068ecf16242c28766979b067459bc4a909792b3e047808b08f6115a1f3ce79016a005c013857b00fa070c1f382ed05d2))) (q (ReplayFast.packedGroup 6 0x166034805916a62d3c0aa8e668e03030c01b806900ce019400a8021174a2f1c0e8811f00ea17b42f985f90ca21a54599873706c602640f881ff0e022e6a39bc06500d2019c5d2821f004600541cd83250a8e133412881ff17351a565228015052f1a5414b47338abe1252383c06900ca2e6c5fe80c7020112561318147149e01a407080b90042125454c8de915fa128424e83d91c9e2c1c3bc85570736146428e81e90e061dc438387370e660c442058c608e0f01a43b7840b0e0e2d42381c1710e052c1e57e84a100d212542e04afd80d2125454acea515292a6605b8a6f94de128c0ba8c87073112562bf8da709292a5605b85c119263a7c1cc4a4f8172355a520c0b708de32ca3c7c069003e087c1158e6518751e062308d948efb0e046ca477b98c601a475d8721839e2fba131c14704c601a40318721160a29043bd877d07323a94643477d80d2018c39084a316091dee05b84a302e91c860318069016e008c00a8721076e0ee457e83230efa1dec23381748efb1c841db8023002a01a403183b915fa0c8c237877b9d7e01a40318a410b811c86070840700d20194713877b080611e475686138efa10a43c0449f88ce36a2131c26300c601a40328ac1093a128c58383df1609098e1ed806900c61c24582844114823a4a0a3c2630c261e3c0a383990b6e1c841f2c449088e11ac1d283d6828f1e3c1cf849f0c260f94034806700ca018c02c8015147a2a945798ad515762bc41c7815507c60bcc745855d0b6a2b9c269833b0cde293c54a81471b29293e040821f018218223bcc383171e0e6a39ace590a91127e39a826315322d7424f80690ef2293c2e04b5d9532184c1318b5d073202dc0ba8ca30e42322423783d696bb1cd40348a771d452aa62d28404953329bc1314a9783fe0262537c4a31d49295e37385b28e6b1cd43c7c4a304c51cd61a4861304c61cd475587218e420e7a39aca751d451c8639085b71de21122387c4a30731184e131855f802a008c309832509920c8c1e4855e8e0313340d546fd8a4a135a309c37b16b9157e52285c089ab0d2c1a38af084c7098c011801f002a1354233846908ca0c8c30980f50abd184e00f801501ea01a4031861315560d345c3461386960d1c55444d584c60f942388e4f07320dec26a87090abf01a40318aad17160d245c444d584c63bcc1cc426387ca019439a86fd0abe0d241a58eb504c613545e2426387ca157c131873506920d2c30983e308e2393c5ae8a971bcd184e0338b5d1849157e39a806900ce157c613834d16ba308a2afc3e50e6a1bf403480650abe295c5e3834d09aa2f0a2afc2630e6a01a42af8de914de1e322afc3e502aa1cd437e80b900d20164010821f0e0204745418c931ace31846ca82970abe0e6c6f18b5118d60e2c0f486130e0f07dc6184701843e1cd40e880c307ca05543c784711c9e33bc3c380691506317c2e082e90e0e155c1cd851d0e021c3a37ec4711c9e01a41cf87090dfa2a0c6ca46fd88e2393c384839f06923ad46ca4001871e01640aa83e30dfa030c0e8821f0d4222ac2f5800100e91e3e39a806904c60f942388e4f00ce01943c78c55177a305c61c83e3152f074438f478f80d20f942388e4f00ce01941a58bb918263a643c3c3df0e3d1cd613183e508e2393c05c806900ca018c00a80210f1e290c5768b0515860f8c6ca839b152e14741c1873503d21e1c54d4a9780c6290c2e0478f87ca1e3c1318a970e42365254bc4711c9e02e4034806500c60054010839b152e29045758ac107be170428e83830e6a07a43c38a98952f0e6c238806307ba0d1c5ae8b6f15d2018c72780b9002a00842e0851d07061cd40f48a970f0f360c3c34b5d948a359c2e047939cb234b23c7c06900c61e4a131c06900c6098c3c78793955628cc55683470f1a2aa23c7c2630f1e0d241a58ed70f1a2e223c7c3e508e2393c034806516ba1e3c5c5472787be1c2a131c3e500d2018c131872715e62bd451e83470ab62bc426a839e8e4f11c4727806900ca15741cf872718aa2ee43c7c3df1d611c9e1a4834b1d6a314426acd671925098e3908262892b2a0c1a68a7c84c7170405c82ed1b56156c28e826287cb1c9c1f284d50f1e1e4c1a4834b092a3aca65fceb5017215745ed839a892b32fc24a8c669d671e3c3c983e509aa3aca764c1830dd93ace1a4834b1d663ad65228a7e9d670d2c1a485c11ace12746334e3b844a346a6b3c37d1d9a0e6a3c9c78f07ca1c9c26a849d0f252f6e64e82608eff0df42e0470184961c023b7c76f04961dfa5a1cc63018601a40338bdb168600e40ff86c50bf601d2631c24503a23aea3c9c06918da2a141a68c630f261e32378c6f11a5932fe0118015079e119c191478f8e4e0f9426a849d0f1d2e3e00a80a7171b145c2e04b6f80d2018c5218a41068e28fa580c1cd1d091e1e0fb81ff15911dc63c3877104961cd2522c023002a15fc2be83268f1f01a40318b0b160e0d1c580878f0f27008c00a837b079e0c8a3c7c06300d22c1c5858347160229143c6cd950b820df41cd47838a2e141a390c01f002a1c823bcc01f002a372c07947218afe03ca2afc55706de0e6a26ac4a307cb0f94772872687cb1de42af872707ca0d2c557806700421c841cf43e58f1a1de42af8ead0f22019c032806316de2b0c56e8b8d09aa1e3c759878307ca) (q (ReplayFast.packedGroup 6 0xef235fc15f1cd9078611381e08d770e2437246a784521b6a342c0610dad06460c887268c93056c08842878b420a1a0e5c2410395158e06a8dde8a1f02fc362436789a6175a194c187038508061b3875f0402143c3a380870102146c28e87550eba1d2418783291c01143e39582490e310d9e04380810a2a144c3ae87490eaa380435f86850e760d9a100c081010a143c3af85170a261cac3ae87551c021b043248201033a1c62287c75d0ac61b0432486a70a1e1d62353c5630d721b34290854a8a1f158c35d86a70a1e1cac28d851d0eaa1d2425484bb0e770c3c3a3450f8a1e1d8c38c8081010a08040ce874e8ac7143c3b787628a1f020c04380850ea21de4287851f0f0e1cec2c485af0dc219643ae85230a4214443b287590ac6167c2e882bd055e1cfa287c087010a143c3ae47878ef2021c04287710eca38543ae47798d761b8c3bc85af0ef7162439d47518e861d743bd86bb0d721b8c36685af1a5a152c2c085870eca147c3a884810b9d1dee70087550a360adc39547798d761ae437186cd1a5a152c3b2851f0ee30b44610476f810e1c6c70087590e9f13dc3aa4737846607220ebc19d03ae38e431dc6a50c751cce015801903591c9e13c81c68e4316fc28a8e1906411c7e0c381c68e3b370c65347138a9e39642d9471185d2394a12fc2ed04bd0cde17983368e1b08f42a045d79d86175a385c18317a11c2615887c48e07014c07a470190760ac415a883c8dff0c4c18888828cab00d432a46f789823a3c2a540ef82fe08ac0da4047808e03ba378c3a708a91a5625a80308cef13946534655817e392c03a46359d72074439046139026206c0ce882c84bf05cc0bc825f04ca08b62348b8c828f033413d810e813314942e486f70caa1ac413a856309b1019611981c480c7103c20a841b141501662c284a70f3616ba00ac4d3045900060338065028e01640008613002a0d2c01b8349174e2f1434a8099166a2ed405f81d100c60e6474583631792134c74b8b9d152e18d462940638c26000402c8147002a0d2c0328349178a359c52c8c92802b019403180e100ce2b0c55a8347157e359c04c8ab9002a19dc7278ac507ba3a5c55981cd0e3d19de0328063146a125a309c06500c6000402c8613146a2a62309c349153201945228a548b6b128c26ac57f020315ec224402188d60f5a000c1010002051c01084a309a9157e2b48567080913562db844701c216dc22483a516f60f5a248c5190afa31ea080c55f000102e6344869b092502de1d08404804705fc58040018172008c24e8e4f0942051c05b811900b20d241a58067184a319c65f80011bcd02e601184a100b202dc1a583491d6a1e32011c023016e051c08c8ead0e21008e02c80b706960d2475a8399073e008c74e8aae80470e7c2a38147016e046402c83490696031c033855d0046379c6128ee71a3e087c1c884d30bd6183c33b849502021bc4298402380b202dc1a585b30dd21a7c1cc839f028e0464070837b0172386401183e3092102e60338d271dc61bfa011c147016e046438540158e12008c00a84d50e0d02de0a380b7023601641f080b889ab3b7c7568613083a108c3c840b980d201943858403093a1c3475684290e2102de0318a4300b2051c05b80b909aa05e424e8e4f16160f8c3a744d581c22a5425083d90e05098e2b78577053102e60318a431ace324c6b380b88043051c031802104c6135408c811b15e91356131805900ca018c55d834b1779098e031805900ca098c55d8a5306921c045db4263828e008408c8063147a128c75140b98e260e62010c0630042016405c84d515ea128c1cc805900c6008405c84d515ea28f42518ccc8173018c0108a3d04c60dec754802100b2018c251849d15ea393c05c4263804201640a380e100c6008c00a839906462f84251849d15ea02e657b83dd0e15008601080710dfd00860a3802100b20d241a580b900ce098c6288a751822344468f8bf7186a34ec2ae820b1ba20e7a131c147006e008403a80991d2e1c7204ccd67148a1574389839a8043098c2f685f90bd619dc0a3803700b20d2c05c806700ca008434a85b517422ef459884a307320e7c745836306d6151c2ae8bbf01322eec5d8839109a6088c296850903e207a45d645b5948a01641a585b50e03128c76e45b580b23a8c24e8e4f18b60f8c385449582aa0f8c081426380b20d241a58c51094601641a48067182217cc32885eb19ee02e4034806300420e7c74585470aba16d461a84d3044607441288d1b03e207a46174059828e01a4033806504c6016453b8c131772046424a84a307320e7c74585471daa157462c8c370446030c68f85f30ca209541728a411b291256131814700ca01a402c8bb9023229dc62a8ea3093a393c3938c5680b3098c0a380e100d201940118015149e125439980591caa31045d9870107320c8c192849d17c21334621877b0f0d1c060348695169602fc0338c0b06c61c042f68d111d2e2fba380c0bf00d201945d98067181600dc00f85f9012e3a5c09a81370ef62fbc5e9878f19da39941398c3a80b31ccc24a814704c61a543808a4f01c2008c00a80590e0f389c191405980b23a5c3bd405986f60dac1b181190186291401b80750bd617b430785f91d2e2d0c10f870700b2365464c470780d2008404c8a9703e207dc38381e717c5) (ReplayFast.packedGroup 6 0x2ece00d802f17653c6e06381029e33097410c4f17847607ba78acca708013c4e14a829102ce044252aca5512613c461d284469e1f0c341b44e539ca6144c2be88029d3715f45ea4e538a26388c23783988f570ab43d54b8588c60ed40988acd86c21162097c12f08a926467298b8490f7169c785857890f30b044c84877806e01da437c87710f60afc440486d90f221b443749b193622b3474d8bd69e1b0a5406c85789e1709ac7854d1380a2344a77cc27b0af1282e1d68ef89363282c4d84f0b84da00c243cc2c3058e21e2784c24103893c1e78387ef085a276a783c427083e1fca5fdc46d199128be60b8bfb039e2bd2505c1d3039a2b524fbc46d075600c407483d28ebb1d7442a49ef93ee27bc5054a1f8e4a16a42bb8290932b0b04161899493ef27dc50f841d145d394e7298bc09e0b3c141cb4e5382322bea41ec83d1ca526c66048e9b15cd03ce02a80f2925f24bc1588918933726c4163899a9e0b11a46c84f0381a2034c2bc4f0184da0a4277fc15f09113bf62378de29df70a9c1484ef988c6114a77bc2c114693bd61da845493db16bc69689ec9de7245c158892c93d306cc476480388d217023fbc8030fee109420789e8940b1f2c21789348f73281421184270f71281646d842f0f751fee211842f0ff528065008423081a279a500c9dd082e2802405c36f0b81200e5028803083227823fbc7f70816202a6d9c4011b660fea778c91d1ddf12a43b4451183ba144232ac1ff0ca914461ab85109dd30be41a24ee78952142a772c0ff17793b8e2918e5b19a1275618989d49acf005c0798d669dbb01cc5694edb9db636e2529c52114a52c063528b009db71c4474349d5862227520fac52103e93b5e23683d29dab104c4ff4ed3885a1f1a767c52319851a562d28579096712cc34a4ecd833a32020fcc1f909793afe2918ebe94af19842fb41f98d52295a0fac1f50d9a1a9435c8b3703f23aca640c5ad19022cda4e9c3130622274a741ce830d95384620e8e109d8719d43554ebf833a2cdc74781f49d7710e470c4eb988de3332340c46d1a3507f6126854a83eb12a42a581f503fa1a047594eb582322ed2759c4a90a193ac60ce87a88ec31d845804ead8956164c2908eab83661362752c3bf16961dda751c4210f713a7e712867106a93a66355867506a939462cb8e509d2f370c1a24e9596961302631c31318c53a4e02680f29ca7394c4ec84150fdd201e40389e5081e1fca745c425127139fe12687129ccf03640894e659d2a1232731c30b0f11397e1d785789cab09243894d1f8a46347a403c40b084a201a729c41108561fea709c41d1c2632ea727c69f0da9392e125854a9c2b1ab43654e03861a32ea6f4c51f0b9d369e2918548944f006c0178322941b107c21184270fe5282e506842d100902662c7809893db16144c4473b8e761e464a18975083a258239dc7910e7610a449a47919272108c4ab406393da1e446d3880300c628124f6ca0b144e27b2505c9fd1416105c4ed4a27881a108c4f249ed93da102c5134de788521f1a6efc42f1271374625585210a1937266e487c7082a24da6e4c42b08221f326d5c44707a1369e216841308521fc26c1c0b302f1359e0458dc883d308c40f44cc98afa332269dc2fb06c1349e39a8cd09a3f396c6964d1b874a10e41e84d118a4a15220d3c18b034d33b628c8c86969f0e945a74cd9809a028a666c5151b212d3e21c8b4e987730ec4974ccb8b4e12d42bc4bf797ee2302092c073024932fe64085ac997b0bec5d14cb38b4a15e2651c45f074e31ee02b805307ad31ae72f877698c71ddc73f86aa98bf015c1934c538a4e162c2e34c438626389261dc2b7118d30c600e807c985f038c3ed482791720aec4134c1f821e1012605c2bb10392ff623985c697ef0aec4174be3857620b25e9c6ad0dbd2f46253858519052f26255852714a52f0e05d8172977f165c2e743098b0a16ba183c30706112eee206841f14412ede15d88b697670c8c2674bb1809e02925d6c31319712e9618083608e2b1c5415a873e973711ac1b58e2c971f105c2d64b87856a208a5bdc2b11225249648782b1124927be20f842313dd1ade35b86ca8b93163c16185c896df16242d74b5d805a00740794b538dd21a7c7064b5188ce36425a7c59b07f52d2e34586aa8e371614701871a9687107c21189ea966720d415c892e96631b842d94b078d722c063668548942f162c29285c69423285c2928a1095fb03fc6654a138a46149c5094af78a46149c4c24ac5876215e255fc01d03592abe1588910952f242c1588920952b02ec0bc4a77892632f42d94a558562246a50ac5211429294e19784d6949f0c4465d4a45994a13ca2f4c5230bd1290620e840913cd06960d284ce946b1494731474580021d12340c681097924562c18c8291071044500483d883a102449b483b922e0ad4419479b8b2e174a3c8c41d083e10244f4417782b205da3c7c90f0f1b0ad4415478b904e0ad44854787930a149c4c7477992220ad4416476f8e921d7e15c82b1103d1d7615888528ea30a7c53c474f922a0ad4418474990420ad44824747923a0ac4483473b883e10843ec472790461c8615a89068e330e3460f46fd8b1e3362377c0c10ddd1b9628987208db7162c37e42cd844e0b3236bc15102591b162bf878a8d8308d467f43bd8746)))) (q (q (ReplayFast.packedGroup 6 0x139c2a040cb8196020c0a580bb0c0528b613881c294333f1c58b49f5994e0be458f400989a208e458b823316320904594805d043639c473686970cd2002429885330a8e142459184ed16420cec179800d9f720e6a004c0bb0b861714593849d0911001e0a9805d04e6001c68c8d250c6200340dd4007800e002475749ef810a060c295c0231f823a1223ccb2907220e4c1c68b21164e2c8c1f58b2507d62e9476f847909020e7c27c89ef0a562d0c4fa8a2d083a2862422c21103e6074c4224fcb821e2c3a7e4c34b09322c92736c085044e3462112c21f044a2c646838b168b9b17347364d1d82a6193658d8281161d191e0b481108a5f0a0458d42c58a12087404281e303e6191c68e865f0c9a352429782c504a53f1e7a78fc584fa2c6a764c0851d913f0e0e68fc183a23efe7db8b129f7b134c1c886690c620cd400880149f770dac69d4fb986d62c7a7dbc049151933be5878e5719dd3ed652385c09e0f2cbc58d4e7b80fa2a32597c14b1a5e035408a8b11029e1c4458e44e389c639ea55bcf07141b283421784290ff92706213842d140d26b615982b71209267e4cf89c1057e26b24cbc99f05860b044cb4aa19542046c55b4b2b965607ec0f98b2e96572cac0fb8b989f671ed440d80e3117104be231812e8e131c243e14fb187261a827d7c04d01e93eb602a80f48ea315ec3a84f8789461122735c0511f0d14be114852e985f22ac73589c7801e0cca4dfcc2f106d022e04580bc90f30b0c43c49ab937e26ac15f89c69b4b0ae4158883897db145c5f64d79811202346d24d6788c600943a68d66811702cc047808b1af12b2e0fd81f716c92a4e28e8c869523066c10846ef806a1bba547ca9115962a3c0f98a92959707dc0fd8aca95c3117422c4ac9879a0c9a548ca91159207fc5704fab805e00b41374fa98a2e364265fccbf0eed388e28d8e22834b146c18f81a49f4f029410b4d51890235422fdc3130eed143e2fd850e9f4b15f42bd85069f47031c0aa81028d6b217c4b6819d1179179e2f386b49f3f19943474f938aba141a7c1c57f12ad1e467cf8791084e10bc2bf89348f23047c2bd857f1f061e442bd857f1f460ee44b04f839f263e0a7d1c57b02e20a9c53a804b14793e7e7cf857b0fb13e8602b81ad005e0c9a7cfc57f1f3b1f2c7cdc4230f8d3e666b88f389f2f0dc41cd4ce999d212ea7cace5f1b713e4e2bd842701c620d20dbc21f036d3e462f580749f1f122c1ce4f8d86fe37d27c5c5f9012d3e262bd857f0e753e1e2be857f1a1d3e162b3856902be056c1ff4f838af615fc4b04eab8b263aaa7c0c5210a9112f612284bc9b8f15fc6e34f7f87d636220b3c57f05220a540b38f0d0d8a04426c9c01b1b253df6235831b07a1121e2d084870ba509d60d982749ef7016c02e806115813b1e2bf8ec69ef31e142118cbe9eef2f8423284371eeb01541e846298a4614320cfc62f0c52067a4e7c0cf01a611524dac46d07ad267e4e789b5058e267a1b3c39106cd3dce1768d4c9ee308f40f74f6f9cbe174a321c34705e6060c1c8864292ff06744bf4e599cb2153a7b6c8fb033a22ba744ce8901793d7601c8f5c9bf737ec0764f6b83a218ca7b4c02b01d93d9e01a80949ecb032c0814f63831637ca6e5c4651b953d86065812a9ebf13842bc4f5d83a601d27adc55b07353d661f084309eaf00d403b4f558b0e24da7a8c0191ea13d4e0b48114849f06040f9824e9ea300b41924f4f831e08e40e14f4d8b32166c0e480bb0229058606a81609e970c041a24f49801600443764f478a2e084a7a2c45d08f61152797c0cd0225351612081c8960f059c08a46f9848a153a35ec0e3078113be2b984ef08b11ace2318d908d2715dc2b883fe88eb11d409586210d251aa618785491d1e12ea164c6b30df10aae1d88400830b0aac0c282c91a8912f625486a90d7a3cbc25e450b960e142a7a1c481141535d60ac8d749e8305640994d5d80b6357279fccdb038d3cf62768c8e9cf30e3c73c4f3b811a08e405e4f3987120bdc1994db7869a0d946db40e7806e039a6c7c1551b1d1bc622f86f09e6f1a243384f35818601e22f0c58d0bc2172a13ac26904e93cce20f8cc09cb339642d74f318d4a1ae471c8f2f9d66066c0ee82129e13065c0f744f189e23c22166c14f05993bf60508efc9c2f146470b4be588ba2f9277ac4631de938b622f8e2c9db30334324428788ca0a1a165c22f0595340e02e8d029ad708946b54e6b80ba3b623bac1cf0ee9345e2698e6b1a2e06e2321c4d30c860052319c6330be201d400181b69e5b095c05e4f2b8b2e173c121879a9e53167c29d85d09e4f29e42e04f259cbe3c8e2e885d305de3c5611b8dee9cbf0b5416980bc9687280423c8b4313ba10a45044c6997062bd408c8bbc98bb02240478386985b022c04784589803042c78a40df8ade15c406f4bff97fe30046014b4d89622d32615c5a91cbd2fc610b821904b207ba5f3c2b111612f9623c80f697bf215c214885e9767216c42b830d10b12b162d28ac4967b2cf45f881f717c92d362898bb2968f31a462e4b4598562d145ef4b3f967e30b45a681fb17e52cfe59f81f303fe2d1a59fcb3f03ee2f9a600c5c518013c862318d9498d3319c2e28c689deb04c477a4d799af2115a0b0c1610221076e12381da9e3f06240f64dfb805637ea78ec2b31191) (q (ReplayFast.packedGroup 6 0x138e03882cb03960d042688daf151a07447648b17002a2c3c06a8273163a22341fcc23504762c6458b82cb03a23b221a2c4ed0681072e00c8e7b01aa09c400a8b0f0056002c1fc83451cae0b3458d8b2903962c541398b1d04860ba416d43f98682035400a8b0f09da2c5413981d1163a286458c4345815a02bc1a084d1002a2c3c03880c5005a32941ed8103195618cc1a2433f963a392458b4105802a2c3c00f8025001634a458e8d6d04e62c5206ac0191cf6002c5238a6f01aa2c64165802d194e134465283b1067e005403883ff1cae04146558f6b068b13b458a41b580f2000c0da4105802a2c3c06283db07d6395c08240d5802a2c3c062802d01aa08cc11a8231162a2c7458b8ca5194e0f6c2688b910357185438540d5804a002c36340cb846600ac516406d84e2071a02fc6270cba19143118631030609cc0f081b5048e362a00ac071018a00b406a8b1101061b741a28015165208dc121823d04822c6458e8b17162a0b2c156805f00da032c5908797164e1eac59186d7071633ca065c6dd002a2ca41208b1509c608f458b8019046e2c643268ce304e2002c08a86dd002a2ca41208b15047a2c5c0c18071003208dc58c864d00be03545888243163a0ab416580d7068a020c06c80c50056291c065812d0c4e189432280b103c20e3c0f88b2703560fe46cd464d83a239ea271c6dd002a2ca406a8b1104862c7411e8b17055a0d14062820b93ea18ba036c0151652036406b8a4709c5005636e80d901ae291c3268b190466005458d806d09d22c82036c00b05da082c6918b24802b2cbc31786dd0c9a2c641198b1500be03545888235163a08c458b82ad03060d1404180710cb635241a08b2109a600546958a8d00da1f8a597c0d516221b743268b19046a2c741188b17055a0d1406289f58c4204b2326c9f5162a2c6c06b80d900560a0432681c693eb3f0c1658b2f164e0e4c4fa460d8596134c011860c93eb0d1402f80d51622020c0388d190cd2181c673800b13ea2c8426980150dd60044138833b07b604524fac0d901ae00b45238ca88bff17fc6ae84d1007627d2597c02d165e0e446ea8b20965f0b2c00c8e7b068a017c06a8b11010601c468c802d0016375459084d31f7a1bac1a582711b0a2c921a2c6dd01aa2c4406c80d700e200b400f8025015605440a78b27163a358469586c1047e2ca45468b19162a07441a28b2106ce0d247e48b1f07320dac6fc4345948e0fdc2748344943335dc58d488d805607ba3d5ce6906891e5e1fb83448dbb007c012800b01791b0e0f78b168cb7035c06a839307220e345938b21164632d47a5464d948e002c08a85a51ebd089601581c480e3089410d802b038608943268b29045e01c2326c225043600ac7384225803e2c5400582248c870444587461783a23cd2306c049162515562aa8b1504163f0c58c455580760bcc1c8834709a20cd433785f50cd2018420385551632030c0e980771626395c67e8281163a3d3c5978e6d162d15560058a470466097a105cd2b151a002c5238b150aaa073c58d8b131cc20bb41058c9302f115562ae8b1509a22c6c64b8e61046207c458b86c30c86142458f852f9f762c8a101ce731629041e130807f873e31f41cd406f871e01bc590400b911a002c0ae8b1c80df0e4c1c58b2900de2c8a005c00b020d01be18086768017002c03786dd1afe2ca2005c00b162a09cc03f800b162a02ec30b8ce70406074458c8d571635080e0058b1504e6052c05d879701de338c0618b13162e080c58c44f18aaa0e7a19cce2b16450b2e0618d2b15190a7e0618f5c831f2c7c6478b2080ff056c0ac8b0f19f22c42005c15b00fe002a038cfc51639002e0058b29161e2a34037807080173a140c3818f162e002c0ac815d16222c7458d82ad1ee6032e58b8b13163208440f9884280e3057458e815f164e056458880bb00e207140e18e8509a209c45948cf9072608bc30b80cb0cba1a5c06182ca80e3057458e81591622002c0c787ab162d002e05d829f00163a44038864c853f01c458780bb053e2a3403e801b0a5e070a14fc071161e02ec0378b2916362d0c140832880e302ec038827100fe2a34005806f00e62ca45a1815902be061c737860d164e13c42688b211b1e0f8c1c786190cde0ce2038c0bb0386006c0c3807100fa2a340378b43165101c605d81c3003601f4005c0bb151a002c7378b1303a62c640388d368017002c083c15b161d002e2738b2909da2c841c88a8d020e002c0af8b26820f2a3405d81c3030e2c4c0e98b19163601c413284f9053d01c65468b1b03a60bb458c400b96420f8c59484d1029609c408386190cde196c19d80710016003c681822f0452286458e4e85817639c627381c4866f0cdc58f4b439626074c5a18b18911b01fc546406f80de1b760ad8e5680df223402d80bb02b605640af815d161e2c445938b1d00de2c6c58a8e710dba030c6ab8b188dbb08bc2e280830296182436e865f07b60f8c2988b2109a20d0a446c393059a2c9c0b48e56859b0e441c9838d16422c9c7bf8b2285970b2c58c406f82ba2c740af8b270b8a03e472b851f00ba0b3403785d500da223232dc3e306710b360ae8b1d045e057c59385c5072605645888083029602ec05886090cb6197c738853109a207247398271059a2c5a738c5471af92d0e05d85530c07) (ReplayFast.packedGroup 6 0x8d47da8b1d06de0df45918b1f071a142417a835b0cf619f431886450d2e1c2c0f282c70a6500360388a471642007c2ae8b29073600540068bdb06c60e446958a8d04622c5c7da836f06fa2c8c58f850906920d6c6b18334801b0bdc179800d1645032e1b5839a818b34ac546834b073e128c592407b84e23c1c58740798d2e14c2038c071162a134403c8d4d1652134c5908e2b0aba38146478267002a378a03cc55d00e22c5426880791b5a2ca42698b21191e14047158e05002a14641c3407980e22c5412b84d10016007c59484d316421b1c0148ca680e3134411988991ce6157413082170a361402035ccdb03890176587815319dd00ce1c88b2504460b2c1a58033162e021402e8b151f860d9a02ecb25069633f438f8b1d05022c3c72b83e102a630ba019c22305960174739803280bf0d2c1a6818e807300e411182cb06ce01e458a85eb00ce18fc005822303c60d9c58b8f3b162901761a5836704050096088810f07d20fc477c401f803e2c640128b1a80673f0c58a4025801634ac546802503a22c5412084e70f3900966bf8b25059615440128033162e17ac02e8b150482180a019cd2b151a1544004800b148e101c02f807b00f2395c019803b007234bc0888b1f16260a1413d84cd1b3e2f841cf405f869a0d2c58f802316410176004800b19ee338c1388d2f161e09cc58e824305d235aa012cd2b151a15440058a47011a08f46af8c8500d200045878b2115322c9472b83e100f635c479c8b230e1a13447dd833680470be433b401f8aa2291c11b8106802b0e6c233839e802300a40478b23071219dc590400981aa2c8402f8b1100120e3c1c4812d164d002600f8025001602f400880dd162a0024593805f162200545878071018a11445918087004601745948243163a054c6b4405d8046017c5888009164e1144591801101ba2c5406a8b21002a2c3c03884d3000e0d7c58e850904762c5a011c01100122c9c00a8b0f018a02ac1658b19020a08dc118810916522c5c308867901b5004606e8b1500122c9c06a8b2100220b2c36e8b19020a08dc1188b29162e134c3858ee101b5004606a8b21002a2c3c1f08b2507b60024593805f1622007c012801102a62c746f7849b0d7e0b4c09881768023037458a80d51642004458e8023046a08ec1218b19162e2ca4042818309a614aa011c1ab002a2c3c06e8b1501962c6c1388011163a035459083e1164a0024593800b00d6017430a80231f81017606e8b1500be2c4400a8b0f00ba01c40158ec90dda2c5c0bf81e71c822c4c6a381f105ca338458c406b87b6002c26985cd1651004606a8b21002a2c3c06e8b1500ba01c4062827301be04a468c8d491a0617bc3188011065e0cc403580ef036a3efa035c0dd162a0054587805d018a00640d885d900d639ea008c015161e01c40628d0300ba3464318866901ba2c5406a80111641032e06f80ca83570024593805f03562c4206fc009164e017c58880df0357021c096c4511645037e06f8b1901ba2c5400a8b0f00ba01c400c8d190c6204b4594823d162e1934671412d81aa2c8403884d31f8606e206fc0dd162a03545908015161e0174038823704622ca458b84d3010a07ac38540dd80122c9c00a8b0f00ba01c40658239047e08cc1208b17163a2c64594808502a60b2c304867f01b7017c58880d51642114435d8b2281970024593801f004a37ba004c0db162a002411f86dc8013036c58a800905962c6411986dc80132c7406a8b21018a005458780091b1e342406d8b1502aa0f8c02e80711a4a39b458b82390251002606d8b1501962c641658271002a2c3c0aa80d516420f8c238805f1622037401581c703862aa400440db81be2c6406a8b2101b62ca426986dd01aa2c8400a8b0f018a08c411a8b17163a09cc0d58d8e81b7037c06d8b18825300ac04286c281bf006406f8e7a80db134c7e1806c81bf0b2c00a8b0f02aa035459083e300e200ac0e8806d09a62ca406f80851ee22c5a06fc015161e01c40aa8b1b01aa2c841f180c51156349472b827104e62c741748d3880db19b47a4833a80bf017c0368b2901b7007c012800b00cb08dc05e405f96321b740368b2900ca2c5400a8b0f029a01c40628243047a2c7458b82ad00be04b2036c065162a0054587814d01060354590807109a60e4436e80db16320b2c306806d151a09cc1fc8b1c81b71b7406a8b2100ca2c5400a8b0f029a03141188235162e2c74156827304161a9a036c0d516420e4400a8b0f029a01c4041805d0c1219bc3038ce700ca2c5426980c51a06004637581bb002205fc19a8b1300e63eda032c02b01b601b41658065163101b606d80df0056072c11c823f162e2c7403681288397036c11240df81aa2c8400f802500160e446b98b2881b700ac06d823f1f8a070a06dc015024e037c01580db05962c6469882331a6e09b469e40db963a139c59480db01aa2c841c881291a6a2c5a094c0d5164200545878083029a03140388d2507c22c941f18b2700ba181c32e8d490c4204a46c5813505ca35ea06dc0d516422ca41c88015161e0534041805d00e2031413880cb16320b2c7a78d49162e1884156812c81ab0054587802d148e03540a68b1101b6037465440d5802a2c3c06a8345162a2c6c1398b1d1b5e2a340e5834109a209c4038800b07f2138c30acdb11631))) (q (ReplayFast.packedGroup 6 0x1fea0f5c1eb0836109c4ec41eb8fde10343f841e7907a201c4ed87fd083227f20f2c46b07a1078e02a8ac882ef05dc5958b2c839712b465941bd9f56370a0ddc401019a36ca0dcc293052a08fc03541b5899214020a3c3a51c320f4402a8325005a0bfc17c83fb080205a408781470d8906c60d88ea311b606c620e842b0f7506ae0d481ad0a2e353a0c7ce5f090e38220c1c4e71a8904b6099816508a504a6094812d112105de0488b2b172e07fc5d54153812207dc5a24149927604c64998313126904b64428129061a2222094c6ff11090446417895b01c61f4a084cd590ba502b633385ed066602b403b4107857e0b1c4e14105855a093a073c0c901cd03f61c5835881f7014c027814881df09d42f38eaa81bf145c76340dd809a029206dc995133903561fb8a0a818b16342478bfc80f711ac6664075862612ea038c31d004101be28e821880db00b400e80ec80d3257c071883280bf31a402f8b59023e2aea02fc11d02362a9202ece530a0900e612e82ee8067145c28e839a804b0e947be401f8a36133a00ac30b06ae3bf2008c46d1b5500362b385c080170acc4874009848633fa002c01d06c1000e1b880a88003007c0008b2100d234ac546800d004a2c540e882cb001600240088e49162e00542688c8f163e00ec001867b0bde18c403a806d19c5000e0008b21002a134465382f1000a2c8c594800b00d200240088e49162e14240018a4706b60d8c1cd83990aae324a00ac00516462ca40008b21001601a400480111c922c5c2848025162a000c006821f1a562a340e88e3b0c5e18dc33c865f0a5a151c1cd836306b900260028b23010e0004590800300d200340128b15043e34ac54681d10596002c00a8ec900120cfa00ac00d004a2c5410f82cb000a2c8c0438d2b151a016c00186090cfe2ca46ff864b00022c840e885ff00161344653805f05e201c45924009800600340128b15043e34ac54681d10596002400586eb04e20052008cb1d0016054c0ab8b0f164e36741fb8c99093a337c244400580022c8471584d1000a2c740008b211b12000c00682cb004a2c5410f83db000e2c3c1fa8301148e32a4004800b021e09ec58d400580022c84180800300d234ac546800d004a2c540e882cb0016392458b8ca51c5613447dd8e3b13de2c7c67b803b0bd6185c1a68b2507de3dfc5878155164d000e0008b2100060014594838d067100160008b2100062ca41c68b2308f23622001c06f164e00340128b15043e0b2c6958a8d03a2000c002805d163a0004590806900223582002c001164201a400582cd16520014593838b1646342c71585371af900161668b2900022c841f584e50685000e0008b210012002c08883f700de2c9a000c0090016000c057800080070024005800504e23f2c01c800500662c746958a8d001a009458a81d1043e000c16585d7001605545938b1b1f923b42036c2710012002c07d8fca800b00e46958a8d001a0b2c0128b15043e0744001801f1652175c1a48b1f000a01b468b852e80db002400583db01fa190a002c025162a000c6958a8d001a074410f81b919ee17ac31b865f0cde00e4165801f1652175c1a58b250012002c03a800506760f6c0888b0f02aa2c9c64c86bf0a8e170c29840398012002c000c0011b4200e2001c4d3000500e60368389071e2c8c01c8b2680db00340128b15043e0b2c0368002807334ac546807b06923f2401c407b801a009458a821f1a562a340e882cb06ce000a000c0010007007c5944001800613446958a8d001a009458a8b0f043e0744165800b06ce0e44036834b00023b241ed83e3164a2c5c5938499073e12247248cde80072c3c0068025162a087c6958a8d03a20b2c02d801f1652134c1c8806d0eb21bb437586a1000603fc7c84039963e0dac1cc403382a601ea012c0d504722c5c1208b29001a291c0128b2109da356c6538e2b060a2c8c28480330e3e30ac0c88b1a80672c5c1228d2b151a2c4c10881d301b50096012852f01aa08e458b8241165214240128391047e2c7400682cb1a562a3402d80dd00662c4c16280390a8e031206ecd2b151a074c5898033830e391a012cd2b151a2c7c1a4802501aa08e458b800d048a00cc38f8845162500ce6958a8d163e0d2401d802501aa0904594839104722c5c042823f163a086c00680dd03a62c4c58d80330b6e128c1f2839881bb0b2c6958a8d1a3a3572012c0d504822ca41c88239162e021411f8b1d043600341658d2b151a134427081bd01ba2c8c7dd8b1f00760bcc1a480251be103765948b17010a09146958a8d0a120bdc012888b06922c7c7238b130422036e0f9884a804b13441c882cb1a562a3402d80090016291c0e98b131636391c58f83490aaa0cd45928669004a34640a98b0e81ab019c00682cb1a562a3402d800b148e342c591808701b62c8406a838905ee074c00f8b1316362ca47378cfd06520a0413c8283044613442708b1d161e15e40a98d190cd20cd419d868506960d241ed8b27164a2c7c7e485b70785036e033800b017a00a42768ca681ab019c0058f3b017a2c5c00f8b290a121c8a038c2230946348c17282550a8e14841cb836306b500561398fca801b2c64005800d00e2005458a4071846613b43ce40158aba0034523807f003e2ca400580691a0e2c5c11480151c0a0d8c038818304c2) (q (ReplayFast.packedGroup 6 0x23c44a78589137626dc799847108e626e423180f7075a0ff4505494f8cb625121fec4490ac6100c1fe833d1c5521e64a1872711e2196c3a38907128a250443c81711da624e243cc2c70bd208a22ecc1710e750afe29184bc820f0afc4cc82bf020e26ba15fc5d9057e21e44d046bf890a1e6c0b186f08cb7241c3ea865b120e1afc1988b86927f337c281472183be3aca32dc7210cb520e62a085d08cb7196c5c3883891d70e9434a48e18b7e0862004c0090b9d237e6ed8f44868b273c1a248dd82b6045246dc16d05d23ca405e48d1833a24ea32dc8d10e8e1afc236865b0ff63264461879a8c2b0bac30a48d982e20e5a468c6bf0e8e196c0b6846d0afe3274461872d017a3ca427e48c38e5a219223fc47f0ba522e605e88651e51196e44f839687af0f5c788865a913f05c43a346b783be14846e886b71c9522665df8f2b0a81224641182bb11691d1607f8bc48c7f1d1431f40098e8a002230ac7450c2922363a28f2289671d1425946958e8a1a520c7c745031d01963a2806490f71d1443d488b8e8a383a045c745011522263a28f6e910f1d1474448858e8a3cb2432c7451cbd212e3a28d74908b1d144fb483f8e8a3c2a41ec7451c111d9e3a287668d831d1436048358e8a37f2403c7451c0d1ff63a28dee8fe71d1466340bd8e8a02f2018c74500610eae3a283aa8d5f1abc755479781c61f1a3b4c7450b2e11f43b4476b9b4a247235fc727126a1ff43b584631f52241c3cb8eb902e21e6449d82b31d721afc46c88e111ba0e8c2048c628d7f3ae446f888713a627ac4f2819d1cba1fcc355868b0d7d1e6624088068f2f241c3fe876b08c63ea43cb476b920e2e1c3b587fd0fee1f8a3b5c7270e8e1ff42318835075a168424087990eda3bd4097810f0ed520d648387d50ffa1d1c0b88063087e118c19085170b82052453f47fd87361ff423087fb0fc520c613f8b06900f0eb43cd82d50eda165c77a8f43021e2e9420247fd928625043fe8747100e11c4240806312723d5466048078e761db449a88070b1223c2403c93916a616b23fec74512761ff4230847b159e1d1c4038f6f1cbe1b34367856f0b0216842ea86b90dc6114c28f85ad06ae3b9c50048078e8a152472f8e808ffb24d41cb87471276241c15a89430e8a2b3c3fe840d1f2a05c441f47fd8f3a24ca3fdc51d1b211fde54985670aba01bc36c87f183121fa60f78f71047617423f1c9070fab0acc45a47bb8a3a028410b44bd8bc612f42a547ab8e8a3c923cac4710f291e766218b308f2f0acc15888d08ed30024656475993c227544f847418b2e1cd63a2847b159e0024391c47b0b9d0c5e18b81e48e1b12ac529470b88ba332237fc48d0a921bb62388de88dd7073451c46dd8366026236bcb6b1546073c5b246c784923962361c2451cb11afe2078cb88d77117c71046a79d6a2df2350cab5039a2aca34bc11f023a2d5a342c1cf173d19fe5478b3f023a05da336c51b1b8d01be050806e815702ac03b46698b3216e2333c1d315b9197e5f188be8cbb08ec296465b88da0f620c7c18f1cbe3782326c41f1171192e0f98b3a8c8b23ac12389d08c8711941ec463f8af20ed41d980308c6f103420f889e801300242e946338b5e1b8435c82c503e61432318c3851be918be02781ac8c4f0ad441a43cd879a03c2312c3df068117266398c770b91188e323829880d301a43eb46179596000230ac5d11e2a174a306c40b19763cdc1a74609894e1da2303c2d71e51180e7be85731c2d17fe30185ff1d16255a301c7c70f9e10743e545ff8856108449a45e7885604922f0c0911521176643c89bc8baf074409445cd954e04745ad45cb937e258a2b6c02d003a03d22aacca70ad914de02b84cd1a1d041606181048a6b02fc73e4533874a38c2298c7d9106a038c4b0452f84ca0842296c5710ad615dc784412d825a1162295c2c70b95138e1638cce89a7243415a8828898b16345fe448f8b3a3d32243c15f1b7511e61c48eca8597119416543f9817e3d5a1fac25d1e8d0fc61ee8e7880cf019c79d43e98a2e3c621f2c45f1c150f0e0a080dc87230e947bb438784da3c321b7c51717e10d9e2cc8a4483d707ac3fb435f84d6332a1aec2f906060f5a1a2c0ed01e201547164341829a3d9219fc1f71ecd0ce60ab85c517b10cde11f81c8866b3b0c63741478872051c66e43318a2e371a13bc2bf04ed09562ca832f094e06cc26d422984aa08a41cf43298dd21a7c24942758b2609d218ec5350ee10b3607f82cc85e706247b84229927e08a418e895c846b145c12e81ab1e3108a6179822913161f54432823500e60c4474f422985e608a44bd8741166108a617982290dc2335c27a898284530bcc1948229129d0ca63448683061a0da41e081391ca620c2114c2290a2e0bcc18e895d0e8225ec2be8c870e9d0c7606f822885ff1da41878e9885e709544b8842b0fa9080e292820285e3145476342cd858e09a42f0427784d209da165c43d07a50b1672d85ae852b12b470b4293861e0a160398354850703fc2078b5e850301b4192427b894e3aaa139c7350b5909c620d8ee484ab1fa40b8874e849f0c4c5d6823d969612ea11cc2d7184108d627d897a84533504461418d831a13146f9419f839a05fc0ff803d033d08962d28400843f120c097420b8a462c043bb42039d0615220f5c1eb082e) (ReplayFast.packedGroup 6 0x8523accb6f17a63ab2357c4a91e621aba39ac8df0e6918de31b88a51146102444d42d585aa04ca2a6ce4f0a9918164cd8758843f2e9410f41af8c0a06bc2e8412f890a04ba4fcc61716c50c9e014832718b9237e2b788de9367119471888791a2905de0bb8119151d26ae089805e932b27e45098a1081b726ac06d82c7132a26ca4fcca1d142a286a4cdc9f913f6283a4c9c99b05820b0c4c949fb861a0c444fd49f9861e0c444fc42038b16080a503c48908a928066e184008967169425984f28a572b14295803091c72a740e68a9e8f731ee447184250f7d27c6016832693df11b4237832093d7305c08e8ba093cf2b6c1a38ad88ccf199c75b8ad303a22fca333cc0d0cce2f724f2c055064d1a9e4f281d10d4d27965b88119174d277616980bc93732b746128349184d248605d8174923b00dc01a800090e314646e641bf90e203fc44a4167837e059a11bc2370a81220e44189e713ba10244f54883910629042058a229107220c504488b86223a5452746ed8ec21bb4708460d861a183243dc5a30e692086445883f0d891fd65e985ae82930e9c0a482fb08b11f9632084b310f51f8621f8c16877f1a9434484bb0ac20efa3d1c08d0112085a3b5ccfb15a91d7e2548c6b13de2cda380c51b1d3519766bc80bc8ae315c47b8865d0ba117a62548ce88bcf0c6c35d42a5858e17a20a4c3a71599049609281490fc9049609282a50f81049609282a5085e23c2152c2a513a5172640087f4854b172415287a28b930494217876b054b04940a48f9d0b1215fc13882a513e21f42152c40718d60c2c71642719bce1f3a0a4c125085e1d1a092c229024a052415888ec829323bc092c1250e021e8a092c1250fc21c040a4817b0ebe16242d686e70bc616ac15285e7049a0ae42a5851f04e232b42e4475f82921c04092817b0b1216b436f86530572172414389e4824b1c042c485ad0dd217942d5817b0ebe16242d686e90bca21544108921123a038c092475f854a215448e80730ebe248c07f8122856f0adc3da48e5848e2392380c9d313721c044fec57d13e3146c40148d38492234a4dcc7010292274c2be8a93072d1f860a48ef28e03052413bc5ab0a0d052613b870102911d7e5f084371a422bd2380c70b0e0109c62d5844504e220a23a4c5131b951c062c485ad0dd21a7c3a482b9092620aa2f3c2b9102503a607580e9111509de729814982922abc4fe414993fa09dc0a485e70b1216b437086a505721c043c288228bcf16242d686e10d4a1ddc18582af02f505264e985e70b1205222f3c2770b1216b437086a50eee0c2c4fe86b9074a0abc4da89d301c227c4158875f0fc2179c3e48eef0f8d179e37485e50bce241a3f0c9391dde25223afc8591dde215a13bc9fd0ebe27f42c485ad0dbe194c50089b904ee05262d686e10d4a1ddc35c89f10fc2052213bc7a504ee22c4766885294030cc44e949fd8e92268c2c485ad0dc21a944fe86b909522cdc3bb819b06161444778891e93fb249c59b89f790aa067445946f98df201ba4facbc3106927ce32d89e293e332042548cbf13df066c185851084e3237413849e5905220843d08277103d08ae05f822a901b12b440642898ae20a22004c5a100110cfe05f833e936f0f1c4db49e1805a2e12419c65b13e51c360a183cb01e111d610c8d3f042d03be2c980ee828f166c0a3422b807e36da113c15108e9054e122815281cf047c07340078456001a0c2c227030916462c8870c8fc312a43bb8b371dde3de4185819b0a22251a3d2c2b10f8514463dd85111df9172641088330b9220da3d1c7a505720ac43d147a58f4a0ad43f0499986c226624e8cd2d057e1b9a402c423085e2012400c423085e20024d2c2c71219268e5578926898b148c26245c98a461722104c209014d206e2cf8734882727444f0881a881b104c20689a48827107c20989a293c30acc40f49a98b0e16244d446598cb220b24e0c41f12b126865bd8928881b10344d3499f8a2e26841fa4997932e267a4b0cbbb12c1210e42188128fff27043ff49db9e3a246a4ecc8ed056622ba10fc21f075a3bd460f49d5805a0ebc6d9491192220acc45f49d3935a2f9c459433987260ce24e8c2bb056a22c24e7c9a10425270e28e8dcc918b2314159891691d715fc47540f78b5603da44bce73112d188e2d186230ed90b6616c80bc85af0b5c29c8c2092e30c644b849bf918226f61598912936f034c07942618176098244bc9b7038918de31b889692e312b418f8970937726bc07649b992460ac448649b78466084a4d7c5a9180126865d88214933b0c7c445480d895e155223fc5a305b211fa3ffc80d083e1ffa10fc3ad043d26661d3845f025a033c22c498b90a60acc4204843856a0aec42149838afe15e24bdc57f074e15e24b8c57f075621ea4b0ced5140d225e44a8413112d0a262bb828908090596244816508b12576109862f0429227e08580ec90f33dd41e946fd884e3e6a299c391086e0c94299469586ae0f92004c47d001114ee29d80bc8cb30ae44934387870e3c4a295c3af0d290ff604d8324855f10dc29940f781ee1c9a093cf53177903de43c80f701be1f8a07bc89f0e7621e43a3889f11e2253c1fe846319a21b7c63a82c70dfa11c413486e10cb214ac07b812705660abc45a81dd04ba1b641cc452b927214ac49b43fd913e))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec69686e10d4a1d3c18384b901ee1e14178878a8ce734b437385e31b4e233a319cd2d0dc21a9411484a9166e23142c185230c650c1e25c83070ce60ad42b8819b0d86320c25482288d8716244764673903a16242b8819b0b5e1b8435284c1061e03da32ec0dd08e9193e6f68c1c8ae30a143b743a98dfa281219cc8bb057620a2140c3d310f20a041e84273897209ca0cac1950ae1052622f8148862f0ea418b422f845e0ce2323c25d133d188e1688622868b117c1a28e2685270d2453f4285850a0a4a2fdc5ab09fd0a1614285fb0c8e0b5c327816d0cb9193e14285fb0c8e1dc4396816d1079191e14285ab0c8e09743cf886502cd191e14285fb11861cb42d5816702da1fca2fdc5fb052518ae15a88128bf7104c2d5801f050a1e7c432893e8bb305c41cc4285850a007c4c089530bb225dc3ed842d0b661b8435282291dde25122ecc171050a14ae41b82b512350a161428293803e09da142c293050a34b437086a50b0608a406f852b128e3de4499452b9dde17ec49a44f392260c7e15a882e860f209415a8908850b0a4c00f8d2d0dce178c14282291b4e037c4be4285803e252c69686e70ce6256418387ff10c21f4449d830d05090c1e0b8801f0ef10a4e4ed83070526262c69686e106331a945e68228852722dc4208d2d0dce19cc3da88b5085e0a4a183c01f122109ce189830f13e5059e15182ee80bb072411f82ee807b3eac183401f8b5609cc01e805d063e12b400f84f5011213cc0d28319107e169c25682a702ce25c2279c05d095a0c7c00f851b09ea00f41398a270b4e11d4028852b0646084c17c82651a9a070427945138e721cbc160873089e315f43a683a71c5a0d7c4b8428989da0a2218fc03d13a5017618f85ab00b9109e158891e863f00f43b740e98ae603a44da41ef874a0c644d7808d863e0c64410403d807a394c1cd403d811a144c400803c811b023401e85ab0f2a1cea046c03d0b561764213803d84e602340f7803d0ee215f427884691eb507be046857d03de146c5ea41ef811a394c01e8245118a276c7718228811b09cc31584ad0826007c6fa81ef0a36085c04684ad003e169c0d28319107e25ea0f7c4130a3618ac256801f007a37d410b8257144e07ba315c03d0b56104c12e85048a57169c513832305f234d47b884f2807b14ac01e84f511b114ae01e84ad0826146c10c8df5003d101629580310aee0cf4202451387320a3e28d857d1c6500f62d5803d0a0908761d28e1910f2087201ec3990e9200f210ec06d137500f6289803d1ca60e5a0f6cf010c8e0a3a01ec5130b5600f4282851b04262d340d0c92103dd00f62d585050b56144c2248b4d03da0b942a380a900790606240876c807b03c425c8b3f1f6600045b48b7716fa00f40c0821d0182094c327862b0341144e2d585130d851bfe72984128d8f0b442d1888c8c9b1e4c6d3427384e61c044ec86c70c9a262a363c70104e51936139857d0c9a11b475e88170b1220ac37f88050d8e224237fc589102e20ac4498229118a1d642d686e90d3e1b9c2f1884d1caa1bfc2cf89e28c9b09cc3808229102e16244158893118a1d644df859f001616bc37386e91cb2178c34f82490c9a1bfa449c2290b5e1b9c46289db0bc6369a415c12502e209ca40bce5304e5002e00588bc84e709cc40b882b169a1dbc42d8893104d20ae415827310a2205c5a6876f11be224e1f48de5112520ae2c4876f102e09cc5a6882b156e16b4370868308260fa40488de51126216478788569127097427a81c70b562292415c70b04e51b0e2be8c928b933e341f4427384e623fc40b827312be162440b827312a217244a085ad061a1b843448069078109ce13986c3103a273c3cac57d13f51b0e139881711ea09cc47c88df11e6107c2d986e10d06224a139c5890b5e1b9c2f1822913be09cc3618759141220ac41785491b4e107c660851f0f2a20da504c2290b1216bc4ef82730d861d642d78817057616ac39d89e3095a2824185801f116a0c345db4a098dd21a7c37086890d060f0409c836909262522361c6e90d3e383442f427393be08a42c485af0dce178c37086890d8628244128823061a09ca504c2bb056a16ac3c4851b11611b0e4ef82290b1216bc37385e30dc21a2418586c3104609ce21182731976369c28f88291aa220da361c2bb0afa1b0c45b89fb8a36324a361c5af05761b8415a86830d8622c24f1c5af0dc21a0c4a686c31181277e40b85890b5e1b843418947104e1b0e28d86c2939f0aec457499b8f860ad43d04997903a0ad447648df981622ba361c6c30b56265a449c51b0b5623fc3898245132d205e40b876f082616ac46f8892932f08640488e6306d1237e1f483f504ba33ec7a788a5854626c240bc81717be29dc42f4893902e0e5a448c8b5085222f2426c9731caa22f2400c8011121205e2be84130a3638ca213c535084e209a402c97308522502400c42f0a6b1ed415d87a08a1f143c29a410781b6041c19789968b931724400842713bd1fe640289e3084e1fe2289c5130a0914be22e8454816b301c5f481cf15c902260468089016a14ba049c8171126024c42648a38c6a2b6c0e68aea9137062c6e7421f8b423d0c240821e84131a6c36686fe809f013c10442bd84ea09ec15e851f1bc10b4e0cb87e884b30b4c794423b8a2e096411d89cf0702) (q (ReplayFast.packedGroup 6 0x33e0fb80dd16820cac01d80471742033c24e8738808f0c8c60b805518220d1c0fb803b0106011c56a83f90bd6199408f40cf83ee0c8c60b805518220d1c01d848b01060f846d1866b19561a441a08435179e15c4067870280ab00ec22e80d118260c8c60b804b15aa0d2c191804b15aa07dc7c68b4101a2304c02a8c1701060fe42f585f10c1e1a4406983b701ea03340678ba1179e0f841a040d38646305c01d848b01063d642188ba107b63b62068c0d1064607dc01d8df71d0e3eb41e380d3072a3df428340d380aa3454664839a81a30be406980d114ce32a219fcc05067e30220fbc135007604ec5e785d903ee2e822ecc083029a12742518c19182e189430886211ec10cce60d822318110c8e251803a83ef2f9476c411f87e2127460c410387f202fc6da40f3819a3eba007c6650c1e0ccc00781028077180408f832308820f6c0798c111a422b5401d85f70106299c2ec8c1303ee17ac3328f39182a0db41cc41f7810607da2eccd21073e1ebc27c84fb0aba26c42ec8ca68c03047c69085f701e61ca41cf84f916ba329a2fec363073117de191811f08910c8e60b811f0e7639dc60b811f03cd03ce191811f01e50c8e1918c13023e020c06680cf196e2e845e785fd07b60d046558601182e17dc2f8808306960fe41bf8b408c0317f408f87930892299c2cd84c31e0517f608f80cd17420c8c60980550bfa110460b45fd87c224dc1a588908647015408f8a671a1e0c8c7d680d1191e12b45628f030b32018c3f04323823e015468782f9064614645338c868bef348456a411f823e0e62219cf9f0865143e5eb808315aa157460489b1090f07fc287425386960f84106cf9907f1047e235811e83ef0fe403b8b4101860834604411f94ce3aa2041cd2b15aa020c60b89eb023e056c5b68d8703ee05e46698eeb0e7507de0418d2b15aa27ac60b811f16da3b640ad80cd1bb22f920a5c4a1093a0abc1d2837d07f60e6c66489b28107128c041817514ce34ac56a815b174204645b6870d1d51020e251839f026a020c5a08d2b15aa00d405f805b0102151c6bf855d1836302411181f7012a17dc2fe865104a60b94691848702963ec460c41f783e207dc0ff8c051e3e2f5a1ebc44908da0f5a07ec0f101da034c1e8408381fa0e0c041814510f903f607e8083028a299c1e1cd95072d03f6041814116da128c60b811f0ed5020e67d8ad5010605d42518c1713d6047c4498b6c810733ec56a805b1f1a30440a5815902be05740ad8bcf1832303c5d0808302322db410683c318120d8c1b880c30442305417a838b0c0203f2449c04d1a95224603e8ad490fb299c2e0431590fa0c52446c451179d21f625c865a87db0fb45d040158952005241ec5d1025e20f241accf505dd1fae24288988fd3120444c46d98b6e3102179c5b703ce199a0cac7eb02f101be03782f30db1062608c850e82d334d416b81950eda1fa40d7829902d2062441a83e890df1334190482387f6100c1d88d2e8f2f208c3cb89348c6b18d4333416388f6119c2b4856708aa1c8c2e98163048602f2436ca57012d05de217894e800305dc00089f8909b006c7b4484790d225fc46348338afa33b20b5c16b1ac920ae2dc85990a0120962368146902f0a6c363480b9c7207342a5480583360a1213ac2c704e9181e20c8edc88ff11fc30380bc9003247403b444b91f223d43d988f6836f2c141ef8ac0833f067c2258cc8833f15442ea417f82fe067c0e681b68fff015c02884748fe71ddc11447b7861e152474784c08f671024062c47301891e16307866507c60e3c4e3849486db0db440546858f0a1ecc3db46358d0a18d43f981cd11460f8455a47f395a20f8455946358c6a074c0e88b948fd705740af879a8eeb047c3ba811d16a91ef605d82648f67093412387bc8f0b092412387ea8d0b1e141f08b990d0a2ae23d6c86d10dd1e9e5bb8ae302322eba3acc759108e21f412588a08eb31d6446989c48b9b26442e6811f02362af2139c65b106609cc4eb42119e9e1cdc1084793803227c23c2c8a317dd1d6612688e48e9f0cdc6a2861c8e9b16742dc41ed8b460b440f6876c8e93118c50343878ade0e1a39ccc13071e30622c3c587171d1cc63d987a704961eb2397c51b0962068c26743ab8ae606941d5472d88c21fea164c58d18a60b245e441a7874e15fc65181a68df711cc24686fb142d185e2928cc281d3267407445598ab213fa00ac20b002a142a000c0010c2e07fc5ba46fd9d621ed2361c43d19a50e1e2b98577070d19ce1888946866b0c3c19a8608864b366419283d48c4f189c48c4633918e0acc48c4591906a0852216cf811c2a1642193c1971f4d09c6138842d1bbd0bc657b8228802f005c19342bf81ee0492152c4490e7629e207bc2a5057e0bc407b82eb82e20e7a152c2a501ee0afc23785ab02da38fc15182eb001a277444642eb857e16ac25c85150a0d0a9607b82bf08de0a9431982eb0db201bc5498cd5031203ec6f54633854a16ac25c82a30072141a152c6c304522adc37e89db118a18cc33982a513b11bf63618ab7057e145407b86c308de16ac15184491e4d0a4e1498a828d870c1c1ca82be8bb300bc55f4307897209da15fc5d901ef0c1c07b846b0afe327420940f78e9e12e44cb878b0b1203dc7bc865a81ef14ac3a784131a5a1b9c183851d057e) (ReplayFast.packedGroup 6 0x1c3c1cf8021008900760078ca5003a34ac56a808314ce00dc1fc8297168100de0028c15071600dc0098c1105ea17ac3308358806f003c652801d002630440028c1514ce0d8c1b2808f1681004e00780551a56004c1cc82510735004e533800f008e2d046fb803b06c60df401b8ba11b7e004c29b805119260e7a028cd2b0a1d00de533800f008e2d040028c150046306c1c6803700f2306201bcd2b15aa02fc01d8b6d006e020c0aa80d31e362f3c30881371f15011e1bf8051011d004e76f8be10731003e6958a6715aa004c39482fb14ce003c56a80130e52304c1a58c170946011c5a08135072e155c2ae8dc710de03d2023c4a3028a0dfc1e1401380762db401b800f026a004c0028c1518260bdc041820d015a2d04675813d179e0324072400f801e0184023815b000a377408a404780c2003c533804700c21274007815b02e600ec25184a116da386450f8717059e36f2030cc9f001d004e007815b002605d41ed800f02b6299c08a8047870e00140b08ae080270f6c007815b008e19240b080d9022a128c0098178808f305c1ed800f02b600ec5338115070e1d3476b81ea8087305c01d8ed703cd004e0f68748801f34ac5d08c13000a305401d8b6d01062b5401b8047001e01dc79c400f808e010c01d8b6d15aa00dc0078ba1018e001460a8c1305ee0e24030808701060d2c60b8d7f183601e460c8155092a004c308861902fa19e4337835b067618f429488ab018602fc6048b41040a07a203cca67012e3a7464c404780862b540078ba1000a3054609838907b60f8c1f08c19182e057c24d8047065e326424485470b8635fc0408479183601e433e40479826001460a8083012e0dfc23c8b410cf617bc1fc404380762db456a8037001e2e840638005182a304c17b8389010630443948047008630641ed83e102be305c24d848908f219ec3318314801f00ec5b68ba1018e001460a8c130712020c1b1800f18220d945a08cfb0e52011c04b8c188087010c6d180778cd619bc65585f501563c6a007cba106c6304c00780771681025e24e839880ef025c0028c1501061c3c1298c16801f2e841b18005182a304c1c4803b16da020c5338f8d027a05145e7814d014e30240258ad5006e030c0078c1709460f0a007c34b07c201dc00785ea814f3e340288d551a09025e0258ad4811f023c1cc88030149023e1c18033014d02062ae8551066501561ed8df6809f0fac24c8399073e3294721846106ba011627c843e800b00140228b4106e21c3a022cd2b009e0f6c0488081000a00ec5b6808315aa02fc02a8137179e011418083eb07de212c60c8ba10436031c0aa88ab072619dc60d404595aa0f6c0228c11000a00ec5b6808318261ca440085eb0cca183c6d180af0e723c6c1f6405595aa02fc01d8b6d008a304402180050106128c02a87290bfa040a02ac04f00762db40228c110086001438783eb06c6306404b8ded023d013e0228d2b009e3624394404f807601145b6804f179e04dc6958ad51822010c041810306c60342027c08100762db404181611742031c2288c1902aa212c10d8d8918261ce41f188ab017e34ac56a4047892a0f8c30c866f1b45011607980058076023c5a08047008a0014608837503ed00160278135019e2f3c0028c1902a200ec5b680c9182e020c6c6860b0c3e04aa027c08f1682011c02283710149011e0028c19019e2f3c0478b41182e0d5c5338ad500aa030c60483710196013c609834b01ba04d40a280470ab63e3a06ec3dd00762db40418f8d0ae230441dc843307e10016002808f16820de41bb887c800b001469d8c11089a00ec5b680cf179e03240478b41182e020c53380a5026a3634305861f028a2784277812b029a053c5d08c0f051a34ba067c08f16820dc406780050149033e047813d1681023e60b808f010634ac56a80dd18260d2c1fc80e7019e2f3a073cd2b06ae0a7c2288c1881bb0d5c695829f18322b5460b888d017e00ec5b6813701ce0374608429f95aa02fc02a40cb94ce0dc41808f9707323b146494055982a01541cc8a6706d9015656a805504a2032a02ac48b182e00ec5b68037010630441a683b900ee17ac2f886650d220fc402a843084a32b541918bd70106151c2ae83950aa230244d88c1b0186088c14f85f30ca218b41288b4103e2223a191ca67099a0c8c2ab82270b810c8e26684a31056141a17dc37b0efd089e1bd839908ca0c820fbc2fb0e0d047e01d8b6d01060f6c1f78fa3174103d656a8bd7010630244d8865481e70dac38740dd9c56362401d836b01960e6427a8be10641034e040803b16da020c06381551156086c42540cf80762db409b80c90bd617b430f85f9019e04aa068c03b16da2f3c09b8ad5017e3044073870f182d033e01d8b6d026e053c60787670d820cfa02acc1307b63622023c03b16da03241c783dd044d00ee067805503ee00ec0238c13194a0abc07840cf808e304c02a832303ee00ec1818e310ad9011e02a8c110646305c01d848b01060d1c02383b7019e2e841f08f590d1e199430787851e720d0460c888d1829033e01d804700aa0abc76c404783ee011c5a080cf01e62e82067c323182e0154608834707c224dc19180f9019e07dc0238b4119b21474195803b14ce125c20140478646305c02a8c11068e0cac01d804717420f8449b849d0805))) (q (ReplayFast.packedGroup 6 0x1f4c3ec858b094e18240a386a30f9a1c24356832f0d86136c3e080e783661ea2072c3630f8e039407387d081e713ec3e840e79ca61e8415d80df0f6901e601b80790fb103963e480370fb212e405687d3066a1f3422f8146815b1f4401b84f90fb102763e887c70c121aac34f809d01ca1f3a04ec7d1006e1f643e386090d46194c21d87a90f4a1f1466987c104ea1f0a040c43d0101024627b87d2810335bc1d38f7c80b3016425c80f480b30e9421c81e5061601561058228808f00dc3ec80470e1100de38485ab057e00dc3e98229095201543eb831d0fb6160c02289150a2e09740cd8219050a1f1c7bc80810f9501562d580370fa61c1402787db04b2266c0b680bc809f193411440478f8e12e42bd80590fa6013c3d48055008e1f242358c9d0f6a09242a783190d99016625c8059097201542cb857b013a1ed404889c30f9e1bb43e5409d80aa07d41144091808e31f43e44059808e1f2201bc2290fb201643e280910fb6149c01b409186121b9c2f182291f02015202cc7d90b0a08a425482bf19060c240cd86e10dce1a9435c85e300b21f6c3b8851f007614340ee87c30e421ed41fa87a910161f5a02cc7d906121b9c2f186e10d7208a425485851906066c02285270a1a07741fa8d110fad011e3e8809d008e066c05687c7061e01643eb83e909f202443e983690e7a182202cc7d1013a01643e580e70f821f1c18787c304d2165c1b181030f9a165407987cf08ca10f40b8828104520e842f440f38f8e0c3c6e482090d4a1fca023c09d0fa2011c02c87ca808f1f443e3830f09821a8c3568653013a1f0c3d480e70f8203cc3e98103008e1f1c18784c10d4a165c3a087cf1b920822081c36301eb20944cd40f384aa0af43e64059876e016402787d281cf1c1440b409d8fa20d8c3ec80f7050a1dc40cd81a90a3e00843eb87b70f8d01d613d8e351d8101662538363062601d435187c30e0a0274363829b00b21f6204ec4a70f8202742c982690bb60e8c3e68799133502763e084d10fb203dc3e8801f0e3e02743d440519a22080c36686d50d4a1a7c30487d100a21f1407381711335039e28d87cf1d8e03962ff849281bb266c3e3804381ba1b9c2f185490a3e010a06ec5870b661f341d48271050e34b43ed40438afa153c02187c5045214846d387d30fb6167c2e7877108e21f042c480450cae146c40187ce804b1f1c2038417075200943e640d38e0239543da40d19936165c2bd847d1b72034467280d9005a19dc1fd40d188061a4c272871c819f1db43b740cb8af220fc79f40c9819231e465340c9994e323c18284ce817f15f40e540af9eda2142056c6fd0fa101ae145806a815703ec0d540158a460052053c0e311e902761518060810f20ec0438276811f0b0448b40878e02231202ac0550fad020e2918d26810315fc3be407988c2333202ac70500aa01de2a882d705b2308202ac05500ee1f6415f87d109ea01e43e987c10f520a8c0d9805d000901e603b81250fb101de3e0870509f21f4c3d4874f0366001414e855100cb219430e40558aa601543e0806509f218743e987a90e9e06cc00282e70539019602a87c10fb20afc3e884f50f521cdc15187d300c306cc00240558aa61dc4384405185821f0a027c7c7009e1f2c27b87d100aa01443e640558f8e0e8c20580550f92318c11440558af6119c64e86fd1115014638287690f8e013e3e7804f09ee1f42027c7cb0b2e1bb4023c4f90fad01163da82b30f8500de01b87c2808709343d4403b8b0a1fd426c400f801e22a201bc2c105bd008612e851705a21db42d182d702be05a42c840138ac63d4c7338454801b11bc41980131b22322462e812f001a02f412c84fe801b3224097846f18ba00344ee883c8027147428a80210ade15dc1d683b50076004c1308e751ada188c15187aa802700ec01b851d106614540108171035215bc1d383ad08de05b471f844300c6004c6958666802721942e8853b002500ee01083a708de38fc40b803b04b2010c0b68886808700ec2378021074e147428a81711c7e00dc41981a907660eb42b983671a56010c130806480870bcc4d8403b88de00841d3851d0a2a16ec0b88e3f102e00dc41981a90ade06bc1da83ad0aee15cc09a874f1d2e1fac0cc81170c7e027401d85df11861eac44486150ba2113428f85b70cce18d40218045118a002c0d88249151e19fc59e86f704562ce201dc44f113100862378c2d025e05c428a8865017a3ca401b803b0c3a165c3f48241046e1eac0108d2b008e16dc1e881e6808f16dc33340458d6a06740d8404393fe20242108a20807711bc0978c2d10ca145405e8f29106613fa01bc51d13150086419846f0352028428e8c8b001a04bc44287f1042900765b38b7903a62a92009c2410a81003e2928523114d00166958ad5001e001460a808700762db40418013182200741ed802118320e2c01b834d182e0fbc2518ba1073e031c0aa80810aba22ac0618c08806f008460c801d00762db46958ad5001e020c01b811f195617c443b80c30946354c6044037803a004c608803b16da020c60b8e1b07721fba010c01d002630446958ad5001e00ec5b6808307d60fcc60b83d507720d343f7401d801e00ec65283030042007460c815f093a013c02181748043003c65283030686004c6088d2b15aa00ec1a68c170946) (q (ReplayFast.packedGroup 6 0x6c403a807b01e60b2c6cc839681e7020444a407b80f606c42dc80e10ade19a473b8cd3024e0b2c6cc83d500ba00140d981cb01e613ec7a8804b13561ea2079c86701e6056c42b412780ea06c4669866900ba00140d9885a80f719a4669805d00f6049c03a81b101c200140d98e271029049e03a81b10b7203842b786691cee334c0b88ed712ae11cc02e800503661ec40df8415024d01ee03a81b10b7203842b78c9b03ba3b5c03d889c83bb06c43348c9b19a6020440c407580ea072e64d81b110d601ee0d9866919a601ea03ac1b10b7201d40e581dd004a103c07f8061091e2ef20eec1711026038c3d441cb80ea05c473b882901c6009203ac1b11cee072c42e81dd09f624dc4b2831112ca039403a41dd839639dc0ee81e791760acc48641dd8e5a0e5a0e5c1b11cee334c032840908e6009407f8127824e316a0d8c0e11c4e06c43348c9b1cee334c47b881d120623f40b88065037623fc292844a837713ec75c88f111f60cd447941b199a6029c01241af95862c2c1f18b04833305c44e9417982f210bc01241798f8e106c49b417782ee1dcc57641778d2e1a9a0b1c1690eea058c08d86a082332ed408c8aec82d31b5c47181d303a22d820b1c7750ee505861d281ba82b7104437d415580761054246869d0dc6323434c8c750d361a0c352815b074615841d0895b130e05544c484e3122505564d086bf0b2e15fc22f875b137a23047118979110a0b4c0aa83690bc212fa0adc4151cc9056659b822882ab0c3c49e415184fe1c44418414f8636179c301805301f90536126854e81fb03f41ec41499e2e0a620a3c24d1a3d04de215842512ad04be42d80e3102504ae3a5811f861e19ca02cc15900b1045e38f8210822b0c347094109810e263207ac5a5080903761d78a0081a332b421d80d081430a6c66e403b80162494048897300ca25d442f803b11f203dc151896d09ea25bc0d980f4807701944ba89250142037401d896c81bb02844b7892501ba147c3b8897701cb149c11440dd8f9e34ac0328975127210bc42f807301ba2c34224887107310376048855112e50286048897309ea01944ba8925012225cc18e89771a5a1b843528583001625b40728229166e24e40cd8f7907d23e0c3be40658f9e02840058925012225cc06e8cd3020634ac03241038e3e31c41fa4065812225cc0058925014224e442f807301ba334c4b788f9036603d4174806512ee2b5c163890e81eb00e419b800481bb02444b98939080e02844b7800b124a217c03980dd12da129c17f89490af6097428b85b70da6170206ec09109f625ca050c09109f225ca032c09112e6002c49285170ea613e44b7885f102e23e427d896d04ba08a4357851f00c902461148753124a03d4081897505361b1c4bb8523014225b4254809101ba2522048c753124a002c07a810312ea0a6c3638977014202444b64103814225b407a800b124a16ac072851d13a225dc3b8802502ee147c2d984bd0dcd0286050800a81eb002c07a80a112d903d649280f712ea151c1cb872d001503ce15a890e8143243c380878c807725bc050800b0ee2147c25385850042217c4b982c5007607345e840a192de27b437385e3121e1e345e8819b0b56039407980a10df20fa44b940f389721ad2072c97501e625dc69686e10d4a0392079c7530ee21db4142819b17a225bc0af853a81cb25244ba8939061e201426040dd8d5224e206ac6451159034e124824b110103161eb817a815b1a14398409d8b6e2b9a048c0150f1d02060d9807b800a017639b805c80f33cbc57e4055874e117c22c83730291014640d873510f6015422e80510e46159c6ca405180f20574028807a80f30154567847b08ba174c2ea856f0ace14e42298f45100e3d040168da906c1015602a807908f61e6c27e407982ba014403c807b84860b6a03cc05508f62efc283405580a211ec22e805508ae114c0ac856f0211015602a849118620d8202ac05108f60154391856f1e8a2efc1508125130e32b4722870b08ba128c02f8e230f7e1fb43f3880f0d6e204202cc13d13e90156385854108ba388c23d8f2b00a2049461d405180a205c4209405182e22b3c028845d02c63272028c45d08f6014402a845306c200b47a040558ade0ed416a85d280a311ec22e8f4508ae0ecc63f8360808f148c06240459c2e007a021c805166d00de64d82e90f35009601280450fa1009602380790fae00943ec803701ba1f42012c0430b36009421c83a500f21f5c3ed80590fa213dc3e9858b0c2e11c45a783ff1c5603541a240438fb61f3401280790fae01443e8808109ee1f3c02187d280a308a403c87d70fb61f342c680250a4612a4767850b08e21a52021cdc90df5009602187d10fb61f2c01287c9062601e402a87d68087009403c83970086024401287c900f21f5c3e387db00a20adc29a81710f89010e3ec87c700f21f5c021899a804b00943e587db00f21f5c02287d10f8e01ec3e784670f5208a475f87fb0f6901ee03c87d70fb61d842918228808b266c3808044804b1f6401b87d100f21f5c01287a901a6266a03cc07b01ca01e4079407b80f61f2c3ed87c901ca13ec3e880ad0fa602743e687c7149e2d2c30440e581ea266a03dc07b01ca1f2203dc99b00f603d63ec8e53006e1f42072c7c70fb60d8c07287cf0e1611943e880ad006e) (ReplayFast.packedGroup 6 0x1cc05a8ea117c22ab4212878a817700fc276822480fb13e403e40b599a6166427c857b01e205841cf80ab89be02d407840a3804a334c2cc84f70af624ec69580a301e2058436484ed09be02ac215803b016b0e4405340ab803a0bb433340a389ee34ac012893b00e602ac0518aac815710ac212803b17c22562053cf0301d9028e2cc84f719a615ec070874b1dbe386c1d28d931ea236cc13784e8812b0e441cb405f9dbe2f841cb4041804e134a01fc2ed00c900ce4f489128057009c669857b0066166c01f80e10056010402480950146386c0888797012206cc02f80e68147133402b81a9046a140204ac04101022ec41c08d9081231f04053881c808300ac070859b003a334c0558cfb012a010412282e704ba095c1028091022201a46998541107214842e580b50b16152c36786cb0d6231d47568e2f055223b2048cebb0c62386a017c0d7005d010602080ab012a334c6978c9f00320244052820716a101060558cfb005603840204095815633ec01580e119a6025402080a3003234ba055c41307d201f62bd807e80830194012402f876200b400c80411c3500ae070801d19a631c40c881c70e3e072439b801b005600bc05d807d0122043c08b8bcb1f660004012403f804e334c01f8c71038e1c7c39b801b0122045c2094099915e22c416388c88123028c68680a4807f00cc013803f003a0bb4048409585da0072048ccd30b3601546958169010202162cd8cd30af632444114081899638a40d4407980da329a01fc03f0065017e0de8ca680ab0584078403380660092020c98309860c92019c93712ce009c669807300aa23dc0d98d2b01c224dc00e8cd305d2017c63881c70e3e072439b8343005605f405d8133022617347bd892108ba36440198b05158604643d38ad3158e0cb4063808503e601042ee81e08067038408d8aa10ee62ac455981f3055a00cc466405f95ba046c46e8ab480ab24dc0398967004e334c02a8d2b00be21340e38079036623da03cc93715ba10ac01d405f80e62ab421589a703662a7c49081c880ab34ac4b3801d19a623dc0d9893700e60ba402a8a9f154e1d3c4d2896a80ab24dc0398cd312ce23dc0d9802700aa22ec0eb89650e1625a412481d90c721ab4756822880ab03c42328e231f521402013c02705d613e44b382eb1d7201e402f805480f313e401f40759a5e035c562406582c6199a030c0610a01017e669859b02da043c1d8809707f5015604b8402807f329c2cd8cd30af606f44ea402780aa3ae402f805502e213ec2688027104a17fc695803f003a0bb40a1813b028202ac333403f803a0094268805f004e015427d882502e217fc6958321026a334c2bd82ed02da199c39981a9021e07c428b8fa902ee1a9c5618d05027e2b7457f8a9b158e06cc01f80c10c9e025202ac4d100be334c02a85011db60186419839680ab08a400e806509a214f40138cd305da05b40b8805500c1019626885210f0d01866148c45039a074460180491619015603284ab004a134421080551a5e03646788ed7121626544b188f5058e03ba02ac0650842134429e8055132a23d40d98ba911ea06cc26889950a7a046c08e80611a422dca02ac57b08da1a0470c813b00aa2f52030c4d10a7a265447a81b315bd009e2cd8cd30af6071c00d8027005e064c1d680ca80bf334c47b81b309a2017c4b480610e9e25ac4d2809880c3017c66988f703661344280893710663c142648d2b0686039a02fccd311ee06cc01284d10af613ec49b896500e6075c45d8517020634ac56e8dc9100600ea00eccd31cee19a403a801d010223da00ec07500be19a473b8cd3003a214442b81550049007604884fb00ea017c3348cd3004a045401d817100f234ac0d4801d00c223c47b68606803b071c426801c822b19a4669805d012201d464d8cd300c206ec40e8127139d024608a8075193639dc669815d11ee240c4788091059208a2048ce7719a623dc64d890300ea23c40ad8091065e2144334845d06860094695801300e606da0aec02519a639dc64d866900be01d40ae81148103020442e415d82ba05544b5885d134a1b720aac0ff02a905764a288570dba0b1c483411580ea19a4669811511fd0556197841906862f1c7978b8a803b071c38f8737003601f400e412780723ea40ae823b05c50456040886681e72a4c4c540e79372279c1a6834b184501ee03d8c6506962c0a03dc347069a2c2203cc57b09422e3203ac0e700f619a44ad85b90ade0b2c66988fd00ea39dc49e88631a5601e401240e78cd201d466988fd19362624073894d00ca11cc0aa802481cf019403a8c9b0cd22624239807b12b616e42c0846b0ff62fdc75c82291d9e261203dc6691cee259c6698e770cd216e42b7805f1936262447e807b105e23f41db802501e203fc1de840f16be11c42398e450a5e00ea03dc3a300be05c403284731c6e1a1c3468cc50049017e3348c9b00be01ec073898912b603cc08a817100ca0bc43d9411580be19a4073811081e7017c33480e7022219a402f893d01ce256c64d898900f605c475c8065022a2532073c05f0cd203842dc856f1dae13ca03dc05f00eb19a473b896680bf06c43348e7719a601d403d80f3024e13ec0d885b901c215bc3348e7719a636641ea8f510096044c02e800500be039a093ce770cd203842dc856f19a6)))) (q (q (ReplayFast.packedGroup 6 0x8c00c801d074a15fc3f28502804f227c00d8026805315c45994027809a11d2011c01d0d8a00a428d87a3004e042c2578821072203a40114027803a1b1440680270792388a013c01d074a02fc36280290a36009c25880190b520a9c44b878902920fd2014c01d0d8a131c157866d0052387c1cc4029803a1b14657880d0796388a013c01d074a02fc2bf85a90372388c232846d0045006600c851b004e10e400e83a50d8a02fc26387a303dd00660148ebb004e10e41d28879003a006400085a90afe0bf47d48f63011221140cb87bb1745006600c80ec8053009c21c801d0b520e942bf85bf08d611b41e786c505fa00a41af87ff064900a625b889b00360c9a013c439003a0e9468d868103ca386c2df86c5109a063432e401d805a09ac00e802f004e10e41c88575034a145c3ff803106de014c062825d005100c6026809b018a24842968646805b09ac00e802d005f0e9428e809f00e2014c23a402d812a0072013c3a510f216fc23687ff1c3632c432e401d8b5215fc00e843708ca052c2e0401d803a00b40bd851b13862a540138825054d009e66e802d0a2e009c28d83a50afe00bc01b854309fa09ac1368031067a0a24259403784da09ac2ba85a90b9e174c2a0828d01e900be01387fc805b00746e3817a803b270c135801d005a371c490852d035a3e9a016c517005d00a613585a9074a15fc6e3895d12423c2200ec027138609b42ba851b0cda02342678bb100520bb4490801c805315d428d802704da023426789c30cda2ec413580a10afe20d412e8c91004603d428240278166009c014866d02e900a60138d830f3e028428340278052270c5f082af08ca388c5d14023821a05d200cc02d003227947a881e30afe042c2d482ab08d608741d8826d09d100662be8019021616a41e6880d014d007629682148027061c317400d882210543e34001800200341cc4001801a0e6c0b8800108ca003438583a7050100060b8802707b6334c46e800d004e334c00084f7064200940098797012204ac20c87448027334c013802501e2004c47882831269004e0208013004d000601383db068603c4020802700020444012893d002734ac039841915590006012857b1926020400e80f11a560ba42e682ed00260104669803f1e9e1d3c08b80010131004e00e8d2b01e20034020802719a62ec47c680a50036071c01f87c7065e039c0d987dd0c1a1f7a006cd2b001a124400e802519a6009c1ed800d11ba0bb4020872d00ea15ec009849f0046181c478402381fe2bf403d8b9880273db457e88d111690036695802707b6007466980131ea6009439680410af6003417480371b2214640d4803f00923bfc1f380228093248477f81c909ce187201bc5bf08de3242006c00d08de11ac078402391b61d3a006c00d1066053c078400d801a1cb40d4802707b6334c0098f5300da2134024400d8076009c1ed8cd300263d4c02a857b17aa00344db83731bb61162009c027003a009401d84150e5a01041ed8cd308c2004c695805f10663ae411481a9006e01542cb800d0f36173c01182e7030618d202ac72d004a009c6698055116222bc16688c880ab1cb40d48027004a1054396801d004a010466982ed0da2199c7a7867e806f007439681a9004a01040138cd300aa00fc17482ed006e04647a785cd0f4e02640ef8249122d017e00e846119a6009c1ed8013004a00ec20a872d00820d140788d91199a0ba449080370a32150c0d4805500be3ecc0ce874a80eb12440d4405f96d22ffc2e540498082009c1ed801d19a60bb449081c3194a18d2020c049008201d44e1805e80eb389c02440418082210a02fc04100da2664024c7a9008204bc078802707b6334c024885101fe23745af40498f52009c207885a80831ea401380410832215a020c7a9004e0f6c669804909ee010423688dd1a56215c6e38cc910ce017c07f8873085a21d202fcac306862f1c1a484c91789010602484f700821ea40138cd300be2144431885b01fe0f6c42b830d06860cbc6308bc7196e044a02fc04110b1012600e80410f52009c1ed8cd30af60b9417482ed11ba01d402f81f1026a2f045da822100f22e740248ac3041e1bbc59a4079844204d43d486f3166a33ec0a0813d1a0a081c5618b93020a1e9a03ac3db11ba04d43d481a900be2e745e08bb504421bcc59a81450282223c1ec81291789017e07f885080ab06a45af8b6901fe02ba013c02700562172020c57b01e500ae013857b00560104790839702e200aa020c0270af603cc015c59b19a615ec01580f100aa01e427c80ab108600be4e18396805700ac2cd87a919a601040978edf17c200bc1cb84f9191d0106015859b0f52334c0208823010a1b9464c402f874a36cc017840080830c2c42b832b191e13e427b88610082017c42d4041884a0efc338834e8057215c69587a90af6386c42d812f084a2ab45c48311061a0d244308859171613dc27d851900fe0322013c02700560104695807480f7250412488b480eb00942cc84f709f2334c05a8ea101a22f8439380730182172c03480750ae6137c26e8db304521e4c291807b161901d605a801d19a600942bd80a300fa01d405d407d89ee01f2051c0b51d422f840608727014613dc063807d80fa06a2063c02500e61e2c21280e306222b4c3098aff18fe0c82060c0250e4e) (q (ReplayFast.packedGroup 6 0x157c195804709aa0e541908a3f147a181415180091dda0d4a049c57b0afe024c7c38a42812701fc51d857b0afe16ec3c88a33019a3a4c7268a31043228dc0ff87b9008d02462bd857f03d502360468091146e074452e409183a61baa046c07f1476297c0e78a64811315ec2bf83ef0889021603f8a3b069a29b203fc57d0af63e4a029c30d00a602e41e040538272124c70e8368808f1c9c02386b300a5011e3a382290b7e014c483804712823ea43ea4047920e16fc02380850cb5011e483804701120acc4a288b511e21474134807e8113241c2df893b010b388c3ea407f8b1e16fc042807f08e23b3a042c4a90a46142a03fc35708a60f941d080490bd1011e3f1851b1276196c02985bf1f52147403f82291282014c0008407128a00ec10580470092028449b407f80a6000421d843d126e08a425480530002101c499824f1269014e029807f0e4d014e02984b9129d01fe0298943057e002437086a504521ddc2c186e70bc61ae43f1875f0092369c198894080a708a44a187e312761d1c0028075128219344a24045806601ec02240398072014c0194069800a268a029c00513a601a455b80530fee01a41cc4053800a1c0477980090dce178c54b89a30f3a014c0cd86f900bd014e00480530dc101a6019803900fe11fc034803908d200dc71185fa80ff11a471f4069807200cc01b82d70e162fb44034039800a1dba01bc00513a500ce002812480432d1401c864b16910016002807f0042037c209402180fe00dc240847100660144034802101ee26a44b08cc10075020643285d080ff00cc13b406f81ee1de2034c413000b359c01b848500a216ac002888510ca02f40b382d7047201bc1ce4005800a00cc6b38037090a16ac43280bd1172059c16b84fe800b359c01b84811b82001430a403780d21db407b80330eae00dc2308c9d0ace222201bc76d01ee00cc47d858900a200ec3bc803712b2107c2d6807f0102259203fc6e10d12256420f894b0b8632e47018272806f08a4034876d01ee00cc2bf80df07ca0074043835702f21c6c4bc859f006d01a6019876d01ee2442019c57d010a00cc2658bd4806701fc02885ab089201fc07880510b5602240198b83054600243b686e908e21a7c246803a806701fc019807900d100ce2a3803300a20e5a044c051156d00ce2be8032810b15f4019801e80ff01fc438801e8103060410f407f9946117c71184cb099a371c6fd86ba80fb1c0403dc76f00eb01d403d872f1ca60974385851b0afa1df40d0821480f7394c26685c880f315f401980758e160e6202ec441000101164e985510ee101066d388c880230174020804508ca388c0bc801113b601360418228808b12b402080450b4e069c02085ab009a13c2008c0090dce178c0088771063a147c2a48086802301742568041008a002437385e30b5626b403a807900221dba03cc8b3029a2102008c1a31b0625c41d5801080eb26b40bc876f13fa22cc73f8840808301042d5806300121ba434f8071892600ea036c853029a241202fc4271211017627a808680831e540cc841280130104004805d050e006469689da80bb002400c800b0b6610a400480190fc500262d98ab700ba11f400480ce80bb34b43fc85b2805f00bc1174057805e02c202ac0d501a6235c126884e80a71a940ac404d888e00642244049823e04c201fc43d000100f604e8aec80732d140a981fb17d500ce2308d80800b168c2cb82a30b3e168c0ea856f05de00e4002825b033e1ff4425845a800b00e42cf85a300ba001417785970ace00cc71185c10a3218cc26582848067014412285970b46160422f84630066240420685b10dce178c2a7883a8067091401e81b30b3e118c2d1831f006500f6231845f00a2165c43386370e26189a01cc59f0b46017400282ef0b2e159c01e803f00921704230804d00723252026c0a903520a144c388470366024c59d40498b3e0bbc2cb8558807f167c2cb85670ab22f5201ec5a30b2e240407b88fa801311a471f8008806f00f41b0403192421ff2017c031005e00dc3bd803e806f00bc01b8d2d0eca00bc01b8743030201060bc85b2807f00dc2d7802e806f00dc370803f0ea900de02080370e7d01063808714807f1ae47008228806f0acc395403185621cfa017c7630e2a15ec1008bd4805b15fc15240278662008e2bf807e803b006400e84390002394200ec01d003204944e182870045007600e833108da0a1c2bf8c9d072d008e1cb879f031d007659989c3050e16841d2857f05a6191c1cb4019804e066c0118019003a16a41d2857f0d8a062c016839100ae014c63d8e1b00e226d42df802f072e09740d0895c805f101c2528b3303f21962016c3a50afe008c2d48d97004d00a663d81ac804f008c00c8783005a00741d2857f0c82009c0118019005e085c1098031138600a41fe89b480630974283402f8f4600b400e86c509c20e942bf835f005e23ac01882311e2e16a414c8291021a097a018c02717c2086404f8398805f16a40858148805b008c00c8502804f009c28b851d004600741d2857f005a19042998396805b008c01380190a2e13f2013c02d003a1b1401183a50afe00bc01384e9096d009e013801d0d8a00b42bf84b51d4e1552017c0270b520e942bf8ea7080100b600e80270b5215fc75380dc804f009c075810b0f46) (ReplayFast.packedGroup 6 0x6600c8083087200ac4e94083803200da03dc3ad08aa120c045401182e201ec00884a3000101ee01f807782e200ca023c351008d01d61aa804680e70d2402340718696011a036c34d008d01ae039804680d31094023405f868e011a029c419008d013e1978046808b1074023403980720cda021c051032900ae1ed802a807308fc035400f8b86003a003c00700a20e62005c00b006d007600e84f9006d007600e84f90015007627c80048017002c28b80768017037c023802508921cec695801d002203c40058aac803b145c06f873b089234ac0208025008e01d402d89ef003a2bfc005c07300150016002892e806f00143194033800a189a00ec0050c0900460028530801700144344009801223a412688d48013091c12489cc800b0014008839e800b001400580750dfd0016002800b1ca60014005807b13a500160028ef3024a002437385e30452369c52a401180220074002852a803b0044002817114a9004600884130f2a002a008c00b0e1605c40278ef28017002c0218778801708a4008800b003a014c0b880051a5a1b7c63a80430b56042401d84c5010601a200ec00500862602005c005008626040058011003a021c0a38d42803b004409280090dce178c02189c91b4e272a008c03500862442002c03300121b9c2f18005003a0044158806d1de5007602f803917f60112008c039006e0074002803300be0044779803300121b9c2f1800512563e04494405f800a010c4d1400b8016017c2458047141a29dc02f400b80be011c00584290652002202fc75d0076214c0b8862a808712e402980090dc21a9402182291dde011a021c05f008603da02fc07100bd010e11480090dc21a940218071857e002437086a500e205640cd809701320fa41c0804c8133025c15f822900e2147404389d1000a002411480710dc21a943bb830b02b2066c35c84a90a2214aa04bc2bf00121b84352815903361ae4114807109521ddc18585110edd01c6114830713a603dc00486e10d4a2cdc0cd82850a2a01c420940958816011a049c5150081020e48880191382020c4c04069945205e40348083145501a60348a288123119c020408d86fa010200fc4e109d6007a044c4c9008102164fe806f0a010206000876e800f001c3c0407f800e374a035c00700d501f60038b8c80ef001c6494071800e2f52037c0070459018e0038c9c80b7001c5494057800e3412026c0071b29007e00385788017002c209801f00ae0134029401f8016007c02b80530b5611ac2f3814f19620f142488447017e1412020c0070b81002e005805700a60104026c28f072d01060238033009a08a4012842f0b661b9c2f1804101063954435404d80ae2312005c00700a6146402b8047100600cc38089db00162314214804c803f014c00f805b052a16ac02b850480b7014c023805b084616cc374869f00e2124400f405b808e014c00f805b0922283202dc0570b56042401982290106258a02bc0530dfe01f4029c12501ee011c13b805302e201ba029c007007610a402b882d00b6145c06f85c112b21184029894a80b7197c02bc911006b001c28b8bd48063001c24f402f8622011a016cd2b1559005e0ce81da800f34ac016849d1f12001c0318a42800f00b403f857d0afe00bc003801714e229fc1908e6b05f2323c6eb83631492279462f8a5914a2022404e8a60802f00b424c805a800f00bc016807f0af615fc0038a7107d6126421f4007805e00b47d2807f0b7a15f42bf85bb006a005c1ca805b000e38ac1b8845109a213b45248a6902fe29840d580fb0061001e016802f1f4a00d41ca805b00ae0fdc52c83db0aa22a2c1118363018615f42bd8a8705ea140c1c6802d1f4a151c26884ed0e3229a4284800714d605ac53d40579f4a1544016839500b615fc2be85bb0b7a005c2b385691b12015c0b2405b8af615fc1f5843e806b025c016402f806a011c2be857f0642016c0174035806a011c01780638afe016e016857b00b500d6016857b0afe00d4541805b8932112201acfa5072a15fc2be879302020d8c03f85bd0ad229c41b5837f01862a1c5248035025a11e409a886c80af020403b8750805b16f42be857f0ad2024c02385b5005a00bc190836b08a500be149834d069629f2016c0850b6a018c023802d01263e942be857f005e122c1ca832100ae0d3404885670ad615ec2b483ff1f0a1e445268151019a027c6788d0102e23bea02bc5510186016c2b385691516088c1c9808d07b60ffc0a88a7b02ae171423b8056811b15f42bf832114fe356c2eb8a68805f02142da8063005a024c7d285bd0ad21544017830108a500be2a385670af615fc2b48ca5194e0ffc268873b0186016c2bd8a8b005e29ec13f82a2810b16d40238fa500fe15f42bf8a71010a0c841ca8f88811313b40464063808e024c7d2857d0af615fc0318a5b012a2a24044844901362a1204ac07f14e6011c0498fa50afa15fc1a6834b15022a14190837f0a6e3cf41b183951496298c046809480c7011c2be85670af615fc2b480f90b6a2a241ff834d0132018a04fc57f01e100b67d2802d0125025609b8486805b15f42bd857f008e00b41ca84a30642025453c409d83fe062204dc34901330e541908a80812b0d3453a40938ace15a4049809514860ffc04840958af615fc222840701263e942be857b0afe))) (q (ReplayFast.packedGroup 6 0x1047d08321070a2382011c0a100f2028c04080230149003e2a3800e8047151c0118051073d008e000854700521344008809d01ca14f4012801f9a5601ac0348b0c801f1344007401b931e093404e4019931e023c051400b81060284124806b0009000e00880018052008c00083d100060f4a000c02900460084000800b01b603040618263038a006c07e807f009a06d2005c00b00020214062400b814e0e7c05d8398801300bc00840038012000c1e3836b1bb637e2001c3c7004632f4140813b08b10006000802b0002000c00c808b006e0c5c652801d193234ac1cf801f0c863b64005805b1cc2035c06c80ad00a600fc0d78c6d00e6319a005c0010006006400e839f0116007c3218ed91c6215dc0218037062e329464c8d2b0162036c013829901ae002c273805501b202b4029803f035e2d1c0398c6c803f000401b80030116008c0464003803a0e6c062805b000200ac695808b018603c44cd803d0826007c2bb8001000600f404081a9003a02641cf816f009609f40328044809700741cf816f0006020401e81a90132010c05985cd0532070403388070cfe032a022c043017219fc420401f8002007c00e803d013202040d48044800700f401b80030706015a022c0651315000e02c80a70152119c0af800308ad00f600e839b00b6147404880a6807301a40084037803a0e6a014c08b0001008601580008027016c190400f89721402006c1e7057201f42318828800300041cc800f01760032007c001073d00360538001894602d401c849d001a003c06f80b50686004c0148021009e000403c8d2b006e089c02640018002212404b824b10cd008600680b500420362014c0451871008605a800d001e021c2b780df0686033c03c8d2b035200dc68980211315004e006800f010e15bc06f80b50686033c02f8013186e036403c8d2b0352008442e401381be02d41a18c5718aa021c2b780cf07be2ee42508e4508a9003e2ae8098801b033c69580df002602d405f8343006e003403c855d010e00e42b78395044e0c846c9802900c226c4044400d81be02d41a180370026017405f8501099a021c29e856f001a03441cd8e3d1efa01ec00780bd01920254517400d81be02d41a18037001a14044fe8f8d099a06d410c401381be004c03680cf00e202d419b871f0686351401e800f186e2fe40e98cfb15e500f600780b5017e00f467d8076801f017405f800f0095004e03680cf00e23d3c03c80131e8d01c61198737003a02aa036c0cf01be045a02fccfb1a2600da025c0d3189900de0368036808b017c0388c3500962b9a01ccd2b0732011400e80dd068601b41bd8092804302bc05f89b11ce600e408b802100f6232c16188e6808b037c006c0dd017e0d0c1cb80e1001a01144b3853d1106148462c807115f10386036831b0a0101160068a03008a289206ec0dd01bf02c404340dd810e15bc05f8d2b068600dc1cc837b06d60594229405d817e0172036c0dd15e601b462740dd80be01c4578400d812a00344ab40d781ba037c002807301ad037e02f806d15d503765748c3d00e230fa044c0d300f5007e13c801e8013008c04440018002002201ec001020d001601e800481b700046e240d980021d6203fc00100fd035e36c800481ab00044d040558002015202cc00100b102b600080ac80870014000804281a700043d640d180021ef2067c74d0009033600089f68197000428940c98002036a063c0011de5031600089d28187000465040c180022f0a05fcc9b000902f6000899281773ae400240b980020b8205ace77000902ce2ce80048163166400240af8002248a055c00104c902a60008172814f00040bd40a5800224a2051c001125902860008854813f0004493409d800224c204dc00111dd02660008266812f000443f408b8b6e0012043c5b90009020e00088b280eb00043ae40278002009a031c069005e01d2030c00105b901760008a54807f001421e847117360f92018c0010edd00ae000829c804f2f0c1324011952e000600280010b6e0014013803f01e200ac00084410022009402e8b7f006201ac6958aa4806300c40138bb280bb0014013803f01e200ac000844100220094018804b06422a9427b806b10c63ba442e804f170100fe002802b004e00fc0004031800a00ac0138001006200fe0b88440806300fc01880810ef100fe01f805d08ce018a02ec0050056009c02e403f908600ac19c802500d62fdc002802b004e0004220801101e2013c6958343155500c6002803f0056009c0008031088100fe01280050056009c000844108ce018c01f8061005e009c4134061800a00ac013800108820044028840704521ddc35186ab18ea179433a868b0782216c4aa896300d616342918121008e0f8c2e3403f800a00ac0138001088200444b4895f074600bc752822880671484114402b80560014000843b07323ae41cf402b800a000421d8921073e0e64003884b0065009e002802b000e009a015c005005600fc00c8eff1242212c378402b800a00fc0158dc70aae0182040c4f7000901ee5778c4b00e201b46248ee9188d01de5778bf503a630ca011c00508da0202005c00508ca3ea40114005800a01dc005839e806f2bd4628807318a900ce230807a805713e4013c03f073d006600c80330032009c01b4019887200ac00c829d19b9) (q (ReplayFast.packedGroup 4 0x3bdc40f400d801a00cc0048079018d00360048079001e001c0058043001a263a007c00900f2001c00580e50562245c006c24d0a9a124a004c003155e002a003c00100720092001c0c50006031c003822900120054018400980020124003800b0452148c3bb8e8f03f9001e0008009008600940008963005212e403580690a5634ac0098afe80070004003801d0006258c4c4802f094e00340128069047a000400389630d7a003a006c001000e000c4b1802f001623240138e8d0c76005a001c01d01aa03942c58021004a01ac059800b000600bc0348ec1003e3894355861b0ce21bd43458123008e171c1dd80f9065611c405b800c801f00d441b400b8002003c011809f00f2028c04c8011004a01a4695800a804f01ac012402380020284008802f001e033426086ab0cea00940358062803f129c072804f097638d426b400f808602840f8809d001e007c03c80a300520204052858b01ca08a4255854b0d9a1b3c36585e30d721ac463a86291d561b6c51a85c701360cac027815708e202bc0c287250742159200fc09d0056007405280e5000200a40508011004e00942a9801e801f008c00780a5003a008c015c09d014608a40008011013e00bc105400f813e091400780a3004f00040128517013e02840088029005e01ac0348d2b15fe) (ReplayFast.packedGroup 3 0x1d4000800901020352000c029001a00ec0288003000a0004072898100f2006a000c00f001a00ec02884d1000e00040128d2b00d62c3429f801915f50006000800b000a091c006803b000e000c03c88bf004a01ac037874b01e200b2002c00d007601440038003000a01e44c080e5004a01ac0088551188900462a98010800b003c006803b00a21344003898f01ca009403580050a8a00466958b0c800b34ac002400f8066151c014800b049a003401d805109a2001c280800f0a7a3112007c0330a8e002c126800d0076014404c89fd0a961b2c15c8c75106e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23266 : (runProg 6 (evenMask 217) (s23266,get4 s23266 0) p23266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h80 h84 h90 h93 h100 h103 h104 h109 h116 h117 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4865 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1099 u54 54),(R Z5757 u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2239,Z7561,Z2239,Z2239⟩,Z3384⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5126 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,Z6618,Z1375,Z1375⟩,(R u109 Z2439 109),Z3671⟩,⟨⟨Z514,(R (R Z5325 u26 26) u90 90),Z514,Z514⟩,⟨(R u65 Z1698 65),Z6860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z3982 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5407 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1965 104),(R Z7130 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3018,Z4582⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4939 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),Z5796,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2255,Z7604,Z2255,Z2255⟩,Z3443⟩,⟨⟨Z293,(R Z5162 u84 84),Z293,Z293⟩,⟨(R (R Z1443 u76 76) u90 90),Z6736,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u104 (R u80 Z2495 80) 104),Z3763⟩,⟨⟨(R Z570 u28 28),(R (R Z5342 u26 26) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1759 u100 100),Z6894,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2826,(R Z4162 u84 84)⟩,⟨⟨(R Z889 u26 26),(R Z5453 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2083,(R Z7217 u28 28),Z2083,Z2083⟩,(R u121 Z3056 121),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),Z6002,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7714,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3519⟩,⟨⟨(R u7 Z337 7),(R (R Z5203 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,Z6757,Z1557,Z1557⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3809⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6961 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R Z2874 u103 103) u117 117),(R (R (R Z4260 u26 26) u90 90) u93 93)⟩,⟨⟨Z961,(R Z5580 u93 93),Z961,Z961⟩,⟨(R (R Z2162 u46 46) u58 58),Z7261,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1231 u72 72) u84 84),Z6386,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7799,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3620⟩,⟨⟨Z440,(R (R Z5254 u100 100) u117 117),Z440,Z440⟩,⟨(R Z1603 u93 93),Z6818,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u116 Z2643 116),Z3859⟩,⟨⟨(R u71 Z742 71),(R (R Z5380 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1920 u103 103) u117 117),Z7082,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,(R u57 Z2945 57),(R (R Z4304 u26 26) u90 90)⟩,⟨⟨Z1044,(R Z5670 u100 100),Z1044,Z1044⟩,⟨Z2198,Z7503,Z2198,Z2198⟩,Z3333,(R (R Z4813 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4870 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,(R Z5770 u117 117),Z1114,Z1114⟩,⟨Z2243,(R Z7578 u28 28),Z2243,Z2243⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5132 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1381,Z6690,Z1381,Z1381⟩,(R Z2452 u103 103),Z3708⟩,⟨⟨Z519,(R (R (R Z5329 u26 26) u90 90) u93 93),Z519,Z519⟩,⟨(R u65 Z1704 65),Z6868,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z5411 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z7148,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57),Z4614⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4943 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),Z5805,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,Z7629,Z2259,Z2259⟩,Z3489⟩,⟨⟨(R Z297 u72 72),(R Z5184 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u30 Z1449 30),Z6740,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨Z620,(R (R Z5347 u26 26) u90 90),Z620,Z620⟩,⟨(R Z1764 u100 100),Z6900,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2838,(R Z4184 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5475,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z7226,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3060 121),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5068 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1195,Z6086,Z1195,Z1195⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7734 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3534⟩,⟨⟨(R u1 Z392 1),(R (R Z5207 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1574,Z6794,Z1574,Z1574⟩,(R u116 Z2598 116),Z3825⟩,⟨⟨(R Z703 u94 94),(R (R Z5366 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1822,(R Z6982 u28 28),Z1822,Z1822⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R Z968 u84 84),(R Z5639 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2173,Z7289,Z2173,Z2173⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4788 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),Z6434,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2390 126),Z7814,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3645⟩,⟨⟨Z473,Z5304,Z473,Z473⟩,⟨(R u80 Z1638 80),Z6831,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u116 Z2647 116),Z3863⟩,⟨⟨(R u71 Z749 71),(R (R Z5387 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z7091,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z2952 121),(R Z4356 u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5678 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2219,Z7511,Z2219,Z2219⟩,Z3341,(R (R Z4834 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4901 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1123 u94 94),(R Z5779 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2247,(R Z7589 u28 28),Z2247,Z2247⟩,Z3424⟩,⟨⟨Z247,(R Z5142 u84 84),Z247,Z247⟩,⟨Z1389,Z6719,Z1389,Z1389⟩,(R (R (R Z2479 u16 16) u40 40) u64 64),Z3729⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5334 u26 26) u90 90) u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1726,Z6885,Z1726,Z1726⟩,(R (R Z2744 u54 54) u61 61),(R Z4042 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z5419 u93 93) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z7175,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3032 57),Z4666⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),Z5954,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2264,Z7669,Z2264,Z2264⟩,Z3501⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6748,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u121 Z2542 121),Z3787⟩,⟨⟨(R u109 Z632 109),(R (R Z5351 u26 26) u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1779,(R Z6907 u28 28),Z1779,Z1779⟩,Z2850,Z4204⟩,⟨⟨Z921,(R Z5511 u93 93),Z921,Z921⟩,⟨(R u121 Z2125 121),(R Z7238 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1205,Z6154,Z1205,Z1205⟩,⟨(R u109 Z2336 109),(R Z7744 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3550⟩,⟨⟨(R u65 Z421 65),(R Z5235 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1586,Z6799,Z1586,Z1586⟩,Z2613,Z3829⟩,⟨⟨(R u7 Z720 7),(R (R Z5370 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1842 u52 52),Z7018,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 (R u104 Z2910 104) 116),(R (R Z4279 u26 26) u90 90)⟩,⟨⟨Z976,Z5651,Z976,Z976⟩,⟨Z2183,Z7325,Z2183,Z2183⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z160,(R Z5092 u84 84),Z160,Z160⟩,⟨Z1341,Z6518,Z1341,Z1341⟩,Z2401,Z3653⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5315 u26 26) u90 90) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1659,(R Z6840 u28 28),Z1659,Z1659⟩,Z2658,Z3880⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u104 Z1954 104),Z7103,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2957 121),Z4434⟩,⟨⟨Z1076,(R Z5696 u100 100),Z1076,Z1076⟩,⟨Z2225,Z7516,Z2225,Z2225⟩,Z3355,(R (R Z4840 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4920 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),(R Z5784 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2251,(R Z7594 u28 28),Z2251,Z2251⟩,Z3430⟩,⟨⟨Z270,(R Z5151 u84 84),Z270,Z270⟩,⟨Z1393,Z6724,Z1393,Z1393⟩,(R u104 Z2485 104),Z3758⟩,⟨⟨Z548,(R (R (R Z5338 u26 26) u90 90) u93 93),Z548,Z548⟩,⟨Z1746,Z6890,Z1746,Z1746⟩,(R u126 Z2815 126),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z859,(R Z5431 u100 100),Z859,Z859⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z7204,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,(R u121 Z3046 121),Z4704⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4967 u93 93) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),Z5978,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2271,(R Z7693 u28 28),Z2271,Z2271⟩,Z3508⟩,⟨⟨(R u71 Z328 71),(R (R Z5198 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6753,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2560,Z3803⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1790,Z6948,Z1790,Z1790⟩,Z2860,Z4252⟩,⟨⟨Z942,(R (R Z5523 u93 93) u100 100),Z942,Z942⟩,⟨Z2151,(R Z7250 u28 28),Z2151,Z2151⟩,(R Z3120 u128 128),(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5077 u26 26) u84 84) u90 90),Z88,Z88⟩,⟨Z1212,Z6218,Z1212,Z1212⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7753 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3591⟩,⟨⟨(R u65 Z428 65),(R Z5247 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1598,Z6810,Z1598,Z1598⟩,(R Z2635 u52 52),Z3835⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5376 u26 26) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1893 u45 45),(R Z7043 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u116 Z2917 116),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5663 u100 100),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2188,Z7492,Z2188,Z2188⟩,Z3319,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z5102 u84 84) u93 93),Z164,Z164⟩,⟨Z1369,(R Z6554 u28 28),Z1369,Z1369⟩,(R u109 Z2428 109),Z3663⟩,⟨⟨Z493,(R (R Z5320 u26 26) u90 90),Z493,Z493⟩,⟨(R u65 Z1689 65),(R Z6847 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2697 116),Z3884⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R (R Z5403 u26 26) u90 90),(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨Z1960,(R Z7118 u28 28),Z1960,Z1960⟩,(R (R u121 Z2964 121) u125 125),Z4526⟩,⟨⟨(R u30 Z1081 30),Z5715,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2234,(R Z7524 u28 28),Z2234,Z2234⟩,Z3373,(R (R Z4848 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4866 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,Z5758,Z1103,Z1103⟩,⟨Z2240,Z7563,Z2240,Z2240⟩,Z3385⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5127 u84 84) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1376,Z6638,Z1376,Z1376⟩,(R u109 Z2440 109),Z3672⟩,⟨⟨Z515,(R (R Z5326 u26 26) u90 90),Z515,Z515⟩,⟨(R u65 Z1700 65),Z6862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1966 104),(R Z7133 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u57 Z3019 57),Z4594⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R Z5798 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,Z7605,Z2256,Z2256⟩,Z3445⟩,⟨⟨(R Z294 u72 72),(R Z5163 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6737,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u104 (R u80 Z2498 80) 104),Z3775⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5343 u26 26) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1760 u100 100),Z6895,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2827,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z897,Z5464,Z897,Z897⟩,⟨(R u57 Z2086 57),Z7218,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3057 121),(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5059 u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),Z6014,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2291 u76 76),Z7715,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3522⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1560,Z6760,Z1560,Z1560⟩,(R u116 Z2589 116),Z3818⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6964,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R (R Z2875 u103 103) u117 117),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5597 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2164,Z7265,Z2164,Z2164⟩,Z3211,(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1232 u72 72),Z6390,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7800,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3635⟩,⟨⟨Z453,Z5275,Z453,Z453⟩,⟨(R Z1605 u93 93),Z6825,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u116 Z2644 116),Z3860⟩,⟨⟨(R u71 Z745 71),(R (R Z5381 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,Z7083,Z1924,Z1924⟩,(R u57 Z2946 57),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z1046,(R Z5671 u100 100),Z1046,Z1046⟩,⟨Z2207,Z7505,Z2207,Z2207⟩,Z3335,(R (R Z4821 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4874 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1115,Z5772,Z1115,Z1115⟩,⟨Z2244,Z7581,Z2244,Z2244⟩,Z3412⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1385,Z6698,Z1385,Z1385⟩,Z2454,Z3713⟩,⟨⟨Z535,(R (R (R Z5330 u26 26) u90 90) u93 93),Z535,Z535⟩,⟨Z1712,Z6878,Z1712,Z1712⟩,(R (R Z2740 u54 54) u61 61),(R Z4014 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),Z7154,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57),Z4620⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4945 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z5806,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2260,(R Z7633 u28 28),Z2260,Z2260⟩,Z3491⟩,⟨⟨(R u7 Z304 7),(R (R Z5187 u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1458,Z6741,Z1458,Z1458⟩,(R u57 Z2518 57),Z3782⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1765,Z6903,Z1765,Z1765⟩,Z2839,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5480,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2119 121),Z7227,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5069 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,Z6090,Z1197,Z1197⟩,⟨(R u109 Z2323 109),(R Z7737 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3545⟩,⟨⟨(R u1 Z398 1),Z5213,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1578,Z6795,Z1578,Z1578⟩,(R u116 Z2599 116),Z3826⟩,⟨⟨Z705,(R (R Z5367 u26 26) u90 90),Z705,Z705⟩,⟨Z1827,Z6985,Z1827,Z1827⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z969,Z5640,Z969,Z969⟩,⟨Z2175,Z7308,Z2175,Z2175⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z155,(R (R (R Z5087 u26 26) u84 84) u90 90),Z155,Z155⟩,⟨(R u121 Z1276 121),Z6478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),Z7819,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3647⟩,⟨⟨Z484,Z5311,Z484,Z484⟩,⟨(R u80 Z1640 80),Z6832,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u116 Z2648 116),Z3866⟩,⟨⟨(R u71 Z751 71),(R (R Z5389 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1951 104),Z7096,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2953 121),Z4360⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5689 u100 100) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2220,(R Z7512 u28 28),Z2220,Z2220⟩,Z3351,(R Z4835 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u94 94),Z5780,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2248,(R Z7590 u28 28),Z2248,Z2248⟩,Z3425⟩,⟨⟨Z267,(R Z5146 u84 84),Z267,Z267⟩,⟨Z1390,Z6720,Z1390,Z1390⟩,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z3752⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5335 u26 26) u90 90) u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1729,Z6887,Z1729,Z1729⟩,(R u126 Z2809 126),(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5421 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z7184,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57),Z4670⟩⟩,⟨⟨⟨Z35,(R (R Z4949 u26 26) u90 90),Z35,Z35⟩,⟨(R u71 Z1161 71),Z5958,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2266,(R Z7688 u28 28),Z2266,Z2266⟩,Z3503⟩,⟨⟨(R u71 Z324 71),(R (R Z5195 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6750,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u121 Z2547 121),Z3789⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5352 u26 26) u90 90) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1787,Z6910,Z1787,Z1787⟩,Z2851,Z4214⟩,⟨⟨Z926,(R Z5512 u93 93),Z926,Z926⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7241,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4765 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1206,(R Z6194 u28 28),Z1206,Z1206⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7747 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3572⟩,⟨⟨(R u65 Z422 65),Z5238,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,Z6802,Z1588,Z1588⟩,Z2632,Z3830⟩,⟨⟨(R u7 Z722 7),(R (R Z5372 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1843 u40 40) u52 52),Z7019,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,(R u116 Z2911 116),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z982,(R Z5656 u100 100),Z982,Z982⟩,⟨Z2185,Z7346,Z2185,Z2185⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z5097 u84 84),Z161,Z161⟩,⟨Z1358,Z6522,Z1358,Z1358⟩,Z2407,Z3656⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5316 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R Z6841 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665,Z3881⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R Z5400 u26 26) u90 90),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨Z1956,Z7106,Z1956,Z1956⟩,(R u121 Z2961 121),(R Z4478 u100 100)⟩,⟨⟨Z1077,(R Z5697 u100 100),Z1077,Z1077⟩,⟨Z2226,Z7518,Z2226,Z2226⟩,Z3357,(R (R Z4842 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4921 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z5785 u117 117),Z1129,Z1129⟩,⟨Z2252,(R Z7596 u28 28),Z2252,Z2252⟩,Z3433⟩,⟨⟨Z290,(R Z5155 u84 84),Z290,Z290⟩,⟨Z1427,Z6727,Z1427,Z1427⟩,(R u80 Z2487 80),Z3759⟩,⟨⟨Z550,(R (R (R Z5339 u26 26) u90 90) u93 93),Z550,Z550⟩,⟨Z1755,(R Z6891 u28 28),Z1755,Z1755⟩,(R u126 Z2816 126),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨Z864,Z5433,Z864,Z864⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z7208,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,(R u121 Z3047 121),(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4969 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z5986,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2274,Z7698,Z2274,Z2274⟩,Z3509⟩,⟨⟨(R u71 Z330 71),(R (R Z5199 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6754 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3805⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1791,(R Z6949 u28 28),Z1791,Z1791⟩,Z2869,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z943,(R (R Z5525 u93 93) u100 100),Z943,Z943⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7251 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3204 126),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1217,Z6222,Z1217,Z1217⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7763 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3610⟩,⟨⟨(R u65 Z430 65),(R Z5248 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1600 u93 93),Z6811,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2637 u52 52),Z3839⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5377 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1894,Z7044,Z1894,Z1894⟩,(R u104 Z2920 104),(R (R Z4296 u26 26) u90 90)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5665 u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2189,Z7494,Z2189,Z2189⟩,Z3323,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z5114 u84 84) u93 93),Z166,Z166⟩,⟨Z1370,Z6586,Z1370,Z1370⟩,(R u109 Z2430 109),Z3665⟩,⟨⟨Z499,(R (R Z5321 u26 26) u90 90),Z499,Z499⟩,⟨(R u65 Z1692 65),Z6852,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2703 116),Z3885⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R u104 Z1961 104),Z7121,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u126 (R u121 Z2992 121) 126),Z4554⟩,⟨⟨Z1082,Z5741,Z1082,Z1082⟩,⟨Z2236,(R Z7527 u28 28),Z2236,Z2236⟩,Z3375,(R Z4859 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4867 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z5759,Z1105,Z1105⟩,⟨Z2241,(R Z7568 u28 28),Z2241,Z2241⟩,Z3386⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5128 u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1377,Z6642,Z1377,Z1377⟩,(R u109 Z2443 109),Z3677⟩,⟨⟨Z517,(R (R (R Z5327 u26 26) u90 90) u93 93),Z517,Z517⟩,⟨(R u65 Z1701 65),Z6865,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z828 1),(R (R Z5409 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1968,Z7141,Z1968,Z1968⟩,(R u57 Z3020 57),(R Z4608 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4941 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),Z5799,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2257,Z7608,Z2257,Z2257⟩,Z3446⟩,⟨⟨(R Z295 u72 72),(R Z5176 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6738 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2507,Z3776⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5345 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1761 u100 100),Z6897,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2830,(R Z4180 u84 84)⟩,⟨⟨Z909,Z5466,Z909,Z909⟩,⟨(R u121 Z2112 121),Z7220,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3058 121),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5061 u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z6018,Z1182,Z1182⟩,⟨(R (R Z2292 u76 76) u100 100),Z7729,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3524⟩,⟨⟨Z387,(R (R Z5205 u26 26) u90 90),Z387,Z387⟩,⟨Z1563,Z6761,Z1563,Z1563⟩,(R u116 Z2590 116),Z3823⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1817 u103 103),(R Z6972 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2876 u103 103),(R (R (R Z4266 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z966 u84 84),Z5622,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2166,Z7268,Z2166,Z2166⟩,Z3231,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1233 u72 72) u84 84),Z6406,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u126 Z2386 126),Z7802,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨(R Z461 u26 26),Z5282,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1606,Z6828,Z1606,Z1606⟩,(R u116 Z2645 116),Z3861⟩,⟨⟨(R u71 Z746 71),(R (R Z5384 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,Z7084,Z1931,Z1931⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨Z1049,(R Z5673 u100 100),Z1049,Z1049⟩,⟨Z2209,Z7506,Z2209,Z2209⟩,Z3337,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4883 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,Z5773,Z1118,Z1118⟩,⟨Z2245,Z7584,Z2245,Z2245⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5137 u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1386,Z6713,Z1386,Z1386⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3716⟩,⟨⟨Z538,(R (R (R Z5331 u26 26) u90 90) u93 93),Z538,Z538⟩,⟨Z1723,Z6880,Z1723,Z1723⟩,(R (R Z2741 u54 54) u61 61),(R Z4022 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5415 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z7155,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3030 57),Z4650⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4946 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z5848 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2261,Z7639,Z2261,Z2261⟩,Z3498⟩,⟨⟨(R u7 Z306 7),(R Z5191 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1461,Z6744,Z1461,Z1461⟩,(R u121 Z2535 121),Z3784⟩,⟨⟨(R Z625 u45 45),(R (R Z5349 u26 26) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1768,Z6905,Z1768,Z1768⟩,Z2848,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5502,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7228 u28 28),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5071 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,Z6138,Z1200,Z1200⟩,⟨(R u109 Z2332 109),(R Z7740 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3546⟩,⟨⟨(R u65 Z415 65),(R Z5226 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1579,(R Z6796 u28 28),Z1579,Z1579⟩,(R u116 Z2602 116),Z3827⟩,⟨⟨(R u7 Z716 7),(R (R Z5368 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,Z6988,Z1833,Z1833⟩,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z4276 u26 26) u90 90)⟩,⟨⟨Z971,Z5644,Z971,Z971⟩,⟨Z2177,Z7309,Z2177,Z2177⟩,Z3257,(R (R (R Z4790 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z5088 u84 84) u93 93),Z158,Z158⟩,⟨(R u121 Z1277 121),Z6502,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),Z7827,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3649⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1649 80),Z6835,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u116 Z2649 116),Z3868⟩,⟨⟨(R u80 Z787 80),(R (R Z5397 u26 26) u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u104 Z1952 104),(R Z7097 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2955 121),Z4364⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5691 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2222,Z7513,Z2222,Z2222⟩,Z3352,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4911 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u94 94),Z5782,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2249,(R Z7591 u28 28),Z2249,Z2249⟩,Z3427⟩,⟨⟨Z268,(R Z5148 u84 84),Z268,Z268⟩,⟨Z1391,(R Z6721 u28 28),Z1391,Z1391⟩,(R u104 Z2482 104),Z3754⟩,⟨⟨(R Z544 u76 76),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1735,Z6888,Z1735,Z1735⟩,(R u126 Z2812 126),(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5422 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z2070 104),Z7202,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z3034 57),Z4700⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4950 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),Z5962,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2267,(R Z7689 u28 28),Z2267,Z2267⟩,Z3505⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6751,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u121 Z2548 121),Z3792⟩,⟨⟨Z652,(R (R (R Z5353 u26 26) u90 90) u100 100),Z652,Z652⟩,⟨Z1788,Z6913,Z1788,Z1788⟩,Z2856,Z4218⟩,⟨⟨Z938,(R Z5516 u93 93),Z938,Z938⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7244,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u116 Z3105 116),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1207,Z6202,Z1207,Z1207⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7750 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3575⟩,⟨⟨(R u65 Z424 65),Z5242,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1589,(R Z6808 u28 28),Z1589,Z1589⟩,Z2633,Z3831⟩,⟨⟨(R u7 Z723 7),(R (R Z5373 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u40 40) u52 52),Z7040,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R u104 Z2914 104),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5661 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2186,Z7489,Z2186,Z2186⟩,(R (R Z3261 u125 125) u128 128),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨Z162,(R (R Z5098 u84 84) u117 117),Z162,Z162⟩,⟨(R Z1363 u28 28),(R Z6538 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2423 u45 45),Z3658⟩,⟨⟨(R Z491 u90 90),(R (R Z5317 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1666 1),(R Z6844 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2693 116),Z3882⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R Z5401 u26 26) u90 90),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨Z1957,Z7107,Z1957,Z1957⟩,(R u121 Z2962 121),(R Z4486 u100 100)⟩,⟨⟨(R u30 Z1078 30),(R (R Z5703 u100 100) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2230,(R Z7522 u28 28),Z2230,Z2230⟩,Z3359,(R (R Z4846 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4937 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),Z5787,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,Z7598,Z2253,Z2253⟩,Z3437⟩,⟨⟨Z291,(R Z5156 u84 84),Z291,Z291⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6734,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u104 (R u80 Z2489 80) 104),Z3760⟩,⟨⟨Z555,(R (R (R Z5340 u26 26) u90 90) u100 100),Z555,Z555⟩,⟨Z1756,Z6892,Z1756,Z1756⟩,(R u126 Z2818 126),(R Z4150 u84 84)⟩,⟨⟨Z877,Z5434,Z877,Z877⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z7211,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,(R u121 Z3048 121),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4981,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z5990 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2280,Z7705,Z2280,Z2280⟩,Z3512⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z5201 u26 26) u90 90),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1553,Z6755,Z1553,Z1553⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3806⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1805,Z6953,Z1805,Z1805⟩,(R (R Z2872 u103 103) u117 117),(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z956,(R (R Z5531 u93 93) u100 100),Z956,Z956⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7253 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3205 126),(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,Z6350,Z1223,Z1223⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7772,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3611⟩,⟨⟨(R u65 Z431 65),(R Z5249 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1601 u93 93),Z6814,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u116 Z2640 116),Z3854⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1895 u45 45),Z7046,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u116 (R u104 Z2923 104) 116),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z1023,(R (R Z5668 u100 100) u117 117),Z1023,Z1023⟩,⟨Z2194,Z7497,Z2194,Z2194⟩,Z3325,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5118 u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1372,Z6602,Z1372,Z1372⟩,Z2433,Z3668⟩,⟨⟨Z500,(R (R Z5322 u26 26) u90 90),Z500,Z500⟩,⟨(R u65 Z1694 65),Z6856,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R Z2713 u100 100) 116),Z3939⟩,⟨⟨Z811,(R (R Z5405 u26 26) u90 90),Z811,Z811⟩,⟨(R u104 Z1962 104),Z7124,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 (R u121 Z2996 121) 126),Z4562⟩,⟨⟨(R u30 Z1087 30),Z5754,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2237,Z7532,Z2237,Z2237⟩,Z3378,(R Z4861 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4869 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,Z5768,Z1112,Z1112⟩,⟨Z2242,Z7577,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5131 u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1379,Z6658,Z1379,Z1379⟩,Z2446,Z3707⟩,⟨⟨Z518,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z518,Z518⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z3998 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5410 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1975,Z7145,Z1975,Z1975⟩,(R u57 Z3021 57),Z4610⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4942 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),Z5800,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2258,Z7614,Z2258,Z2258⟩,Z3447⟩,⟨⟨(R Z296 u72 72),(R (R Z5183 u84 84) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6739,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨Z599,(R (R Z5346 u26 26) u90 90),Z599,Z599⟩,⟨(R Z1762 u100 100),Z6898,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2836,(R Z4182 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5474,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7223,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z3059 121),(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5064 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z6030,Z1193,Z1193⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7733 u28 28),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3525⟩,⟨⟨(R u1 Z389 1),(R (R Z5206 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,Z6775,Z1566,Z1566⟩,Z2596,Z3824⟩,⟨⟨Z696,(R (R Z5363 u26 26) u90 90),Z696,Z696⟩,⟨Z1820,Z6978,Z1820,Z1820⟩,Z2878,(R (R (R Z4267 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z967 u84 84),Z5624,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2171,Z7274,Z2171,Z2171⟩,(R (R Z3232 u61 61) u64 64),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z6410 u28 28),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u126 Z2388 126),Z7812,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3644⟩,⟨⟨Z462,Z5284,Z462,Z462⟩,⟨Z1637,(R Z6829 u28 28),Z1637,Z1637⟩,(R u116 Z2646 116),Z3862⟩,⟨⟨(R u71 Z748 71),(R (R Z5385 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7085 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2949 121),Z4352⟩,⟨⟨(R Z1070 u93 93),(R (R Z5676 u100 100) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2212,Z7508,Z2212,Z2212⟩,Z3339,(R (R Z4824 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4899 u76 76) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,Z5777,Z1121,Z1121⟩,⟨Z2246,(R Z7588 u28 28),Z2246,Z2246⟩,Z3422⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5138 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1388,Z6717,Z1388,Z1388⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3725⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5333 u26 26) u90 90) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1724,Z6884,Z1724,Z1724⟩,(R (R Z2743 u54 54) u61 61),(R Z4038 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5416 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z7167,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3031 57),Z4654⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4947 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z5852,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2262,(R Z7644 u28 28),Z2262,Z2262⟩,Z3500⟩,⟨⟨(R u7 Z315 7),(R (R Z5193 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1473 u61 61),Z6745,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u121 Z2541 121),Z3786⟩,⟨⟨(R u109 Z629 109),(R (R Z5350 u26 26) u90 90),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1773,Z6906,Z1773,Z1773⟩,Z2849,(R Z4200 u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5509 u93 93) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2123 121),Z7234,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5072 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,Z6142,Z1203,Z1203⟩,⟨(R u109 Z2334 109),(R Z7741 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3547⟩,⟨⟨(R u65 Z418 65),(R Z5232 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1584,Z6797,Z1584,Z1584⟩,Z2611,Z3828⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1839 u40 40) u52 52),Z7016,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z4278 u26 26) u90 90)⟩,⟨⟨Z973,Z5646,Z973,Z973⟩,⟨Z2180,(R Z7322 u28 28),Z2180,Z2180⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z159,(R Z5089 u84 84),Z159,Z159⟩,⟨(R (R Z1282 u90 90) u93 93),Z6506,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u126 Z2394 126),Z3651⟩,⟨⟨(R Z488 u76 76),(R (R Z5314 u26 26) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6839 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2651,Z3875⟩,⟨⟨(R u80 Z788 80),(R (R Z5398 u26 26) u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u104 Z1953 104),Z7100,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2956 121),Z4430⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5692 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2224,Z7515,Z2224,Z2224⟩,Z3353,(R (R Z4839 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4919 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),(R Z5783 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2250,(R Z7593 u28 28),Z2250,Z2250⟩,Z3428⟩,⟨⟨Z269,(R Z5150 u84 84),Z269,Z269⟩,⟨Z1392,Z6723,Z1392,Z1392⟩,(R u80 Z2484 80),Z3756⟩,⟨⟨Z545,(R (R (R Z5337 u26 26) u90 90) u93 93),Z545,Z545⟩,⟨Z1743,Z6889,Z1743,Z1743⟩,(R u126 Z2813 126),(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5426 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z7203,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R u121 Z3045 121),Z4702⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4951 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),Z5974,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2269,(R Z7690 u28 28),Z2269,Z2269⟩,Z3506⟩,⟨⟨(R u71 Z327 71),(R (R Z5197 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6752,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R Z2556 u117 117),Z3801⟩,⟨⟨Z657,(R (R (R Z5354 u26 26) u90 90) u100 100),Z657,Z657⟩,⟨Z1789,Z6918,Z1789,Z1789⟩,Z2858,Z4230⟩,⟨⟨Z940,(R (R Z5522 u93 93) u100 100),Z940,Z940⟩,⟨Z2136,(R Z7249 u28 28),Z2136,Z2136⟩,(R u116 Z3117 116),(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z6206,Z1210,Z1210⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7751 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3579⟩,⟨⟨(R u65 Z427 65),Z5246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1597,Z6809,Z1597,Z1597⟩,(R Z2634 u52 52),Z3833⟩,⟨⟨(R u7 Z725 7),(R (R Z5375 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z7042,Z1871,Z1871⟩,(R u116 (R u104 Z2916 104) 116),(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5662 u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2187,(R Z7491 u28 28),Z2187,Z2187⟩,Z3318,(R (R (R Z4796 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z163,(R Z5101 u84 84),Z163,Z163⟩,⟨(R Z1364 u28 28),(R Z6542 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2426,Z3661⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5318 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R Z6845 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2694 116),Z3883⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R (R Z5402 u26 26) u90 90),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1959,Z7114,Z1959,Z1959⟩,(R u121 Z2963 121),(R (R Z4500 u100 100) u117 117)⟩,⟨⟨Z1079,(R Z5707 u100 100),Z1079,Z1079⟩,⟨Z2233,(R Z7523 u28 28),Z2233,Z2233⟩,Z3372,(R (R Z4847 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z5788,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z7601,Z2254,Z2254⟩,Z3441⟩,⟨⟨Z292,(R Z5158 u84 84),Z292,Z292⟩,⟨(R (R Z1442 u84 84) u90 90),Z6735,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u104 Z2491 104),Z3762⟩,⟨⟨Z561,(R (R Z5341 u26 26) u90 90),Z561,Z561⟩,⟨Z1758,Z6893,Z1758,Z1758⟩,Z2825,(R Z4154 u84 84)⟩,⟨⟨(R Z885 u26 26),Z5438,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z7216,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,(R u121 Z3055 121),(R Z4720 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4993 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z5998,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2289 u100 100),Z7708,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3517⟩,⟨⟨(R u7 Z335 7),(R (R Z5202 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z6756,Z1554,Z1554⟩,(R (R Z2585 u54 54) u58 58),Z3808⟩,⟨⟨(R u80 Z682 80),(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6955,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R Z2873 u117 117),(R (R (R Z4259 u26 26) u90 90) u93 93)⟩,⟨⟨Z958,(R Z5558 u93 93),Z958,Z958⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7256 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3207 126),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6358,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7778,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3613⟩,⟨⟨Z436,(R Z5251 u100 100),Z436,Z436⟩,⟨(R Z1602 u93 93),Z6817,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u116 Z2642 116),Z3858⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5379 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1897 u45 45),Z7049,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z2940 57),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨Z1032,(R Z5669 u100 100),Z1032,Z1032⟩,⟨Z2196,(R Z7502 u28 28),Z2196,Z2196⟩,Z3326,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5122 u84 84),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1373,Z6614,Z1373,Z1373⟩,Z2437,Z3670⟩,⟨⟨Z503,(R (R Z5324 u26 26) u90 90),Z503,Z503⟩,⟨(R u65 Z1695 65),Z6859,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 (R Z2714 u84 84) 116),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5406 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1963 104),(R Z7129 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 (R u121 Z2997 121) 126),Z4578⟩,⟨⟨Z1088,Z5755,Z1088,Z1088⟩,⟨Z2238,Z7535,Z2238,Z2238⟩,Z3382,(R Z4862 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23266 ok23266)
