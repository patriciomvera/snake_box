import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s20372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080958476085542956) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 1103490772168654896) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457250336) (lf 3391835)) (node (node (lf 81000834017446539126980612) (lf 1035940071326974004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 46734412128323) (lf 6125057705276382412822) (lf 46734412128323) (lf 46734412128323)) (lf 1630361895557480490) (lf 117656804573224)) (node (node (lf 117108525670547) (lf 8265096220299510841420) (lf 117108525670547) (lf 117108525670547)) (lf 8707854109071898132676) (lf 1859763) (lf 85765531172892)) (node (node (lf 1319057) (lf 8855473108646722584676) (lf 1319057) (lf 1319057)) (lf 103367511432038939215151126) (lf 3277079) (lf 1035922479140667432))) (node (node (node (lf 1597575) (lf 8412670155297269645356) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 5682263782215928414216) (lf 1450033) (lf 1450033)) (lf 15369789635) (lf 3391845)) (node (node (lf 647215) (lf 1053959967663112244) (lf 647215) (lf 647215)) (node (lf 12027664488512300269574) (lf 747685504979615776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15906726061) (lf 125353386082356)) (node (node (lf 12416360585) (lf 8412697198885266473044) (lf 12416360585) (lf 12416360585)) (lf 12396644407632502292496) (lf 16712130775) (lf 8855211860285916020764)) (node (node (lf 15235113123) (lf 1103458883646619656) (lf 15235113123) (lf 15235113123)) (lf 66526963769429) (lf 3309863) (lf 126450682740776))) (node (node (node (lf 10000343173) (lf 8634058105779951190060) (lf 10000343173) (lf 10000343173)) (node (lf 1466515) (lf 828759097586614280) (lf 1466515) (lf 1466515)) (lf 7449927751) (lf 3359091)) (node (node (lf 10805715085) (lf 123153758814260) (lf 10805715085) (lf 10805715085)) (node (lf 114362498449544) (lf 101166210547750) (lf 114362498449544) (lf 114362498449544)) (lf 110621361578709332299202606) (lf 1035944469373550603)) (node (node (lf 18143888236557) (lf 8412697199984778100822) (lf 18143888236557) (lf 18143888236557)) (lf 5839151123) (lf 3187075) (lf 7896161312436369653788)) (node (node (lf 1368103) (lf 1103473177566429196) (lf 1368103) (lf 1368103)) (lf 15101305051) (lf 3522871) (lf 1035947767908483112))) (node (node (node (lf 1368199) (lf 8855491092258906521644) (lf 1368199) (lf 1368199)) (node (lf 1450145) (lf 8191020978444014092300) (lf 1450145) (lf 1450145)) (lf 6913040425) (lf 3441023)) (node (node (lf 12013707411) (lf 1117004865827602486) (lf 12013707411) (lf 12013707411)) (lf 128657491845314) (lf 132507124990128) (lf 1035951066443415563)) (node (node (lf 2214846491) (lf 9150612001129799385178) (lf 2214846491) (lf 2214846491)) (lf 1531270608053633044) (lf 3178765) (lf 9150611967044938924060)) (node (node (lf 3288670245) (lf 1103489671851704356) (lf 3288670245) (lf 3288670245)) (lf 69825364451415) (lf 3490125) (lf 1117024657037197352)))) (node (node (node (node (lf 548869) (lf 7896125292435443646508) (lf 548869) (lf 548869)) (node (lf 3020201997) (lf 1103512762401538096) (lf 3020201997) (lf 3020201997)) (lf 123710025113761) (lf 3162463)) (node (node (lf 95118293082253) (lf 112158642372660) (lf 95118293082253) (lf 95118293082253)) (node (lf 11953940561512599404548) (lf 7305703369191469744150) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407411962059) (lf 9060728872)) (node (node (lf 954848892909928580) (lf 9150593979034708475980) (lf 954848892909928580) (lf 954848892909928580)) (lf 5436465227) (lf 2007269) (lf 1008892084880736284)) (node (node (lf 2617548835) (lf 9150639028225121796196) (lf 2617548835) (lf 2617548835)) (lf 135804653068487) (lf 3277083) (lf 94566456066088))) (node (node (node (lf 873787397950718084) (lf 9150539918246993887276) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 91882494582086001678942224) (lf 6051207670890045292552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15504007331) (lf 3309929)) (node (node (lf 1187857) (lf 1008926169741606964) (lf 1187857) (lf 1187857)) (node (lf 98531217821735768159698950) (lf 6494001601647080685604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906676941) (lf 136348502523956)) (node (node (lf 101165808386184) (lf 8486511196778003169364) (lf 101165808386184) (lf 101165808386184)) (lf 16174948557) (lf 16712122612) (lf 963856087936040988)) (node (node (lf 55528357437477) (lf 1103472077786349576) (lf 55528357437477) (lf 55528357437477)) (lf 1558297154224275530) (lf 3309867) (lf 1117004865827602472))) (node (node (node (lf 11074117765) (lf 8412724198492798189612) (lf 11074117765) (lf 11074117765)) (node (lf 11437512780695877238806) (lf 5682263784414951669772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 131407143526599) (lf 3252619)) (node (node (lf 11879456905) (lf 1117018059967332404) (lf 11879456905) (lf 11879456905)) (node (lf 1663051) (lf 8781559997477323096102) (lf 1663051) (lf 1663051)) (lf 16108085478) (lf 1008923973335646294)) (node (node (lf 18143888187405) (lf 8634085150467459645526) (lf 18143888187405) (lf 18143888187405)) (lf 14295916691) (lf 3318163) (lf 8265105201110486532124)) (node (node (lf 88859811084653856798556166) (lf 1103496267310956556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15101305045) (lf 3162439) (lf 1026943867054456872))) (node (node (node (lf 1188959098322862084) (lf 1080958477025542188) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 5033730115) (lf 828753600296828940) (lf 5033730115) (lf 5033730115)) (lf 8121098341) (lf 126452897726475)) (node (node (lf 14161207443) (lf 1117010363385823286) (lf 14161207443) (lf 14161207443)) (lf 42336231399437) (lf 974931) (lf 1035953265466703883)) (node (node (lf 6375596059) (lf 1035947769519194202) (lf 6375596059) (lf 6375596059)) (lf 121510330671253) (lf 3326221) (lf 9150638988642703196188)) (node (node (lf 10994466657705893576714) (lf 134701180977188) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 123160269373654) (lf 3260753) (lf 963864884029063212)))) (node (node (node (node (lf 548899) (lf 8486421102795223040044) (lf 548899) (lf 548899)) (node (lf 1062944631225090188) (lf 1103496271471706186) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123709823778976) (lf 3318163)) (node (node (lf 112710479093893) (lf 1026937269984591924) (lf 112710479093893) (lf 112710479093893)) (node (lf 14295867589) (lf 6051252716781923729434) (lf 14295867589) (lf 14295867589)) (lf 1071986469458690250) (lf 1035922479140667403)) (node (node (lf 14429642899) (lf 9150639015030982262860) (lf 14429642899) (lf 14429642899)) (lf 5302214727) (lf 8121147495) (lf 1116978477548240924)) (node (node (lf 11208532131) (lf 8855491124144743727206) (lf 11208532131) (lf 11208532131)) (lf 1108007568553951430) (lf 3211553) (lf 119852807651368))) (node (node (node (lf 2483101701) (lf 8412679162496524402732) (lf 2483101701) (lf 2483101701)) (node (lf 132503030833297) (lf 6493992579054663139336) (lf 132503030833297) (lf 132503030833297)) (lf 1876069) (lf 3457387)) (node (node (lf 5435957261) (lf 1080983764853276724) (lf 5435957261) (lf 5435957261)) (node (lf 127008023044291) (lf 828759099465662500) (lf 127008023044291) (lf 127008023044291)) (lf 1957999) (lf 117656804573238)) (node (node (lf 10404368998033136959498) (lf 8486529211176512684116) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 15101206673) (lf 2007277) (lf 1053928081825628188)) (node (node (lf 125905692565667) (lf 1103490769484300296) (lf 125905692565667) (lf 125905692565667)) (lf 122610379350219) (lf 3309873) (lf 1035944469373550632))) (node (node (node (lf 13221798021) (lf 9150593961442522431532) (lf 13221798021) (lf 13221798021)) (node (lf 1400987) (lf 6272559594774731063308) (lf 1400987) (lf 1400987)) (lf 131407143297191) (lf 3449251)) (node (node (lf 14027202705) (lf 1117019159478976564) (lf 14027202705) (lf 14027202705)) (node (lf 99740291233317385788735498) (lf 999895880608448560) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584210993) (lf 1080981567373705302)) (node (node (lf 121506840682651) (lf 9150611998930776129622) (lf 121506840682651) (lf 121506840682651)) (lf 14698569923) (lf 3547567) (lf 8486484144393913319452)) (node (node (lf 126455045701766) (lf 1103478675661520916) (lf 126455045701766) (lf 126455045701766)) (lf 14832803997) (lf 3293511) (lf 1035953265466703912))) (node (node (node (lf 106507) (lf 119852807667764) (lf 106507) (lf 106507)) (node (lf 14161584323) (lf 882782498684698636) (lf 14161584323) (lf 14161584323)) (lf 1621357445350457384) (lf 1026906486007955484)) (node (node (lf 1220629) (lf 1117018059967332406) (lf 1220629) (lf 1220629)) (lf 1495237412451287052) (lf 2023669) (lf 1117019160485757030)) (node (node (lf 10625756950164884652048) (lf 1117012562812010586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9003002017000365523092) (lf 3260687) (lf 94561490010152)) (node (node (lf 129204227498147) (lf 134702523793446) (lf 129204227498147) (lf 129204227498147)) (lf 14967062742) (lf 3391829) (lf 1053936877918650412)))) (node (node (node (node (lf 1335429) (lf 918828890439909420) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 5460866824533992112136) (lf 7449485359) (lf 7449485359)) (lf 7181459523) (lf 3440993)) (node (node (lf 253969) (lf 116556688949300) (lf 253969) (lf 253969)) (node (lf 15369543813) (lf 999883785980543002) (lf 15369543813) (lf 15369543813)) (lf 1071985919098699946) (lf 112159246352436)) (node (node (lf 12416376981) (lf 8412679184486756958292) (lf 12416376981) (lf 12416376981)) (lf 7449731143) (lf 8523800663) (lf 8264916049926136627228)) (node (node (lf 11476983971) (lf 1117019159881777254) (lf 11476983971) (lf 11476983971)) (lf 1108007568553853078) (lf 3195173) (lf 128649974415400))) (node (node (node (lf 4630618117) (lf 963864886713696300) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 7674593206973476683784) (lf 3691421747) (lf 3691421747)) (lf 1099008066820260004) (lf 3309935)) (node (node (lf 3288604689) (lf 1035951066443415604) (lf 3288604689) (lf 3288604689)) (node (lf 14027382921) (lf 882806693175001126) (lf 14027382921) (lf 14027382921)) (lf 62129856897071) (lf 963886877550231636)) (node (node (lf 14698111123) (lf 9150621005030519259220) (lf 14698111123) (lf 14698111123)) (lf 1728595) (lf 1720444884563640414) (lf 981870486713974812)) (node (node (lf 1026915284114751620) (lf 1103512759717183496) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 999920078253867210) (lf 3473717) (lf 1026938369496236072))) (node (node (node (lf 319495) (lf 8855464070661142249516) (lf 319495) (lf 319495)) (node (lf 434205) (lf 7305577262904345001996) (lf 434205) (lf 434205)) (lf 1108012517094375590) (lf 3416479)) (node (node (lf 1812111379) (lf 128651317035060) (lf 1812111379) (lf 1812111379)) (node (lf 119860459299010) (lf 909834882774548548) (lf 119860459299010) (lf 119860459299010)) (lf 132507192107185) (lf 1117012563415990362)) (node (node (lf 990879889489084564) (lf 1117010363788755030) (lf 990879889489084564) (lf 990879889489084564)) (lf 46734814781461) (lf 3227913) (lf 9150593952646429409308)) (node (node (lf 26940786663433) (lf 1103512760522489876) (lf 26940786663433) (lf 26940786663433)) (lf 69825498701915) (lf 3375437) (lf 125352782102568))) (node (node (node (lf 1155085) (lf 954875276826345524) (lf 1155085) (lf 1155085)) (node (lf 14161633475) (lf 6051252713483388846100) (lf 14161633475) (lf 14161633475)) (lf 58830516477995) (lf 85770967695388)) (node (node (lf 10182836931262867980292) (lf 128651317035062) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 121509793849541) (lf 2023651) (lf 1117024658043895920)) (node (node (lf 15100813469) (lf 8855473106447699329120) (lf 15100813469) (lf 15100813469)) (lf 52232775720983) (lf 3227925) (lf 963864884028997672)) (node (node (lf 1417261) (lf 1103503965637296166) (lf 1417261) (lf 1417261)) (lf 53332689952801) (lf 3359063) (lf 918828887084285996))))) (node (node (node (node (node (lf 90117) (lf 1116987273641377836) (lf 90117) (lf 90117)) (node (lf 3020251149) (lf 1103492971191943216) (lf 3020251149) (lf 3020251149)) (lf 1585320401054597152) (lf 3440987)) (node (node (lf 81000834017453136398098442) (lf 1053954470104891444) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 55531042086981) (lf 828753600967917590) (lf 55531042086981) (lf 55531042086981)) (lf 13355938164155175485482) (lf 123154362794024)) (node (node (lf 10537312389) (lf 9150539935839179931724) (lf 10537312389) (lf 10537312389)) (lf 8707854109071898132620) (lf 1728691) (lf 954848888546983964)) (node (node (lf 15100813457) (lf 9150621013826612281444) (lf 15100813457) (lf 15100813457)) (lf 122609976631495) (lf 3162395) (lf 1053936877918584872))) (node (node (node (lf 1335443) (lf 8486457131592242069548) (lf 1335443) (lf 1335443)) (node (lf 26941189365801) (lf 5903624711100845686792) (lf 26941189365801) (lf 26941189365801)) (lf 15369789603) (lf 3424613)) (node (node (lf 81605370723245044590002182) (lf 1080981565829988404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12027736546106338197510) (lf 765699903489130528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175177957) (lf 126452897726516)) (node (node (lf 12416458889) (lf 9150566961834990714964) (lf 12416458889) (lf 12416458889)) (lf 12396716465226540220432) (lf 16577781975) (lf 9150359765465805717532)) (node (node (lf 8338730055520019054755) (lf 1103463281693196296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1549291054346977364) (lf 3326247) (lf 131948911968296))) (node (node (node (lf 11074084997) (lf 8855419034664868462636) (lf 11074084997) (lf 11074084997)) (node (lf 3557072917) (lf 8191147077034557440008) (lf 3557072917) (lf 3557072917)) (lf 7449927719) (lf 3391859)) (node (node (lf 11879456909) (lf 1035953265466703924) (lf 11879456909) (lf 11879456909)) (node (lf 13289160840) (lf 999900283486847014) (lf 13289160840) (lf 13289160840)) (lf 132507192090855) (lf 1117009264881107028)) (node (node (lf 2214830107) (lf 9150566962934502342742) (lf 2214830107) (lf 2214830107)) (lf 14430150867) (lf 3195139) (lf 8265096193911231774748)) (node (node (lf 30239724216359) (lf 1103478675124649996) (lf 30239724216359) (lf 30239724216359)) (lf 14832853205) (lf 3350935) (lf 1080983764853276712))) (node (node (node (lf 1630343) (lf 9150638997438796218412) (lf 1630343) (lf 1630343)) (node (lf 12349472928) (lf 8781316788803793485836) (lf 12349472928) (lf 12349472928)) (lf 8121098343) (lf 3473791)) (node (node (lf 14161191059) (lf 1008922871206674486) (lf 14161191059) (lf 14161191059)) (lf 1679437) (lf 132507124760752) (lf 1080987064931844192)) (node (node (lf 2214846487) (lf 1026940570264436826) (lf 2214846487) (lf 2214846487)) (lf 1531272257522401300) (lf 3195149) (lf 1026906485403975708)) (node (node (lf 2751766537) (lf 1103490771363348516) (lf 2751766537) (lf 2751766537)) (lf 105784551419033653416149022) (lf 3178833) (lf 131949851967528)))) (node (node (node (node (lf 286731) (lf 8043699245025388494892) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 134703328460868) (lf 95119232770189) (lf 95119232770189)) (lf 123709890896033) (lf 3211615)) (node (node (lf 112710479126669) (lf 963886874261880884) (lf 112710479126669) (lf 112710479126669)) (node (lf 14295802051) (lf 8191147084731138834454) (lf 14295802051) (lf 14295802051)) (lf 131407411962027) (lf 954857688062918700)) (node (node (lf 1237015) (lf 8855464088253328293964) (lf 1237015) (lf 1237015)) (lf 5436465223) (lf 2007253) (lf 1026906483658653724)) (node (node (lf 2885984291) (lf 9150666049822886068324) (lf 2885984291) (lf 2885984291)) (lf 122609976533143) (lf 3326235) (lf 112155286732840))) (node (node (node (lf 1089541) (lf 954857687458938924) (lf 1089541) (lf 1089541)) (node (lf 11216124826914795094032) (lf 5903651732698609958920) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15772442819) (lf 3359083)) (node (node (lf 1140957193) (lf 1026940568519524404) (lf 1140957193) (lf 1140957193)) (node (lf 14430036163) (lf 828753601907441700) (lf 14430036163) (lf 14430036163)) (lf 15906676909) (lf 8456142855)) (node (node (lf 1269787) (lf 8634085149367948017748) (lf 1269787) (lf 1269787)) (lf 14027432081) (lf 136905708437688) (lf 1008892084880834588)) (node (node (lf 55528894308389) (lf 1103473177297993736) (lf 55528894308389) (lf 55528894308389)) (lf 1558297154224275482) (lf 3178801) (lf 963886874261880872))) (node (node (node (lf 13221601413) (lf 8486511174787770613804) (lf 13221601413) (lf 13221601413)) (node (lf 2039993) (lf 5903624713299868942348) (lf 2039993) (lf 2039993)) (lf 131407143526567) (lf 3375481)) (node (node (lf 14026940553) (lf 125352782102580) (lf 14026940553) (lf 14026940553)) (node (lf 58829979623499) (lf 999890383050309670) (lf 58829979623499) (lf 58829979623499)) (lf 16040935654) (lf 1026938371845161046)) (node (node (lf 2214830093) (lf 8855446079352376918102) (lf 2214830093) (lf 2214830093)) (lf 14698602707) (lf 3449251) (lf 8855401011470265925660)) (node (node (lf 11208507526) (lf 134699570364428) (lf 11208507526) (lf 11208507526)) (lf 15101305037) (lf 3211591) (lf 1035951066443415592))) (node (node (node (lf 9740061023700435124228) (lf 1116987274044571692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 5033746499) (lf 765688908372852748) (lf 5033746499) (lf 5033746499)) (lf 7584129065) (lf 85770966990876)) (node (node (lf 12013756563) (lf 117656200593462) (lf 12013756563) (lf 12013756563)) (lf 44535388872717) (lf 811091) (lf 1117018060974129252)) (node (node (lf 6375596055) (lf 9150639022727563657306) (lf 6375596055) (lf 6375596055)) (lf 1098999269653364932) (lf 3162383) (lf 9150666010240467468316)) (node (node (lf 90068884478223274941366282) (lf 1103503965503078436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123160269373654) (lf 3293521) (lf 1008900880973856812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633995055385167888428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693858444) (lf 134703731114058) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1859683) (lf 3342687)) (node (node (lf 112711552966797) (lf 1053958868151468084) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369609413) (lf 828753601236353050) (lf 15369609413) (lf 15369609413)) (lf 1071986469458690218) (lf 1116987274648551468)) (node (node (lf 117657878806662) (lf 9150666036628746534988) (lf 117657878806662) (lf 117657878806662)) (lf 6375989323) (lf 8121147479) (lf 85770363011100)) (node (node (lf 11476967587) (lf 9150639029324633423974) (lf 11476967587) (lf 11476967587)) (lf 999917328870719638) (lf 3244321) (lf 123151745187880))) (node (node (node (lf 4630585349) (lf 8634040091381441675308) (lf 4630585349) (lf 4630585349)) (node (lf 16174686353) (lf 828752500516749320) (lf 16174686353) (lf 16174686353)) (lf 6778560549) (lf 3506539)) (node (node (lf 2214731785) (lf 1117012562409111604) (lf 2214731785) (lf 2214731785)) (node (lf 1035945575395639430) (lf 828755801064947750) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129856929895) (lf 136348502523958)) (node (node (lf 10537361555) (lf 8855464092651374805076) (lf 10537361555) (lf 10537361555)) (lf 16174948497) (lf 2007261) (lf 1080949679992504348)) (node (node (lf 125905692565637) (lf 1103492968507588616) (lf 125905692565637) (lf 125905692565637)) (lf 121510733373595) (lf 3326257) (lf 1080980466318344232))) (node (node (node (lf 1105927) (lf 1008900882987483180) (lf 1105927) (lf 1105927)) (node (lf 12013887643) (lf 6493920523659648335884) (lf 12013887643) (lf 12013887643)) (lf 1108016365720846534) (lf 3506553)) (node (node (lf 7674638256168252833928) (lf 126452293746740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 120410282221763) (lf 999907981276201030) (lf 120410282221763) (lf 120410282221763)) (lf 62129856716849) (lf 1117010364392734806)) (node (node (lf 86322065875085) (lf 8855473100950141190230) (lf 86322065875085) (lf 86322065875085)) (lf 14698569875) (lf 3383707) (lf 8855419025868775440412)) (node (node (lf 26940786663461) (lf 1103489670777962516) (lf 26940786663461) (lf 26940786663461)) (lf 14832738461) (lf 3162443) (lf 1053967664244621352))) (node (node (node (lf 221195) (lf 123151745204276) (lf 221195) (lf 221195)) (node (lf 15235326147) (lf 909804096448970764) (lf 15235326147) (lf 15235326147)) (lf 1621361843396968488) (lf 1035913685262712860)) (node (node (lf 46732801122323) (lf 1080990361923141686) (lf 46732801122323) (lf 46732801122323)) (lf 1495239061920055308) (lf 2007267) (lf 1117019159478976523)) (node (node (lf 1297089471455674384) (lf 8486529217773582450784) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 1098999269653250196) (lf 3293455) (lf 94561624227880)) (node (node (lf 15772000427) (lf 1103489671985922086) (lf 15772000427) (lf 15772000427)) (lf 1843297) (lf 3424597) (lf 1080958476085526572)))) (node (node (node (node (lf 1597573) (lf 7896161321232462676012) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 5682227753418909384712) (lf 3154468903) (lf 3154468903)) (lf 7181459491) (lf 3490145)) (node (node (lf 647185) (lf 981902372551442484) (lf 647185) (lf 647185)) (node (lf 125908377182341) (lf 6494001599448057430048) (lf 125908377182341) (lf 125908377182341)) (lf 16175177963) (lf 116557292929076)) (node (node (lf 12416458903) (lf 8634040113371674230868) (lf 12416458903) (lf 12416458903)) (lf 7449862223) (lf 8523800631) (lf 8412490002516081475612)) (node (node (lf 12013854883) (lf 9150666053121420951658) (lf 12013854883) (lf 12013854883)) (lf 53332287348821) (lf 3309861) (lf 131948911951912))) (node (node (node (lf 4630683653) (lf 8265123224305089069100) (lf 4630683653) (lf 4630683653)) (node (lf 3691405347) (lf 747672310840082440) (lf 3691405347) (lf 3691405347)) (lf 9003074083391570215076) (lf 3342703)) (node (node (lf 5436088337) (lf 1053965465221333044) (lf 5436088337) (lf 5436088337)) (node (lf 14027366537) (lf 891813892429758502) (lf 14027366537) (lf 14027366537)) (lf 69826572574767) (lf 1008922873824018516)) (node (node (lf 119857237680274) (lf 9150639019429028773972) (lf 119857237680274) (lf 119857237680274)) (lf 5839167571) (lf 210015244697710) (lf 1080949679992520732)) (node (node (lf 125355399856260) (lf 1103463281961631756) (lf 125355399856260) (lf 125355399856260)) (lf 999920078253867162) (lf 3506485) (lf 1080981565829988392))) (node (node (node (lf 581639) (lf 9150611975841031946284) (lf 581639) (lf 581639)) (node (lf 368669) (lf 7453151215494289850380) (lf 368669) (lf 368669)) (lf 1108016365720617126) (lf 3359103)) (node (node (lf 1812127763) (lf 1117024657037197364) (lf 1812127763) (lf 1812127763)) (node (lf 128656552321218) (lf 999907975236354118) (lf 128656552321218) (lf 128656552321218)) (lf 132507191877809) (lf 119855828156506)) (node (node (lf 990879889489084556) (lf 8412724223781565628506) (lf 990879889489084556) (lf 990879889489084556)) (lf 48933972254741) (lf 3260681) (lf 8486529180390187106332)) (node (node (lf 3288670247) (lf 1103472079396962336) (lf 3288670247) (lf 3288670247)) (lf 53332690034719) (lf 3391821) (lf 1080990361923141672))) (node (node (node (lf 42334217805837) (lf 963882476215304244) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235375299) (lf 6494001592850987663380) (lf 15235375299) (lf 15235375299)) (lf 1630363545429098570) (lf 94567060045864)) (node (node (lf 10182981046450943836164) (lf 1117024657037197366) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 130305886871749) (lf 2023635) (lf 136348502573176)) (node (node (lf 10805813393) (lf 9150639026026098540640) (lf 10805813393) (lf 10805813393)) (lf 48934106488855) (lf 3277077) (lf 981879282806915112)) (node (node (lf 26941055131685) (lf 1103478677137915946) (lf 26941055131685) (lf 26941055131685)) (lf 53332287299617) (lf 3227993) (lf 963864884029079596))))) (node (node (node (node (node (lf 155653) (lf 94566456148012) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 1103496269726875696) (lf 26941055082509) (lf 26941055082509)) (lf 123710025212113) (lf 3473755)) (node (node (lf 95117487743109) (lf 1080976068271767604) (lf 95117487743109) (lf 95117487743109)) (node (lf 46734412128261) (lf 7305658333195195957270) (lf 46734412128261) (lf 46734412128261)) (lf 131407546245323) (lf 126450682626059)) (node (node (lf 14295474325) (lf 8265105227498765598796) (lf 14295474325) (lf 14295474325)) (lf 8707854107422429315212) (lf 1108019663920054450) (lf 963856087935942684)) (node (node (lf 1843361) (lf 1035953267077333092) (lf 1843361) (lf 1843361)) (lf 122609976631447) (lf 3195163) (lf 1080958476085461032))) (node (node (node (lf 1597587) (lf 8634031084182186917932) (lf 1597587) (lf 1597587)) (node (lf 62125695672361) (lf 6124985639985762959368) (lf 62125695672361) (lf 62125695672361)) (lf 15772475619) (lf 3457381)) (node (node (lf 1187975) (lf 1117010363385823284) (lf 1187975) (lf 1187975)) (node (lf 12027736550504384708614) (lf 909815091565248544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177933) (lf 126450682724363)) (node (node (lf 87970997764232) (lf 981901275455766612) (lf 87970997764232) (lf 87970997764232)) (lf 12396716473473078771728) (lf 2039929) (lf 774704906270769180)) (node (node (lf 1351717) (lf 1103466580228128776) (lf 1351717) (lf 1351717)) (lf 1794139) (lf 3162411) (lf 1026932871938015272))) (node (node (node (lf 13221568645) (lf 9150566939844758159404) (lf 13221568645) (lf 13221568645)) (node (lf 1387137825643986964) (lf 999873890375893000) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6912794663) (lf 3424627)) (node (node (lf 14026940557) (lf 1053967664244621364) (lf 14026940557) (lf 14026940557)) (node (lf 13960265864) (lf 1071957877524906022) (lf 13960265864) (lf 13960265864)) (lf 131957436268774) (lf 116557293273172)) (node (node (lf 15944730714125) (lf 981902374967394390) (lf 15944730714125) (lf 15944730714125)) (lf 14698586323) (lf 3252619) (lf 8855392004271011168284)) (node (node (lf 56628540153895) (lf 1103490769752735756) (lf 56628540153895) (lf 56628540153895)) (lf 14832853197) (lf 3195205) (lf 1117012562409111592))) (node (node (node (lf 1122313) (lf 1053936879261270060) (lf 1122313) (lf 1122313)) (node (lf 1597507) (lf 6051225687487578062860) (lf 1597507) (lf 1597507)) (lf 7584145449) (lf 3506559)) (node (node (lf 10403111059) (lf 1117009263874179126) (lf 10403111059) (lf 10403111059)) (lf 44535388921925) (lf 132506990543024) (lf 1117015861950873696)) (node (node (lf 6375612447) (lf 8855473103149164445786) (lf 6375612447) (lf 6375612447)) (lf 121510330785989) (lf 3244301) (lf 8855473069064303984668)) (node (node (lf 3288670217) (lf 1103492970386636836) (lf 3288670217) (lf 3288670217)) (lf 105785658228184424664121374) (lf 3211601) (lf 136347898544168)))) (node (node (node (node (lf 548875) (lf 8265060173910305767468) (lf 548875) (lf 548875)) (node (lf 1062946280693907620) (lf 1103512763743715396) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123709958095008) (lf 3244383)) (node (node (lf 112711552868493) (lf 981901273039798324) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369543875) (lf 999900282413105174) (lf 15369543875) (lf 15369543875)) (lf 131407411765419) (lf 1026915282100977708)) (node (node (lf 10256632915856606773254) (lf 9150611993433217990732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 6376005711) (lf 2023543) (lf 1035913683047612444)) (node (node (lf 2886000675) (lf 1080989263351119972) (lf 2886000675) (lf 2886000675)) (lf 135804653068439) (lf 3391773) (lf 116553870114856))) (node (node (node (lf 872488965) (lf 8043744281021662281772) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 6125039683181291503624) (lf 11879686289) (lf 11879686289)) (lf 15772442787) (lf 3391851)) (node (node (lf 2214731789) (lf 1035947767908483124) (lf 2214731789) (lf 2214731789)) (node (lf 15503777987) (lf 7305658340891777351716) (lf 15503777987) (lf 15503777987)) (lf 15906480301) (lf 9060728884)) (node (node (lf 10404098780955983101962) (lf 8855446078252865290324) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 132505178579089) (lf 136905708437688) (lf 1026906483658752028)) (node (node (lf 55528894341157) (lf 1103478674856214536) (lf 55528894341157) (lf 55528894341157)) (lf 1558297154224209946) (lf 3211569) (lf 1008922871206674472))) (node (node (node (lf 11074183301) (lf 8634085127377715462188) (lf 11074183301) (lf 11074183301)) (node (lf 1466539) (lf 6051198665889813790732) (lf 1466539) (lf 1466539)) (lf 135805726941383) (lf 3408249)) (node (node (lf 11879587985) (lf 1053968763756265524) (lf 11879587985) (lf 11879587985)) (node (lf 99739700883462732043010058) (lf 909828291207708714) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1974385) (lf 1035945571099918422)) (node (node (lf 10477894764999764770828) (lf 9150593984532266614870) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 14430134467) (lf 3482023) (lf 9150548916650155622428)) (node (node (lf 126455045701766) (lf 1103473178103300116) (lf 126455045701766) (lf 126455045701766)) (lf 15101304989) (lf 3227975) (lf 1080987063388209192))) (node (node (node (lf 1188972292932182022) (lf 112155286749236) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 13356277955) (lf 7674638245168773726220) (lf 13356277955) (lf 13356277955)) (lf 8120999977) (lf 954848891969896476)) (node (node (lf 14161240211) (lf 1035951066443415606) (lf 14161240211) (lf 14161240211)) (lf 1495239061920104516) (lf 679987) (lf 1053968763756265483)) (node (node (lf 1318945) (lf 9150666044325327929434) (lf 1318945) (lf 1318945)) (lf 1098999269653364884) (lf 3211535) (lf 1080949680932519964)) (node (node (lf 10994736874783114616842) (lf 1103512761596231716) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 15034212570) (lf 3342673) (lf 1026915279751774252)))) (node (node (node (node (lf 1106053) (lf 8855355984270085161004) (lf 1106053) (lf 1106053)) (node (lf 3288719403) (lf 1103512764549021776) (lf 3288719403) (lf 3288719403)) (lf 7181475939) (lf 3375457)) (node (node (lf 918820095555379332) (lf 1080980466318344244) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369674949) (lf 8191102050933888303130) (lf 15369674949) (lf 15369674949)) (lf 1071986469458493610) (lf 94566456066055)) (node (node (lf 10805764245) (lf 1117004866230616140) (lf 10805764245) (lf 10805764245)) (lf 7449731147) (lf 8121147447) (lf 7822194192156302082076)) (node (node (lf 12013838499) (lf 9150666050922397696102) (lf 12013838499) (lf 12013838499)) (lf 1108007568553951382) (lf 3277089) (lf 125351036878888))) (node (node (node (lf 1409392645) (lf 8855401020266358947884) (lf 1409392645) (lf 1409392645)) (node (lf 131953275011216) (lf 6494001586253917896712) (lf 131953275011216) (lf 131953275011216)) (lf 1603336999258325028) (lf 3162479)) (node (node (lf 3288473609) (lf 119855223881780) (lf 3288473609) (lf 3288473609)) (node (lf 14027382981) (lf 828759099599880230) (lf 14027382981) (lf 14027382981)) (lf 69826572574827) (lf 9060728886)) (node (node (lf 120407060603027) (lf 9150611997831264501844) (lf 120407060603027) (lf 120407060603027)) (lf 132506252353681) (lf 1941725) (lf 1116978477548339228)) (node (node (lf 94569074278532) (lf 1103496267042521096) (lf 94569074278532) (lf 94569074278532)) (lf 122610245001371) (lf 3375413) (lf 1117009263874179112))) (node (node (node (lf 73735) (lf 8486529189186280128556) (lf 73735) (lf 73735)) (node (lf 11946770586) (lf 828743704692031500) (lf 11946770586) (lf 11946770586)) (lf 1108016365720846502) (lf 3187075)) (node (node (lf 1204243) (lf 1080992560946430004) (lf 1204243) (lf 1204243)) (node (lf 129207314784459) (lf 1071965575314260038) (lf 129207314784459) (lf 129207314784459)) (lf 7583965233) (lf 117656804900950)) (node (node (lf 88521223348365) (lf 9150639020528540401750) (lf 88521223348365) (lf 88521223348365)) (lf 1744981) (lf 3178761) (lf 9150566931048665137180)) (node (node (lf 22542605918217) (lf 1103490770289606676) (lf 22542605918217) (lf 22542605918217)) (lf 1826911) (lf 3195211) (lf 1080989262411497512))) (node (node (node (lf 352267) (lf 136347495350324) (lf 352267) (lf 352267)) (node (lf 13624729795) (lf 999876089399148556) (lf 13624729795) (lf 13624729795)) (lf 1925227) (lf 1035913683047514123)) (node (node (lf 46732801187861) (lf 1117019159478976566) (lf 46732801187861) (lf 46732801187861)) (lf 114912724082885) (lf 2007251) (lf 126452897923174)) (node (node (lf 10805813393) (lf 8855464099248444571744) (lf 10805813393) (lf 10805813393)) (lf 1761367) (lf 3326223) (lf 918828887084204072)) (node (node (lf 15771984035) (lf 1103496269055787046) (lf 15771984035) (lf 15771984035)) (lf 53332690018385) (lf 3473749) (lf 1116987273641361452)))) (node (node (node (node (lf 1204359) (lf 8043735273822407524396) (lf 1204359) (lf 1204359)) (node (lf 7449468971) (lf 5903588682303826657288) (lf 7449468971) (lf 7449468971)) (lf 15504023779) (lf 3514795)) (node (node (lf 385055) (lf 1008923970718318644) (lf 385055) (lf 385055)) (node (lf 8412670172895966150788) (lf 828753601639006240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726117) (lf 117656804573236)) (node (node (lf 12416376969) (lf 8855401042256591503444) (lf 12416376969) (lf 12416376969)) (lf 1712209) (lf 7986667575) (lf 8486276978811053899804)) (node (node (lf 15235080355) (lf 1117021358905032810) (lf 15235080355) (lf 15235080355)) (lf 66526426882133) (lf 3162407) (lf 136347495333928))) (node (node (node (lf 4630814725) (lf 8412697176895033917484) (lf 4630814725) (lf 4630814725)) (node (lf 3691405331) (lf 8191102041038283653128) (lf 3691405331) (lf 3691405331)) (lf 1099008066820014244) (lf 3457393)) (node (node (lf 5436219409) (lf 1080987063388209204) (lf 5436219409) (lf 5436219409)) (node (lf 13960265924) (lf 909828290939273254) (lf 13960265924) (lf 13960265924)) (lf 69826438324327) (lf 1026937272333533268)) (node (node (lf 1286173) (lf 9150666041026793046100) (lf 1286173) (lf 1286173)) (lf 6107603027) (lf 210015244697694) (lf 1116978477548355612)) (node (node (lf 1026915284114751620) (lf 1103466580496564236) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 999920078253801626) (lf 3408183) (lf 1117010363385823272))) (node (node (node (lf 1122439) (lf 1026915281496997932) (lf 1122439) (lf 1122439)) (node (lf 1515697) (lf 7674512144379207122956) (lf 1515697) (lf 1515697)) (lf 7584145509) (lf 3383707)) (node (node (lf 10134659219) (lf 131949851967540) (lf 10134659219) (lf 10134659219)) (node (lf 128657491853515) (lf 8191291228506517274698) (lf 128657491853515) (lf 128657491853515)) (lf 132507057660081) (lf 1026943869403299936)) (node (node (lf 990878240020267148) (lf 9150593986731289870426) (lf 990878240020267148) (lf 990878240020267148)) (lf 1531272257522516036) (lf 3293449) (lf 8634103132980131954716)) (node (node (lf 2751782921) (lf 1103473179177041956) (lf 2751782921) (lf 2751782921)) (lf 69825498701911) (lf 3440973) (lf 1117019159478976552))) (node (node (node (lf 80999653353768227677749252) (lf 981896874993221684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8338874188302428700867) (lf 828753600833699860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630363545429098538) (lf 9060122664)) (node (node (lf 10537312403) (lf 136347898544182) (lf 10537312403) (lf 10537312403)) (lf 112713566560397) (lf 2023603) (lf 774704900767809564)) (node (node (lf 123705863938193) (lf 9150666047623862812768) (lf 123705863938193) (lf 123705863938193)) (lf 52232641372183) (lf 3162391) (lf 1008900880973791272)) (node (node (lf 26941055131661) (lf 134701583630378) (lf 26941055131661) (lf 26941055131661)) (lf 1585320401457315920) (lf 3277145) (lf 981879282806997036))))) (node (node (node (node (node (lf 286725) (lf 7822338316140471222316) (lf 286725) (lf 286725)) (node (lf 3288702989) (lf 134701986283568) (lf 3288702989) (lf 3288702989)) (lf 123710025212065) (lf 3490139)) (node (node (lf 112709673787525) (lf 1117004865827602484) (lf 112709673787525) (lf 112709673787525)) (node (lf 11953868503918561476612) (lf 747680007421476886) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 130307900137643) (lf 136348502523944)) (node (node (lf 14295408773) (lf 9150548943038434689100) (lf 14295408773) (lf 14295408773)) (lf 8707854109071898083468) (lf 2040053) (lf 981870486713860124)) (node (node (lf 1335331) (lf 8855491123045232099428) (lf 1335331) (lf 1335331)) (lf 118211661586583) (lf 3244315) (lf 1116987273641295912))) (node (node (node (lf 1597603) (lf 8855392013067104190508) (lf 1597603) (lf 1597603)) (node (lf 11215841098488869093392) (lf 6493920521460625080328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15504007363) (lf 3506533)) (node (node (lf 1179782) (lf 117656200593460) (lf 1179782) (lf 1179782)) (node (lf 12027736550504854511622) (lf 8191264183819008819232) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16175177901) (lf 128651921014836)) (node (node (lf 101165808402568) (lf 8412724220483030745172) (lf 101165808402568) (lf 101165808402568)) (lf 15101206733) (lf 206716307161176) (lf 954848888547082268)) (node (node (lf 29140078370853) (lf 1103469878763061256) (lf 29140078370853) (lf 29140078370853)) (lf 52232909840411) (lf 3244331) (lf 1080976068271767592))) (node (node (node (lf 10000375941) (lf 981879285223211052) (lf 10000375941) (lf 10000375941)) (node (lf 1396180759362289686) (lf 5534689831825006821388) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 61029808136231) (lf 3506547)) (node (node (lf 10805715081) (lf 1080989262411497524) (lf 10805715081) (lf 10805715081)) (node (lf 13960249480) (lf 891803991590617126) (lf 13960249480) (lf 13960249480)) (lf 16108085482) (lf 981902375571374166)) (node (node (lf 1946378253) (lf 8412724221582542372950) (lf 1946378253) (lf 1946378253)) (lf 14295916739) (lf 3260675) (lf 9150539909450900865052)) (node (node (lf 56628540203047) (lf 1103492968776024076) (lf 56628540203047) (lf 56628540203047)) (lf 14832853149) (lf 3227973) (lf 119855223881768))) (node (node (node (lf 9740061023700435124228) (lf 9150666019036560490540) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4765294659) (lf 6051252709085342334988) (lf 4765294659) (lf 4765294659)) (lf 8121016361) (lf 3539327)) (node (node (lf 12013723795) (lf 981902372551442486) (lf 12013723795) (lf 12013723795)) (lf 44535388921869) (lf 974947) (lf 123154363039840)) (node (node (lf 2080595991) (lf 9150621008329054142554) (lf 2080595991) (lf 2080595991)) (lf 117112149942421) (lf 3260685) (lf 9150620974244193681436)) (node (node (lf 1400875) (lf 1103496268921569316) (lf 1400875) (lf 1400875)) (lf 123710025195735) (lf 3244369) (lf 954857684640104492)))) (node (node (node (node (lf 548883) (lf 8412634126500250615852) (lf 548883) (lf 548883)) (node (lf 1062946280693907596) (lf 1103496271203270726) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123709957996704) (lf 3277151)) (node (node (lf 95118293049477) (lf 1008922871206674484) (lf 95118293049477) (lf 95118293049477)) (node (lf 125908377182403) (lf 999881586957287446) (lf 125908377182403) (lf 125908377182403)) (lf 129207851638955) (lf 1035922481355735084)) (node (node (lf 10256777031044682629126) (lf 9150621000632472748108) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7449747535) (lf 8523817079) (lf 1080949679992406044)) (node (node (lf 6644097059) (lf 1117018060370149476) (lf 6644097059) (lf 6644097059)) (lf 135804116066455) (lf 3178785) (lf 117653515960360))) (node (node (node (lf 1409359877) (lf 8265105209906579554348) (lf 1409359877) (lf 1409359877)) (node (lf 16174686381) (lf 6125057697579801018376) (lf 16174686381) (lf 16174686381)) (lf 8634112179769926238370) (lf 3441003)) (node (node (lf 3288473613) (lf 1053962166686400564) (lf 3288473613) (lf 3288473613)) (node (lf 15503909063) (lf 747687704002871332) (lf 15503909063) (lf 15503909063)) (lf 8855504637150434525356) (lf 8456142859)) (node (node (lf 85232590831888008332066826) (lf 9150593983432754987092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16175079633) (lf 16712106168) (lf 1035913683047710748)) (node (node (lf 88255274378863047984037892) (lf 1103489669972656136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1558295504352788506) (lf 3244337) (lf 1026937269984591912))) (node (node (node (lf 13221666949) (lf 8855446056262632734764) (lf 13221666949) (lf 13221666949)) (node (lf 1466523) (lf 6124985642184786214924) (lf 1466523) (lf 1466523)) (lf 135805726941351) (lf 3424633)) (node (node (lf 14027071633) (lf 1080990361923141684) (lf 14027071633) (lf 14027071633)) (node (lf 99740291179273090748661770) (lf 8191246178216592326704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584211025) (lf 1035945568885194763)) (node (node (lf 88521223397525) (lf 8855464093750886432854) (lf 88521223397525) (lf 88521223397525)) (lf 14430134419) (lf 3514795) (lf 8412697168098940895260)) (node (node (lf 15436406918) (lf 1103475377126588436) (lf 15436406918) (lf 15436406918)) (lf 14832804045) (lf 3260743) (lf 1117015860944044072))) (node (node (node (lf 1187977) (lf 117653515976756) (lf 1187977) (lf 1187977)) (node (lf 13624713411) (lf 936849886958714892) (lf 13624713411) (lf 13624713411)) (lf 8121098281) (lf 963856091224653852)) (node (node (lf 7748434236364146507923) (lf 1080989262411497526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1495239061920104460) (lf 1666396739890462770) (lf 1080990361923141643)) (node (node (lf 1297054836638056464) (lf 1080983765792981082) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1098995421161226388) (lf 3244303) (lf 1116978477951549468)) (node (node (lf 11611234467) (lf 1103478676869480486) (lf 11611234467) (lf 11611234467)) (lf 15034212566) (lf 3375445) (lf 1035922479140732972)))) (node (node (node (node (lf 1204357) (lf 9150503889449974857772) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 134706147213400) (lf 3288719399) (lf 3288719399)) (lf 7181492323) (lf 3408225)) (node (node (lf 918828891648401540) (lf 1117009263874179124) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 14295801989) (lf 882790195266093082) (lf 14295801989) (lf 14295801989)) (lf 1062978719843958954) (lf 94566456066059)) (node (node (lf 10134659209) (lf 8043744303011894837332) (lf 10134659209) (lf 10134659209)) (lf 6375989319) (lf 8523800679) (lf 7895981168451274506268)) (node (node (lf 15235063971) (lf 1080990362862747750) (lf 15235063971) (lf 15235063971)) (lf 1108003719927611542) (lf 3326241) (lf 126450682724392))) (node (node (node (lf 2483134469) (lf 9150548925446248644652) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 828753600028393480) (lf 1466419) (lf 1466419)) (lf 1099008066820260036) (lf 3285391)) (node (node (lf 5435957257) (lf 1026943867054456884) (lf 5435957257) (lf 5435957257)) (node (lf 13356277897) (lf 8191147093527231856678) (lf 13356277897) (lf 13356277897)) (lf 69826572574823) (lf 1035940071326973963)) (node (node (lf 14698127515) (lf 8855473099850629562452) (lf 14698127515) (lf 14698127515)) (lf 1080987069898653840) (lf 16376496348) (lf 85770363109404)) (node (node (lf 125355869642914) (lf 134699301928968) (lf 125355869642914) (lf 125355869642914)) (lf 120410684874907) (lf 3391797) (lf 1008923970718318632))) (node (node (node (lf 188423) (lf 8634103141776224976940) (lf 188423) (lf 188423)) (node (lf 434221) (lf 7231790286609372577804) (lf 434221) (lf 434221)) (lf 1071983720075411622) (lf 3219847)) (node (node (lf 1543675923) (lf 1117021358502264884) (lf 1543675923) (lf 1543675923)) (node (lf 129207314768067) (lf 122058139484248) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792661942320) (lf 1035947767908483083)) (node (node (lf 720662262378037388) (lf 9150666042126304673878) (lf 720662262378037388) (lf 720662262378037388)) (lf 48933972369429) (lf 3211529) (lf 8855446047466539712540)) (node (node (lf 2751782949) (lf 1103492969312894996) (lf 2751782949) (lf 2751782949)) (lf 53332690034775) (lf 3342667) (lf 1117018059967332392))) (node (node (node (lf 614411) (lf 8456159284) (lf 614411) (lf 614411)) (node (lf 14161600707) (lf 6051225691885624573972) (lf 14161600707) (lf 14161600707)) (lf 61030076801099) (lf 1116978478555529244)) (node (node (lf 46732801122309) (lf 1117021358502264886) (lf 46732801122309) (lf 46732801122309)) (lf 114912724082829) (lf 2007219) (lf 126452293746699)) (node (node (lf 1319069) (lf 9150612004428334268512) (lf 1319069) (lf 1319069)) (lf 52232775721031) (lf 3195157) (lf 954857684640038952)) (node (node (lf 128654404575394) (lf 134701315194918) (lf 128654404575394) (lf 128654404575394)) (lf 53332690018337) (lf 3490133) (lf 94566456131628)))) (node (node (node (node (lf 1335431) (lf 8265096202707324796972) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 7674476113383164837896) (lf 7449468967) (lf 7449468967)) (lf 15772459235) (lf 3375461)) (node (node (lf 647199) (lf 1026938369496236084) (lf 647199) (lf 647199)) (node (lf 1630279) (lf 7674593220167616217120) (lf 1630279) (lf 1630279)) (lf 15906726093) (lf 123154362794036)) (node (node (lf 10805747849) (lf 9150548947436481200212) (lf 10805747849) (lf 10805747849)) (lf 62128917192781) (lf 16712130791) (lf 8633850931400998748188)) (node (node (lf 12013887651) (lf 1117024657439916144) (lf 12013887651) (lf 12013887651)) (lf 66526963769431) (lf 3227943) (lf 8456142888))) (node (node (node (lf 9463472261) (lf 8486484153190006341676) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 8781397851398063046664) (lf 1466531) (lf 1466531)) (lf 1892455) (lf 3482023)) (node (node (lf 9731940489) (lf 1117015860944044084) (lf 9731940489) (lf 9731940489)) (node (lf 114362498449544) (lf 936849888703545382) (lf 114362498449544) (lf 114362498449544)) (lf 110620845065368920025317422) (lf 1035944471588290644)) (node (node (lf 18143888236565) (lf 1117009264277127252) (lf 18143888236565) (lf 18143888236565)) (lf 6107619411) (lf 210015244632158) (lf 9150503880653881835548)) (node (node (lf 125355869642884) (lf 1103472078054785036) (lf 125355869642884) (lf 125355869642884)) (lf 990912328639266970) (lf 3424567) (lf 1026940568519524392))) (node (node (node (lf 1237127) (lf 9150620983040286703660) (lf 1237127) (lf 1237127)) (node (lf 1515681) (lf 666609716570521612) (lf 1515681) (lf 1515681)) (lf 8121016421) (lf 3408255)) (node (node (lf 10403094675) (lf 136347898544180) (lf 10403094675) (lf 10403094675)) (node (lf 1053962173263995074) (lf 999910174259609674) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 132507124990160) (lf 1035951068658057312)) (node (node (lf 990879889489035404) (lf 8855464095949909688410) (lf 990879889489035404) (lf 990879889489035404)) (lf 1531272257522515988) (lf 3326217) (lf 8855464061865049227292)) (node (node (lf 26940786647049) (lf 1103478676735262756) (lf 26940786647049) (lf 26940786647049)) (lf 69825498701855) (lf 3457357) (lf 1080992560946429992))) (node (node (node (lf 81000833945388945089052676) (lf 1008918473160097844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1613893) (lf 8191264177221939052564) (lf 1613893) (lf 1613893)) (lf 1630363545428901930) (lf 116557292929064)) (node (node (lf 14295408787) (lf 7896161338824648720460) (lf 14295408787) (lf 14295408787)) (lf 114912724033677) (lf 1859795) (lf 85765396955164)) (node (node (lf 15100813469) (lf 1117015861346893920) (lf 15100813469) (lf 15100813469)) (lf 103367511432038939215151174) (lf 3227927) (lf 1026915279751708712)) (node (node (lf 3020251173) (lf 1103489672657010736) (lf 3020251173) (lf 3020251173)) (lf 1585320401457315872) (lf 3359067) (lf 1008900880973873196))))))
set_option maxRecDepth 524288 in
private def p20372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e19e83a8978b0c3431a4bc38a1206da5e0c02d05d62efe0348b6300fd2ef624f8496977715f42c74bb9883e10da26ec4dd0a6d2ede1a18550976b0fec1904bb384ce0a825d8c0dd02252ebe02f80a6975b158c2c84bab842e110c26884be9753107c24b4ba78936125a5d2c2eb00fd2e8e1fd8170971b141c29b4b7d832a06d25bdc13d021115ee2bd8012837b2bec0de4b4f816a2d3a5bcc26705452dde19484e496e7178c1904b6d8ab201b2139cb7b00cd09c613982710a092d960b48634969f134c18783228cbb156403346598c360ff20dfc059037d195e05e8b8c8a8b01dc2a2454180b6150232ac163169d194605b83208c930c345b6464780e22d92322c063170519060b18b768c7f0c2c5bc463b80e22df2033c05500cd01a602a806880db0154036412d80e604b2040c071010107ae03a81ea825f01cc097413180e604c2152c05b05490a8e02d82a280fb01c403e42cf80ee0b3a150c05b05410aa602d82a8854f016c15341c980b20722087c057021d0b3603b82cc80ff01c403f408380e2020a31cc31f05d90b4603b82d083db01d40f646378ca219122dfc6510b7d188e32886228bb719642ed458d8cb216322fdc6490bf515e632485788c6b19545b9461d8caa18d22e9c6550ba5186e30e861a8c0f187430345f78c3a17da2f0c61d0bc118c631f86308bbf18fc2ef46258c7e18922a3c65d0a8d18ae32e862a8b87170c31d46138b86184a2f6c5c30bd9184630886388c531844314459b8c22166a307c6370c1d17f631b85fc8b2b18dc2ca45c58cae17122ccc6570b3113be32384ee8a8f190427740138a8e004a086c0db00ae0432593c3d1164d2e760b08b9c8a5b141c29644398a1210e20e6c0610399073e03081ce86db142c1b6411380be044a21bc509086d10f6284843c8877142421d43738a160dca1b7c50b06dd0dae285836a86e3142c1b8452b8a0e14aa5d0c51f0a51074603081d0973f164c0b74b9d80e6036409f812c885710ac0144b9b895214da159c06305652e661a583be972f128410745d78b86175a2c1c6550b052e5603880af040a00dc03e4b93804a0a725c8c19103752e3e15783968ae30fcc0b940a38ae2028a2bdc6370af52e36269832297170cbc2724b89814e033c062815e970f029c06180cd02bd2e162e485549707034405345d58cae17522b5c05500d7028c2b586550aaa01ac00381be846308c40534b8180aa2e025a9c0a316a6043a5c0c06900120a825bfc061014d2df6016808096f715642d34545816a0c442a24b7980aa0a8a2bac57501452dde02a810e87330fe41cc4b758ab2179a2a2c1e500aa15125b9c56b014506fe0df81c88c87196432184ee96e315642d74b6f80aa00cc0344b6d87f20c925a5c57f0b0d150e00980a31696150a2d4c6110b51171e32485c696d7064c1074b698092082c5b3c193036915b62b680a28733028c19283990ad517362e6816e96cb0154055807d00d22d8e2ac856496c30cfc1eb83aa96bf0cf41ae41e980ea07a25aec5ed0b8615a25adc17702b12d660c2841096ab18041d5454f8a9e17da5a8c65f0c0319643004b0b87fe2c2c293464f8ca2193a2b9c573014517c632c85f0968b14641ee853c8cb7197432d8b348aef15dc32b8556967f06440da45a58caa16922cfc6490b3d17362c985598c9215622b1c6570ac5168659f82288b3b13bc5a2861e8a9301645aa45418b3a16842a085490aaa17445a8456f8ade028a2a2c0a30ad615bc2a085450aaa17345a8cb5100d52d5e32485cc96ab06340e4457f8c9215fa5a9c57f0c9215ba2d8c5490b612d4600482a28afb19542be4b4f80ae00c40598b3d80ce028c59e8554839701840e545898c6e16225a3cb470b3904360b3810c969b19542ce45858cae16122e4c6550b912d2e32b856c8b1f163c0b84b498afa2d1e32a8554968b19743204b438a9216825a0c65f0c5b196431641bf8b42028c2a48572836f06dc00c81be967f028c2d58b3d8caa15aa59dc0610322072a31ec061032207322a6c54d0c79170600d8027036915462858291079e0daa0cec5510b81066e0cd819d0a092ce61e98b10966f0d7c2fb85270a9f153c32945538aa6196a59ac50f0a7916de32c85b68aa7154c32585269667143c2934b3195f600a2597c5f306bd2cb602481b89657146c29e4b2987fa17c432c8616964f05d4592c10502b12c8e285834307a204141b64b218216049258fc31d09bd2c7619e835e96370f1429b4b198a4214a2322c64509dd17ce32885f2962f01340dc45ff8bde152e32e85fe8a53141c29442478a9616fc1234b1589de180c32886448bf319742fc4b138466029a588c17b0116056a587c49f078a0b541804b0d87fa2c2e32786510c312c2628484370a6a0daa583c33b06b906560ca819304a92c1612a8b03832607da580c38b070603ba57fc27505b12bf613a82e08b0318dc2c04afb832a065c2824af989f213fc1ca452d8a3e14b257bc3d90801182632a86088a5f141c2974af5864217241ccc6550bc50e4e1cc84fb0725102e205853695e7101429b4af184de0bd416c4aef87a614da310c6590c412bb62568aeb879614da574c2cb075d2b9e19880a69297197432d40ed81da04ea48ec91d125a0e744a5491d873e0e8448e4ae58a2a149a571c347069200a20e8c19903a12b861eb833f0751) (ReplayFast.packedGroup 6 0x1dc03885e10c0e2fe43608b0f0aa20dac35b827f05e118ae07686e1079a2cba076c6ed0dae1bdc0398077185a180c30285f30bbe18c431586c1067a1a4453586e901da1bcc58c85290d9e13e41cd8c0b886e09fc1ae4a6b8dda1b5c03b80730dee30b430285df0c621a4431586c100e22cbc1e98a6b0d6d1a465fe8c150dde304c35b462b80ee01cc37b86ed0dae30b4302863101da1bcc28383d10d2218ac14a836b09fe10da376c0ed0de60f1c28385370dda1ba42558c0a8ddb303c37783c70dee01dc03a8c0b094212b437686b708fe18cc2f0807700e20bc413f82830d82305e1a2836a981f0f1c6074c1188fe3042607c0ed0de6141c60b8536981b126c29b4c09818a0cda5c6c4111706098a59bc4ab0a6d1a463748c0d0dda302434884a10a6d2cbe0768b8d0de52c26062809695f30f0c1a2836c8ceb193459940ed81da19d43744a6b85060bc2352c33b079717c41ae40ed8796193431680ed0c571bdc03b80750946127453586ee81db0f2c326860101da1b8461183078a1214da076c3cb0c9a18b430085db01da2be436086a5060e1adc13f862b00ee01c417784370826310a183c6a504fe01dc1e5864d0c0201cc0768af90d822fe436b862b0742194c30d83c518121a4460d8093060d1a9603b83cb0c9a180403980ed15f21b045fc86d70c560e84325894b0c5a17c437b807506ba0ce42758b090d6e30ec1e2850f083e0b541dc86a509212c261e5864d0bb601dc03882f095f31bdc0398077161e30b436b83c3052a0dc2315c6f700ee01d425484a3093a1adc37786ed182618ac23f43cb87961b8407686f70a1e149c1d0839f0d821b3c14a8ad986860dba538c29506e50f2e1e58a70954703340534a71830a26f461386ee937b0cbc20843cb87961adc29a8c230c0a181c2ef86310cca061437b807700e201d44de86ef08fe0bc4376827f177126f6287832f09be103c352c4b107aa14e2342c631090119a61a1836c879730e425483cb01da19a4193829306020dcc360839d0d9e0b1c15e8437087a010c155841f08460b8401483e702222be233ac46d0d0903b660d86a50cea1b5c07686e101e201cc03b83cd02fe14dc28585090d821ba45fc833d0c0617cc2088361064e0a0c35b46a5982e1bbc60584ab184919d633a8a71183119d607686e1078214dc334807300e21a9412c82570cea1a4409b89bd0112029a54bc1f304a929c653880ed0dc20f0437b850f00ee01d460786ed096a11fc31886630a720f541dd84690dd212ac615869094e303c437b850f06720d141a586c10d9e0e7459b4a6b8dda11fe25a847e829b13dc29b40ed829a1b041d080f1186203c4076814d0d820e845358b2f0dae01dc038807507fa0f54538864d0bb617c4316835f09d60bbc24086b70dda0f1416a83b894e31bdc0a686c107422cca315c62b0bb129ae59786d70dee0ce41a5835f0d9e17c41ee82778c2e0ff20a6c105183503b60a686c101da0e7c3678b231835054e14a8b0881db0534360866900e201d413b8a710dae2a5c1ea83f901da0f0c1a283bb0772013c13780df0052054c1288a6a82a709bc027815305fa025406082db03ea2a8a076c07300ee01c462280ec952f0c7437b850f1882149a538c6f70a1e01cc03b83d918020eb2076cad914e22a5c1b58153076e03b2622c07307860f4454b8a7381be04ea13bc14d0d820c7403b807104fe0b1c15e804104ee0dac2a883c307a22bfc53980bf012909de13b834305653106326864b0c5a252c29c84b1099e1bbc5fe84de985b0f641d64b0f80e601dc19c83451859053618e80f100ee01d41d08b2f0dae053430b85f10c5a0d7c1b184eb04fe2c3a0a6cc4102992cbe039807717f20cf45978602961f310c35b8b0f187531061fc83a10dee143c6208526988709fc03b8075063e0a0c37784810dd2128c5dc86ec98831bdc61fc50f0c9630f64a5853c98771204376414d874205341ff4c3996661bda0a6c6f707ba1b3c1ec86d70742143c0a68c378c9a149a5cdc3c50b1b14245cd414d86960f54078807300e216340a68675186b0f1c619c137077530c630b86190be2193c1af84e90a4d30be211842100510c1e0af830702da0c742014c2d875e1b5a0bec17d014d30ae12d81370ce930a6082836c984f11bc3424c2588d21ba2242c4850a6d308e039807707820f2436b8bf90d8130860f98492983f08bc2724c1b983619d260ec5df0c09306e12c86a498331bbc60bc4a71815305624f84a90dda30343744c1380ee01c46024c118dda303e2508c0a981b01dc03a8bfa98171a44604c2570d49301e327862e980b0c7c1774c0396c230063018bff8c9e149a5fec07700ea128c24d86e90dda2fee20a848097f30cf41d745d180b217445ab8b430ade002c0e44bf78182029a5fac01703692fce1e283be97e3012c04a4bef809a06ea5f6c5630b9529b605b80ab016a29b25f5c1e517d309ac5f3c2a3170b2e140334be5819e029a5f1c50903752f8601980b503ca019a5efc42509212f7605782e9007202025edc3cd02bd2f665c2806897af00fc04a4305895a0c125eac4c9084a131a5e9c4cf088212fa5d6c07d175a05c25e8c0b100720bac0404ba9893a2ea25e7c03100cd10ae216842a889311242268504885f10bc28243cf879e142c29b4bcd87a214da5e5cb4703912f2631b86030751)) (q (ReplayFast.packedGroup 6 0x82266fc3dd0a711cb612d872c96230f1409b8cdf03ee2c446a0c01f014d34fe2808b049a7b0edc2824d3b90c634e612b88d69a6f0ca426f462785e2189c21a4d35904a095c4494d3384ae1c8a66fc3c719bd34c61ce83a1128d18ce20b84bd08f5178612b8824841318bc31986230bc2331c10482f08e37095c38d4d2f86720d7a696c04901292c7e2588b1e9a5709bc16d4c77878214da310c5270c9a18842f88c7706b934a625884e09a4f1394692c333014d311e3188663188d348e1418b069a43148c2294d1f918a11b43cc4d1d84ea0b6a3a4c39d0e9125261ce89489a3704ec12a4d1987c20ea24a0c3dd1281345e2878bfe84ef180413b4d1592da11ac3e24d1384720912688c32b014d341e46d8d07117d1a1646488df0d0a22fa681c46d0f2131c667f83d90c0e199429c41a18342064c21c4c07911a340c44945118a22301c6384d0f8a1e0e846008cfe9a1b0a4c63a4d0b84fe31d2684c26f086d340e68188989a0f22cc27488de8d0b1a1467f4d058a2e12dc29c4d03912a13a44474d01845a029a67fc33d18e533f60148241069e14122ffc33d17f217fc1ae4cfb92f60f644b54cf988da1bfa67bc01b03751a1620a86850c0933d661f85268907105c25e848299e713d429b4cf18aa62d1223fc47f096a18c4331853a99df06cc21d4ced8ed603d449e4cad87420e6c6564ceb8bee1bb2674c0df021119b612c866c99cf0e841cd88a48cbb02dc32e4beb86222faa5d6c0ad1759339605b8cbe8b9f02dc2e74c15817a3052671c0b302e12e1605b8b8497a70c645e94cb7861e195a657c4a1196d32a601b8ca889d312d42744c8582d23212360c1790d812e960588ba49697036c5a54b77894a2dda5e0c0b11781192605d86488c8f00b432342cd86120b32621c035195d30ce1e38c428c7702ac31d427985ba0b6c13c8c3299c3111c2a04cdf826e0eec66ec50304a9336e0fb802705b5336618f83fc99af06142064cd598022b82669c023002e06ea668c2d91751301e6038526999f107c24e8438999b02d42a04ccb84ce0a92664cbb102512f9e24684c48a832f9c2a04cc785063102662c25904b61fd2661c0d1019a103a660c05d017e029a65fc3fb06492f5e05f8bd68373064c0dc4cbd868a0eea214c42900510b3613482e5059932ee0cc81f699730ed41f64cb783e608322a1c07301b6059c2a14cb599661aec1cf86b899670e841ce86c89917111c6454aeb8952142457543cb867a0f2a658c5530a7131361da813a8b5307a42d48c4c86070f141814caf829202b403f4cad98721b4a655c06300c2148c22c4ca9840a0202653c5130a4d32962aa8066994709643374ca1831a06fa2a4c21b0a91327e20e8438993b13fc27c839688b7096433b445788b613e422b4c8d8a463232624c50f0a7128ae0108c9a944709ac1664a2182ce312250ec3c30a6d286e50d8a23143205045104a1b943628740a28a2a9437052409f8a1a9937129424d82da97cf00440038be69933128c21b45c5806601a4144c2890b8a155a5f6cbed00fd28a60ee8a28992f018c02e82c4992b147c6464b7196e208a2569c06300be0fbc64b83ec951b14841f7452b8496325402f80630726018456b8ad3151a2b0c1bd852b0a3e1b3435881c50d01325e1a58396992b31441f746f38de61852649c53d0cb319643324c91878e04dc0ac4a9b83ba079454d4c8f878e14da513ca2703ba29ea558c1d903aa2ac2646c06300c22e0620e8458963712b458d45cf8ab6173c5c045418a820722645c21f03911976190865d0bcd322617e8c8784de0b620cdc19b039532161d3813099070ed457f4c8181d20e1c08944898a0a09ee244827b05b531fe318860498fb017c02e8185024931e615982c289d30f6463c84eb09d231ee23d8b410a7131e61ec8c1118e531de2758359086931d620e84368c4f17843134c7387b20ea2638c4b3082e11ea637c4ad0126083a636c28d053200a25c9c017172531ae2db824497972f2c0334c69864e1042633c3d30605319626184e098c714d41074b8f8a462e3a630c3c90cd1317e53c81411499317616583a898b714d40ad4be986222fa2123c2470cc131662fb865315c9315e1ec83aa98ab00b40348b630c75314e31b866098a314842954c4f8096025a626c075042a15ca625c0d1066d312606d8b52954b2a9c56f83f915492a9e1fa83fb154d311e28b853a85f70bec29b4c45867a0eaa61cc05f1871310e1a58c329883105421a4bd997b20a8261dcb51075530e603183929857033c0608a5c970b0c2c5c282a6984f0e9c1664c2588a207322bbcb75064503ee1ad80690aee03ea5a9c05716a52d2e0b3812d1696043a100c18b040207a2611c22d095a02341074c1b842a062c0fd81ea98330c6422082a2982b134c1154c1381ca044a608c6070cca181431884b508f6303e273853897fb0f4c049815e961f2c3c597cb2f0f3a11ac4644b2f88de11a43ca4b0f91b629ae3cd846d118d1bde17283fc8de7252c29c452f849614ba377c18507922e32376c33b07360d7a367c33b0d9d1ba61cd83dd0dc32d141ff86d78c361992367c39b168a0d7c2f986608d830f3420646b7879214da348c3c906d503b60768c1a8c5712d429d40ed8c5603b4319869117fa1bba348c0ed0c6618ac37b807700ea3042076c0ed0dc20f3437686d700e6) (q (ReplayFast.packedGroup 6 0x20a4431881710d6219c401831f07b6197c33285db0c360ff4200839b02da20dc0ad834b00f20efc16482ee87b712d428d853887973664009827907aa361c14283cb04ae0f6c1d0841b0a2215ec28a85270c96194c4a5861b1b420ff418f88188af71fe46ca88048a23200443485150a4e192c273c94b1655106e47c88611026106618f8b0c87b7209c23787768797004c6c88285878e0c1a140c2db077d09e609b83c704f20ef20a8c3d5186503ce1ea8da08027366400980f3111a22a445988b502a222c413bc46f0f2105461d0887102a222b46ba827f05320a34572864d0c9617c44a5835d168a0ce4627889a82a3119c3c840f3802603cc46b8d87110e0b2c45f8d99112e1aa428488df1a0e0f6467f84a3079635ac302812b11a2177c6ba82dd0a6e09fc0a885ff05da0fb4553423d912a11bc3c6423b87aa0ff2079cd87002636641ed841908360e84079823b059636f446e831f04ee229c28888d3055e10742638d2084770e8419e8889110a0f6425a8c4908c6197c33288810be2180430d841d06be302c6df83ff01e214d40958d8881e70e8419e813d0946139c1658d650d5a1aac3578877079614540958dbf0bfe180c13f8285050217cc079835f047a08ec2bd80f889cf0e8434c886d11120f2c1ec812b18b236fc5af860704fe19946ba8d5f1101106e6cc88790d36226416583d9180e0f2c0958d551859106644986a71106236445783a10832235418f83fd0cb6185220cc3a109460f2c6b2812b1b7e180c30085f30c2e1bdc5af43db9b32223c19e88bb10fe0b2c46083db1b6622f420c83ed1176311c41188b8883322ec0958daf0c0a181c318866509cd0f6e45d87eb0d3e21fc25182dd079604ac6d786050bbe18c431988b91aea327c13f829916ce0bb4178831d0406139412e8acc8797128c5828d3f047e090463641958a461782079cd3f086e04ac2098b1515d1004e6c380131aba366412b882910a2205c079886a82170abc16240f390c60b2c3498d9f07b233fc2518d6b0c0a217c2ef8c7504fe0bb418e8d70802736640098d5704ae207442087fd047214541d085270c96252c326884701e60cec4168339108e042c41f82af0a460fb41c8410b897a14ea079c5f10c860d7420b827f107e35d431588428027361c09e81950216095c1d0833d1b860f2c1658d0f0d2a201411c851517fe149c32685f10c860d741af841908361a5c301828501e6004c31083a90b120f6c09643cb84ae0e8447c886517fe149c30c864d0b7e0f2a310c257067a300457488648b7f0e841ec86f71a1d120e1578d208383079c310410b867a358c12b880d10a60b2c28787ff0472120c425841d1976180c30385bf17fe19941ce882f055e148c22c8d21038212c41248c4902160f541c94cbb85962ba41d4812b07aa0f8441788239b720abc2918459072232ec66e468b8946327a2f0c2af08b106566e38dbb1b3217841658d730a1e0f642748d6b04ae209c411868b094635d464f8299051a36ac6c181949b8f366412b88069b7736646dd4dc58bbe17d26e1c33d0742095c3fc8819102608e428a8d0f07b22ffc29386610c9a14e423b8642961b2c342934c1d983a0bb26e0c2cb19fd36fe62b8bf911120b2c46c4c018742143c6004b059b722c1421c4dbd8596343a600cc0118af0cf462b4d6f9ade225a6ddc257103d36e628084231af536de5a28b2b11d1313e2518509193e32342918afb1b5522be46c83d9115d2c9e1e88105164e313c0ae486f8a2a144c4374db59b6a22d41eb88a69b6b0f741ec889a9b6722a444e887f1176230445e8d8f8596363a6d8cd7b02b2057400c817b012d36be454887f15d222ea6d6c46f08ce233a683c8d71166221c1658d069b57369c01481331af536a64228b61106d369e11f8241005136960ba815f017e04926cac4b5063e36526d1c4a9086d368625a8c489b3f0b2c274825710cd367616584e89b37095c428427787ae09dc5704d99852a36126cbc3dd073e365632c8c489b270d0c1b54d8587a236126b3c1051acd34fe21b8d3f0879364612b884f08de1df2183c4a3060d34362548d0c9b1f0cfc1f08c11075136361f08538875f04ac1d74d19867e3462273c4b508f6139c29d4d8b81e236260b6815896230f741fe4279878e2c4413c4d878a1212a457748f98a1e145447c4d85820a0dca4a0c3d91281360e095853d16a230b26c0c1ad03561e1a6bfc2590ecd35f61f083d9129935ee0fb82549af312941e74cc5998a1cd2699c2591a6535de23687729aeb128c63a4c47897a311c3194d7384ae20aa6b8cb1309c935be12b882899ab0e7c66a4d6d88da1e326b5c6331682357a38dc2590e3535a625384de90ab095c42a4d6782ee057a2a3c415101a1ffc14182390a8e0d5c2f783609acb143c67f83d90742181c30086650c2e2c7e29c8b1f07f9358e12b884c9ac3210412b88ae8a2f095c4314483897a145c2418d438cbe14ea241c417067a1804316864317f2350c2414d5f897a145c29c4d5d84ae21126adc25710b5356611c8c378c8630da6abc257107520f612b883c9aab181c3328b349aa7095c4354d5184ae211a6a7c46d0f8d353659c80a69a9722dc6a4c46d0f25351e236879e9a87079c6a14d45908a33fc4284d438256188611b82548b3b0cbc2074357850610541218621198e0d5c2ce42098506) (ReplayFast.packedGroup 6 0x12061f485030b7e13bc2148415046e340c236848108d20f44082817702b204ac409448187a221bc24088a689df0fa428185bf085213dc11b852f105e21bc20a861908d2187c1e9880d09dd187e4378415105a0cf461b44ef90de218444a88a302560cf40bb815909de03c46754619882a223444d8469067622c4277880d0bee198a16fc39f05be20e2214c429164607fa214c1ff07a210541f482370a0614bc2df8619100620dc422851d067e18dc30184291b51186629783e9046e10540ff85030b7e095c1e88875114a14744598481867e18dc3018b61085304ac0828b5a87d3186424083e90a5e366a213c5230a0a109c214461989020fa423682570ef9154e26b8822890312041f48d4889030fa429788be87d3120440d8783073e0e841f4825710662c8c41243e989021e0c1d0881b0aa61864236825705be2c8c3bb42df87b20e7c1d2851707d23614082829104fe2c9c145880905be04ac165861f048629fa30cc4810f060e7c40d861904ae2c8c41c478390361204423825708da1e0a423c81b0aa6120420a846d10c6095c5918777067a211a431c41508da095c3bc833f108f20f43b9481b8902206c1cf83a1108e22845918892908f154c42383d90902206c1d0852f10c62c8c6b64863873e0e944178d8507d20f440bb810505220a2c14b815f10f60b7c58482cb154a2b72423c48110361864591839f114d206e00984811a3e154c240881b07a20414591817702b204ac423846908da204e287881310c3106c451484787a205dc082815902562c8c42348139af21e2c409878e908f106c453482d9116204c43c481b8aa6120430c87fd87b210022a9c4810aa61ff426b863286af149c32685f105060d5c1b147fd89ae340a2a9c4810aa6208c681863388da095c3bd45538902186431985531ac2206c20a8257103a1ff4416864f867620f22a9cdb51036143c2a9864e8c67120430c813704aa18cc42382570a2d211e2df833904ae211c4198b451a2e1982423c415107a35da319c13703ce14bc319882f873e339c4454633878e143c31985270c9a192c316894b17f62cd416483d50779206e1cf83a1122d145e1cf83a1103512060ff8b23108e07fc297882f090204ac28b86af114912061ec825503ce36dc32f86610c5a120412b8863100620dc20a8849867e1ba2240c8d710ea1054240886d0596218446d482f8a5e212228bc82f074a0cfc28b48619af2221a424cd5311bd211e29788470412135e09b84d71af5211e0ff852f10460826104884490470d142df441b873e106a30fcc410596187c2a583ac900b09fc6c246198c3207fa3c4c847067a1a163fb883d1009186623684a58f3e095c3c441ff90c214bc424852f104607fc43587f510c61054252850309ee200c3428845067a1ba430186611a8a18641658867101a205a342c52f10d604dc1e38c35077e0f5416486931656029c32f8b3902f6176c40b815b050601e417844a58a5e21ac2528845067a0f6434246e98472146c31b4685900608e428d8c53165512962978137078e35ec25284d7826e009c1e3834b077e350459c82da894b21ac26b883701e2362437441ff9046129427b82370a0614bc43b82570a5e235c43a84150a3607fc459833d07b218dc30186610752186416588db101a221a0ffc52f11ae105409b83c7077e0b2434281ff110d1a163548d4c894b208c297887d1a7214bc43b82570a5e004c43a88b3094a04ac43844a587b2105412a81e70d0a21b429f82cb11b612c444384a51a6d21f643b8257026e09546bd83c710fa36c407886cf114a336c5cc487d826e2ce46a0487784ae237a438c3d918ae2d44595486d896a0f6c5a0847c90d3095c44f48219042095c44848618a5e004c42ec85b04ae2322313cb5d0641082612b88b283ff0a0c104848103fe189a2d4c2150b51213622f846d0f9521264288257117d20fe12b888e907b14546ac482f84ae20da28bc82f082a145a417c2571b52200c3558602904714bc6b7481385963352406c4a515dd1bde4248257116d1bce42682571175189e10186268d5f146419f83e1187614f2169c2cb1a3102461e3813705a6024234ac3d10d291aae11c851d0c6d1a7e09581588d3320f4455469790ba095c46546958a5213ec61446639136223443e865b8736348a327cb451656239a319c8a1112617863748d8b0d9d14fe2f08b410a7d18c6607847c8c43181c3328b448c330f6425a853e8c2b1bcc1ff45e1882a11f2048cda7020602440ae45bf87de30d22bdc11902360562148c2911b09153663f847a8a23018c053427985960bb2079c0510369004e009827901e62c641f744d790d61b3c41b441b8a26300a1e5c6170cbe0f2a009c52f002510665948b5e879714641ee8b1e850b31b421b423d98d6197a079c0131b0e0a141e580f311b622fc443831f11ae1fd446f8279096a0f5443a83db0cc6153426b82250f3903ce0798d990026361c14283cb04f20f5411e83a108361064288888910ee0c7c28a8b0c8a23143c2a98da08833220c47c841888372374200c50f19e903ce00981371b32361c1e583c7111e03cc1ce889d02ee0d2c0ac815b077e040c5848d1d05b6025c14680bf057d03ce07986610c9e0f2c572887281e7004c14283cb117a22ec13c80f311810f2e6c38d9900260a1409b83c704f20f541e58d9b04ae)))) (q (q (ReplayFast.packedGroup 6 0x5400f82c3052a1bac0dd81ab155a0dec55744db8cce1a1c0b786bb00c6018402e82c50d660714378845707de0afc26d87fa8ccf13ec052806300ba154419b82c48b7b018c030805f00ba005400f82c3052a1bac0dd81ab14522a0226ec29519310afe37d83dd0da5092635883dd0d6905be290816f04921aa429084fd09f600845db8c3907da095c3498259057e19da124c16f0a4613f427d8021049213745db8c3907da095c3478259057e19ca26ec16f0a4609245db8c3907da215c14a845f09fa13ec010825704b21a3433882bf826e154c12a81f305b509263518c3907da215c14a845f0d4105be29086bb18720f540b786a90d5a0afc34d416f98720f5429186bb02de092437a86bf057f0e842004249849230e41ea850d00c6017c02e812501e213741d08c310a4e0ff4326831d0be20d8c13f82be89bb119c33f4249987205b41ea850d033a05dc336419d87422c2a0b7cc3907da1aec0b7852100be0174092817708b505be29086b30472148c37886fb18720f541ba850d09f213c400e801501e2042409e8177078e1a1c0e286e509ba05bc12485bd033a16dc33382451a0a06940d586f910561baa26ec06100ba28b41fd8a3909ba0ca429b84a30c3d137637886fb00c2017437c84c9096e28fa0b7c6f102de018c030805d058a2a6c23284dd0df11b96030805f00ba2a1c51d8aa102df02cc0b1816f0b2615642bf8069000a043a36fc3d9187d1aee34186bb0a5e1b9236ec37715091aee35d86f28d93129c11784e08d771b7c236886f0dba1aec3738c8d083a326465986c904fe1b8e59986a50c991b7e37186df08de1b9236fc6df0dc6325423586dc90f3128461046df8dc6119436f487784fe0c74160486f88de11b437186dd10db128c434c29518e921961ba8cb50d860e6c37245cf8616173a431c219182920be24d882e860b024c1824553878e154a430c0af195120e6255883890af0f0c60b480b82c6202a320c067000e0722007c5cf0b021904007800517b1010e0218b3090a718cc009484f8996137a425c3d91655211e27d84fd01dd21166d3802901fa04cc1a78110812f02fc04b442188420a3c21b484182fe2f6a41dc33d06c120e621181b1087120ce1e983069063041457c482f8986124a3c4c41f087220743c4482d89463192415c4a30871209601c8ba4847b08e411e482380462fd2410c1d915a114ee2878b330c96252c694853a903b014421b481b84de00a2409c7ad038a24a2405c0d7021d0a061be8a20822304440774135878e0d4c09a82809003058c5a947738ee628cc5588aaa8fff03a42824789883e125c5b384388ee71e243b947fb8ff62adc0f28a3c8ff7076c0ee8a428ff3143c658478983be074c51b47838dce1b6c1eb86d48ef31b141cd86d48eef024c6334773956a2ac452044538a1e114a0bac175014d1bde33a8ab503ba2902182c3d306091bce34184670dbd1a5e28486328d0b02240ad467583b6079451b423d847a14ea327c4a10cc6193c28484a115dd198e2848c8e8c9f07cc20f84a1092e342416c4637894218ce1e685368c630224116820e8c3f0054010805d00c60a7416145e188d2178230cc46d0f65178623687848b7f0aac1624553826e0efa2a3c41508f5145e0bc89bc89ef05fc1e689bc80f303c403c44ef82fe135e1e6841089032c242084479802605fc1e68c6888a7146428d88e88853095c3c243e98a320f8419f8c3b0a710b7e0bc841083ff0cf419f891e812331fc5744013812207fc00986f683ff004c04881ff10ae095c46241ff85be2c8c0098429046e07fc048869708f20fa434c882107b20cf42294479802607fc04883e9002602440ff869705be30cc23bc3d508010b7e214850306ae024400984290a0616fc0ff869712820b7c34c82371042120419d84538a1e149c687864d0c9618b4321894b08f211dc318442988522c8c00984290aa607fc0488453073e12064348830885310a426b81ff0122004c34b83e90ffa1a62214c091002610a40ff82df08a71a5c4a084008853004c04881ff05be04dc1e386970a1e10a412b8cf1106110a644885e1113d0fa61d0882085bf34c41cf891880f301e40af41ff80260244297885c81230b7c37983e90a060d5c21481ff05be0fa427b809104ae207c3ff883b0a2a0cf42a3880d08d2213a048c42904ae0f1c1f48503026e0efc16484fd186a2b4c1ea81ff082a0b7c28087ff10a6145463d8d6b012212c44258d1d08a510a60ff8d4905bf0fa428182df06af0f4461442df85be07fc1ab83a11a690d5e0ff82df11f20d5c2148257108221941ec8cf488530fa416f81ff06ae140c61a83d511f2095c67a886486af0b7c0ff80131a3d0b7e16f8b23090210a41ab83a104ae11b43bb43578902145c214841507d213dc11b825709de35dc20a850f08da20f42348777067a20744218357101a202a240c2df164610a4240851708520fa411b84151a8e143c23687910f1a0cf432186748a2f04dc1e383e90a060efc16f8c3309fa2b4c0bb809102b2056c16d8d1d020609bc1cb8b09022e0afa240c3a11ad90b7e21483e9046e140c2df84810a2e095c31982df082a1864287846908da187c40087fb1af20cfc3fc86370596180c570461f907a0cfc3bc461990720cfc3424517890210a420a82570a2e11b43b987790c9e1dda277c7891055) (q (ReplayFast.packedGroup 6 0xabc0ba43958c3e0e52337c4f1055e13d41cb85310de62eba30fc67f08c211b423580f10a0e14c430f86c309ca19bc46886f101ea1d9c375c533170d19be2798cab0cdd1b0e28485070df21ae4337c6bd0215187e33f846d08d603c429985090a0e187c37c8b0f01ea2e243b5461f8a12142c19983290c3e029a1cac67f01e214cc28484f10a0e13d433788c90dd603d43b0839502eb0e5c5d7851702ea057a28bc0c5017e0b121cac5070a1214cc27884f5055e1ae44c1851712ee1b0c1ca81cf11e207144f989f113f20ad408d83f707ea2a7a361c5070a121bac1c585331b4a029a337c67f074211bc361806308ce1424283850b055e19bc376c6e5014d1b0e27a84f1072e14243618baf06660cc44ba46c380be0b1435ec06f014d19fe28485070a1614c433f86c3126a1af4233846f0dda1bd449946c38a0e142c298846108da11ac49c86c30df624f233fc5090a0e142c298867f0f5e1ed4234845f0f661ec437dc2af0deb029c379c33309ca032416246ed8a12142c15789308dcf1424285891908da1eaa372c5330662060c20842678076099a371c4250925037e06f8c4c8dc3142c5e64677816a079426a86768dbb015405a821501451b6e0c88bee8db3142c50e409787b2312201fc03f012d1b5608c86688da30cfc62e447d896a11f2366cd3d04a91b1e212882e81c7037c07183ba8d8b130c5ef428986323382134c03304d20ba414486bf8156019a35cc6bb0d721f5c3f0845d0fb906a63eb879d035a1e1a0d3c1a70352232235dc6bb0d7e1f5423187d08d7f117c23487da8d77119c236846f13011ae635c898b08ca260a35cc46108d6265234ec0310d391ad60f2806c8d6700c403446b1805a01f2356c0db021d1aa6236870e8d470ed464346a1874a04ea34ec1df00cd1a6e2228540854709ac18882a28d1f00b4034468d98c20f24344c12506da19e607481128cef08541154673895610da338c0bb174506660cc81ca8cdf25cc49883a1130519b613a82b28ccf1744151800d801a00440df45ef85aa2fca2a7cb070a9e329a2e6c5cd101214bc40b877508ce11b42378811101e20546ba827f052a201c29488188b9b1dd4297881708ce11b42378811101e20541578523083a35d43458299167e11622decc530a79154622882c28a87014440d42f785ee3022295c39b0c7237145834529873a1b8a28fc2171999136e1218360848f146c1238b2a8923015459e445b86160dec5d9440381960ffe02e80a686ff0c4413582a086bb03640b0812e86830ba45df42bf87ee0594671428781ca313207dc02f01f5099e133835b050d09261e18cbc838f02d4033418f852a12ac63a416f8ab601a2086c42510f103de35d80f702de071c599864b12962d14086869d00be01740c741c782de1aec086805f00ba0e7c34e818f824a09640bb866e82df1aec07b810d00be01740b7818f07ba0e6c29586c3024a2be40b686d900c601745a286650c362bdc18e82c4831f014c0c7416f81ee0434029816f031f14a4369416f8d76017c02e83dd024a05b437040f7821a014c02f805d024a05b40b786d50d76018c02e839f194e193432985f10c360ffc26d8af901ee1b12086c10d0d5a19e408686d501e2014c35d87790d8a1bb42fb86530daa329c0b7c5290df5043607886bb02de04341ee852b10ca0f7420086cf0d8504360b786bb01e20fbc029869d0d72063c08681c70a520afa0e3c3a10a1e149c32686710be234ba086c6bb07de14ac656810d0da5063e35d83ef09b61b1c295833d195a1b4c1af850f187a17ba0b7c16f0cce1a720b7c16f09b6063c0e3852b08b5071e1ae86ba831f14ac12486ba82df1aec1f7818f0a5605bc0e3824986ba1aa20e3c52b068a1aec1ae825906ae19da0b7c34502dd063e1a283ef0d760f740b7c6710d3903de58388770805035e06b834107010296164849080a71a34336816f07de19cc2de86bb0492143405281c70a4e192c4a5851f0a4e194c30d864b0bf2193430085f100a61b5436286db0d121bb419d819d15c22d841fe80f7107a0e041bf80bb02c609ac188812b0b9a063c0e18542838f1a3c35a410d80ba29140308acb15ae100412e88210d1102961f784fb014a018c030805f00ba014c010801d002a15445658a8f148a2b6c1ab82d9012a04ec56f8a75153201dc1358311005a02ac0b380690aaa17242be86350546071c086468d8b7a05bc12486bb073e13ec65a8357194519b62de86bb049205bc346839f0cd919e608286788d27123416d468d82de0fbc33985bd04921a34347c50d19e91736030805d147a2a54034813f0b991a3627d868c8cf3096433c467387aa16f435d816f09f6136c33983dd0d1b096461a86788ce705bc2de84db07aa13ec338cc35194519b665a8af90ccf041465145bd8d7605bc34e86ad07ba09241aec39f080109260b786bb04921aa434e852b07ba1ab2124c16f049214bc36986c306761aec43286fb057e018c02e851f0cbe19942f8861b06ba21dc1fe451f8a1a14f226dc6bb0f060f741ec86c6849305bc35d806300c2017c26d852b0a3e2a34124866707ba16f437a8689038a1b74543466789e213ec36a86cd07b21b1c1e183b910ae14dc14a8a2b0d96117436845bd80c601841ee837d06f21bd434481c5158d116e082845a89b705bc34385bd0da6136c031806100ba) (ReplayFast.packedGroup 6 0x2a410f8a4f01ca292407481f701aa221437d8a60876308ac531821f149e111c444422b81ca03a407389bb076208ac40385048457223426484cd01ca039c1d885d714b621bc00e80a7015229240fb80d504aa2c4c529822b0b5a16146428a61071a162a446c9bb01ca039c07483b10bae296c21f8449111229622ebc48d04a90ec607480e701ca00944dd84cb098e10fc2248a591112296c2eb82e119360ec429b488990de007405380a9043e293c0728a4903ee0c4433381611496048c2a08a18910b0164039887e90df087c4378a4e90ff05a40518589190921be0ed81dd14a61ffe4318a188baf0b8416d83c50775122e00e82d18152029a118c025003a0c3c16d8d1114b907de0fb821f8046072a10dcc8514b507de00e8023149e087c10b821b14c6294c52882d103ee08c426342d1949e086c5288251004a007400b8da7043e298c01189bb09160b44530858b069e33f41c680ee8b1721fc1a983f085a3293c10d8a51043e298c2468a5b08ea0944524821714a6218c50c801d1546292c05080d5074e32142c3858b0ab2175c16880090d011ace50c83f5016e1ffc359806d149a077431e8a4e8fff0c3405b855f0bda0c9426684cf0992298a3bccb7509c50e660b283988cab0c3c18c8a5d0c8a29622d9c1d9038d15c621f84c882db018c0b680a6816f02dc05d85708b3315fc2c98172817302e405a85719496048c50c444f8b02156c036444b8c6a001c652437d816e124210ec0cd175d062e2288a590152062c50c80cb018e218c52e8a4b14a6135410a81fb03c208a42d985ed10de297a0c5c18b034a114452c843f015200c40f1806717d215542ab855d14b6169410e85990b62294c10a81fb183606bc11484750ef213541378a5d05ea0b6a10ec0d114ba0874185830f14b21144531421d819a292c0688a5d015200c421f80751376221452c8b850b420dd42ad85950caa027410e8a630896113c3ff8a4706fa29842b883ee8fff044c07387fe8cab015432a8635148e05846098a48910b033452580d114ba00c42d0843f0aaa157c5a685ed110a293c2288a63099e339452f48858316086c0ea81c88caf034452e89bb06120c2c186830f14b629645308a630716195c3364883968e019a440c25d14a907a610a81e882db088418e816d00de034a1ccc30d07310f7e57383df061e29721efc21907e62b9c52e84d3064a0f7c25f487f891a1bee37d83f090c7017406480a68bd72e0c52942f98136027c61580cd06160c24186830f14a6296452d8a6114c60be433645c3968e01b22d1c0310b4302dc03344e3817a135419244c180ea3282091c12314a9121605e821f03b20a22191c2f51a5506fe10b8059037e15cc2d08187031a18440fc8a51097e094423a824d1af5060e04f8a5d0b56296403183230306029a191c27509a22bfc17082e308ea0c8c5d583df8c2217aa0c1ca5d0b562964258822109c6134410b83df149205840b381691496291c530838b0cda046c0c1852d14be2be448e87e087bf110c04f83b514c2094452885490b4617b42e1832507be1302005c00300162f2a17cc43f00c61144527821703b62f940538a5d018e286424282f914b5121603b83090ad50be606382f9058d0bee0368a1885f309b44dd82f905f6121416d42fb85f226ec17d46578226320407384488b5716ac43181db03c2293c30ecb3b149916ae10c830b0b5e16ac2d98b570c3a17b460c8bd30cae0994135847505c60b6c52d487d900e132a13dc30b0632297453180a704f60cb45ea487b899e134452e864514a507a60fd81e886030f4c18048778a122e42437c30b197d2196028829c909b02ac62a482f808e042230fc04b0a12142c30f4821809e042230fc26f0c3d206e1d087c8903302dc1928b7500d120561ce87b8900f140424582548f07289c40381db1449075e0eb8783102a075c3c18a3083af07840f181d7146920560ed8a2e85f30be41d88c8690230ad421b435f86760e741af480f852a364a404c3c914e11536165854d0751201e0ee81e514f51fee62f8a768fa3299c548814514f11e0e0ee81e503c62aa23bcca4d0866295a37dc3ef07820efa37cc14102e11bd62568aee8de700940f982411752095409c82d88de312ac14d8cee8ddb07cc65786eb8422030c04a46e78a122cda369c2530a091b2e5b1863a8d0f225c14188868d0702dc05a8a048d0302cc034467f831219be10b81c88c3f0bf414e44f585860b1428b82ff17e10e56058837f05ce2fb21adc5090a0e232407a876085bf02dc5b7417989e213d402f8063072d05d6283850b02ea0d6c33f817882eb141c0ba82df072a1a043de83a10dda1eda1cac0f10a12141c2988395114a254436980f508d61d344ab861f0dd6139230fc3330a0e1b4c05343958a66142429883a108de11b44a3894f0d962e2c55189bc85bf141c28581798dce247a0bac67f072a187c1d081750cfe1424283817901ea2c3c3ca866f08be1e5a0bcc5090e1611a422f870f0cde1c320bac53302f20b7c28486830f9205d4426417981e213c427a8179072e017c284850702ea1ae4197884d0f9105e629985090d0e05e4206838b05720492343c7c9055e213230fc3950cfe03c428485070f3a03d4388861f0d72141c34385310dd6349a361c33309c9187e283867f0f3a03d4388868702eb03c429984f109ea))) (q (ReplayFast.packedGroup 6 0x6362538c1e83170d34158839683070abc5c0416f87921042076c86710a20c7c40b40e9859630441d640d38596307436840b9893a07d46368bb8813712840f9849681330b545de406b893e12b40094059895a1dda008c0bb1789002e008800b148e0354590401184be2952005c00b0022293c0e78523013100460358011019a292c005809b14b20e2c530816501a229741868a5f07f6035450c8cc300b202a402a80b9055e1f2c47680ed038618d205cc06b0022034452e800b0136296452f838b14c2035421f86b2813701642e4806b0022034452e800b06ea0c2c22282a6813301642e4806b0022002c1ba89bb039e10fc0cd838714b2195c153405980d6035450c8059149e155404c861c80b3155406a8a1903ba01ac05480e88023002c0088a590716298452f80d51432294c04d8a4f00b2164c2f380b914ba0c341fa84e28173002c0088a590716298452f806b0152033c525816507ee05ca008ca530136293c10b80d5143207640058375017215542e48b4d088a072400882a48173035450c8a530172026e00589bb013629641c3838f0335026e529806b0152035450c809b0aaa1a7430e409b8016294c1ba806b0152035450c85c914aa046c59d80d306fe293452d869d013610fc1538ccb0632295c531832303161234528400b8016044a05cca4f03b202e4036413180661682035c13102de027c035416f96fe293c22280d5143205bc0ec821701721502035cbaf0306297414f816f16fe293c10b80d51432076405c8a4700d610fc2a0831714c22c8420480a707de3274655406b82de2dfc527821701aa28640ec80b900aa06345318447063203b4035418d948e060c52e816f16fe293c10b80d51432076405c8221088a151452d8b21031a03bc528418d97ca2f9c246802116ee0b6a0c1c16f16fe293c10b80d51432076405c830b0d3502de10a80b682df2204529416d83aa062401885a1035e166c2ae41318a222962091c031110503be2e1854881d30bec06ac06f07fd02de0fd822881470c2c5bc409b8aaa169431e8a4d039a07440c381e914a1026601880a90d02019c52581df019a294a02cc1d901722db2006c41f0875002e012800b14b20264524800d062e0c441858a6114b629741da82d9064e32e2006c059001a292a02cc00b14b2087c527801d1546294c02c81231432111428f4059843e293c00e800d1496048c5518a1903b2294a006c00d14c6026c24580a300b2291c0fb80d51001003624580a30016296402c8a47003a00345298b8314ba02dc525800f0ffd02de00e800d1546294a006c00b14b2087c52784470916028c02c8a4703ee00740ed800d02c6292c0918be51432121452e40a38016296402c8a4706f6297a04dc0991492009403a807714a2296c246813905c100362e8800d055102660058a5900b2291c0fb80731102294c05c809914c20c5c14040999102007404c821f00b204ac423800b14b2026c1888a5b04f6116204dc88114a6007405c8059148e059c039812b00ae07dc06a8025002e15b42c28da7026203bc1d2834f07e102660958025002e007404d8059148e26ec09588470132298c52980b714c202e40b381f700e6015c051856d0b0a0354265848d043502de00e8025002e008c265887d1b4e33f42c5825481470264531812b001629640128017003a0c4452d84cb091a026e6d3825481330074168800b14b20c6410f8a4f00b2291c0b3807300ae07dc2b98b431102294c0ed80a31916112c50c400b82da2864074843f00b2291c0fb801d043e293c005809902c6059c5258a4904a22a8c5288a53031a07642e181c88017087c527816d143207740fb80e9087e026c0b68a190016294c3228a5d016e13045288251149201cc2b5400b82da286404d80e9087e07dc05c81d9001615aa04dc09b143205b600e86bc8137026c01181cb0455026e0b6809b00d905b606a809f00b2291c2aa857d021e0dd4032816d05f204920b6c01d014d03a602c8a4701aa0094159837501d2297415c8a1902da027c04d810f169206fa0b6c0e914ba00742f580e914ba0ae450c8059148e02e40b781630306292a074c059148e00740b680e902c6059c5258a491546294c1288a51143202dc35a855d0b6219da074c025056601640b68a19016e0dd452380d5021e05bc2c0855b01d201b4115c1dd149d05b60918a4b10c605b4529416f804a0acc1ba8059148e07dc06a810f02de2d4a0dfc2b516de295a074c023061e03a20c1cc2b0a2105be2c0800302dd03a66128a62814716ac2018a5c80b3007410f8a4f014e02a4437822b14c603a452d80591496033c10e8a53030600740538059149630ac1158a63043a294c269830f10de02a410f8a4f01ca292403980a3037d01661448a5901d2296c1158a63003a029c05480a300b20c6c32a823114c2294c23a838b07be0fba051c22b14c6087c2218a4e80b303945248161043e293c1158a630886087c527805901ca292403981f7003a029c05485730c22028c2c4828914b203a452d822b14c603540128131074a0b8423a887b097d0a261158a6310de007405380a9043e293c0728a4903ee111c18c82891496058433342898152048c1448a1881d308ac5318315003a029c054821f149e01640728a4900e6039c0fb80d5076229640748b0110fe2982074c22b14c60c54164801d014e) (q (ReplayFast.packedGroup 6 0x1a9a377c6ff0dbb096c3b84299853213dc00982988a3f013401442998d5a21b46ba868b04fe0a640da819103061b7428f87f70fce14a43f4451f8a3e096439285290e2d1b7612b825b0e521cdc29487268307148c0c146ad8d5a15e423686fd04b21dc2356c2570af2096c67c46798cf20832353c6a70d591b16060820e884f142c21346b1818a34b22b9c5730d62096c39946c399221efa35fc77f04ae1e5235ec79504b21c2a35ac29506991a7e34f8467126d1a766d6869c8d671bfc23787328d63095c2b946ad8fde096c009872e8d4f095c12c80130e391a9612b88268d3f1ec423187b28d3b1e5c231879a8d37119c4cb42a5804e0a9233bc2951b2614d433b46578d3612f423186570f9512f625e87cc8d3711bc2338979074224da346c4ab05091a163b28259119d0a96012801b0b8212ac152466b81a208d22f5c79b096709643874371923a11bc14dc4b30bd5005e00b829b0cd61084284843709fe13e41b843af87420e7448242a5854a0ebc21b467d8e921d0a33dc2590e1919e6696820e8a77097429d4677884210dc27f842306dd19ae21e843905360eba333c1570249106e57c841b10ad195e1d087b08cab06144de461d88da119c42a88c282df06140b746159a9e258a308c333010d17e624d84c309bd17be352865e8bd71eac1cf87ac8baf14c42724049841a0124107437185f60dc22e8cc9112c900ee1ee803a8b5b018c208441b8516041a080c12b026e106c4af401582020052287c50f07b21fe42678b0c8b571d7c12c88c68b432c3c12c859b8ebe11bc3854543926611bc3d7450584b2035a049c09307a6056a1f3c3e719ad0ae60bf82b880a70f4c029429f867e2f22030c29f0a160f4403044278686109a00ac0150a0912fe00a84be86df00541b742fb802a0bea083c015020d0a1600a82848573005415c40b9802a02e2213c015084d135e00a8542875f0054617432d802a3402182c01510890c0e00a8d10856300546d342a5802a31b210fc0151545074e00a86ee82fb00545fb415d802a05f20abc01517c904e600a8b82814f00545894087802a029a031c01515cd00a600a802880bb0054571405381260c140ae82c9075d008600a85ef02720b5424d8251043e029c19680870605007e00f82510bdd007e24f82d50132125421284c8803b04cc0ab4015803e325c031805d00a631f433e801d05860c9c20281d30cfa008400a829d04ae1b9c33d41d3820a0964335410983a626aa00fc01f00a50186606801280bf0f64158401f80c2017400a801f00be007412e82a50a12042425581b503ad0a9602f825d00c2017400a801f0376075a084c18515e614dc1e48108803b1b04152801c80bf017c02e8185024d042626b801d803a00540848c7c8b170e9416c458989561b8207bc3d719b1014e029806300be03dc56983928a9f0e742a74585873a2c1a0bdc17b0d0916060fa8254829b12840a68a968af31c6c39687ec8ae71c8412c87f28adb0a4c6d1456b85ce18ea2a2c7fb0fa2052409f8a648a8325841ec89768a3f096438a451d930e253c4af86d112150f7e28983de8a230c24173832116ba02021b9c3c906e51416571837089b30dec1bc8ace898325dc4c7898b131213a44b0436f820e0dba25fc35306a200a225ec3a10f6512ce1ce83a10f6d122e18784d30649113e23786fe809301240dd410f889e043a242c1f3172d01ce0398b6488f702d40f28b7117c1112e225871108be1c32225c46108da1d9a0abc0fd02ad0a064cc899f08ba263a03ac075042a15ba13dc28104f5111e149834c8857009400d8108850b20e4142440386861a421ffc4fd072d0fde073811287bf145428788ea8763114c28e88fc820f03fc0838028815b0584056428984620a221d6c51919bd0eae03a86dc872302d435a438f830a1a321c3c31114450e061858bb286db1144262435d81561a3a1a7c02d0d7d055609f835c812b055404a414f829e29ca1a6c49d17710cc624d86c4808701740214313816a2faa180c1b70376064c63142fb809a2cc2056c0ad0df1059e0b386ac85f307f435842e18062078c2d042b3891a2c0a153c3fd07520c741648300853f129c37042898dea004a119c3d11649035e29788d701ae0a9a0cec23309461b0a07cc3d91925035e14f82890d4e34940c6403b8676144c1d08527033a193432586530be217e430d835f160e0e0406b83fd0076058c07c80bb0af22e7a14bc107052e0dba14fc2b311ae0a7c5d088cc853f0a7c46a84650f310b4633c8bb106d90ae61e68b8c85670a7c15342b1867a2c741d580f10d3d0aa6157852306860e42153c8d508de1e62152c3c919ad0a7e197829f0d4e35c214fc29f0a6a26f214fc4a70fe205fc12d873085131fc412d80130e610a061408995097a266a140c4b5096e264a13dc999133e12cc4ce425f883e0a4c64c40918596024423d4231893e2bba006c49d001908ae1e8815e845306dc0dd84a716d5087e2158ba682f305e4053821f02b604dc1f68331082105e610f815b00c6017c10f813707e205e464e8cab09923034265400f8616003a110c16302e1087e1e383cd07d9086e26c853681f7036407d42118626309a0fdc15b008e05620fbc04d009205720f4c1f30de6193c68d40958182011c04a41c387b218520dfc497191208420d7c4a103e608420cdc4c30219) (ReplayFast.packedGroup 6 0xdba33dc41f093a321c24b466387a2359a32bc49d0d2d0f9e1e083e6830b061420746418956327a30cc72b04b609643f541bf83e606fa2ffc6cb069d05760ae804b035d17462658d6888af333c00a433189861b1c198819915fe115a2e6c95112c22624368890c8b6f0c0c16245af88d61daa2d5c7110f5201ec3c345a1921a25841658988885f2bec217459f8f5211ac489459b8f6a24d4235893c8b0b20a441b839b10a1144e28989088a872524495451d92aa25ec1cd893a85370a6c3e787bd07361ed2289c39b120d122e3ac874707361d3215ec2bd09160b0a287c34d002913ae49782831211124e414890300f61d1a023c15d008e06ba248c4c3084a120a13ec4fb09f209f2245c0cb066d1116375820c85031114140444f90ce096c3b544458b36118c23489848887055c131437d86fa12440558a6e88831104221844515a9110655d8441158910f62648492846b033411a4421960e20d21d8c0b5042e089c2d785590b3e19021cec95112c20f844c74371819e0cda1b1c4eb06c10d7e1e986e686b312ac331434192020e7c47f433b8f56222c1cf888e8673041408382f9847e07bc539825485ef01340dc428581560a12178c0bd09150a6628983b082a302ac17c413581760542007c0b3001d00960128134850b00e41a0401182ca00420aec4a10dd905461858bb4823f12743c440538cfa0e841cf8740803b013c14e401782ba056200ac29900a614240a888390956007408f869d002a005c39685850d3e145411c81770c66195c29382f10c9a119c2db85f1050a0d8c5af80f10ba10bc63ed84170e5a1454293883d0c960cec19e894b0b421f0c61983d51abe173200bc69d0a12118c23787a10f6205dc00b86330cad005e11c85150a4e19342db85f1002e0a1613f8437087a104c0d2883d06b2091200bc36316be03c464887c0802b0a541e88421002e0054014401d80a60544255841d193e0a1408f81330482095410581770039054608f81010025014e029811f02030f340318b5881ef16ac6c24053853203dc029872681ef0a6429286b90532149402980f708da047c0bb82f1082a2c3c0808371073a20f419c833b067a1eec3e18b8f078e04dc6488553022e056c17b810a8203149414c805301ee047c58782f1082a11b42ff83570ec60ce441e40f780a60a644ba811f002605dc07b8731089e2b94080864d0be21804119839d06be03c46488bfd12be0f5c28e40f792ea2c8c1b88ae5131a192c4a586df12be18646194053853211a4237811f00261f243e9817702a21ee43bb8ca70c9a194c2f886010c3603dc2a1833b160e0d7c13f80f100a61b0a07bc29110621e9407b87be82a311bc23487c916461d743ec84b50a1e05443fc405387ae014c66c87a48c330f54595415182a21efa2ffcb23023d17d625a83ac8b9b1a6c3f145ab820a13bc1c7c2bb071d166e4c6845f132d161614c87df08ce2642227c7bb08da253a1cec61912650dc61b884bd074211b449943718e5225d2178c299130e11b43ef411f8532166c34e859b01ae0dc422782990a4a2c3c2848d0d0d66047c12d85cd08de1e343c587710e2a12ac3c78c750a6e0e7413f83c10b0a1e442fa82cb0bbe17fc0a382f08b370a6412c859b0eca118c237870c8b370dc4227816f087e095c12c82990b56166c2e6846f0dfa1c5425587128b9b0a642b9871509561db22d5c4690d51047e1e48809052a0b1c08f84108b43254c23387ba86e30a642d0846f06e216ac2e6869d031e1bba2e6c7490b57168423784630cf60dc42d0846f0b5634340c788690a6a203c12c82570b9a1c6418f87168b57168412c84690db90dc614c868506e20a6429285ab06e2168423786ff0e020dc406b85a108de096c3c9878b0ee20c7c38a878f0e661e7a380c3710e9116ae6868b0e86e30a6434282590b4211a423782990b561b74385871506e11b7614c859a8b571684237825904ae1c0428a85270c9a192c2f8894b0b561b742558c750e061c5413f8b070e091b7638f862b0e4916ae2d084690e6d168614c85ab0b421b742b9818f0d391b762d585a1053215cc12c818f0ec9168614c86dd112a16ac2b98685095631d438a827f0b411b762d582990ae609643a287570e760e8428a85270c9a17c434284ab18ea1c5413f8b070e9516862a788a2889f16843cc846f0e1611bc36e844e8e2f096412b87170e3e1c2439987248f570e841ce889c8f330a642d085728e27096438187050e261c3468585288ecb1c3c23387648e5b1cb43d1476d85321db445188950d3a342c2a7476d853209643a2874b0eda1c3c294846704fe31d43b2472791de11b43d146858d3a1eac34245a18532168426387270d3a1e643d5c46308de19ea3ccc2990d3a1a16342846709651dde3dc839f0f911d8e3e6839f0f751d7623784691036150a3a4c2990e87149458747378a2a149c325894b04b21d8c315875c8b430a6429285ab08d21682399c4b51b2d16ae14c85ab08da17aa398c975073e253a397c8bd07422252396c46711e51ca623687cc8e4f20e420e84ab0396204422b4721865e018238dc3a1073e246a14cc2990667021c199818c8e2b20e4353c1cb0305195668e832305850a6614c84f700250a6614c86a7065e195429a884e8e17096412b86fc8d4f1a9c23386fb8df21bf412b86fe8df3096436e46a78532))))) (q (q (q (ReplayFast.packedGroup 6 0x16542f68321064a0b8c57f83a507c60f941ba84bb0cda2b142248ac1076e0afc174c14115250a1e0658abf061a0a1c2f385e50ab217541748ab50186032418a8a6885d3032c55f821515660ba453482f7157203ec15b8a3685ef0b341d3831a85d302fc1c88a36850f032c55f80a906420b9c53480c309c62ad2034c0cb157e2b0c186805714d202fc06180c1156a138c51b8a9d01962afc054800380aa179c2f185590022000c03442018196138c55f405781962afc561830d015201c41008a8300ae05ac31a85750bc6184c19082e305ce2af457f83a507c608761bc8ac08403032c55f8ac3061a02a41008a9d018e087451b8ab5005a0a1c3bc8066850f144451b4073946e00b402a8ab501962afc18680a905ce02c419081fd0bc62acc039831a840301c40658abf15860c34143820100210a1e0658abf015215542f1832105d62ae415b868f146d080602a806f146d07b653e815181be2af2067c1491776202a065c0d1018a032c55a8a69146e033c07dc1e5069d033e2ab85630aaa17242d280fb158a032c51b80c514d200b40678a9d01a22ad405489f102a2027404f816502c2058c5618a93150605e41288287156618c455e820105d22aac55c8553056a2aea0a8c5570ac615542c180cb146e033c54e80c514d2034455a81ed14fa05240a88ab304a22e7454941ed8aae158c07d8ac5019628dc0628a69019e2a740688ab501520bdc0f6833505c60c5a06fc13d0282037c54943178aae158c2ac8a3700aa0b0c32a8af1091a2acc03a8151062e05041da8a92866b213443081f903fa2aac195c2b3156507b613a85550b4a03ec56280cb018a29a40688ab5065619543498475156608540fe81ec85ef155c2b180cb146e031453480d1156a2af419a8abb056a1bdc55c82e917ba09a443081f903fa10c455582f715650cd656085550b9203ec562837f05460dd41bb843f1586132419a83ee8637094454940fb81f62b0218ac35d146d03ee0688ab50432032c51b8055018a29a40168071019e2a7405486810aaa03ec561831b02ca18d207dc0a901a2032c0628a69019e2a743158ab9146e00b434085f70aae158c55a831515260504142815100fa03ec55e8ab303f229f4581804d091e121c21b81b8862b155c2b185550c562ae40688ab50432032c51b8055018a29a40168071019e2a7405483150c6a058c541863105d22af4143813d02a20c62318c08103fa0c661288ab2862b0c6418a8abb157a0cac64145f78aba16c455a82190bed18ae0688ab50432032c51b8055018a29a40168071019e2a7405489f1056a2aec18c86810aaa15742e486350b6205940b0816315862a4c54185530bef2aac1028773044d154e06580cf025203942a98375071a0e14150826505f5154e06580cf199114460f28ab4898f04dc0a6447f8aa6004a181c4c708a9097e12f867b0699009646880251afd0636117818d0d92021c26580c5090900963628025094e1b240438511099500964ca86c511ea266428d85f713061aac4c9862b0cbe18b436587670606079c23f847d08260b244c98059121e0b2c4b380250d190c0e36284ab0c61016618180588d97096446846ab895610f60f9843c8bef1b2c4ca4435867e1aaa1b1c4350bee0d8a365c46b0fb91b16468825710bd1ace28c84b51b191a4612c87608cb31d8412c88c88ca30f7432c83ac8a270ed416c448b998205e21f0c90f1226341448a41a98d661fd2079c0f31055069e0d483e1034e36043fa43e18fae069c42d42719a6633120dfc33f07c22f2204cc4ab083e193c0f9800d037e02640ae405380a6122a059c513120501b6059806c81bb037413882fa81e706dc28484a30c66004c0c980f30699192e54b85010135024620a8ae9012218142ef84cf04f1028e1758af50145025e326864b0c02252c04b45a1815e01d227fc30905ca194226cc03300d20b7c0598a9e89832b4426c8a8b06ee2a2221dc49d08790c5e55d83171585108e2d084c080bb108c02e869084c3098436244238956108c0d8843a80bb13fc378805c8d8b1b1433c46c3852a1a422a6c4170a9910f620f843c854f09fc15346bf87fa1b5c68245af8b5e1c4235bc0f50f691ace41480f50e4517be2f783ac8d6322fc6738896875f2454141893e86830ebc1a046a996c60d3a34fc1030051154e24f83d319e6154a2a1c71b0a85130e00a84c309420ca4099c1f30c6103f609980fd02b11a760c98bee8aa70b542a9467d804e33da318c631010d14460f98630898710c4236c1b709c10ca626180150d0a11a42b984c30652005423684310bf2144433e40a58ba62dca04bc097014a31ca00fc2d5013613fc00f468583e614966118086898710c4261825908da117c00a84e10a4a2c3c34281b689870054270845f08d211b437f82570e1e1a7426186c9036d1a7638e822f031a1ac42424411859231ca1b0c28306c10a661ba8298802f0f3400b43998782104205dc0bb073100860098572803f008400f44e189c2005434dc32d195d1a5e16c809a8c3b142c30e46858d92130c3cb461d89421ada270c4570c3a1a1400a84e10a4a095c5874685802a1784270c4c30936029c27045e18bc21dfc23788588a23117c288467d8efe117c3c0461d88ae187435f845f0cf914ee29d82628cfb1e04288c2570f2d02c60588510814b12c4052436f8686) (ReplayFast.packedGroup 6 0x2ae41ba80cb157e02a406480bf018e00e455a8a69153a2aec1c58ac115060fec0b180cf14fa010403485650ace15fc2fd859502ce0e8c1108a9306aa04f4674406981962afc4128bd1028207f418c8a928073001455c80bf14d200e40658abf05d60dd41c085cb0baa158c05140458da62aca017ca3706ba01b453480c30ded00160028ac0801f08541268ab2800b001400184fd0a060114007839704da0ac2007c0c7153a02fc534804506ea000c0658abf07162aec08b8a7d029200d41ca8abd04de0ac2002c3750006032c55f8a3703022a741fd800f1506039c1c581291576013c2e785950bfa0e8c1aa802f02c20012017cb7b0ce1003e0658abf03022a741fd80a902c61664004c3750006059c002c24f1525000e0658abf000601a453480a5157202b400289f1061e0c2c1848ac515762af41c1838905fa1222002c06914d22b040048a3701822a740658abf07f6030c55a800509aa2062002c0ad06ea029455c806914d2030454e8009146e000c0658abf13e20014017803114fa2aac05d8abb001e2a0c1c6838501b902ee056837500d229a40608a9d0186002451b800301520e2c54186f702c6043a056c0cb00d229a4060800307e20e641f740a58012032c13f82c680d302b40528a9d043e2ad40048a3701962afc1ae884d0abe07e410281fd0bda2aac5598b4f16062b14246806906122af2056c003014a2a7410f8ab5001228dc0658abf05c60b9c1758abd157209bc2898a93040e051c32340a5801228dc0168ac10006032c55f83fb0d02155c2ad855f0ac616542f680ad1526029455c80df05c60b9c05d40df81962afc0548c4300fe0c8453e830902a102960048a37158200b4340855f0bda155c2b180cb157e0fec00182eb104a13fc62181ec813f037c53e40099582000c0658abf015202fc0638a69153a0fec0048ab905d6027c09e8149028229f454980df14e62af41d28309014a0b3204fc0bf14d2032c55f800915720bac56080c7153a0fec05488250ace15a42ca85ed0642027c338400980120adc55d4009817e29a40638a9d1582000c0658abf0152038c55c800905c60b9c55e826f190e144c1d28a930282058408f8155025e29f406d80fa823f0fec2c1858e8013032c55f830b018e2a7405f8a691582000c09a85e70bca2d5c2ea8563188629f4051800905420dec07dc1171505028e05f8a69018e2a746218a7d015201fc051813d02820e94072ca731525038e0638a9d017e29a40658abf05d604d42f38b570b8e116c1338a83022e29f205dc6a31579028e0548c4300fe0e1c0f64083817e09fc06582c080d3032c55f80a901f613542bb40038006032c55f8ac300b70fd4560400381962afc561830d00d22aec0018a6901062a7406380cd146e2ad40168011157a0b9c03980b104461972008c0c7146e00b40668ab50022032c55f830d0152016c190865d0bca1dcc2b1863b03f207f4195405b819a2ad40638a3701962afc18682e305d6038c55c8ab304de0b6c23a805b023e169a02dc1fd042a016c0f58c1b030e2aac26b80a30b4205a40b58a9301ca2a0a051c55901f5020e038805b01962afc18680a902ca020c05d856f023e28dc06484d51569020e00880cb157e0c340518a3701922ad410a8ab3040217942ea856301062af413582e704220c6a041c0cb157e02a424680e310c22aac58181f904a20ba404140e385c60bac349826f1571028e00880cb157e0c34054802d023e15942f3832105c60b9c1758abd157209bc3498ab30406052c03e401181962afc18680a9158a038c55a80c9146e004455e82e702e60c82008cac501c62ad40648a37019a2a7402d80cb157e0044051864902e7047c2f340a381c62ad40668a9d02ca032451b80cb157e0c3405484b90976028c55c811f0bce183419083e505c60e94643411f8ab20d72008ca37153a01c40658abf002215541ae40e380e2016c0658abf0432134c17880bb0bce2a7403bc559018e0c52001c06915762b0c0018abd01862ad405f8a3701962afc56180e300ee2ae2071c30d00660b9433a865c80ef2af403b80c1153a030c55a805b01962afc0718ab3042a135405d40e38096030454e80c3017e032c55f80e302e6082c581811f037105ce51b87730b462aaa071c1650152156c046c59502e5000e0608a9d02ca030c55a805b01962afc18680a9000615542af85590b9217b403a808d06420bc4559826505c61a4c562400381862ad40658abf061a000c271408d81962afc0618ab505e22b1418680a9064a133405f8a370ae218fa001c0c1153a02fc51b80cb157e02a42f38b570006030c55a80bf146e032c55f8219042a2b14559848d011a0b6c132863f087e132a046c0c3156a08545598219158a02fc51b80cb011a2afa034c0cb157e2b0c1868069050e2af413a80e314d202fc0618a37156a086410a8201158a2acc2f386930ab2023604682fd05662ae43b9813081c72b0c0658abf061a038c2b285690ab217b41008ab501920c52071cac300d20a1c55e8275057e28dc06480c7156a2a7410c8215158a2acc349848d05c62bf44308c43078a2aac53e80e30326147a15fc287157a032c55f830d05ee2ad406682be85ef09d410c821504022b1455985e70d261564171834f044618ea15fc287157a02740658abf061a02a44f88a9d06ba15542ad855f0c12)) (q (ReplayFast.packedGroup 6 0x1de22b8051083e09fc4608295005e1e4c0da81910a5222740ca807588ce22e2039c28d18e901c624d8509083e03cc647825e80b7016c04c4001838a073c000406d896a1942034c41f09b90196594865a80bb066459d820c80af207421c405580ae01542ce405789460c1c20280a709c90156251850900aa102420384e50436137a02ac18509461424205404f8b822d9c668403b80761d0c02b80d7083e013c04d8685190e143a027c5730e86015c06b849d0a1223743198743083e127401d88b1009e225445e872f00aa2cca02bc475002900ee00a874300ae115c02d805d11461fcc46e8743093a013c44a850904b631dc01d88bc80bb237402e8477069630d42b9405d809e0f9c397405b883e026c0d881b30de60b5c0144057878a16343a14055867a025a027c0550652013a02ac0550986231c010c3d10dc21b9c24e802080ab01545358d99031e15ca02ac0551b320a5402e857280ab233c22f88c6809f231c026c2950a1d011632b8014808702d460d803104e50106047820e806f150c28e402f907e207c01b88e30086204c017822f094e01041068199007100be0218045005e249a022c8e30086204c41f881f006e092c00088390399010e5d080368083238c409863d006e00e61258000806f24bc41f881f0f5a00542378467125a066c4944035878e131a017c92908ba24b2008c2570f39003e009827080130674043400586761ac2001c441002a0092000c087000a29a405f8a3701862ad40008ac300122a740658abf0152003c0018ab2801f05941fc830d011a0eaa001c24d000500160008ac300122a740b280cb157e0fe418680a9001e0c842f4859502e2004453e8009153a001409e814101c9003e0658abf05d6003c55c401181962afc0008ac300122a741fc830d015200d40a480371572003c313807e801f00140658abf05c60b9c6438abc80130004561817d019a29a455a800f14fa00442c3802f00122a4c0b4814501b204b2017c0110aca05f453480c7146e00b400280cb157e02a45e8856b01022ae455e82e3190d00460be807714d1003e06380cd000a0004561814f152605a437b800302fa29a403880c7146e00b40668ab501962afc0008ac3061a003c1be400796c62f42002c0010006140c0658abf074a00140038a93077614d41e2801114d205040a28a9d14fa031c0668ab5005e013402787731556084c55c820505d61dd2017c003074a00140038a93002229a40a28a7d01c200041248b7a8023000400183a5000e09245498005027a030454e813f14fa03844174007849e000a002c0cb157e0004561805b000e2a7406680c7000a29a40008ac3005e027402b80731576004455e402f8152032c55f800115860c340028a69000e2a740638a37019a2ad4017800307c60dd401c8042805f00b4306860b0c1e15642b185e9069e01f41128324800f032c55f800115860c3400180a907f205940178a83000e00e6000821d158500de1758627104900160658abf00022b0c18680030152030454e83f9000a00be0b283f706ea001e1f186130b2e05c2002c0cb157e000456180c1153a0fe405f80a9150608842c98559005d000600180cb015200140208a9d00ca000455c806f146e13642aa855b0b06165401c8a93008a00141f8803714d2010454e8039152604fc53e800301c200040038857105d00e60008ab9019601040378a3709b215542e9800700062afc075813b189a00e201bc0011572032c020806f146e13642aa85d3000e2a740018abf028201b45498abd01d604ec1d282cc800f000455c804101962afc09e8007006e2a4c09e80011572000c0028041153a019406580a9146e13642aa855b0b061654022c17107e60fac1d283f7025e036c5414037827a000455c8003000a010454e80650a0213f428180cb157e02a44f88037146e015426c8bc10ab229a4061808301162ad43698c8315662af41848074806f04f40008ab90082032c55f8007819202fc55a8a6905d620942b485ed196e122c56240019582011451b80bf14d2032455a8003000a010454e806501962afc05483fb006e05040368a93157a002418480b104a6000400385a9156500de0228a37017e29a4001800500822a7403280cb157e19c42cb85ed00d200dc136826f15762af4173813480d3032c55f8041153a000c00280650ce216442b183fb008a28dc05f8a6901922ad40548bad00fe01a4173826f157901960b1804387ee2a0a01bc0bf14d2000c27e850313e200dc01a8aab14fa0384021404580820194022812680db052404f4045800600141fb404180822ae410f8ab502fa29a40638a37000613f428180cb157e27c41ae85550b4a011417182e7157a09bc28982db152611d40348647028a29f4070804f00520bec0cf8aab18362aca034c003040a2aac02882b0808b0d742ab8563005a000c27e8503015227c4426886100fe07e40048aab027a2a4c02881bd028a0ac4147842b14f9010610f8ab502fa29a40638a37000613f428180cb157e02a44f882eb00822a4c5e0884d028a07e41028a7d1556038402682fb037a099421885c4808305f453480cb157e0bac10f8ab5018e28dc004884c80730e9402040098006140427e850313e207f4022400581962afc1ba8005157200e451b82df0aaa17242be838115760e2c0048a8280830b3455e4039800a) (q (ReplayFast.packedGroup 6 0x27f2023c43f0aa211c42688a16807b002c4f485090a0e27dc35c843f0cfd00b600589e9003a282c21981e504d203344e5401d819a011c00e807d00160ad401e807b00a6278c4df802d0155014e29880a7042614242858b930a0e00c402985570ac602ac4e28205172a04f441084e103522752055c5090a0e032c189407b8016029c28485071402277c0f1803101962fa2023c2b50b6d007603e800b014e007417182f505fe27945018047138d007606685090a162e4c03e800b014e141c2988213003a208427080ab13be270c4e8849300f603840d440ab8016138429880a70426142428380ab034e26fa055c1e50016138428385aa803b00f4053813d003a279450189c703c22f3c5b18b94803b14cc284850b04de0074064407d801614cc284850b00fa26cc137861f05ea007405580c982ae057a03ec0cd00fa0ad44d8800b1352029c4d685090a0e2684055813d172a15945ab80cb054502ae4d480a7135a26841028531042614242858b930a0e208427081a9134501f615a89b104d60c4400589a9014e26b417182ff134221842b2856116ae174c60c82a3059e26e421f8475098901764d48433135d014e0ef81c6808f077c3548860807b029c05a80ab138500ce01989af007a26a2005c04700160324284850700fa014c35c843f00b9014e08d85330a0e142c4d389b702ea0dd4609857b134a16b409f805281a3029c0ee81db135901f600580f10ccd002e28485070d7201f415680d1001614245e1869d014e14c410780cd818a021a005c4f309e2115421f80a70a12268c4e889d3139a1e0c5f082170aaa155c5a685630a9207244e781870016033415989d717ba096c142400b814e27440fc820b001617fc5ee82e30d26275a068c0a70a12114436d89d9036e268c4e889d3043213440fc847a819710fc35c407d89e613c459d845880bb142466981b703f2029c298811306ea01740ba89f700fa281a023c051014e14242858531036e19f45f1829d05fe011a064c0a7088500ce019803113c1029e05380870192034416240a7814e1b9404340a7814e032c06e85090a0e038c19681b7034e08d432283ef13b627ac1fc89e681c7142428387cf12ee11ac4be40cb8a12032c04340e1835a0d6a06ec863065a029c06e866b0215037e279819481bb029c06dc5090a0e1ae2000c43f0001036619e83d9054e2d7a067c23f0b0102ce1a080b2819b2cb458b800a819708b4236405b8a122c6c02d40c7883e030e379868c81831b8c01240bf96a20ea205ec27f00bd02ee32780148163107c1a6856d190d02be24e841f00ae013a040c27711650136026852f12e1013645a8d51009a185400a835f0f8e11bc233896f066225a2026c01509420ca44b184570a1e013420f808104fe0a4c49287c7013a153c2338199128a06544b440ad8d6e1e72054c463004102963b58769096a1dba03dc8870e6a01ec3fa40a380b607a204ac0950901027e250813280d3027c0dd404796d6084a001c0470556000c56c885716460be41b7404780062b6402381170585011e1a18bb700062b6442b804705ba0e5c13e8338808f0d0c001885715b20a5c5918bb7013e028c03481bb008d027e013809e8147000c1b7800308062edc15582bc813f1284216809e8007000c250850b0a6e2c8c5db800305160a541a182970786057425081bb032e027e0f8809c80070a2c04f8003014603fc1b4828b06860a5c08382b103de109c05286d5022a0cb413140a5993a073c0d140a386860a5c5918bb70cd214d42228251049a07bc088802880070a541a182971646142c001852305522bec20d83ed18c20be40dd40038146314404f863d0996000a051c09f0686029408c83ff0145029614a8343052e2c8c630866915f20fb41c9811d09ea097418040a385160a542858343085e148404f82971646048416284f5027208a435c409f855e0a5415a85d116321ae204ec2d9092d025e229829912b1023e0d58283048a16e42dd862506c502360bc8498811711a4012408394da02f40578a1e80ef128c284807110a5017e1cd85ee80431e6c25980830faa017c0108077020a1eca03bc7e3004203c403b87cd16321b3c3dd40838f3610a43f1802101e21e6c3d182390a36022c0d28d130b6a152c32787df0956020c3d380770f9a0d6437087c31b821eca045c64f0fbe12ac03b80830f4e1f3464f83590dc21f6c3e187b3082e0f6419e82cb1791020e03b82891b0e141c3ea805f89861f82010c05f0bd6008434a87e0804301dc02f85eb098600843ea405f8f461e6c12c870f02ee14bc3f084c30faa1f8c3cd852f0fc201dc3e687b304b21c3c02f87a704ae1e14648864f0f8636f43ef405f8a5e1f8403b84bd0a2a149c32686010be21e6c3e687b304b21c3c1e9805f02b204dc3e1404383be010a040c2a50cf901fe01d88da80fb07641d840778f3601dc29787e080ef12cc1e682570f0a1b9c26187d480eb066c0c640398a5e22fc01c8077117a08bc03a84c3116e20b400a40758f2614bc03a88be80ef1e4c03b846f117d01de3c98ba108ca22e201cc07d0102333c03b88bf00fe18f443988b90f26071401c40818f2601fc45c8461116d01fe03f80770a5a22fa03fc077049622fa03bc077117201fc23188bc80ff186426188b700e201f203bcd4b00fa01dc24e8c7480ef01dc03ec0130c31) (ReplayFast.packedGroup 6 0x36006804901160054223800d8092130c006803b002a096403a875b08c61d7a006c03b002a012400684a1001210f2006c03b001a130c23388c28093130c2bc8049001215ca024c46f001900ee024803b08d9012600a81f30a4a0054270803b0063109433e869703e6026c250832d0092033c1d98030807700ec00a8425093a015c0398d0d193e0ac40518b67000e027201dc0151a1a10940618015093a21a40538c9f014231d413f800d015211bc1ef85270c9a17c401d86a504ae1082054c46f1239029e00a849d084a1a2c363805703362d9a050c6a70322060a006c00d094a028400a8045883e016c022400d81420034053805b0029029e050800d002a107c022c0b10135003602283f3001a029c000847f0df5029e00686f90142029c0218d0d0e061ec441980a8814f0114050800d09520e84599864d0ca617c4300861b01b21bea006c0a108ae208c02283f30df6004c04980b90019024e1e381370125028605084c30fb2029c02284c30156000420083d507ba30cc3dc40ab814e1ff402240a7808a130c1d0839f0f5e2c8c3dc40a189861af2049c1f716f9011626180930f2a00e457580a1008a1bea050c4c301161e52049c4c301261f2408086bc8127096412b80930df601143be409381761c24575808b818e0052033c0670001020e1dc800080f70924000407791f623dc6ce88e080b326743578954809b020c464869100ee01644788001164605dc49a833d0202004c045804d094e01ea045c98f0a822624000898b08460f6c049865f02562d5203bc0770cb1016642e8083011626244648001014225dc0538691131e01344c584e905920162053c39d12a202844bb898f0c421732045c8c912a223c411c80830116028608086908117000425081f3131e14644bb808b096212541648879082606fa045c33f075a0fa432f812b0c021044325408391921a4442e8081878e04dc03ec17b010d01ee0338333084501de464809f1ab5001e0038c7680cf001c647405d800e08c2029c0071819014600386cc809f001c429404d800e2032025c00715dd010e2978042808f001c144404385220f3c25484ad0d5a0f3c25682708063001c29b402d826e0002015c0070de900062978000803712d406b40018036130c000801b08de010c3c84001808600040168031005601c4458404384ae00b400d803100021dec03b846f108500ce00386328063006c00a864f000100b6003801b000200b40188637002900c6236801a805b1a643df801b005a11bc4af402d92b6006c0268001094e08bc0308921074205dc29d402b802a006e00d89611a2a0ccc104401b800e1f1410480010c9e00244b6896b009a12d4255863312ba1194012871510d231d44a180bd1245003620f849d17520274137801b009e003200ec4b1096e0302005c00715d900060008259001622ac00488b10a5e0202005c00104b20ca429788b28003002c3aa824b00161d54000852d0ea1000639c870704960002005c3290e9e00243a9846f0e0d001e06a800b0c22001a005c007014e175a003c01d0016029c06d843f000e00ac01689ad13f627bc34180ee805b00ac00380db087e007400580a70a1214c402181b70092061c0168683006227d42e1866e80631354010402d8056008400580468057007401681e5005500b6053801d01a227ba003c00b014e142401681b703262da40fc8be300a2001c50289ad138600cc4ff4007800e00b40c98be300a214240db81f916d20074005803103b227d44e089f300670bac4264031800e0074015c0d11355001e0168b690016064c5f18051005614240db81f9003a029c01080070106011c26a89f5042e019c2ae85b1044d001e0538a05135a270c4ff8007026100b606d843f003a002c053850909e613c4283850b0a6200cc0108043140a26b44ef89ef0062062422c802d03f2084c06f82e102da0ab42aa846908662d342cd87bd13fe072402580a1053a281c171839b0cb9010e00e80330042002c021804789aa26d2021c01d00660084005804309aa27d2021c0db003a00cc0108043006210fc33f8b4d0aaa16ca021c00b09aa279a019c033008626a40ec89dc8087077c0844033814e26b44ef81d513dd00b606d843f003a002c05384f309e211640eb8021005a13544da89f513ce1a0c091867e805b141c2848021014e277c0d384690066281a00ec5090a0e1ae405385090a62007402180a7005a26b44ef81e30041010e053802d001628142678a0908a20b12016c43f001600b402184d109aa28542288a0f0582011c0288876808f079405386830a12141c29889e700622fa4508861f1392084c10285e1034d010e01681e5004100b600589b509aa029c2848531004207844d4801d832206dc0cc80488017029c005801d058600b44d689b7135201740f08032805b0074161800b014e00b450389df13fe078c21980338a12141c28586b90fae1ebc1578814805b0074161800b00661424283850b016a07940338555169a00b402186b9087e0abc14d832709c21f5c2cd87a90506278433f89f28087002c00e8033016a0794033855d0c52036c21f8551004213444f68a0d08661384239403d88ba022a016c00b003a00cc05a81e500ce157431485b10aaa2d3416189e9141610cc0168a13007a011c02984d1142e0db45f38475008627f2029c0b703a2)))) (q (q (ReplayFast.packedGroup 6 0x2dc05880b9001201340158069164604f405a880501a501a605b80ab0246024202fc00906660a02004c0830b1204041af8009000e193c01580690a1a02cc13f80850e2a043c036805f01620b2c08580bf0a7902160158025082e021407280f901f602dc11c833d07b2190c32f8126816713e433940698166193c004802b06be01a4042c0850172119406840b38c9e002401280b3018d02c605c831f016102ce20e8b3b0605017e07380e501f602dc07584b500bd01b606680e701ca02dc059806d01d5033608782cb04f217642a581470752042c05880ab0a5602d2063c6410049024e63a8024810701cc3734051805a01cc09b404180c62d640c2816f07aa014435c8aeb0992009435581cf005604e408880690a9a0b2c19e8ac90082071406b406981ce11940494043808614bc0418069025d020e2978069023a14bc003852f008601a407a807b0666046c04e8465004a020c056c11f0099020e034852f00160384040c6e70e2a014402c80c71b1e00aa03dc0ad01c501a6078806190820334277404381e20dcc1c7816e80430a540268021008611ac030807504b603dc0714061804204040268143028a001a021c143004201fc12c810101b900860a18295009a018418e827f0576010c15a837118960cdc28b808100d202ec073810900f60f5c069802b084a020c27d834906ce08ac22c86a1023e008459d8a1b03c61512041c04301ce0f5c069802b06ae037412d8485019101ee040807b005a00540a18043056a020403483370a2e312c0898485010501ee1f7807a8103000c591811c80d3050c0218371057601a41b283670d1101a614a804d08d602040a1804318960a5415a804d04fe04fc034814881070c8c1f7808280d301a4235804307de0b4404182c9025a034431c83dd0bb213044a584d10759052614a804d08d6035209fc04d00860cdc625831d029200ac026846b0a2e0d5c242813e8293010c09680d31b1e0f5c058414781762b84084414584b2047a041c0690105050e39081418666047209fc07504b6038a030c52f004a04fc14a804d08c2050435c807504b601842254141852a14bc19986b8827f0a54197852f0d7104f608580b107ae02d2048c33d012104ee1d283f082730e9416e40018776000209bc3bd000104d61df800082670b54000413185ae000206dc351000103161a9800080e70f1c000406987860002028c3c1000100f61a58000803f14640df401b8a46062a003c03d165e02a4039833300fe01a400f801b003e00ac20e807f01de12ac38a80ff00a2001c6c7800080a303fc2558057107200e4028831f0ca2000400284bf02a501a601a8068810b0b2c623407395d601ca02dc46500b501ce199807f015200e40288b9b00010146039802b0c9e0142039cd9d01de2cbc1af805180e6007c01584cd0036036c02880d907b20fcc28d83db0cbe180462b814300d2070c232800500b71c5401240519b3a010c077401f803e00f6199807e803f01a400f803588ca009200fc4a103e602a400e80db0a36109404d82c91a8602a4300801f0002346407f8035164603645fc8cff025600e41e6814c806b18042ed801f000207cc0398035007230b40a38c050a4a03ba01ac601003e00042ed84a103e6187400580d901de2f1c01e83d505de0c74130840e803f007c01a403d97f233fc0a38039020201ca01ac69b094200d436c803d0942133402d81f310f2026c16b8865065a19e45cb8085099203145eb82b100a21134160403d80b60134212803c821b039c05b83dd075a17d409384b1021a00aa097c0d904b200ea03bc259013900360068076825b00342cf404d801a0132008c00d00210076006801c825300342c2400f801a003a052c00d014902b600680ac812f003404b4025801a0092093c00d07c1048e00683ae823f00342d7411d801a09c208dc00d19d9045e0068686822b00342754113801a113a088c00d04f503b600680ec821f00340ff410b801a35f2084c00d12ad041e006894c81ff003445240fb801a240a07cc00d11c103ce006881681df003444340eb801a241a073c00d12250396006890881c7003438840e1801a1cfa06fc00d0eb10376006876a81b7003443a40d9801a225a06bc00d11c9035600687ce81a300343f240cb801a20a2064c00d10cd030e00688508183003443540bb801a25f205cc00d133d02de0068914816b00344ac40b1801a25fa057c00d11f902ae006893e8153003446f40a7801a200a051c00d11f50276006876e812700343d4408b801a20da040c00d0f7901d6006878680e7003439a4069801a1e7202cc00d0e990126006873c808300343da403b801a1d1a01bc00d127900ae01d8333001a0104080897b005624444cd831f02ee0164119893b133a012467d813d01ae01a411c8001006e146c07c824707362d2a02cc00d133a0124020810112f601a402c8000806f00344bd899b063e267428d80d706aa0cf462286030c0e180437486650c2e104c29c83fd096209ec241803680b304ac02c8871164624ea015c03b00560102034c00d11ed012601d80810083003428287688077003469d401b801a237c00d807e802b0d14000400d802a003402e8041002a00ec22b800d0c9e02ba020c0150076115c006864f012500ee236800d002a00ec11781f3094231bc6578041006a01a201dc03b0d75) (q (ReplayFast.packedGroup 5 0x126c1e580a8803300e403f831f162202a2008c009002e004c00884251646006c01981cb0032009c14e8483010e01bc2a84033802e011a00dc009002e004c008842503290046026802500021184008401780120f340198037007a014c00b86b9084a05fc1e68cd7057201840818119012a006c0ad83050a2607d40464017806600dc01e8017079a05fc09d840c8053095c000401f805207d42c58496802f0f340168067003e033c01f8255090e04d4062869f002d00fe01680cf079a007c120802902fe07ea01ec009006613dc25740378012127c23c4001806e13bc000403780c60006004801300020c7401b803d0bf2009201ec009002600dc038804d08c201d201bc001001200fc02580ec8003002401f8001009603ca000c009007e030400080370196030c009803d009a01c4064805d00a204a202ec3d908321afc13f809280a30024009803f00e2107c667843700ae0a3418281a1014210ea01ec009000200dc009803d00a20324248807508c20092028c00908d601d201fc0010012030c01f83d9018100fe0048037000201ac0798013093603b424e804d007a032c1418535067a05dc01f812b188a180c30285f30bbe0d8403c82f2807f03f4067815b03f600fc58485bf005100f606580c3011604a41eb8064800300dc00480cb0186004c039806700a601ac24e80c901e603b402682830002022c094865b0a5617c4164861704760142000c0090026019c24e804d006e032c03580f3050601cc02980ed005a029c01e8001026a03041ea82c905da139c2ec40378012004c02e800907a2198c0bb8105164600be01f81591826049200fc0db026204d2006c0f9086a03aa004c101001200b4039807c8013027c199802b008e003402f80bb0146039c16583d90012013420a851b003e13b463986070cca212a006c04700be00dc004804d013e00ac25a800d01ca0b2c6c78547020e18bc59186230be604540178cc71076090c003400d805612d4004804d082a0f646ce806901d62c8c07d833d001a079c29f400d87b2133412a82370b7a146c00640699b3a133419f8519021a197c3168643038211f201bc03701aa00241998037017611ac0264037866604ac02f8009009a001c04f802b082a011c01583d9001a146c11c801f1b3a12d41ed83e90cbe03ac3008b23188a03ea00fc0e705962f2400f833d02122c8c01b405f866601a4039805f00f901a602380b701620024026809f0056105416580af000e08e40348b230156048c19e82790bba188c2f984db198d01a609e80b5012e0a7a02fc04700be0024016806903e610942508087092e02242c5867d035d01a6016812b008e) (ReplayFast.packedGroup 4 0x31e409081d2801f00640098295001d006600c86b88027005c08e80070036008c0098259003e0114013801b0026008c12c801f094200a404e81f3003a012428d802501be00ec03d8035084a026c164803118e204ca013c01b0026008c12c801f0052009404c804d08d601ea012c01b04b20cb400d80130046007c2508029013a07cc00e80490a3632bc0d2823c8047006c00984cd0082010c01482590076027402480e3001608e4070808f01020132009c01302820002009c00900020ccc02a8004800301fc12c825700020372008c2d31a3200ac16484250135002600880090025007e00480df0666029404e801f00b2008c25580e308ca00944348c75017a00ea011c04d00120ccc08f401f80120ccc056800900b6038a00dc029023900661998004801f0d340074003800619dc58c8005800a0472008c005093a004200bc009000a004424e8013006e14d40bf801718b607ec58484ee802f001400884a300121274009802b006e0004095802d002e095c03f80a901d20f543604011800a361c008401784ae03ba008c005002e107c0048067199e015c00881b4802f002402740118046009c216801e800b000412b8033000a002400883d102ee04140178662800b00cc0088009002e004c026800501fe00e408b80d901de2c1c2f886170032))) (q (ReplayFast.packedGroup 2 0x343304017802e0472004c013000603fc000810104b20162002c013000602e408488490145000600c80070012004c002800104b21ad4056400180020066004811c800b0ccc002800f10da004a007c00f0666004c00c8041052a0d34000c333000e000412c801e801f00640098003052a003c40486c3068e) (q (ReplayFast.packedGroup 1 0x5bc1e4801500420daa001c0130002005c30e802b0202001c19980090792003c00586e7009a105403b800301ce001430180108007004c00186b31b1e) (ReplayFast.packedGroup 0 0x14bc00980010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20372 : (runProg 6 (evenMask 217) (s20372,get4 s20372 0) p20372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h69 h76 h84 h90 h93 h95 h96 h100 h103 h108 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u91 := (R u96 (R u95 (R u93 Z1580 93) 95) 96)
  have u87 := (R u96 (R u95 (R u93 Z1581 93) 95) 96)
  have u79 := (R u96 (R u95 (R u93 Z1582 93) 95) 96)
  have u127 := (R u96 (R u95 (R u93 Z1583 93) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5219 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,Z6506,Z1082,Z1082⟩,(R (R Z2478 u46 46) u64 64),Z3735⟩,⟨⟨Z270,(R Z5368 u90 90),Z270,Z270⟩,⟨Z1717,Z7202,Z1717,Z1717⟩,(R (R Z2744 u54 54) u61 61),(R Z4154 u84 84)⟩,⟨⟨Z473,Z5710,Z473,Z473⟩,Z1971,(R u121 Z2962 121),(R (R Z4906 u84 84) u91 91)⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z5854,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,Z2212,Z3427,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5271,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,Z6732,Z1182,Z1182⟩,(R u121 Z2541 121),Z3776⟩,⟨⟨(R u7 Z316 7),(R Z5386 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1787 u36 36),(R Z7419 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z2807 126),(R Z4290 u90 90)⟩,⟨⟨(R u76 Z586 76),Z5762,(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z2052 u36 36),(R u121 Z3047 121),Z4934⟩,⟨⟨(R u65 Z856 65),Z5954,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2254,Z3505,(R (R Z5097 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5288,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6829 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u52 Z2619 52),Z3833⟩,⟨⟨(R u71 Z362 71),(R (R Z5402 u90 90) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z7593 u28 28) u108 108),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2850,Z4571⟩,⟨⟨Z654,Z5790,Z654,Z654⟩,(R u57 Z2099 57),Z3318,Z5012⟩,⟨⟨Z917,Z6050,Z917,Z917⟩,(R u126 Z2377 126),Z3579,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5307,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6898,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,(R u52 Z2670 52),Z3883⟩,⟨⟨(R u65 Z421 65),(R Z5462 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1923 u69 69) u103 103),(R (R Z2926 u116 116) u128 128),Z4655⟩,⟨⟨(R u7 Z707 7),Z5826,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z2161 u46 46) u58 58),Z3372,Z5045⟩,⟨⟨(R u52 Z983 52),Z6370,(R u52 Z983 52),(R u52 Z983 52)⟩,Z2413,Z3677,(R Z5190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5259,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1093 30),Z6530,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2489,Z3750⟩,⟨⟨Z287,(R (R Z5372 u90 90) u127 127),Z287,Z287⟩,⟨(R Z1735 u36 36),Z7241,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2757,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R Z491 u90 90),Z5736,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u7 Z1981 7),(R u126 (R u121 Z2996 121) 126),(R Z4914 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5858,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2232,Z3446,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5275,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1205,Z6750,Z1205,Z1205⟩,(R u121 Z2548 121),Z3799⟩,⟨⟨Z334,(R Z5390 u90 90),Z334,Z334⟩,⟨Z1791,Z7490,Z1791,Z1791⟩,(R u126 Z2815 126),(R Z4306 u90 90)⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5769,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,(R u100 Z2068 100),(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4943 u90 90)⟩,⟨⟨Z877,Z5974,Z877,Z877⟩,(R (R Z2316 u46 46) u61 61),Z3524,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1365 u28 28),Z6885,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2651,Z3854⟩,⟨⟨(R u71 Z366 71),(R Z5406 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1871,Z7622,Z1871,Z1871⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4594⟩,⟨⟨Z663,Z5798,Z663,Z663⟩,(R u121 Z2119 121),Z3326,Z5022⟩,⟨⟨Z940,Z6082,Z940,Z940⟩,(R u126 Z2386 126),Z3642,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5311 u127 127),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u1 Z1666 1),(R Z6961 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2677 52),Z3955⟩,⟨⟨(R u65 Z428 65),(R Z5479 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1931,(R u57 Z2940 57),Z4675⟩,⟨⟨(R u7 Z720 7),(R Z5831 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2180,Z3380,Z5052⟩,⟨⟨(R Z1044 u29 29),(R Z6386 u108 108),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R (R Z2448 u103 103) u127 127),Z3692,(R Z5199 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5263,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1127 u94 94),Z6654,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2506 u108 108) u128 128),Z3756⟩,⟨⟨Z291,(R Z5376 u90 90),Z291,Z291⟩,⟨(R u100 Z1749 100),Z7293,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2766 u125 125),Z4235⟩,⟨⟨(R u76 Z523 76),Z5748,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u7 Z1990 7),(R u57 Z3020 57),(R Z4919 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5863,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2236 u108 108),Z3470,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5279,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1224,Z6795,Z1224,Z1224⟩,Z2560,Z3806⟩,⟨⟨(R u7 Z338 7),(R Z5394 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1805,(R Z7512 u28 28),Z1805,Z1805⟩,Z2825,(R Z4334 u91 91)⟩,⟨⟨(R Z625 u29 29),Z5774,(R Z625 u29 29),(R Z625 u29 29)⟩,(R u100 Z2074 100),(R u126 Z3204 126),(R Z4948 u90 90)⟩,⟨⟨Z897,Z6002,Z897,Z897⟩,Z2323,Z3550,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5296,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u95 (R u93 Z1487 93) 95),Z6889,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,Z2658,Z3861⟩,⟨⟨(R u71 Z370 71),(R Z5410 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1897,(R Z7727 u108 108),Z1897,Z1897⟩,(R u52 Z2885 52),Z4610⟩,⟨⟨Z682,Z5805,Z682,Z682⟩,(R u121 Z2126 121),Z3339,Z5031⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z6126,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,(R u126 Z2393 126),Z3649,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5319 u90 90) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1694 65),(R Z7012 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 (R Z2689 u36 36) 52),Z4098⟩,⟨⟨Z440,(R Z5497 u91 91),Z440,Z440⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z2949 121),Z4702⟩,⟨⟨(R Z780 u12 12),(R Z5837 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2187,Z3386,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z1056,(R Z6410 u28 28),Z1056,Z1056⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3708,(R Z5204 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5267 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),Z6713,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2524 57),Z3760⟩,⟨⟨(R u7 Z304 7),(R (R Z5381 u90 90) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u100 Z1754 100),(R Z7392 u108 108),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2771 u125 125),(R Z4270 u90 90)⟩,⟨⟨(R u76 Z575 76),Z5755,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u7 Z1996 7),(R u57 Z3030 57),Z4930⟩,⟨⟨(R u65 Z849 65),(R Z5868 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2240 u108 108),Z3489,(R (R Z5084 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5284 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),Z6813,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2608 u116 116),Z3824⟩,⟨⟨(R u7 Z342 7),(R Z5398 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u100 Z1851 100),(R Z7589 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2832,Z4554⟩,⟨⟨(R u93 Z644 93),Z5781,(R u93 Z644 93),(R u93 Z644 93)⟩,Z2083,(R (R Z3232 u61 61) u64 64),(R Z4958 u91 91)⟩,⟨⟨(R Z913 u84 84),Z6026,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2342 u125 125),Z3568,(R Z5159 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5300,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6894,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R Z2663 u116 116),Z3875⟩,⟨⟨(R u1 Z392 1),(R (R Z5414 u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7804 u108 108),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2908,Z4642⟩,⟨⟨(R Z701 u94 94),(R Z5816 u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,Z2145,Z3353,Z5040⟩,⟨⟨Z976,Z6166,Z976,Z976⟩,Z2404,Z3671,(R (R Z5182 u84 84) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5363 u90 90),Z247,Z247⟩,⟨(R u65 Z1703 65),Z7068,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2738,(R Z4118 u127 127)⟩,⟨⟨(R Z461 u12 12),(R (R Z5505 u91 91) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,Z1955,(R u121 Z2955 121),Z4722⟩,⟨⟨(R u76 Z797 76),Z5844,(R u76 Z797 76),(R u76 Z797 76)⟩,Z2196,Z3415,(R Z5064 u84 84)⟩,⟨⟨Z1076,Z6438,Z1076,Z1076⟩,Z2463,Z3716,(R Z5211 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5220 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u30 Z1084 30),Z6510,(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R (R Z2480 u46 46) u64 64),Z3737⟩,⟨⟨Z271,(R Z5369 u90 90),Z271,Z271⟩,⟨Z1729,(R Z7217 u28 28),Z1729,Z1729⟩,(R Z2745 u61 61),(R Z4162 u84 84)⟩,⟨⟨(R u76 Z477 76),Z5715,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1974,(R u121 Z2963 121),(R Z4911 u84 84)⟩,⟨⟨(R u76 Z802 76),Z5855,(R u76 Z802 76),(R u76 Z802 76)⟩,Z2226,Z3441,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5272,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1183,Z6733,Z1183,Z1183⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨(R u7 Z317 7),(R Z5387 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1788 u36 36),(R Z7430 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z2809 126),(R Z4294 u90 90)⟩,⟨⟨(R u76 Z589 76),Z5766,(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z2053 u36 36),(R u121 Z3058 121),Z4935⟩,⟨⟨Z859,Z5958,Z859,Z859⟩,(R (R Z2264 u12 12) u36 36),Z3506,(R (R Z5099 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5289,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1305 30),Z6836,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u52 Z2620 52),Z3835⟩,⟨⟨(R u71 Z363 71),(R Z5403 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z7594 u28 28),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z2852,Z4582⟩,⟨⟨(R u30 Z655 30),Z5794,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u121 Z2112 121),Z3319,Z5014⟩,⟨⟨Z922,Z6058,Z922,Z922⟩,(R u126 Z2380 126),Z3613,(R Z5169 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5308,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6900,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u52 Z2671 52),Z3884⟩,⟨⟨(R u65 Z422 65),(R Z5466 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1924,(R (R Z2929 u116 116) u128 128),Z4662⟩,⟨⟨(R u7 Z710 7),(R Z5827 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z2162 u46 46) u58 58),Z3373,(R Z5046 u127 127)⟩,⟨⟨(R u52 Z986 52),Z6374,(R u52 Z986 52),(R u52 Z986 52)⟩,Z2423,Z3689,(R (R Z5191 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5260,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R Z6614 u108 108),Z1108,Z1108⟩,Z2495,Z3752⟩,⟨⟨Z288,(R Z5373 u90 90),Z288,Z288⟩,⟨(R u100 Z1740 100),Z7245,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2758,Z4214⟩,⟨⟨Z493,Z5740,Z493,Z493⟩,(R u7 Z1984 7),(R u126 (R u121 Z2997 121) 126),(R Z4915 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5860,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2233,Z3449,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5276 u127 127),Z35,Z35⟩,⟨(R Z1207 u32 32),Z6764,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u121 Z2550 121),Z3801⟩,⟨⟨(R u7 Z335 7),(R Z5391 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u100 Z1793 100),(R Z7491 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u126 Z2816 126),(R (R Z4309 u90 90) u127 127)⟩,⟨⟨Z599,Z5770,Z599,Z599⟩,(R u100 Z2069 100),(R (R Z3120 u108 108) u128 128),(R Z4945 u90 90)⟩,⟨⟨Z879,Z5978,Z879,Z879⟩,(R (R Z2318 u46 46) u61 61),Z3545,(R Z5148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5293,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6886,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,Z2652,Z3858⟩,⟨⟨(R u71 Z367 71),(R (R Z5407 u90 90) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1879,(R Z7627 u108 108),Z1879,Z1879⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),Z4598⟩,⟨⟨(R u30 Z666 30),Z5799,(R u30 Z666 30),(R u30 Z666 30)⟩,(R u121 Z2121 121),Z3333,Z5026⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z6086 u108 108),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,(R u126 Z2388 126),Z3644,(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5312 u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u1 Z1672 1),(R Z6978 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2679 52),(R Z4050 u84 84)⟩,⟨⟨(R u65 Z430 65),(R (R Z5480 u91 91) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1937,(R u57 Z2945 57),Z4686⟩,⟨⟨(R u7 Z723 7),Z5833,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2183 u108 108),Z3382,Z5054⟩,⟨⟨Z1046,Z6390,Z1046,Z1046⟩,(R (R Z2449 u79 79) u103 103),Z3694,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5264,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u94 94),(R Z6658 u108 108),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2507,Z3757⟩,⟨⟨Z293,(R Z5378 u90 90),Z293,Z293⟩,⟨(R u100 Z1750 100),(R Z7322 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2767 u125 125),Z4246⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5750,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u7 Z1992 7),(R u57 Z3021 57),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u65 Z843 65),Z5864,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2237 u108 108),Z3471,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5281,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1228 96),(R Z6796 u28 28),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u52 Z2576 52),Z3808⟩,⟨⟨(R u7 Z339 7),(R Z5395 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1817 u103 103),(R Z7568 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2826,(R Z4362 u91 91)⟩,⟨⟨(R u93 Z631 93),Z5776,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u100 Z2075 100),(R u126 Z3205 126),(R Z4949 u90 90)⟩,⟨⟨Z909,Z6006,Z909,Z909⟩,Z2330,Z3551,(R Z5154 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5297 u127 127),Z88,Z88⟩,⟨(R u93 Z1490 93),Z6890,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2660 u116 116),Z3863⟩,⟨⟨Z386,(R (R Z5411 u90 90) u127 127),Z386,Z386⟩,⟨Z1902,(R Z7751 u28 28),Z1902,Z1902⟩,Z2888,Z4614⟩,⟨⟨Z683,Z5808,Z683,Z683⟩,(R u121 Z2128 121),Z3341,Z5033⟩,⟨⟨Z971,Z6138,Z971,Z971⟩,(R u126 Z2394 126),Z3661,(R Z5179 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5320 u90 90) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1695 65),(R Z7023 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 (R Z2690 u36 36) 52),Z4102⟩,⟨⟨Z450,(R Z5500 u91 91),Z450,Z450⟩,(R (R Z1950 u46 46) u54 54),(R u121 Z2951 121),Z4703⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5838,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R Z2188 u108 108),Z3388,(R (R Z5058 u84 84) u91 91)⟩,⟨⟨(R u93 Z1058 93),Z6418,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2454,Z3710,(R Z5205 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5268,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),Z6715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2525 57),Z3762⟩,⟨⟨(R u7 Z306 7),(R Z5382 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1758,Z7412,Z1758,Z1758⟩,(R u126 Z2800 126),(R Z4274 u90 90)⟩,⟨⟨(R u76 Z578 76),Z5757,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u7 Z1997 7),(R u57 Z3031 57),Z4931⟩,⟨⟨(R u65 Z851 65),Z5869,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2243,Z3495,(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5285,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1250 57),(R Z6814 u108 108),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2611,Z3825⟩,⟨⟨(R u7 Z343 7),(R Z5399 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u100 Z1857 100),(R Z7590 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2834,Z4562⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5784,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R u57 Z2086 57),(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4963 u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6030,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2344 u125 125),Z3569,(R Z5162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5301,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6895,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2664 u116 116),Z3880⟩,⟨⟨(R u1 Z398 1),(R Z5415 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z7827 u108 108),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2914,(R Z4646 u127 127)⟩,⟨⟨(R Z702 u94 94),Z5817,(R Z702 u94 94),(R Z702 u94 94)⟩,Z2151,Z3355,Z5042⟩,⟨⟨(R u52 Z977 52),Z6294,(R u52 Z977 52),(R u52 Z977 52)⟩,Z2405,Z3672,(R Z5184 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5364 u90 90),Z267,Z267⟩,⟨(R u65 Z1704 65),Z7096,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2740 u54 54) u61 61),(R Z4122 u84 84)⟩,⟨⟨(R Z462 u12 12),(R Z5506 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1956,(R u121 Z2956 121),(R Z4730 u127 127)⟩,⟨⟨(R u96 Z798 96),Z5848,(R u96 Z798 96),(R u96 Z798 96)⟩,Z2198,Z3417,(R Z5065 u84 84)⟩,⟨⟨Z1077,Z6450,Z1077,Z1077⟩,Z2472,Z3727,(R Z5213 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5221 u91 91) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z6514,Z1088,Z1088⟩,Z2482,Z3738⟩,⟨⟨Z285,(R Z5370 u90 90),Z285,Z285⟩,⟨Z1730,Z7220,Z1730,Z1730⟩,Z2748,(R Z4171 u84 84)⟩,⟨⟨(R u76 Z479 76),Z5718,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1975,(R (R u121 Z2964 121) u125 125),(R Z4912 u84 84)⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z5856 u127 127),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,Z2228,Z3443,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5273,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1195,Z6735,Z1195,Z1195⟩,(R u121 Z2544 121),Z3780⟩,⟨⟨(R u71 Z319 71),(R Z5388 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1789 u36 36),(R Z7475 u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 Z2812 126),(R Z4295 u90 90)⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5767 u127 127),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R Z2055 u36 36),Z3071,(R Z4936 u127 127)⟩,⟨⟨Z864,Z5966,Z864,Z864⟩,Z2295,Z3517,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5290,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6878 u108 108),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u52 Z2623 52),Z3837⟩,⟨⟨(R u71 Z364 71),(R Z5404 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z7596 u28 28),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R (R Z2874 u87 87) u103 103),(R Z4586 u127 127)⟩,⟨⟨Z657,(R Z5795 u127 127),Z657,Z657⟩,(R u121 Z2115 121),Z3322,Z5018⟩,⟨⟨Z926,Z6074,Z926,Z926⟩,(R u126 Z2382 126),Z3633,(R Z5170 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5309 u127 127),Z141,Z141⟩,⟨Z1659,Z6918,Z1659,Z1659⟩,(R u52 Z2673 52),Z3885⟩,⟨⟨(R u65 Z424 65),(R Z5471 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1925,(R (R Z2930 u116 116) u128 128),Z4666⟩,⟨⟨(R u7 Z714 7),Z5829,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2167,Z3375,Z5048⟩,⟨⟨(R u52 Z989 52),Z6378,(R u52 Z989 52),(R u52 Z989 52)⟩,Z2425,Z3690,(R (R Z5192 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5261,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1124 u94 94),Z6626,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2503 u108 108) u128 128),Z3753⟩,⟨⟨Z289,(R Z5374 u90 90),Z289,Z289⟩,⟨(R u100 Z1741 100),(R Z7254 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2761,Z4230⟩,⟨⟨(R Z514 u12 12),Z5741,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u7 Z1986 7),Z3018,(R Z4916 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5861 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2234,Z3452,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5277,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1222 96),Z6780,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u121 Z2551 121),Z3803⟩,⟨⟨(R u7 Z336 7),(R Z5392 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u100 Z1794 100),Z7494,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 Z2818 126),(R (R Z4310 u90 90) u127 127)⟩,⟨⟨(R Z620 u29 29),Z5771,(R Z620 u29 29),(R Z620 u29 29)⟩,Z2072,(R (R Z3121 u108 108) u116 116),(R Z4946 u90 90)⟩,⟨⟨Z882,Z5986,Z882,Z882⟩,(R (R Z2319 u46 46) u61 61),Z3546,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5294,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u95 (R u93 Z1484 93) 95),Z6887,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,Z2656,Z3859⟩,⟨⟨(R u71 Z368 71),(R Z5408 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1893,(R Z7646 u28 28),Z1893,Z1893⟩,Z2878,Z4602⟩,⟨⟨(R Z674 u46 46),Z5800,(R Z674 u46 46),(R Z674 u46 46)⟩,(R u121 Z2123 121),Z3335,Z5027⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6118,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u126 Z2390 126),Z3645,(R Z5175 u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5316 u90 90) u91 91),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u65 Z1689 65),Z6987,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2681 52),Z4082⟩,⟨⟨(R u65 Z431 65),(R Z5489 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z2947 57),Z4695⟩,⟨⟨Z758,Z5835,Z758,Z758⟩,(R Z2185 u108 108),Z3384,(R Z5055 u127 127)⟩,⟨⟨(R Z1047 u29 29),Z6398,(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3696,(R Z5202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5265,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),Z6686,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2512 57),Z3758⟩,⟨⟨(R Z295 u69 69),(R Z5379 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u100 Z1752 100),Z7329,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2769 u125 125),(R Z4249 u127 127)⟩,⟨⟨(R u76 Z573 76),(R Z5752 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,(R u7 Z1993 7),(R u57 Z3022 57),Z4927⟩,⟨⟨(R u65 Z845 65),Z5866,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2238 u108 108),Z3472,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5282,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1231 u84 84) u87 87),Z6807,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R (R Z2585 u54 54) u58 58),Z3818⟩,⟨⟨(R u7 Z340 7),(R (R Z5396 u90 90) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u100 Z1845 100),(R Z7578 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2827,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨Z632,Z5777,Z632,Z632⟩,Z2076,(R u126 Z3207 126),(R Z4950 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6010,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2336,Z3563,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5298,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6891 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R Z2661 u116 116),Z3866⟩,⟨⟨Z387,(R Z5412 u90 90),Z387,Z387⟩,⟨Z1905,(R Z7753 u28 28),Z1905,Z1905⟩,(R u52 Z2897 52),(R Z4618 u127 127)⟩,⟨⟨Z689,Z5812,Z689,Z689⟩,Z2136,Z3351,Z5034⟩,⟨⟨Z973,Z6142,Z973,Z973⟩,Z2401,Z3663,(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5325 u90 90) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1698 65),(R Z7031 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2719,Z4103⟩,⟨⟨Z459,(R Z5501 u91 91),Z459,Z459⟩,Z1951,(R u121 Z2952 121),(R Z4706 u127 127)⟩,⟨⟨(R u76 Z795 76),Z5840,(R u76 Z795 76),(R u76 Z795 76)⟩,Z2189,Z3390,(R Z5062 u84 84)⟩,⟨⟨(R u93 Z1067 93),Z6430,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2459,Z3712,(R Z5206 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5269,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1145 7),Z6716,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨(R u7 Z314 7),(R Z5383 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1763,(R Z7413 u28 28),Z1763,Z1763⟩,(R u126 Z2803 126),(R Z4278 u90 90)⟩,⟨⟨(R u76 Z580 76),Z5758,(R u76 Z580 76),(R u76 Z580 76)⟩,Z2030,(R u57 Z3034 57),Z4932⟩,⟨⟨(R u65 Z853 65),(R Z5871 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2245,Z3498,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5286,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1251 57),Z6815,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2612 u116 116),Z3829⟩,⟨⟨(R u7 Z344 7),(R Z5400 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z7591 u28 28),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z2836,Z4566⟩,⟨⟨Z652,Z5786,Z652,Z652⟩,(R u57 Z2089 57),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z4964 u91 91)⟩,⟨⟨(R Z915 u90 90),Z6038,(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2345 u125 125),Z3574,(R Z5163 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5302 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6896,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,(R u52 Z2667 52),Z3881⟩,⟨⟨(R u65 Z415 65),(R (R Z5416 u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1921 u69 69) u103 103),Z7834,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z2920,Z4650⟩,⟨⟨(R Z703 u94 94),Z5821,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z2157 u46 46) u58 58),Z3357,Z5043⟩,⟨⟨(R u52 Z980 52),Z6350,(R u52 Z980 52),(R u52 Z980 52)⟩,Z2407,Z3674,(R Z5185 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5365 u90 90),Z268,Z268⟩,⟨Z1706,(R Z7097 u28 28),Z1706,Z1706⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u76 Z467 76),(R (R Z5508 u91 91) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1957,(R u121 Z2957 121),(R Z4904 u84 84)⟩,⟨⟨Z799,Z5850,Z799,Z799⟩,Z2207,Z3422,(R Z5066 u84 84)⟩,⟨⟨Z1079,(R Z6478 u108 108),Z1079,Z1079⟩,(R (R Z2475 u46 46) u64 64),Z3729,(R Z5214 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5258,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1090 30),(R Z6518 u108 108),(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2484,Z3739⟩,⟨⟨Z286,(R Z5371 u90 90),Z286,Z286⟩,⟨(R Z1734 u36 36),(R Z7223 u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2755,(R Z4182 u84 84)⟩,⟨⟨(R u76 Z481 76),Z5723,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1976,(R u126 (R u121 Z2992 121) 126),(R Z4913 u84 84)⟩,⟨⟨Z811,Z5857,Z811,Z811⟩,Z2230,Z3445,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5274,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1203 u32 32),Z6737,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u121 Z2547 121),Z3782⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103),(R (R Z5389 u90 90) u127 127),(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103),(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103)⟩,⟨(R Z1790 u36 36),Z7476,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 Z2813 126),(R Z4298 u90 90)⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5768,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,(R u100 Z2067 100),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4942 u90 90)⟩,⟨⟨Z875,Z5970,Z875,Z875⟩,Z2310,Z3521,(R Z5145 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5291 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6884,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2632,Z3840⟩,⟨⟨(R u71 Z365 71),(R Z5405 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z7614 u108 108),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),Z4590⟩,⟨⟨(R u30 Z660 30),Z5796,(R u30 Z660 30),(R u30 Z660 30)⟩,(R u121 Z2117 121),Z3323,Z5019⟩,⟨⟨Z935,Z6078,Z935,Z935⟩,(R u126 Z2384 126),Z3635,(R (R Z5171 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5310,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u1 Z1663 1),Z6932,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2675 52),Z3886⟩,⟨⟨(R u65 Z427 65),(R Z5473 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1928,(R u57 Z2939 57),(R Z4670 u127 127)⟩,⟨⟨(R u7 Z716 7),Z5830,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2171,Z3376,Z5049⟩,⟨⟨Z1023,Z6382,Z1023,Z1023⟩,Z2428,Z3691,(R Z5198 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5262,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u94 94),Z6634,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2505 u108 108) u128 128),Z3754⟩,⟨⟨Z290,(R Z5375 u90 90),Z290,Z290⟩,⟨Z1746,(R Z7287 u108 108),Z1746,Z1746⟩,Z2764,Z4234⟩,⟨⟨(R Z515 u12 12),Z5745,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u7 Z1987 7),(R u57 Z3019 57),(R Z4918 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5862 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2235,Z3469,(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5278,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1223 96),Z6793,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2556,Z3805⟩,⟨⟨(R u7 Z337 7),(R Z5393 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u100 Z1799 100),(R Z7497 u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2821,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z621,Z5772,Z621,Z621⟩,(R u100 Z2073 100),(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z4947 u90 90)⟩,⟨⟨Z887,Z5998,Z887,Z887⟩,(R (R Z2320 u46 46) u61 61),Z3547,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5295,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z6888,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,Z2657,Z3860⟩,⟨⟨(R u71 Z369 71),(R Z5409 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1894,Z7715,Z1894,Z1894⟩,(R u52 Z2884 52),Z4603⟩,⟨⟨Z679,Z5804,Z679,Z679⟩,(R u121 Z2125 121),Z3337,Z5030⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z6122,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,(R u126 Z2391 126),Z3647,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5318 u90 90) u91 91),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u65 Z1692 65),(R Z6996 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2684 52),Z4086⟩,⟨⟨Z436,(R Z5496 u91 91),Z436,Z436⟩,(R (R Z1948 u46 46) u54 54),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4699⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5836 u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R Z2186 u108 108),Z3385,(R Z5056 u127 127)⟩,⟨⟨(R u93 Z1054 93),Z6406,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3707,(R Z5203 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5266,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R Z6698 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2518 57),Z3759⟩,⟨⟨(R Z296 u69 69),(R Z5380 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u100 Z1753 100),(R Z7373 u108 108),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2770 u125 125),(R Z4251 u127 127)⟩,⟨⟨(R u76 Z574 76),Z5753,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u7 Z1995 7),(R u57 Z3029 57),Z4928⟩,⟨⟨(R u65 Z847 65),(R Z5867 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2239 u108 108),Z3475,(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5283,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z6808 u28 28),Z1235,Z1235⟩,(R Z2607 u116 116),Z3823⟩,⟨⟨(R u7 Z341 7),(R Z5397 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u100 Z1848 100),Z7585,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2830,Z4535⟩,⟨⟨(R u93 Z635 93),Z5780,(R u93 Z635 93),(R u93 Z635 93)⟩,(R Z2080 u103 103),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6014 u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2339,Z3564,(R Z5158 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5299,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6893,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R Z2662 u116 116),Z3868⟩,⟨⟨(R u1 Z389 1),(R Z5413 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1914,(R (R Z7763 u28 28) u108 108),Z1914,Z1914⟩,(R (R Z2902 u54 54) u64 64),Z4631⟩,⟨⟨(R Z699 u94 94),Z5814,(R Z699 u94 94),(R Z699 u94 94)⟩,Z2140,Z3352,Z5039⟩,⟨⟨(R u52 Z974 52),Z6146,(R u52 Z974 52),(R u52 Z974 52)⟩,Z2402,Z3670,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1700 65),Z7054,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2731,Z4114⟩,⟨⟨Z460,(R Z5504 u91 91),Z460,Z460⟩,Z1954,(R u121 Z2953 121),(R Z4707 u127 127)⟩,⟨⟨(R u96 (R u76 Z796 76) 96),Z5841,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,Z2194,Z3413,(R Z5063 u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6434 u108 108),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2461,Z3713,(R (R Z5207 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5270,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1148 7),Z6726,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2538 121),Z3775⟩,⟨⟨(R u7 Z315 7),(R Z5384 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1765,Z7418,Z1765,Z1765⟩,(R u126 Z2806 126),(R Z4286 u90 90)⟩,⟨⟨(R u76 Z583 76),Z5759,(R u76 Z583 76),(R u76 Z583 76)⟩,Z2044,(R u121 Z3046 121),Z4933⟩,⟨⟨(R u65 Z854 65),(R Z5872 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2248,Z3501,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5287,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6817,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2613,Z3830⟩,⟨⟨(R u71 Z361 71),(R Z5401 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z7592 u28 28),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2848,Z4570⟩,⟨⟨Z653,(R Z5788 u127 127),Z653,Z653⟩,(R u57 Z2095 57),(R (R (R Z3235 u31 31) u61 61) u64 64),Z5010⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6046,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2346 u125 125),Z3575,(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5305,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z6897 u108 108),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,(R u52 Z2668 52),Z3882⟩,⟨⟨(R u65 Z418 65),(R (R Z5417 u90 90) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1922 u69 69),(R Z7837 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2925 u116 116) u128 128),Z4654⟩,⟨⟨(R Z704 u94 94),Z5825,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z2159 u46 46) u58 58),Z3359,Z5044⟩,⟨⟨Z982,Z6358,Z982,Z982⟩,Z2411,Z3675,(R Z5187 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5366 u90 90),Z269,Z269⟩,⟨Z1712,Z7160,Z1712,Z1712⟩,(R (R Z2743 u54 54) u61 61),(R Z4150 u84 84)⟩,⟨⟨(R u76 Z470 76),Z5708,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1963,(R u121 Z2961 121),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u96 Z800 96),(R Z5852 u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,Z2210,Z3425,(R Z5067 u84 84)⟩,⟨⟨(R u30 Z1081 30),Z6502,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R Z2477 u46 46) u64 64),Z3733,(R Z5215 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20372 ok20372)
