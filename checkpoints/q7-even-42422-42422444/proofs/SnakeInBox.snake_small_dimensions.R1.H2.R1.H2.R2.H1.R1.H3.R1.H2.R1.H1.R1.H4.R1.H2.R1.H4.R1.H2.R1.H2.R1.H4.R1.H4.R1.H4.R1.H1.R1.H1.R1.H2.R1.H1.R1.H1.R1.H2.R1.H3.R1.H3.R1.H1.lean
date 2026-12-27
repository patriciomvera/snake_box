import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s27182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560715481146) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 9150639026026098540640) (lf 7449600047) (lf 7449600047)) (lf 13893198023) (lf 1080995317645164718)) (node (node (lf 1695889) (lf 8265006121918684200988) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 891787498379329544) (lf 105015642841255) (lf 105015642841255)) (lf 122609976631447) (lf 2105581)) (node (node (lf 10404224882845128286226) (lf 7084387493895012302902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 141300197744825) (lf 104465953177632) (lf 141300197744825) (lf 141300197744825)) (lf 15101305045) (lf 3457321)) (node (node (lf 15235113123) (lf 112163071557696) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 7969876249829001691198) (lf 40136939708425) (lf 40136939708425)) (lf 15503777959) (lf 3490145))) (node (node (node (lf 1409359877) (lf 136352864600136) (lf 1409359877) (lf 1409359877)) (node (lf 7583703085) (lf 630578716770140168) (lf 7583703085) (lf 7583703085)) (lf 1728595) (lf 1007735)) (node (node (lf 9731940489) (lf 117658213859356) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 7453151215494289850380) (lf 136352328261814) (lf 136352328261814)) (lf 53332287348809) (lf 3482023)) (node (node (lf 18143888236557) (lf 8265096208204882935862) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 8781442903887011250214) (lf 14161584323) (lf 14161584323)) (lf 1008928926440472734) (lf 3162431)) (node (node (lf 3288653833) (lf 136352327729216) (lf 3288653833) (lf 3288653833)) (lf 13490495625) (lf 16644964552) (lf 3342703))) (node (node (node (lf 4899020805) (lf 126458199326806) (lf 4899020805) (lf 4899020805)) (node (lf 1080969475564880016) (lf 909801896485847048) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 12544200349672429731908) (lf 8121147479)) (node (node (lf 14161207443) (lf 7822284272944942678060) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 7969687075554907602964) (lf 4362575931) (lf 4362575931)) (lf 123709622493385) (lf 3162383)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 101166478917674) (lf 117111747289283) (lf 117111747289283)) (lf 843875) (lf 3260743)) (node (node (lf 129205167022243) (lf 8855392030659290234956) (lf 129205167022243) (lf 129205167022243)) (lf 1679437) (lf 7315742797) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 7527046286976412385308) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515669) (lf 7969786148149640167432) (lf 1515669) (lf 1515669)) (lf 990910679573102740) (lf 25233924184)) (node (node (lf 954848892909928580) (lf 8634031084182186917932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405471) (lf 882787995705966614) (lf 106115691405471) (lf 106115691405471)) (lf 122060556353738) (lf 3162395)) (node (node (lf 14966841503) (lf 8634085135074296856634) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511682) (lf 972881985465417790) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1892455) (lf 3293521)) (node (node (lf 15906218155) (lf 131955086458956) (lf 15906218155) (lf 15906218155)) (lf 990904631520952460) (lf 62129856897071) (lf 123155772080156)))) (node (node (node (node (lf 548883) (lf 109964048269376) (lf 548883) (lf 548883)) (node (lf 16040468655) (lf 128658296356966) (lf 16040468655) (lf 16040468655)) (lf 16040714439) (lf 62129856716849)) (node (node (lf 113261375897744) (lf 105563585773596) (lf 113261375897744) (lf 113261375897744)) (node (lf 135802505322663) (lf 972852292208951304) (lf 135802505322663) (lf 135802505322663)) (lf 135804653068439) (lf 17249018097)) (node (node (lf 102815008792731) (lf 7527136373262611120182) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231119024) (lf 12348686368) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 14832803997) (lf 3309867)) (node (node (lf 1368103) (lf 8855392024062220468288) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 7969885260326791331908) (lf 48933703852101) (lf 48933703852101)) (lf 135805726941383) (lf 3424613))) (node (node (node (lf 4630683653) (lf 123158993305676) (lf 4630683653) (lf 4630683653)) (node (lf 91882494649641645491191824) (lf 630578719991365640) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1745107) (lf 811091)) (node (node (lf 1204243) (lf 9150638988642703196188) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 8781316788803793485836) (lf 32439015923739) (lf 32439015923739)) (lf 66526963769429) (lf 3178761)) (node (node (lf 33537319477269) (lf 8265105215404137693238) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235342531) (lf 909828290939273254) (lf 15235342531) (lf 15235342531)) (lf 53332689952801) (lf 3375425)) (node (node (lf 1400875) (lf 112163608428616) (lf 1400875) (lf 1400875)) (lf 1486230763086635074) (lf 109412288176133265261609002) (lf 3482023))) (node (node (node (lf 109960827576452) (lf 126458870415456) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499315) (lf 828753600028393480) (lf 1499315) (lf 1499315)) (lf 119311307530437) (lf 7986667575)) (node (node (lf 1220629) (lf 9150449846254446313516) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 101165002522644) (lf 4362575901) (lf 4362575901)) (lf 1008925627905638600) (lf 3293455)) (node (node (lf 6375612447) (lf 8486421110491804434490) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 909828291610361904) (lf 117111747289221) (lf 117111747289221)) (lf 7181492323) (lf 3195211)) (node (node (lf 1053944578930204834) (lf 8634040108973627719756) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 51132727140421) (lf 7584194605) (lf 3416479))) (node (node (node (lf 774704907479523460) (lf 8633850931400998748188) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 34638307581975) (lf 909828288926007304) (lf 34638307581975) (lf 34638307581975)) (lf 48934106488855) (lf 17249018073)) (node (node (lf 1252047979033059346) (lf 117659287601196) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 7084410014100092207262) (lf 972862187813208090) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 122059885199514) (lf 3293467)) (node (node (lf 87046201075363972919820304) (lf 126456320278586) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 118211393167559) (lf 107764488208452) (lf 118211393167559) (lf 118211393167559)) (lf 65427854647335) (lf 3490133)) (node (node (lf 15906218125) (lf 8634112170965712289876) (lf 15906218125) (lf 15906218125)) (lf 1062970472097415308) (lf 13503521126143398363182) (lf 1277980)))) (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (lf 62127843418185) (lf 1657386792527724592)) (node (node (lf 3288473613) (lf 8633995046589074866204) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 666609712812425228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076798002144061571222) (lf 17248952513)) (node (node (lf 12550643867) (lf 105565330604086) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 107757508788256) (lf 1597507) (lf 1597507)) (lf 1576312652513853518) (lf 3178801)) (node (node (lf 10847144912193109418018) (lf 117660629778496) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 119310502125765) (lf 16712081639) (lf 3359079))) (node (node (node (lf 13221568645) (lf 1671244) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766673) (lf 7231799291609604079624) (lf 106114751766673) (lf 106114751766673)) (lf 14430134467) (lf 2023635)) (node (node (lf 5570207763) (lf 6863008545114027376684) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276715) (lf 828753600296828940) (lf 105015911276715) (lf 105015911276715)) (lf 12691900407449987498056) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 8855446061760190873654) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 1071957877524906022) (lf 1613893) (lf 1613893)) (lf 12986944728738600517664) (lf 3547567)) (node (node (lf 10994736881380318601250) (lf 123158724870216) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 13893214411) (lf 131407411765419) (lf 3252619))) (node (node (node (lf 9887652997286160605188) (lf 1835104) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12550856883) (lf 7969741112153366380552) (lf 12550856883) (lf 12550856883)) (lf 121510599237829) (lf 16577781975)) (node (node (lf 1243039678521843716) (lf 7822338316140471222316) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 35738356244527) (lf 909808493958610964) (lf 35738356244527) (lf 35738356244527)) (lf 1117015867454554312) (lf 3227925)) (node (node (lf 4228112407) (lf 8265096210403906191418) (lf 4228112407) (lf 4228112407)) (node (lf 954873085387358340) (lf 7305793455477668479024) (lf 954873085387358340) (lf 954873085387358340)) (lf 15772442819) (lf 3342667)) (node (node (lf 26941055131661) (lf 9150593979034708475980) (lf 26941055131661) (lf 26941055131661)) (lf 100344827939109294114947140) (lf 16175177963) (lf 3383707))) (node (node (node (lf 385041) (lf 7084369465202851627036) (lf 385041) (lf 385041)) (node (lf 101717107957927) (lf 7231979435594699227144) (lf 101717107957927) (lf 101717107957927)) (lf 119311441748167) (lf 1007723)) (node (node (lf 118209782145171) (lf 123156845821996) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 101166210138144) (lf 864796144030826654) (lf 864796144030826654)) (lf 6510321693) (lf 3211553)) (node (node (lf 1368227) (lf 7527172407557188288576) (lf 1368227) (lf 1368227)) (node (lf 963883583378350274) (lf 111063023091786) (lf 963883583378350274) (lf 963883583378350274)) (lf 16040911075) (lf 3227993)) (node (node (lf 3288719399) (lf 9150639019429028773972) (lf 3288719399) (lf 3288719399)) (lf 6376005711) (lf 132507192090799) (lf 117659287601196)))) (node (node (node (node (lf 1597603) (lf 116561655005256) (lf 1597603) (lf 1597603)) (node (lf 4362477615) (lf 101166210834470) (lf 4362477615) (lf 4362477615)) (lf 101553901283135817486237712) (lf 16175194289)) (node (node (lf 5435957257) (lf 8486457122796149047324) (lf 5435957257) (lf 5435957257)) (node (lf 12953526455) (lf 828743704692031500) (lf 12953526455) (lf 12953526455)) (lf 1777753) (lf 3227907)) (node (node (lf 12550627475) (lf 7896125297933001785398) (lf 12550627475) (lf 12550627475)) (node (lf 5570617411) (lf 118753162035232) (lf 5570617411) (lf 5570617411)) (lf 15101321431) (lf 3359035)) (node (node (lf 126455515504802) (lf 126456722931776) (lf 126455515504802) (lf 126455515504802)) (lf 119310502125705) (lf 16644964582) (lf 3162479))) (node (node (node (lf 1220741) (lf 128657088397396) (lf 1220741) (lf 1220741)) (node (lf 864788446912544912) (lf 765686706262507528) (lf 864788446912544912) (lf 864788446912544912)) (lf 1744981) (lf 1728691)) (node (node (lf 12013707411) (lf 7527109346167288709164) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454634) (lf 882806691430170636) (lf 104466155454634) (lf 104466155454634)) (lf 136903762043093) (lf 3244301)) (node (node (lf 120956816408724) (lf 131953610063926) (lf 120956816408724) (lf 120956816408724)) (node (lf 5704884293) (lf 891803991053746214) (lf 5704884293) (lf 5704884293)) (lf 140752589668572) (lf 3342661)) (node (node (lf 129204227498147) (lf 7896161338824648720460) (lf 129204227498147) (lf 129204227498147)) (lf 15772262603) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 112709673787525) (lf 1917034) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824083) (lf 828759097586614280) (lf 12550824083) (lf 12550824083)) (lf 990910679573217476) (lf 2039929)) (node (node (lf 10537312389) (lf 8855355984270085161004) (lf 10537312389) (lf 10537312389)) (node (lf 96111964126363120197550110) (lf 101165136740374) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14967005387) (lf 3227927)) (node (node (lf 12819095707) (lf 9150539925943575281722) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 972874282441506864) (lf 56630687899719) (lf 56630687899719)) (lf 195720318304324) (lf 3178833)) (node (node (lf 11068532865974057410572) (lf 126457528238156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 121509793849485) (lf 16175177901) (lf 109961632350236))) (node (node (node (lf 647215) (lf 7822257242551085383708) (lf 647215) (lf 647215)) (node (lf 135802505339063) (lf 7305793433487435923464) (lf 135802505339063) (lf 135802505339063)) (lf 135804250415303) (lf 893021)) (node (node (lf 117659959222418) (lf 9150638997438796218412) (lf 117659959222418) (lf 117659959222418)) (node (lf 1441187619047702576) (lf 1071947978161569824) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1843421) (lf 3211559)) (node (node (lf 11476983971) (lf 7822338327135587500096) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575865442498) (lf 122058139484240) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16040911047) (lf 3277151)) (node (node (lf 4228243499) (lf 126458199326806) (lf 4228243499) (lf 4228243499)) (lf 7449731147) (lf 1080995317913796814) (lf 136350985551916))))) (node (node (node (node (node (lf 286725) (lf 123157785346106) (lf 286725) (lf 286725)) (node (lf 11879702699) (lf 128657893703776) (lf 11879702699) (lf 11879702699)) (lf 14966972619) (lf 1076488969238724782)) (node (node (lf 1433759) (lf 8486367050803601473564) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 7969885227341442498568) (lf 105015642841239) (lf 105015642841239)) (lf 118211661586583) (lf 2105565)) (node (node (lf 1270031589472165906) (lf 7822257256844736544822) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 141300197744817) (lf 107764488110112) (lf 141300197744817) (lf 141300197744817)) (lf 15101305037) (lf 3522857)) (node (node (lf 1417379) (lf 7896161332227578953792) (lf 1417379) (lf 1417379)) (node (lf 48933703852103) (lf 891817185193279550) (lf 48933703852103) (lf 48933703852103)) (lf 131407143526599) (lf 3514795))) (node (node (node (lf 4630585349) (lf 1638472) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 7231754255613330292744) (lf 62126769446957) (lf 62126769446957)) (lf 5839167571) (lf 974947)) (node (node (lf 11879456909) (lf 8634085118581622439964) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 666609716033650700) (lf 1531963) (lf 1531963)) (lf 66526963769431) (lf 3514795)) (node (node (lf 33537319477275) (lf 8634031089679745056822) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235326147) (lf 855785095410728998) (lf 15235326147) (lf 15235326147)) (lf 1843297) (lf 3277119)) (node (node (lf 19864616998) (lf 7822338331533634011208) (lf 19864616998) (lf 19864616998)) (lf 14564270217) (lf 1925227) (lf 3375473))) (node (node (node (lf 4899086345) (lf 131955757547606) (lf 4899086345) (lf 4899086345)) (node (lf 1080969475564863632) (lf 74772159660040) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 12544200349672429731860) (lf 8121147447)) (node (node (lf 12013756563) (lf 8265006130714777223212) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 101165002129428) (lf 4094124077) (lf 4094124077)) (lf 136904298930389) (lf 3211535)) (node (node (lf 2214846491) (lf 7822338323837052616762) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 1071957877793341482) (lf 117111747322053) (lf 117111747322053)) (lf 876643) (lf 3293511)) (node (node (lf 837765199746654370) (lf 9150539935839179931724) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535388921925) (lf 7315742765) (lf 3219847))) (node (node (node (lf 112710479093893) (lf 7822194192156302082076) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349489300) (lf 855785093397463048) (lf 12349489300) (lf 12349489300)) (lf 1761367) (lf 17249018103)) (node (node (lf 1237015) (lf 8855392013067104190508) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 7969876227838769135638) (lf 106115691372703) (lf 106115691372703)) (lf 122060556353690) (lf 3195163)) (node (node (lf 53330676293661) (lf 8855446063959214129210) (lf 53330676293661) (lf 53330676293661)) (node (lf 113812943986883) (lf 1071961177267748926) (lf 113812943986883) (lf 113812943986883)) (lf 61029808365639) (lf 3342673)) (node (node (lf 11879686285) (lf 8486511196778003169364) (lf 11879686285) (lf 11879686285)) (lf 1062962225558880396) (lf 13503521126143666995246) (lf 128653330300956)))) (node (node (node (node (lf 548899) (lf 116561118134336) (lf 548899) (lf 548899)) (node (lf 11745452199) (lf 131956831289446) (lf 11745452199) (lf 11745452199)) (lf 16040845519) (lf 62129722499121)) (node (node (lf 1187857) (lf 7822338307344378200092) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 8781623031379431981064) (lf 135802505322647) (lf 135802505322647)) (lf 135804116066455) (lf 17249018081)) (node (node (lf 10671595675) (lf 7822284278442500816950) (lf 10671595675) (lf 10671595675)) (node (lf 140750441922744) (lf 118759604551712) (lf 140750441922744) (lf 140750441922744)) (lf 14832738461) (lf 3326251)) (node (node (lf 3691372583) (lf 9150539929242110165056) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 972885277557784644) (lf 44535120437257) (lf 44535120437257)) (lf 135805726941351) (lf 3457381))) (node (node (node (lf 9463472261) (lf 128656551526476) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 7231790284410349322248) (lf 106114751783085) (lf 106114751783085)) (lf 14295916739) (lf 811059)) (node (node (lf 1543675923) (lf 128653330300956) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 7969687071156861091852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66526426865737) (lf 3211529)) (node (node (lf 51129505521685) (lf 117659958689846) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161633475) (lf 101166210482214) (lf 14161633475) (lf 14161633475)) (lf 53332555735073) (lf 3408193)) (node (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (lf 12175328513094859710530) (lf 109412288167125515646877738) (lf 3359091))) (node (node (node (lf 13422895236) (lf 128657893703776) (lf 13422895236) (lf 13422895236)) (node (lf 1532083) (lf 7231871349203642138632) (lf 1532083) (lf 1532083)) (lf 119311307530389) (lf 16712130791)) (node (node (lf 1243008891726479364) (lf 105564659515436) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4094009373) (lf 7305793440084505690132) (lf 4094009373) (lf 4094009373)) (lf 1117015867454570708) (lf 3326223)) (node (node (lf 2080595991) (lf 8633995063081749282874) (lf 2080595991) (lf 2080595991)) (node (lf 954875284611965122) (lf 101166881570864) (lf 954875284611965122) (lf 954875284611965122)) (lf 15772475619) (lf 3244363)) (node (node (lf 1053944579064422562) (lf 117661435084876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535388872717) (lf 893005) (lf 3441021))) (node (node (node (lf 918820095555379332) (lf 9150359765465805717532) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65425170161703) (lf 101164197216264) (lf 65425170161703) (lf 65425170161703)) (lf 52232641470535) (lf 17249018041)) (node (node (lf 1252047979033116695) (lf 8486511174787770613804) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 864796144299327662) (lf 828753601236353050) (lf 864796144299327662) (lf 864796144299327662)) (lf 1810525) (lf 3326235)) (node (node (lf 10625756967207516225552) (lf 128655343566906) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127008023060679) (lf 909835988728627270) (lf 127008023060679) (lf 127008023060679)) (lf 13208400242012121219142) (lf 3359063)) (node (node (lf 1062946280693907596) (lf 8855473099850629562452) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1695823) (lf 13503516619794991923246) (lf 105564659515436)))) (node (node (node (node (lf 1597573) (lf 136352327729216) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (lf 62128917192781) (lf 16175194349)) (node (node (lf 5435957261) (lf 8855355975473992138780) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 6124985642184786214924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076770979996205891734) (lf 17248821441)) (node (node (lf 102815008776339) (lf 8265042165009354391606) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 972885277557686304) (lf 4765294659) (lf 4765294659)) (lf 12913153249393488019486) (lf 3309873)) (node (node (lf 100617059360931) (lf 8486511185782886891584) (lf 100617059360931) (lf 100617059360931)) (lf 13490512069) (lf 16175128777) (lf 3457383))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 7305586267904576503816) (lf 132504104607917) (lf 132504104607917)) (lf 14430134419) (lf 2023603)) (node (node (lf 1812127763) (lf 7084369473998944649260) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 828759097855049740) (lf 105015911276699) (lf 105015911276699)) (lf 12691900407449987481672) (lf 3326217)) (node (node (lf 86322065875085) (lf 123157516910646) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 7305793449980110340134) (lf 46734412161093) (lf 46734412161093)) (lf 12986944727638820388896) (lf 3178821)) (node (node (lf 102816082665643) (lf 128656283091016) (lf 102816082665643) (lf 102816082665643)) (lf 129206509478091) (lf 1071986469458690250) (lf 3375481))) (node (node (node (lf 9887797112474236461060) (lf 136354877866086) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12282388643) (lf 6494019600652427411464) (lf 12282388643) (lf 12282388643)) (lf 121510599237781) (lf 16577781943)) (node (node (lf 10537312403) (lf 8265060173910305767468) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244511) (lf 101165136347158) (lf 35738356244511) (lf 35738356244511)) (lf 14967087307) (lf 3277077)) (node (node (lf 6375596055) (lf 8486457139288823463994) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 882802289357127728) (lf 954875284410613892) (lf 954875284410613892)) (lf 15772442787) (lf 3375437)) (node (node (lf 33538124898317) (lf 123158993305676) (lf 33538124898317) (lf 33538124898317)) (lf 100344827939107644646129676) (lf 15906726093) (lf 94568469331996))) (node (node (node (lf 647185) (lf 8486322014807327686684) (lf 647185) (lf 647185)) (node (lf 101717107957911) (lf 7305766411889671651336) (lf 101717107957911) (lf 101717107957911)) (lf 119311441748119) (lf 1007675)) (node (node (lf 118209782210711) (lf 8634112148975479734316) (lf 118209782210711) (lf 118209782210711)) (node (lf 860289795624386718) (lf 891803990382395424) (lf 860289795624386718) (lf 860289795624386718)) (lf 6241820749) (lf 3244321)) (node (node (lf 1400995) (lf 7822320312737077985344) (lf 1400995) (lf 1400995)) (node (lf 1035941177416278210) (lf 972888582535184458) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15504007367) (lf 3277145)) (node (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 7449747535) (lf 132507192058063) (lf 123156845821996)))) (node (node (node (node (lf 106663500726404) (lf 117661166649416) (lf 106663500726404) (lf 106663500726404)) (node (lf 7583703087) (lf 101166881923120) (lf 7583703087) (lf 7583703087)) (lf 101553901350691461298487312) (lf 16175177905)) (node (node (lf 3288604689) (lf 8634031075386093895708) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 7010429357724455305228) (lf 16711622839) (lf 16711622839)) (lf 53332287348821) (lf 3318163)) (node (node (lf 837756402579759250) (lf 8265060179407863906358) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6644359235) (lf 130849266335776) (lf 6644359235) (lf 6644359235)) (lf 123710025162959) (lf 3391803)) (node (node (lf 126456052375714) (lf 9150639008433912496192) (lf 126456052375714) (lf 126456052375714)) (lf 13490512009) (lf 16108011720) (lf 3244399))) (node (node (node (lf 13221666949) (lf 136353669906516) (lf 13221666949) (lf 13221666949)) (node (lf 1080969475564880044) (lf 101164196823048) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 51132995625029) (lf 135255098540210)) (node (node (lf 14161191059) (lf 7822257251347178405932) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454618) (lf 909828289194442764) (lf 104466155454618) (lf 104466155454618)) (lf 123709622509769) (lf 3260685)) (node (node (lf 120956816408716) (lf 136351656640566) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926090784102505085681668) (lf 972868784883367974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 140752589668568) (lf 3162439)) (node (node (lf 129205167038635) (lf 8265096220299510841420) (lf 129205167038635) (lf 129205167038635)) (lf 15772278987) (lf 1071985919098699946) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 1966192) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515699) (lf 7231916385199915925512) (lf 1515699) (lf 1515699)) (lf 990910679573217428) (lf 206716307161176)) (node (node (lf 117108525670533) (lf 112161729380396) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732417495893935505438) (lf 972878684648833046) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 14967005339) (lf 3277079)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512367419458) (lf 882809992917844030) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 23891640418) (lf 3211601)) (node (node (lf 11879686315) (lf 8855491109851092566092) (lf 11879686315) (lf 11879686315)) (lf 121509793800333) (lf 15906480301) (lf 112160655638556))) (node (node (node (lf 1216014783430770704) (lf 102265050841116) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 101717107859607) (lf 7453367386077380771848) (lf 101717107859607) (lf 101717107859607)) (lf 119311441649815) (lf 892989)) (node (node (lf 117659959279767) (lf 128654404042796) (lf 117659959279767) (lf 117659959279767)) (node (lf 1441187619047702560) (lf 93463857414176) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1810645) (lf 3227943)) (node (node (lf 12013854883) (lf 7896125303430559924288) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 130854232637520) (lf 1646665) (lf 1646665)) (lf 16040911015) (lf 3318163)) (node (node (lf 7449468971) (lf 8634112177562782056544) (lf 7449468971) (lf 7449468971)) (lf 6375989319) (lf 1080995317913796782) (lf 1409068))))) (node (node (node (node (node (lf 548869) (lf 136351925076026) (lf 548869) (lf 548869)) (node (lf 11879702695) (lf 131956428636256) (lf 11879702695) (lf 11879702695)) (lf 16040714443) (lf 1974385)) (node (node (lf 1695903) (lf 8633941003393546321948) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 909801896888844296) (lf 100617327796375) (lf 100617327796375)) (lf 135804653068487) (lf 1941725)) (node (node (lf 1270046982769180699) (lf 8264979114614571089974) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 141300197695665) (lf 108863999754272) (lf 141300197695665) (lf 141300197695665)) (lf 15101304989) (lf 3195179)) (node (node (lf 1417349) (lf 8265096213702441074752) (lf 1417349) (lf 1417349)) (node (lf 44535120453641) (lf 972881979022901310) (lf 44535120453641) (lf 44535120453641)) (lf 131407143526567) (lf 3375461))) (node (node (node (lf 1409392645) (lf 116561923440716) (lf 1409392645) (lf 1409392645)) (node (lf 4362477585) (lf 7305541231908302716936) (lf 4362477585) (lf 4362477585)) (lf 5839151123) (lf 974931)) (node (node (lf 11879456905) (lf 123155772080156) (lf 11879456905) (lf 11879456905)) (node (lf 33539064422427) (lf 7969660049559096819724) (lf 33539064422427) (lf 33539064422427)) (lf 66526426882121) (lf 3547567)) (node (node (lf 15944730714125) (lf 8855392018564662329398) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 882806693175001126) (lf 13624729795) (lf 13624729795)) (lf 53332690018385) (lf 3309887)) (node (node (lf 19864535048) (lf 8265060189303468556360) (lf 19864535048) (lf 19864535048)) (lf 972888033719779464) (lf 59930564976683) (lf 3441009))) (node (node (node (lf 1188989885118226436) (lf 136353804124246) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1466419) (lf 972852292208558088) (lf 1466419) (lf 1466419)) (lf 12544200348022960848916) (lf 7986798679)) (node (node (lf 14161240211) (lf 8486367059599694495788) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 972858889278324756) (lf 4094124061) (lf 4094124061)) (lf 136903762026697) (lf 3244303)) (node (node (lf 2214846487) (lf 7896125300132025040954) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 855785096081817648) (lf 112713432342661) (lf 112713432342661)) (lf 811075) (lf 3342663)) (node (node (lf 1053937981860438178) (lf 116561923440716) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535388921869) (lf 925805) (lf 3375485))) (node (node (node (lf 112711552835717) (lf 8264916049926136627228) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 882806691161735176) (lf 1499191) (lf 1499191)) (lf 52232775721031) (lf 16712130777)) (node (node (lf 1252030385236402194) (lf 116559775957036) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015911309487) (lf 891795194960723990) (lf 105015911309487) (lf 105015911309487)) (lf 122060556288154) (lf 3244315)) (node (node (lf 10625612834976808796176) (lf 9150593969139103825978) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 118210990497987) (lf 891820490707484740) (lf 118210990497987) (lf 118210990497987)) (lf 56631493189671) (lf 3391829)) (node (node (lf 15906250925) (lf 9150593983432754987092) (lf 15906250925) (lf 15906250925)) (lf 1062970472097464460) (lf 110620845065368920025317422) (lf 131951865233436)))) (node (node (node (node (lf 1161964990027153412) (lf 123158187999296) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 62128917192783) (lf 1657386792662171728)) (node (node (lf 1140957193) (lf 8265060165114212745244) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 5534689831825006821388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076798002144061571270) (lf 17249018049)) (node (node (lf 102814874558611) (lf 8486367065097252634678) (lf 102814874558611) (lf 102814874558611)) (node (lf 140750441922736) (lf 122058139484192) (lf 140750441922736) (lf 140750441922736)) (lf 1826911) (lf 3391789)) (node (node (lf 6912598055) (lf 116561118134336) (lf 6912598055) (lf 6912598055)) (node (lf 48933166948361) (lf 972886377069412422) (lf 48933166948361) (lf 48933166948361)) (lf 131407143297191) (lf 3506533))) (node (node (node (lf 10000343173) (lf 131955086458956) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 7305577260705321746440) (lf 132503030849709) (lf 132503030849709)) (lf 14295916691) (lf 13651140118577370775602)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 101164465258508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66526963769417) (lf 3227913)) (node (node (lf 33537319477261) (lf 8486511180285328752694) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235375299) (lf 972878685722574886) (lf 15235375299) (lf 15235375299)) (lf 53332287299617) (lf 3440961)) (node (node (lf 10994520702001000833058) (lf 8634040106774604464200) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1486246156383649867) (lf 131407411962059) (lf 3391859))) (node (node (node (lf 109960827576452) (lf 131956428636256) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466531) (lf 7305658325498614562824) (lf 1466531) (lf 1466531)) (lf 121510330785989) (lf 16712130775)) (node (node (lf 10182981046450943836164) (lf 8265042159511796252716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 882786896194338836) (lf 1564735) (lf 1564735)) (lf 1117012018962530504) (lf 3178773)) (node (node (lf 4228112411) (lf 8855355991966666555450) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 972878686393663536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15504007363) (lf 3260747)) (node (node (lf 1417261) (lf 8486511192379956658252) (lf 1417261) (lf 1417261)) (lf 59928820162573) (lf 892973) (lf 3473789))) (node (node (node (lf 918828891648401540) (lf 94568469331996) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512784544503578662) (lf 972878683709308936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 52232641372183) (lf 16711884985)) (node (node (lf 10256777044239291965458) (lf 8855446056262632734764) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 864796144299327646) (lf 101165405175834) (lf 864796144299327646) (lf 864796144299327646)) (lf 6510321749) (lf 3490077)) (node (node (lf 1335331) (lf 131953878499386) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 108863999836230) (lf 127008023044291) (lf 127008023044291)) (lf 13208400242012121219110) (lf 3490135)) (node (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (lf 5436465227) (lf 132507192090855) (lf 112161729380396)))) (node (node (node (node (lf 1335443) (lf 1572928) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 666609718919331852) (lf 16040583343) (lf 16040583343)) (lf 62128917192777) (lf 132507192107185)) (node (node (lf 2214731785) (lf 112160655638556) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 6272559594774731063308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076798002144061472918) (lf 1157561459784024256)) (node (node (lf 10671579283) (lf 109963377180726) (lf 10671579283) (lf 10671579283)) (node (lf 5033730115) (lf 108857020432416) (lf 5033730115) (lf 5033730115)) (lf 1576312652513787934) (lf 3359031)) (node (node (lf 127005875298467) (lf 9150593972437638709312) (lf 127005875298467) (lf 127005875298467)) (lf 110514274869385) (lf 16711999689) (lf 3359083))) (node (node (node (lf 1155205) (lf 123159530176596) (lf 1155205) (lf 1155205)) (node (lf 132503030833297) (lf 675614716265152520) (lf 132503030833297) (lf 132503030833297)) (lf 1728707) (lf 1859795)) (node (node (lf 10134659219) (lf 8264961094718503436332) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 792710505600253964) (lf 105015911211163) (lf 105015911211163)) (lf 123709622509781) (lf 3178765)) (node (node (lf 121506572230805) (lf 126456051843126) (lf 121506572230805) (lf 121506572230805)) (node (lf 5167980613) (lf 882796791798988838) (lf 5167980613) (lf 5167980613)) (lf 1153045214564942040) (lf 3195205)) (node (node (lf 129204361732267) (lf 131954818023496) (lf 129204361732267) (lf 129204361732267)) (lf 13758980291) (lf 1071986469458690218) (lf 3408249))) (node (node (node (lf 9887797121270329483268) (lf 1884262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 828755799051681800) (lf 12282388627) (lf 12282388627)) (lf 119311307415701) (lf 16577650871)) (node (node (lf 117108525670547) (lf 8486421102795223040044) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356211759) (lf 828753600967917590) (lf 35738356211759) (lf 35738356211759)) (lf 14967087259) (lf 3162391)) (node (node (lf 6375858207) (lf 8634031091878768312378) (lf 6375858207) (lf 6375858207)) (node (lf 954875284611965060) (lf 7969876242132420296752) (lf 954875284611965060) (lf 954875284611965060)) (lf 1053968771877191842) (lf 3391821)) (node (node (lf 11068532865974057410602) (lf 8634112166567665778764) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 100344827939109294114897932) (lf 15906726061) (lf 100066027552796))) (node (node (node (lf 385055) (lf 100066027552796) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 855758701360300040) (lf 105015777091751) (lf 105015777091751)) (lf 122610110881991) (lf 1007725)) (node (node (lf 100066162565266) (lf 126455380754476) (lf 100066162565266) (lf 100066162565266)) (node (lf 1581121) (lf 909818389160312864) (lf 1581121) (lf 1581121)) (lf 6241820701) (lf 3277089)) (node (node (lf 1466531) (lf 8265042170506912530496) (lf 1466531) (lf 1466531)) (node (lf 1035945575462789314) (lf 1071967774337515594) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15504007335) (lf 3342681)) (node (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 5302214727) (lf 131407411994831) (lf 128654404042796)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (node (lf 62126769446959) (lf 12349038672) (lf 62126769446959) (lf 62126769446959)) (lf 101553901350691461298454544) (lf 17248952497)) (node (node (lf 5436088337) (lf 8855392004271011168284) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 7231790286609372577804) (lf 136902151184567) (lf 136902151184567)) (lf 48934106603593) (lf 3350935)) (node (node (lf 1286173) (lf 8486421108292781178934) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 828755801064947750) (lf 13356277955) (lf 13356277955)) (lf 14967038159) (lf 3440955)) (node (node (lf 126456052433063) (lf 128655746220096) (lf 126456052433063) (lf 126456052433063)) (lf 14564270277) (lf 16644882632) (lf 3285391))) (node (node (node (lf 1613957) (lf 1736788) (lf 1613957) (lf 1613957)) (node (lf 1080961229026328720) (lf 882780298318970888) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 51133264076869) (lf 2023543)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (node (lf 104466155389082) (lf 101164465651724) (lf 104466155389082) (lf 104466155389082)) (lf 136904298930391) (lf 3293453)) (node (node (lf 990878240020267148) (lf 7527136375461634375738) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342723) (lf 828759099868315690) (lf 112713432342723) (lf 112713432342723)) (lf 140752589652184) (lf 3211591)) (node (node (lf 102816082649251) (lf 8486457149184428113996) (lf 102816082649251) (lf 102816082649251)) (lf 15772246211) (lf 7584194667) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 2031736) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606357) (lf 7305703361494888349704) (lf 12416606357) (lf 12416606357)) (lf 972894631594852500) (lf 25233924214)) (node (node (lf 14295474325) (lf 7896161321232462676012) (lf 14295474325) (lf 14295474325)) (node (lf 106115691405495) (lf 1071957876451164182) (lf 106115691405495) (lf 106115691405495)) (lf 14966939803) (lf 3293463)) (node (node (lf 12819095703) (lf 117660227125306) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347394) (lf 891817192172601406) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 23891558468) (lf 3244369)) (node (node (lf 97318390292621) (lf 9150639015030982262860) (lf 97318390292621) (lf 97318390292621)) (lf 130305886822541) (lf 1957999) (lf 116558702215196))) (node (node (node (lf 1302673) (lf 7527136358968959959068) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 882780299124572168) (lf 135802102669479) (lf 135802102669479)) (lf 135804250415255) (lf 761917)) (node (node (lf 963870386419851410) (lf 131952938975276) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1441187618913386528) (lf 101166881308704) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1810637) (lf 3309863)) (node (node (lf 15235080355) (lf 8265060184905422045248) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 7305793463174249873470) (lf 44535120453701) (lf 44535120453701)) (lf 16577781959) (lf 3342687)) (node (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (lf 7449731143) (lf 8855513644349823500462) (lf 116560447045686))))) (node (node (node (node (node (lf 286739) (lf 1523770) (lf 286739) (lf 286739)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (lf 14966972615) (lf 62129856946257)) (node (node (lf 1695919) (lf 9150449837458353291292) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 7969903241739952013320) (lf 105015642742935) (lf 105015642742935)) (lf 122609976533143) (lf 17181802716)) (node (node (lf 1270046982769172498) (lf 102266795671606) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 106115624272048) (lf 111063023042592) (lf 106115624272048) (lf 106115624272048)) (lf 14832804045) (lf 3260715)) (node (node (lf 11544051844) (lf 8486457142587358347328) (lf 11544051844) (lf 11544051844)) (node (lf 48933166964745) (lf 891820483728162884) (lf 48933166964745) (lf 48933166964745)) (lf 127008828350631) (lf 3391845))) (node (node (node (lf 4630618117) (lf 117661435084876) (lf 4630618117) (lf 4630618117)) (node (lf 7583834161) (lf 7453115184498247565320) (lf 7583834161) (lf 7583834161)) (lf 14430150867) (lf 1007715)) (node (node (lf 96766755176584) (lf 126454307012636) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638576050203) (lf 8191020978444014092300) (lf 34638576050203) (lf 34638576050203)) (lf 53332287332425) (lf 3383707)) (node (node (lf 18143888187405) (lf 116560447045686) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 891813892429758502) (lf 14161600707) (lf 14161600707)) (lf 53332690018337) (lf 3350935)) (node (node (lf 19864616968) (lf 8633995070778330677320) (lf 19864616968) (lf 19864616968)) (lf 1663051) (lf 61030076604459) (lf 3457393))) (node (node (node (lf 9664798852) (lf 1753174) (lf 9664798852) (lf 9664798852)) (node (lf 3959873587) (lf 1071931485487104008) (lf 3959873587) (lf 3959873587)) (lf 12544200349672429617172) (lf 7986798647)) (node (node (lf 7748434236364146507923) (lf 8633941012189639344172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 828753600833699860) (lf 4362575917) (lf 4362575917)) (lf 136904298930377) (lf 3260687)) (node (node (lf 4228128799) (lf 8265060181606887161914) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 882806693846089776) (lf 117111478853765) (lf 117111478853765)) (lf 811043) (lf 3162443)) (node (node (lf 1053944579064430763) (lf 8265105227498765598796) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 42336231399437) (lf 7584194637) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 8486276978811053899804) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 891813890416492552) (lf 34638307680295) (lf 34638307680295)) (lf 52232775720983) (lf 16712130745)) (node (node (lf 1252047977422446610) (lf 8265105209906579554348) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105015911309471) (lf 972859988790345750) (lf 105015911309471) (lf 105015911309471)) (lf 120960373571738) (lf 3277083)) (node (node (lf 10625756950164884652048) (lf 123157785346106) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007083520195) (lf 909834889216999492) (lf 127007083520195) (lf 127007083520195)) (lf 61029808136231) (lf 3424597)) (node (node (lf 130304007577741) (lf 123159530176596) (lf 130304007577741) (lf 130304007577741)) (lf 8707854107422429315212) (lf 13503521126143666798638) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 128655746220096) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (lf 53331750395977) (lf 1657386792662171696)) (node (node (lf 2214731789) (lf 8486421093999130017820) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 5682263784414951669772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8191327264458147414166) (lf 17248952545)) (node (node (lf 10537361555) (lf 8855301946572114755638) (lf 10537361555) (lf 10537361555)) (node (lf 140750441873584) (lf 891820483057057824) (lf 140750441873584) (lf 140750441873584)) (lf 53332690001951) (lf 3522861)) (node (node (lf 6912663591) (lf 8265105220901695832128) (lf 6912663591) (lf 6912663591)) (lf 48933703852041) (lf 9076870067985174806694) (lf 3539301))) (node (node (node (lf 1122437) (lf 136353133035596) (lf 1122437) (lf 1122437)) (node (lf 132504104607919) (lf 666607517010395144) (lf 132504104607919) (lf 132504104607919)) (lf 1761491) (lf 2023651)) (node (node (lf 3422724115) (lf 136349911810076) (lf 3422724115) (lf 3422724115)) (node (lf 94905178115550791936065562) (lf 972854491231813644) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12691792317210438565960) (lf 3260681)) (node (node (lf 51129505521677) (lf 8634085132875273601078) (lf 51129505521677) (lf 51129505521677)) (node (lf 8338874188302428700867) (lf 999900283486847014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 12986944728738600517712) (lf 3522881)) (node (node (lf 10994736874783114616866) (lf 117661166649416) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1486246156383641666) (lf 131407411962027) (lf 3506547))) (node (node (node (lf 1155085) (lf 136354475212896) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 747672310303211528) (lf 1466515) (lf 1466515)) (lf 117112149942421) (lf 16712130743)) (node (node (lf 1243039678052057092) (lf 109962706092076) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356244535) (lf 891794095449096212) (lf 35738356244535) (lf 35738356244535)) (lf 1117015867454570696) (lf 3195157)) (node (node (lf 6375596059) (lf 112162668904506) (lf 6375596059) (lf 6375596059)) (node (lf 918844288368394372) (lf 1071957878195994672) (lf 918844288368394372) (lf 918844288368394372)) (lf 15504007331) (lf 3293515)) (node (node (lf 33538393350187) (lf 8634085144969901506636) (lf 33538393350187) (lf 33538393350187)) (lf 51132458639373) (lf 7315497005) (lf 3506557))) (node (node (node (lf 918828892453707908) (lf 6863008536317934354460) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091763) (lf 1071957875511640072) (lf 105015777091763) (lf 105015777091763)) (lf 103367511432038939215151126) (lf 1153058410315055288)) (node (node (lf 100615985488019) (lf 9150593961442522431532) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144299262110) (lf 765703198936973344) (lf 864796144299262110) (lf 864796144299262110)) (lf 6510321741) (lf 3178785)) (node (node (lf 2886000675) (lf 136351925076026) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 972886383511928902) (lf 127008023109831) (lf 127008023109831)) (lf 13208400238163494748198) (lf 3178841)) (node (node (lf 3288719403) (lf 8855491114249139077204) (lf 3288719403) (lf 3288719403)) (lf 5436465223) (lf 132507192090831) (lf 116559775957036)))) (node (node (node (node (lf 1597587) (lf 112163608428616) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 792724802137096230) (lf 1450033) (lf 1450033)) (lf 101553310987325458780586000) (lf 17248952559)) (node (node (lf 3288473609) (lf 8265096193911231774748) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 6493920523659648335884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076798001593970114710) (lf 3162371)) (node (node (lf 12550660251) (lf 7822338321638029361206) (lf 12550660251) (lf 12550660251)) (node (lf 5033746499) (lf 111056043720736) (lf 5033746499) (lf 5033746499)) (lf 12913153249393488019486) (lf 3522871)) (node (node (lf 100067236438178) (lf 123158187999296) (lf 100067236438178) (lf 100067236438178)) (lf 14564270279) (lf 16712081609) (lf 3457387))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607889) (lf 7969669054559328321544) (lf 132504104607889) (lf 132504104607889)) (lf 1728659) (lf 1859763)) (node (node (lf 10403094675) (lf 100067101294636) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 855785093665898508) (lf 102816351084699) (lf 102816351084699)) (lf 119311441764553) (lf 3195149)) (node (node (lf 121506572181645) (lf 128655075131446) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704851525) (lf 7969876236634862157862) (lf 5704851525) (lf 5704851525)) (lf 123709958095064) (lf 3227973)) (node (node (lf 102815948431523) (lf 136352864600136) (lf 102815948431523) (lf 102815948431523)) (lf 129206375243971) (lf 1071986469458493610) (lf 3424633))) (node (node (node (lf 9887797121271134814221) (lf 131957099724906) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12550824099) (lf 7969759126551875895304) (lf 12550824099) (lf 12550824099)) (lf 121510330671253) (lf 1117028512710705334)) (node (node (lf 14295408787) (lf 8633995055385167888428) (lf 14295408787) (lf 14295408787)) (node (lf 34638576148527) (lf 855785094336987158) (lf 34638576148527) (lf 34638576148527)) (lf 14832722075) (lf 3211543)) (node (node (lf 10671579287) (lf 8855392020763685584954) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 891809488611885104) (lf 1630279) (lf 1630279)) (lf 7315677253) (lf 3457357)) (node (node (lf 11068532859376786292748) (lf 8855473095452583051340) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 112713566560397) (lf 16175177933) (lf 102265050841116))) (node (node (node (lf 647199) (lf 7084387479601361141788) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 7969849198544423469064) (lf 105015777091735) (lf 105015777091735)) (lf 122610110881943) (lf 1007709)) (node (node (lf 117658348609682) (lf 8855491092258906521644) (lf 117658348609682) (lf 117658348609682)) (node (lf 35738356162593) (lf 91264834125856) (lf 35738356162593) (lf 35738356162593)) (lf 6241755165) (lf 3326241)) (node (node (lf 1859747) (lf 9150485886046581620800) (lf 1859747) (lf 1859747)) (node (lf 1035945575865450695) (lf 118759604551760) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16577847527) (lf 3162463)) (node (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (lf 6375989323) (lf 131407411994799) (lf 131952938975276)))) (node (node (node (node (lf 872488965) (lf 131954818023496) (lf 872488965) (lf 872488965)) (node (lf 4362477613) (lf 5460866824533992112136) (lf 4362477613) (lf 4362477613)) (lf 101553901350691461164236816) (lf 1153054011731837104)) (node (node (lf 5436219409) (lf 116558702215196) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 7305577262904345001996) (lf 16711688377) (lf 16711688377)) (lf 66526426882133) (lf 3449251)) (node (node (lf 18143888236565) (lf 112162400469046) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 828759099599880230) (lf 13624713411) (lf 13624713411)) (lf 14967038111) (lf 3473723)) (node (node (lf 1035927981531652258) (lf 131954281152576) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 119310502109321) (lf 136355549855944) (lf 3309935))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (node (lf 8855301943827497320592) (lf 891787497707929608) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 48933972254741) (lf 8121147495)) (node (node (lf 12013723795) (lf 7527136367765052981292) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 972878683977744396) (lf 102816283967642) (lf 102816283967642)) (lf 136903762043081) (lf 3326221)) (node (node (lf 120956816359564) (lf 7822284280641524072506) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111478853827) (lf 891813892698193962) (lf 117111478853827) (lf 117111478853827)) (lf 1859683) (lf 3227975)) (node (node (lf 129205167055019) (lf 8634031101774372962380) (lf 129205167055019) (lf 129205167055019)) (lf 1053955576194228418) (lf 893035) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 7084324429206577840156) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466517) (lf 792708306576998408) (lf 1466517) (lf 1466517)) (lf 990909030104334484) (lf 206716307161176)) (node (node (lf 14295408773) (lf 8265096202707324796972) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405487) (lf 7305793441184017317910) (lf 106115691405487) (lf 106115691405487)) (lf 14161633435) (lf 3326231)) (node (node (lf 14966579351) (lf 8486511182484352008250) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504854519879) (lf 104465953325118) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 23891640388) (lf 3260753)) (node (node (lf 11611234445) (lf 128656551526476) (lf 11611234445) (lf 11611234445)) (lf 1062970472097464516) (lf 62129856929895) (lf 117658213859356))) (node (node (node (lf 1433745) (lf 7822284264148849655836) (lf 1433745) (lf 1433745)) (node (lf 135802102669463) (lf 7969876220142187741192) (lf 135802102669463) (lf 135802102669463)) (lf 122609976631495) (lf 1711434935858593852)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 891809487940616224) (lf 106115691389105) (lf 106115691389105)) (lf 1810589) (lf 3326247)) (node (node (lf 12013887651) (lf 8633995066380284166208) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 882809985938522174) (lf 48933166964805) (lf 48933166964805)) (lf 16577781927) (lf 3440993)) (node (node (lf 7449468967) (lf 8855491120846208843872) (lf 7449468967) (lf 7449468967)) (lf 7449862223) (lf 1080995317913600174) (lf 1490998))))))
set_option maxRecDepth 524288 in
private def p27182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ee604c8ca48f630fc464647a9815a32023d0c14501cd1e7e1f78c9c8b5719c42d545a98ce216a2155c67305550abe33982ae855b19cc156479d858e2e423c4c7b90f111e663e487c68eab1f243aa470d8f921c32006c7b100191dc63d887708da31ec436847838f82324a34bc7c10d2d1d1e3e087988e631f043a3472f8e621cba387c7310e1d1c0e39887028f031e0c3c0476d8f061db23b4c7830ed11bb63c186ec8f2f1ea43cb47938f521e4a3abc7a90ead1e2e3d4878a8d331f4434c47958fa21e523c8c7d10f211c9e39387a08efb1c9c3be47758e4e1dd23b1c7270ec51ce639387388ef71dec3cf47798f3a1de23b9c79d0ee51bd63ce86f48e6b1f0c39a467f8f9e19fa3e3c7c70cfd1f163e2867e8f5f1f3433f47ab8f9619fa316c7af0c591a663d5862c801b1a6400646978d2e0032665c2a7029a07e416c4c2d816630b2663c143198d2fbe2848bee97f719345fd4bab807a2eaa5dcc32517712eb60178bac99931bcc0b24cc7815a047c08046e78aa2006a0d8c1070dce06c2662c52118db10bc27346e798da1b9a392c77b0e491d4639387508dc31f043704cc382e2061a660c36b09251c1638281b0997f083c3014cbd805e0122363c593009101ee363807a98a700ac6294cbb80fa302a5e6c02f179932e61cd8048988b311402a404d80620132641c20919051b6606586d38f3a1b4a362c07b0d8a1ec436c8c9701c932de3048418996b0bdc0b24cb38af60662658c73b0d5132be6208c9e98df31bc0b54cad862e32625d1c4f717451d263e187489867080c0444235846a022239fc07b1866039a360c07b0d821b143e087b10d521cfc655c045000a0d6a654c4bb0a79329e1028088994b0e2c20b4ca398aa05aa650c0810481327e1f68317193b0e141ae4c9b8eb21062365c6cb00f532662d383ae992f09940cb4ba98a522ea264ac6ad0eb9324e360807a98cb037422f47ad8f921eb431646fd98ca1bf2648c2cf100d323e0418c02991b14a420e4c8b85ea0902391c79d0e45309603d8c2502d532260e6823898b3081c62c4c87816a098a384c77b0e1132160af847701ed1cde3d887368e8b1c9c3a24c838c320902622cc4500f51b0e361807a975301ec20e8ba90d8132060108095023e011463fc6cf019531f6051823898f70234028804518f31ab435c4c77854e06b263ac20705dd31ce0d187010f7531c6163821f05f91c6e3e4871a98df30d43794c6d8f3a1c1a635c299052131a63b187270d7d319e3848c658ef61af2625c0a303c6312a631c7650e591a7634e876298c308140cb4c5f8cba19fc3da87c90f8d1c063d4870098bb01f461d46a38d461da262dc20518051ede11382f88ecb1ee43db46c98d9201ea38cc7c90ec91a9e17c86a70e3131660ac82f28d9f1b3c3e186aa988702846214c1582ba3052614c1af0e0b01ec6148704979700bc5e54c5782de159c0c846fb8f621bea62ac6f30d5b1ec43564c538142011a628c07b186603b2627c7d10e31313604282f28d6f1f0c35b4ba38c5a19fc5d187aa983318b460c8784989700d403446f98df231263e18704988f050c090807b00a6311636087c10d69310e015806898831d1434ec07b0d3a1b2a61fc6c500f530f63d8873e8e271c4c03d4c3b805a011a61cc21104ea300a61bcc3300f530c6618807a986b1ec436c4c338db21ec43624c318d8e1b6c07247138d9208a434dc69b0e251b563e086d4981f01ec60786a8985f1e743734c2d82960392615c21105251b8e3e186e28e771f0439d4c298f861b0a613c6ef02cd309660786ee984701f411c4c21816a03d260fc165019630763788c1b8f861b3a60cc7d10f55305e34d86fc982b09dc07a4c13801e00540c34c11873e012a607c7c10d8130360198068981700bc0234c0980fa301e03f82f2980b0844601c171032d300610887a782e20662350c60f05db1a843d342eb85da020c1754bff810a0bba5fec3430e2f141c22c46a58d4a1c5a5fdc4b90cdd2fe60bd817d0c751a8e35187bc80bb01741f44be597ca1c6234fc7b70d3e1cb417c4bf78492098a5f5c16117d60bba5fac64f053619ba14ec64f0d1a0a7433747299776006a353c6a70e511d9e3b3844297e705cc01a818697df109c25c8bee97e3109c2848bef81ba116a5f6c7290e2b1f4438a4beb810e14825f4c4fd0d0d1d9e3dc876697cf00e40c34be58fa21eca3b5c7d10ed52f8e11b822f01112f8600a80170aa92f7e0c0820f03892f7610681c297b719fc3e5869f0f12156a5ecc5d309fa0ee41ef477f8f6e1ee43bf4bd782ea05cc15f4bd585760afc5e9c17317a308340e24bcf890e11fc0634bcd814a011a5e5c3a300951c863e0872097930dcc3288370978f001400083ef070611a41ad80e7178b1d0436dc79d0db52f0e1b98bc18ae615f431d4bbf8abe2ef633f87890f721f2a5ddc17502ee18ea5dcc40106e12ede2058088976b0fb420d47778f821dda5d9c0b501c12ec62ed8686975f16842cd864b0c752eb6052804897570e840244ba98f821d6224ac2090c01123e24a8631091d2e9e33f82f90f8e1f243954ba58a161a1a5d1c7d10f892e860bc81c2973f19742ad8b9d8f6a1e1e3e487869737176c5ccc5030d0d197e321865e972f10ac216801a972b17241118610972719cc12382cf05820aaa5c8c2230b9207525c7c18f0345) (q (ReplayFast.packedGroup 6 0x35540294e6d884611026a4c3131a9139ae39a833a9cd313fc733c111027139960ed82389cc713fc3434cab8d5e1d041c28caa85b3051c16c4e618396094415d4e5f82ae11ec07b4e5d89fe04fa72dc31306fe0d6a723c02b1c8d30460188c109cb30fb41e183a906761cdc3a54e5788120dca72ac5810f4d394e040807f0c05319e5fc81968e9f0eac2f2877b0e9d040615381d11ca60404000800718cd394e3748c2f0e121aec63b800300a1319e0f78c669ca3054c3644e4f88623936196863a9c9707dc0c84e498266366a6a1c4fd0762350a723c0a10091391631d8e43880a16b419683be9c8303dc14b4e3f8f6a1e1c2ac4e3d884e38ee32a863a9c67172c7194e39805a012a71bc3371bb138d628285389c670cd42ac4e318d0a38be09d8139006601b2716c3b907cd38ae3d7875707a938a632a848c9c4f1734163821f03b1389658e8b290b4e2cc23d2c7890f49320628186931901388e208860c9c4312fc7044e1f8c72098a25ec4bd1c1138763b484409c37142c1f24e198982116270bc5430c862e7a70ac68503d533063288cc09c27140425a8d789c2317a43bd86c89c1f1a1409d47978ae218ea38fc7970e3d1a8635087ae9c1b150c2ad47c58ce60b0c3e246a58d4a1efa705c16f0d2d3826326866e8ecf1d9c3d54e078cb61ed4702c7870f32189c2ad4aaf824a2aba701c20b02f20662700c2050f4d37fe01b806c989f101c5e147c58b8606ac3e28c4f055506060bf81810c7537f631d8181057d37ee0f786c89bf30c8421383529a3b0c7468e4df78ace0d7a6fac0b30e7d37ce1df84fd1b3937c61fb87829bdf07f40aa8c3e9443024404d8a209bdb149428b4deb814607740364de982b20ad408d4de5840637926f3c1cd030d37960ed8de382e6070a6f0c0171b7a2e5c0704ddf8b8a36926eec55f1bb72e7432e436586ca006a6ecc5430ab1375e01e8cf49bab0f141e18a9c9ba7183c6e8c2ed0f75351e6a3835a9b9f007c1e2805298cf07446334ae3871e0e2c571470b8e4e1c2a633c05118ce06b26e6c2070471372e10382f099ab00a466a4dc98b4e179a6e3c20d011137162e985b48d9f0e3421f86cf0089370e15982ea9b8302ac0598a8e8d9f1b3c0664dbf807a006a6dec54d1b77194c31d4db9810201fc2ff4db788f636d60ab80bd01f936ce23a8db1880e0dda6c8c4011b2130de0a28c3701d536be15a8bdc83cf079c121c0a300d908ee121807f047536b616e8251057136ae2858067027d36a610382f29b4f102c24a487990f20b2449f4da58a82156a6d1c68d0d0d368628086869b3f140422c4d9d885e138a6cdc0b702352ff62148bfc9b3308341784d97885211626cac5d10d0d364e20586009b230c941b943558d121a1a1a5c34b00260d526c7c03707ae0c7c1a64d8d8d161a1a6c5c4fb0852116a6c4c3b91a69361e38c87870ab218a42204d8586622f626c1c42908bd360632a84969aff19541484d7d884e11726bdc68f0a7935e6213845a9aef06ec15f4d719ae2110a6bac693061535ce27e83b909c11bb627f8d728cff1bb433f4d738222138a6b8c7690f7a196a6b7c20d05dd35b634886869ad710a42704235845a08d2631cc6305f535a60dd85b49acf06ec15c4d658376358e12582b89ac305cc0e24d5f8d261a1a6aec3f90f05356e27e84e69ab30c741c883709aaf00dc0354d558d6e1cf255ac099011a025c55a4d538daa1ad26a8c12700a10b660f982f705b1353e2a585b29a9b07cc17b86c90e4a0b626a5c505027d3526011838106ba351e65880449a8b00ac0354d438a3a10bc2704d4182ae02f408d453b810201fc669854b0bfd14de29d86830a6d34fe1038239047a0c0c6854cf780a233dc0b34d3d8186092c08d4d3b814a2eaa69cc15701e934de0a8826901c934d621784f90a321382699c187049a098a698c31d090e33b2697c093004e0f2c02a4d2d823603142704d2b805e0e8c0244d2982c21482373c5530dcd349e00b80b901760de42c4c5830b1218ea2aac5550c750ca619483270c751c160fc82a70e09349628183de860b0c143434d2387320122690c23d1a3f1a441854b75880e0de25b5c3f307de2dd45b585791a3b0e4c1b94d1b87e21e0a68cc15d0111345e00f838b0796011463ccc7900a534560af80f49a27174c2dc4bed97da0be2688c00f008d309e36a8c2685d3057410382ff04ee0ba2687c2090c3208f2686c1fb187d342e2eb86869a13141c3434d0785c20222682c5d71749340e0b08bb69a0312dc2138bfc99ff14b420b4cfd86260d6a2f7c5ef011133ee01e834c99f315841b94cf78d6e1bc267ac7cf06a133ce2058cd2976f08545db4cf18ba216e2677cc95082d33b6203837099d718142cd4ce98796014a673c3a100953396283845a99c714b40b34ce187260dc266fc07f00fa0bba0f4c1e90d0d337618e834c99b700641a74cd99776061a66bc783184d326e3c18c9a99ab10fc0664cd3842a1802668c4630ac20de2667c409199b0c741b94caf86260d72652c15d1841327610a82ee99270c741c98350991b1d6420b4c818ba61a1a3b6cbbd0ab118b63b6862c988f1ae436880ca97230c741a847d18e1206ba3e7c323064218ea3e6c03503d20f7403647cb829e1e0a3e4c21505e11f1e1cd8cbc852b1954147428d851a18cc14a47c3811e311a3e0c3f5195d) (ReplayFast.packedGroup 6 0x3f9e32d8fe58f6a38363c38e0c971f0a8413149a586720cdc4d247038f1e1c0c5c74fdd85363f723d2c5bf044e1e947064fe38f12377a7decfbd14093f8625c8d7897a309645e84fdf8a163f6a7eec0dd04c523de2df88f69fb7175c1aa4dfd8a8616a26eccdfd17a12ef63388bbd1bb13f66387878e9faf152432385df1fab063c2b64fd381ba04fa446c5bf11193cf679e855e9ed70ce47b54fd188220f427e1cfc310313f167e2881c9f9f02042904fc782223f1a77ac2271de9075e0d481d69f9b10c431d4fcb84423bd27e4c29b17ed3f1e1258bd49f8b127441f4fc3894220ca7e0c0370279366615f8d9905753efe111860e8f471e443d14fbd8bbe27f27ddc67114213ee620183be9f2f05cc7cb4fb7802200641a64fb5895212ac40e4fb393ce12b44d54faf9f5e26127d8c21f05f13ebe25689729f5b0ec41ef4fab880614827d4cf9b05713e9e321863f12693e9626784589f47028c11e4fa19f360aea7cfc4a3095a206a7cec81d094a20fa7cdc25704b2006a7ccc087010208f27cbc203038924a6320864312512f7e15c8bdf0c75390616e82511c813e5621384b908b13e4e204837091e738fc4794f9189e213bc44848f78b8a173447b413189e204c27c7c6530a9e18ea7c4c6350c623e225e8c2bf17a20aea7c6c5d70a0e35b27c5cb2b034229aa7c4c1950b1d3e1e31b82b89f0b0cc422f4f83973a196a7c0c4fb085211646c58f7f863e3df601d834e9ef7265427888869ef3194431d4f7784a20b9415c4f759eea274c27b88a49eeb13bc27888949ee713ec2148f71807a00e422f4f6f843e2e9a793c5d91e4d376e2df8ddb1bb13db62e687989ed71e346ec4e1d866e38dc3c6ce1d0f190176285805c9ed3065c2c749a786720cdc4d34f67894e0cdc2204f65807a0d427b1c3391b0d1da63b4878c8ad70d64252865b0f761e4c2b54f618a8218fc5cf4f5f84a23d7632982929eb719441b5848c9e1f18fc32e4e4d89fe3c3a46bc32b1c99225e12882dd057522362e685cb11ad222e4468f5b111613bc44b4f5b89e213dc4dd488d89e613b427a888c9eb325e427b887e8ed31da42234f578c8226427aac4370232138a7a9c32508020efa7a8c5bf0f313d3e12882e705713d3633885430b7e2f6a7a5c64b0b1d3d26328858e9e8f02141784f4582c61f8a3bfc5310efe196a7a1c15905dd3d06218801a9e7f111479ec7690f193cee20285fe9e731e643da86609e6f006c12c8f35886618ea6c0c43301e23602799cd870f693cc604f8c9a9e5f1a3c29c4f2d8bbe27b2795c34507d13ca6631865e9e4f08cc76b4f258f6a196a098c16302613c8e0bc820b03953c86253849b10353c7e25188329e3b09a4598474f87f21d3a080c1f3020133de0478cf68e0b05343824ef980523be2774c0991dd132ae04c8caa9cb30c5472c4f1b812a059a6f6c3f11bd9349e2048d268f8302643e04f19829e041a71bc5bf1c6d38b627e8e2c9bef0ff46fb4ce9812633a26a8c0251aa1345e0498d1698ef07e463b47b1813a1ec264cc3f9193132b61fa8cac98af07ec62b4c7b803e31ea70cc5011c313c4627f8f109dcb00f47724ed587da3b52762c0a31d893a860128ea09cf3142c73c4acb8d222b2a78bc5bf1bb1397e05e8e5e9e2b05843e44d39817a34e2789c0a519713b262ba8ec8897b1a2c25e4bdf8b5e2f7a5d0c20b17413c4608884e49e1f04442718639057d3c36205820f01113c2e20384751ab13c2615a830c9e0f130429a4f058eca1972781c251051d3c0625b84589dff13042148d9e9dfb17346d24efb840a067277cc43f019d3bde0b8819a9deb18446e886609de71aa40224e4b84960aea574c405041e16c42fe4aaf82de392a43cc87905820b1443f49db8b8a16fc2e589da95572aac5578ae89de3140422d4eef8caa194c1ba4eed857e076c5ea4eeb8caa121c14947a58f4a183a5dbc0a1176d3ba61c7852d083935160508d449dcf00b45d94ee583b63b8e0b981869dc310a42714edf82b6366a76ec63b0f9e3b6e2a7801a9db313b42548e069daf1a4430f4ed5862a0f0c1d44ed3857e0bca768c5791cad3b3e2e98551076e16ca766c2390bb20902765c5050d1e3a2a727c2491c9d17ee05a827301e917e62fc80870bf53b26317863517f23b1e10281989d8b0774761c03700d13b060528d2a9d7f32f4025808100260dc275ec5cb0ab138fe31f85411c7e197275dc5cb173d3ae6283845e9d6f17143064eb58cda168234fc69f0cc13ace0a2809b0e7d3ac60d687091bf53abe17f82f09557049c08f8aaa9d5b18c431c82969d57130c2d04ea982a63a9e23680e69d4b088c16382fc9d4713f41f24ea1824e023c0294e9f947a290c1be8a3e94a707c45294a3586fa28d2529c1f714a529365268a4b06fa293a74ec7bb0cc13a6e289877d0dbd3a6634e841a9d273a4c3654e978eee144a74ac6a30cc13a4e3be85169d23190432d4e8f870a2dda746c38f16d93a2e2ec8686950b2a141e38a289d132c241c28b04961f2c3c1c28b109d0f11541a84e858a8616fc2ad4e838c6a18bc2494e818a82156273fc5071af139f61c08b689cf70ee42d94e798bb6019c1f44c658a12319273bc317075137d60a58df49ceb13ec3434e7396ca299a738c5cd0abd2b2e119830e945b0e141c58aca945728b41be8a2a96cb0e141c58b649cdf))) (q (q (ReplayFast.packedGroup 6 0x449e147829302ba410c71e80f6a24b356c76f84e0a0e30b0c838502fa05e2e2a891cd871e490a0631d858f17f20a02890c1b7057d336e0088cda850308441408196a23f0b1c17c4b5587162d5281fd03f00353c461dc8f10a0db056c8365097831e425a88ec09722392c860fd81f703de2c8288ec09b013e290a88dc09703de01ea88cc429218d445e0938025011e01442e78ea0a0ef00ac83b51159c6e12ac7c1511380761162888c6430cb943f620590fc93cb152c4f2510f8c322ba2886c0b70176138a885c50908bd3c062138f00a21317b46a75107876a0cba4bac63112e944160a3809d0d95440e10781caa127191c0c79092a2032e4c16786a6a1ff13d43cc4ac580260122560caa5158204845624dd19ba2184287ec2150bfd43ee280853ca1f302cc07350f78166040a87ac181038543ce0ac82b51a5932ce0bc8cb2a1e30c8c1a750ef83022f72876c6590b4143ae2ba863aa1d31bd40b550e7803e011286ec00f21b9439600b800f0ba60d3a871c38510450ab612382aca1c3056c08d50df82be03ea86ec017069d31be0a28c6f01c91ce639c86bea1b71a2c29e4ce3813a338a86cc1790416065a62ec0b518ba03d286bcc03005e435603f8046a1a7020c07a5067817a419a868c401064a0de2867ccc3219b092414c803904c5432e40a885102c61fa267fc38319fd3ee618f8fb8a1930ffc2f550c78772356a862c0b501f10676109819c9d23057407d46a38d463a42861c3ed0831381e2e28e070c4618845ed50c18c7218cc24847ef8fe612a43f750bf8ba6368a7eec2491fb942f628383e8a1770ef427050b985322fda85bc2c50f3142d601e906093bb172c4ee41bf837e06cc7e34cb7813e32da859c5811a3942c60a9846720bd42be1fd8e5aa15b0fbc2348e5aa1570fd418b835aa15302b40a181028a4f149c0a48f1a8d9f008436750a786260dfc852c43f06753b8627d8ee0a1472cb41348b60a143152c6b4509f982e064284ec4ef0f311096055842508dd426e1d385b2a13316c41df5097848e09b284ac09502ca3154022477f89da12a43bf4dd19ba21972849c247059e09b26b4c5d51ad1408e2c68fb282630b240984cab87de32aa09ec4ff027927962e889e4a01713fc8114dfd8b7e37f271ac507201538b63498e34976f05845db4de18ba638b26a8c08f1aa1367627c8d9c9b2f13ec6cb4d4d803237825b5c1471a990f8e1f68b6a87c30f8c34283e0a123051482f508f8716008c0224d4799560e1436d87a1001200046a3508d805e1ca2845c02d009142263c3855ea10f089c5d3508580760d32841c24f04c5318e631865ca103058c2788530a0ff16d45d0858ea0fb124c8278490a0f703c4149503f9f6a40fa13cc2790c751d3e18b874ea0f318c431980c6a0ef028403641018122040283ac6370c5e0a422c5c58b0c7524ee49d89a09f9b19547e65073849236f213fc27f0c7541c60d581d49b3b14646ce4edd884e3b7279ac6730ce225aa4f2c5ed0b6927463288f34938727444f284ef1385274627684f313a141be79489e709e6274a836c161057541ae7da8e3a8a6713b4299413d81a6043c09e41c78406071a71dc42f1c7541960439064a0d300c4025506782ae03da0d3c21f034d308e0418c229b9b0b0445e4cdf99be3732832c081047133a60138ce8a0c7092c1315061863e006a82fc0ab01cd20062548800a0bb2cdc53f81a116a9416e10681caa0b3169c0d7505785260a3c0ae80f69f630b1c7d84b4d94da2d340d08b2ca0ab08440cc50539f56139a828c2150c05413e203837292df11b46fa493b92de0b3c49d504d849238ea825c3b507bd2d5e52f8b5307022d5a744ce891475412616182c71281411e3298fb50c75411601080448e9f169c3a74f9f863a40ea7cecf9f1f39410e1499041818218ea81fc6551e6940f6069801aa0770934127801a9f6b094c7da503984e618ea7dac25500353ece1098198888318942204faf821e139a794c4ed09de27124cac2cf05823ca24c5c6550866095431d4977a0723ed47d949758c720a3a253c97512ee262c253899492eb3ebc25584a912e940e64db89f7094e281a7e1cb61169a0bdc5854f219e423f0a70dc0671c3540de493895b1726263281ac5051b1940ce05c80bb0c7540c605f8492a05f19b45b4470582de1c12816c05b027540ae2e38c5e9a0f0b7c68350298baa14146af502780b608c40f54ae18a0a1264349853c906720f425588229037150c5cf44a5894a206c25588329037206c252c49f094a26aa3f8c7ef093e1fc2410c8211075127641e8823093a211a410c821093a211256fcd611ac528c65708a31070a2b7a812c4931a2a1232811c11109cd40863048e98a03f01fc03e82f0a03b0c741ba501b897635ea80cc5050a793f667ec81d8a02f1a3c2828686a02b0a7c18550138a12116a808c69117c60c3a807c651201b18ec76dc54d1db5402e2eb834307bd40267c7801aa00f044415d500581ba362a801c6431fed40061a0845e9fff109c6bc845f096e3ff601e834f1ff700640c34edd8ca23b727fcc7630ded3fde2a185bf173d3a7674e855a91bb128c25488dc9fcf16fc7f34ff5896e35e27f9c03d19b13fc62eb83e89fdf10c46de4fed8b9a16fc47c4d058d2234127f5cc69082d3a763c58e9c9fcb3f943304eb183de3ac27f4c49f107d) (ReplayFast.packedGroup 6 0x2a340ae8a9b03fa05045518a91013a057c5539171143e0e145d4860507de30fc61e8085010634aa8b8d171234547961be8cfca3572a8c3508a8d1522057c5538529154a14dc1c1881ca2e32a8c1f786a1151a05040218a93152202740ae8a9b03fa30fc61e815f154e0214041837b175218141d18aa508ca34ae1af8df70ac246aa350caa307de010c549814115220274350846d154e05840ad8a9b1b8207f465dc26918611b163628a1e8d432a8c54883ef013a351c50f86a1154a1b1603e8d2a8d432a442348aa307060fbc0218a930282285404e852d0d8a1b7c61a87450ec61dd43798df7082e45bc2578ce302d6171c27982c9187e07c435046c580862a4c8b886c5197544061fd9101153d468e03e8cbca2030ffc1fb8aa915420c947684ea7858244020c0c181039532ee1348a9a991f0a8c08346c5828205740ac8161151a37047538aa681df16040cc40439976020c3d38a1f028201f404185610af616042bf8aa9153e0ff40218a8d02ba055c54d8a8f1522080404a8d490d861b2454e8c490ef617a430280ef032e43640b68a9518ee0734110823d152d03be0ca828501de36fa021c57b1552160454f83fd143e323c0218aa702c21b145484043953e11b455485610282099407586df0e8a477c1b08043001230c410081fb23462a6a8f1ccbb143d145e23290af0a2e1de43a045ab873a16ac1ae51e18a02117a8efc46d06bd1b1604191df143e025454d808302e239543d38a9f0af62aa410083fd0d8a2a3c0ad8aa708da30da8efc265180547762b08e00a3b7076c11e46c58166050404186c4a3b310241bc51d782ba03f28d1d1a3152947562018aa6a3a70fb418a83aaa3a337b455151cf854e041a8e6c15104d230fc62886fb000e06428e5c6091e6147260248a1e8e4b0bdc3c186ef0d921c94132827b05b2332c54682a3151e30c43fc80a923690a1e0a28147151a0a1c54d51c7817e41028e2c2f5203d3c5617f8f14a38703d454651c1890e2a9a5d4c3f1175146fe1f98aa2a29b05842d8914ca37b2a4c8ddcc39153146e62d181caa36f029404451b5823a046a8d9c14703e61e0a8d6c1f9187d46a654c827b152536fe3e78dbe9b73469404e831707da46b454b8cb323521d2c3ae8c3f028e05240a2814315362a9c5468a8f017a36e48b78c85154936e61f686050c122aa46818db92363168c1d751ada35a2a9c69d8dd5153a029404e83ed1d82011c552800f19fe1d7461e90ab215a118c54691af82be03da8d6cd3b1baa02741f68529082e1d7461e90ab08ca3b0455251ab8c022aa28d4cc3d2156118c8d4814502862a348338a8ea35332cc1f6809d0f061d6418b8c3d06ba15845e5809d07da2a9467f916f1baa181430483a1009a2aa48d3c07f01021802659c1ed03de07c40fa8a95152632cc55451a586fa2a74018837b009537ee17f8a988f3703f4546471387e62aa22d5c3131539073e3898a9302e2027c3a387590f3630f43bd83fd070a10740e785611c061e9c54a82111bf62a6c0a88a8d0336143e13d8a98839f0e141fe879f193e0d7c0e78aa10a1e16ac553470b83f606bc38585e49ccb080c73251a3a1b2468613a8a98a33f0c5c18a8a9f153a46761ca804ca3372a8c389c56707fa027c30481a1143e2f2c5528a9122de0e0c3ae8c3d06ba0d7c18b81cf08ca2a843898aa6a3330fbc5515197813e2a8a8cac5e50782168c1df47af9522029c0a38d0315351d4e1ca80488e27050c26e8a8e8b5713748c641cf83ea182404f83ef0d96326c3b18727083a073c2f343d39c062a520e7c4ef062e0c4c18d800b013e0fbc50a85c107a61d4c3ab87950f5e16ac0e7871305823ac28c9c2f7153546463bd85e8a31f34e48c6ca8f02862a428c5c56706260ff41b047978aee1e5a8c4c3931da1461e02d813e9c63175c7184a7fa30e29fc1c28b8aa30f0df41c08a88a30b2fdc8c1c03901c146062e685cb0fd924d64cc8969059e24d28bfc47908e218ea8bec8cb116e0b3c45e517b88fe12145fc4c918ffe324440a51798a8215ba3fcc09502c91fbe3f787f8a2ef122c31d4d7f9f6a35fa8bac65509212b468ba8ad1078e2a8a8bac3cb07862a82811c4092046163400c8378a2e7163c2ce5171828a11a4075516f87de14b41c1841ca2db0fcc8b3516b8786430c2d3875b0e920eaa8b4c26518ad430e1e190c2a2cf02641c7841d192a01128b2cc69083137260fd8dc8a2c71cfc620916180120d6a8afc2bf02b20ae28aec0c30235456e493895b059e26328acc95d12560b3c4c85157825e389a8aac4f509ee26f27bcc4271ef13686211849f08852f9632f8be517252b063478da095572aac560515389823bc28a8c4f90d0d453e2ed8ba4a29b148427c84e6a29704840b35149987a0d728a3c42f09d145162ec8354a287005c21a8d5b21c34384270487f930a13c443f4f839f063c5a8a0d13f036e3ea289fc01b02323e82784cf0903d544f68318039225944ee2e2860e973b2e742ae51398156054c07351378b8a377289ac5dd1ad132c665890aa983330642ac51338d6e3a82399c73b0e6539be04990ab078a39ba898c099211d2ef62df8bbc98c7190c631484989522122853c029214d44be32982969e933d241b585a0a25b06ec0e081869fab191c7ea4bdf856e136c5ef512b8ce60b045d35031a0624092894c4751771)) (q (ReplayFast.packedGroup 6 0x65a289c385234a287a03cc5850b1501c60f6801500862a4c0ff81f103ee2aa454b8a9500e201e40e282350bfd01e654981f7152a07f454d8bdd056a005c0078f9b00e207fc55480150b5e01e4553851308663cdc24480c68a2710dc8a64079952607dc54a81ff155216c455085a303fa2a6c5ee82b5151e0a8c0f88a97008607b403891b7143e2a44551807900ea02a400b85291e321b9437586ad0ea21df41d78513000a0c5c2318a9f1f260dec82c4bdd952607c454b804303da01c40fe8a9b011207dc54a801517ba08c46b7407195262a8c0fb8a9503e22a5c0fe8a9b03fe2aa403881ed01520054021840b154e3a5c17982ef0396099412a8a9105ea0bfc2d7852920860a2c6378a8c9d2f07fc55484051542102454f831708162a9c0fb8a9503e22a5c0fe8a9b00f202a400b800f05463e6c15a8a8f1e321bac3a883af0b463bb22d6c4050b5a37ca350c155231e09dc54d43699b22287c29283f122e20e4c54e908f1e263a5c354417d808603da0bdc3f122e21a820bccf8922f62a9c0bd817d22fe2a945548179152a07ec1f99171003200441b4837321660e6c54e8a1f085e2fe42458a8d02a61a821b4caa9152a02042008369154216ec2d391c922db0e3c4d94f8980320de486891d906ea2a845548407154e0fac7c4502382922ea27c4c39707360e4c5528a1f153a375429283150f721d6c3a483ab02e6169c54a4ec984a63e247c743d382a245c48b68ec90d521ab439d86d501d60394231800922922aa48118a9f07de1e7c8d6856107a53b268b8908f153a1f3c022837b070a0e3c54f8aa51d9216048bf8374a2db05448b880050002039436f8c351c021d142b0879f153e1634554914987e6080461f4e5b8d521e0c721ca9b028e2a426d3c3fd0ace0d7228bc52902922a7c1f783a30a2e2a923d7ca9d153e0c4c1f7837b22e2010c20187af15522a446d380a5236e329c619820715262a5454d8567028e45248d64da78f5e2aa454f8a9d143e390c2b08da69c870fbc8b88d488f5f2a7c54e8a910c32010c2018209236e287c1f791710f5e15846a447af87de45c45748cf3152a2a6c0a381f90d4109fe3be8745153a45c402187af153e0fbc8b790ad1cb633fc3048a8d08c611941e08aa9154e390c07b90df15320954060827e8f5f0dec29687af154e0fc40a487b10c122aa42bc91a921a11ebe54e852d07361ebc50f8aa9004618248b647af8a5a45c42048217073615e468e8a1f014e2a7484786af0dea1ebc681919302d52b468b88aa115a20fb420b51cd8812010c10491b6a353118c289516980863aba82cc095008937d66fa8f1382922a426fac3fd03f637d47898da78ace369a789c1fb07fa37d48b886c9182e1b2c3a283850086477c1af8a8d08c63804549916901f537d68b886c9182e1b2c3a28385008615843cf91df06be002c546846301f609940c891a89bdb081411e83ef080631045508c9f0e861dec0ed8a9503f6169c2f54dc183f64162620c5611882369e7008a92988315842b38da7155130b6620835a828305040098f13152e2a4404d832515420c7454e8aa315a20fb45e58aa50a5a0e24603c4170d8b1d6c2d5c7491da9050682781410b022a4a0a0c40706e2121c546847f08c6413c2b08043154605048b885730af22f0c55481ff1bea47345478a9b005e0acc0249047180d050655183f31da22aa2021d1e302820dec55191710b562a7c0218a93010a0e3c1c58aa5153a34746ac8f0b0ac215e4231847b154e2aa4546910103fe47346fa8a9b02b22a3a0a0caa322e216ac54f8043152605041f983f107da2aa45538aa102be05840ad8325151a2a6c54782690d8a287c61686db0d5e33be8c48ac5a11e2a72362caa302820fb455083f1154e16ac54f86c5154a0e6489446c580862a4c551814107e22a9c0b08a9b02be2a341348a9102b637042d58a9f07da2a8419283f3155245c42968d3718de1b7c8f587630c0a107c1e08f530bda147c8ec4141954605045628a9b02ba05640b08a8d1b822a9c3628aa508ce039c36f877d1bd91b1667786c49a570e6465e4ac5954645c45628a9100862a4c0a081fd00f61bd46958a8d02be2a9c2948ba90c0a05ac8f5c07d01060bd417b8241152d34ae0218a93154645c40a081fd187e1bec1348191000e30c2677ca91154645c42d58a9f00862a4c04291eb155215e468e8a9d1a5607f40fb81f115362a5454b8161221e2a9c8478ad10a5233ba8f6c763082d34ae04285ab153e47ac55485791a3a2a7455191711a5547ae55191710b562a7c0218a93028202140ff8c3f0d5a423c0228a9d003a000418e839306e2324c1a784631cfe1cfc8f4c47b151945c604e8a90958b15842d58a9f22e2287c1cd8ac4a35705cc8d1c1db03892b162d58a9f010a01f45628372a2e345c4021818d152545c62b085ab153e02148b88d1d153945c65518d2b82821a86607908e8b572a8c0218a930282021404183ef0d422a340ae815f15362a9c54881fd013a30fc61e9171143e0e145d486051a5646ac2328aa523d22aa48d185aaa3d32a8c8b88a1f070a010c54986a1151a2a4404e83ef0282057454d81fd187e1ab461e856723cf0114002835ca357010c54986a1151a057454d81fd02822a8c548809d02be2a9c8b88a1f070a2ea430291ab1d6a2a628d1c5610c0134ae0218a930d42) (ReplayFast.packedGroup 6 0x1b0c54a86e3239d01ce0058a8d00e603b45498a9904d22a6c1528a1f04ca010c174846b0a273abc54b446b854a0c6e0d08a1e85d3081c0d08a9681db160407642a58736003c02540ed9546002c54682a901d9099e26e8aa081db005c07683790016099c50f917108c62a3405480e7054a1b6c1f986af19de2aa2133c01701da099a152c01701da0de4231800b151a09fe03880a90e7d03b60058a8d00e202a41f58407154e2a8c0a991710e7e2a8c8b8800b151a0fac2038aa702a601c43c186a9002e118c2338375154a0e441cc8a9d211e287a039c073080e2a9c0058a8d07d6054c551917101d302a40388c3080e72a8c00b807306e615841b8807122e209fc5538475154a050450f82a501d20e3c54b86dd0db603b460b86af152601140018190854b005c039837101d21b6c35781b103422a4a13fd171002e01cc1b8846300162a3403880a902a60fc46284073854a1b6c357827f143e01cc54980ed152e2a8c0d8d197211e42cc54e40ed802a03b410281b080e709fc50f82a50db61abc0d082e9152e01cc076427f854a1b7c3b1837b072a0e645488aa3153a2a942968ad104fe2a5c07691cd0e250ba61c98ac515450a960058a8d054a0aa60a28a9081d3002c54680a908c603a2152c00b151a02a407240ed80162a3403880a9002e0a94102820704062a4c54d8a9502a203b41358c3e854b002c54680710152010c044808b1522051461841b1a37e2aa42c68198820f081400a8c9681db30d437d80ed19a22aba060c2650335002e00580c11552084c549820f152a05bc00780bd151e085454d82a7036202a400a81070dd21c2463b40c18362030405f8071054a0ba41548bc1153d0aa61fe82a885d306c403882a5179e0aa613586c2854b02f4547800b054a2a5c1038a9b04062a5415381b101521b8c08342a5854a2a4c54c80bf0182005413d858b03350a96005807f001e06848cd8a1f19722a7a133c39b06e506c605e918c829f168c2f5400b8086053c044800b1536161454980c1017e005c0d88a9f17860e6c50f81a104cd06c6021814f0112002c54d8585152606c4554919b04cf2a5c54c827705fe407a0d8c5851526053c06080bf0f2e06c454a86010c0618642d88a9715462a840d08a1f1b722a420d8c0bd017e002c54d81a900863b4c13b8a98829f002c54d8585152602f454780bf00e202a40078a1507d609ac1338a9503622a7c1748aa9081610145518aa71542053c289831700f630fc3658c2f187a1d4478c8103063642ac1d783a9054a0aa42b2856908d50ba68cd8a9715320afc17441b18b0a2a4c1358267152a05bc1f5808100162a6c05e8a8f00e202a4203840108122a9c5508aa9029e169c36581b10ea20a8c64c919f143e068454c82e9152d11ae23585a517450eb62018aa084cf002c54d826715320c6613b918e84cf0fac040800b1536161454980bd151e01c403d86c90d9630bc3bd875104ce2aa418c8401153e159c8cd8a97075a168c2f286051bf609021d6c01523450c6e1f5808106ba1e7c18d4319817a2a3c03883eb0b0a2a4c03d8c2f0d961d441338aa9187e30f404080a9001e0054550831903960a8c78c8aa7080e2a7c5518567062e327c1ae831b943e0dec024431995420fac03886cb0ea2168c1f58017001e0ebc1d68317062a0f0454f8a9d07260d3a133c3eb01520054204840b080a2a7c5538aa11e320c5c5ee400b817a2a3c05f807101520054166814d001609ac18c8c2f06360fac204840b080a1b2c54f8aa715421d4478c8317054e099c1d7431b8016030405f8797063230bc005826b017a2a3c0a682cd0b0a2a4c06080bf0152005c00a858906362a842d68e97239e2a5218dc017001616bc18d8a9f04d602f45478071029a02fc06085890d961d4418b91b10c0516be005826b017a2a3c038814d0b0a2a4c00b80bf018216243658751063230bc16680a9002a2a9c3828aa11e320a9c54a8e970b5e168c31d83af062e2a7c24591d88e0b2a3c2d683bf09fa138a2d6c5a30b621c1454a45898b122a9c1fd83f7153e2a848ec85ad22ed162618d8361a3322a7a18dc48723b10c66005826b017a2a3c0a680c1017e01c403d8319154e2a8c1f783ed153e2a84243858921a10c661f88aa28017002c135d1711545099e2d18e971529002e55480bd151e05342c28a9300e228543838bcf0d9201ec61f8c170ef230f46f384631cc22a7c2b3918b1bee0d8454e837b00160c6c18c819104d6099c8348a990d32287c3d983870cb62a9433688529cc3118c05e8a8f029a121c23d8aa723a22a926f3c0bd151e01c40a6858515262f3c36587510d921dec60b80171bce2a9c7308567153e43441ba8aa107262a8c76a8a9c9cc30b342c28a93017e02f40388015008643242d18e97152a2abc13280fa9bcf2f3c00b8b75153e437c2c28a930ace02f45478071029a1b2460b82cd001e00541328aaf152a466c7308a97225a37925e7c0bf017a0ffc1fe83f9154e2a7c5508bcf21a11c1e02187070ca2194c07d4707817a2a3c0a682cd0b0a2a4c06080bf001e005431d854b1d2e2a540b782a70e0e31de6f38c768e0f02a43838c2f020d3a5e15d81ca8b0b143c2c24bdd875e0a8c8dc458b808603ec32890ea80e3162c55480710af601c40f685ff802a06622c5c07103da00540cb8201153646840384585802a)))) (q (q (q (ReplayFast.packedGroup 6 0x316a154c08705b608f4832861b05510b6e0f2808705b50ba63858aa70b4e0eb216dc6870c3a0904154c3051531071e55181c71cca45c40e38c83155247745498567153e15841548d9115420fe40ff80e9143e2a540b785a705b22a7418e8d1d06ea413c0439065154e3b340e685b71b8245b43848aa51ca247a216cc3f907160c54675916a85530dec8ee8a93038e320c55481ff07262a8c54e82db008603a450f8023154645c41f98089040e0b620e3d1dd1526158402182a90c0a1864117823315522a8c0ff8567153e0ba40e342db880e05ec55341c7a2e2010c8df82f5011236442038aa1154e37ec54d815500f61b2c391872705b6179c6e482a30b46071c54a42a9a3ba2a4c2b080e9143e0aa4687823d1552021c0f682070ace2a7c68e8a9d0046166c0748a1f06f62a8c8b883f305b3396c82c8a9085534774549804304562a8c15482d9153e076c54a81f705d305ec5538407011105ee1c98a9d01d2287c789817a85b347745498aa3039a15842b383ef18822aa416c81db15290b66553917103ee05bc6fd8a9b02aa17e436485a30fa10aa62b0859a854f2fe40cc427f83ea30fa139d1d51541099e3a3871081d303a45548267153e0e6c76880130095099e5488267151a2a8c8b88273152e32cc154814187de05141c1846922c503a61398a9719662a8c8b88a9104ce2a340a283f30c12050454f80e9154a1a748b740e9953e2a8c13f80e882830e6c1538141154d0aa65e58aa4854f2a8c8b883f304ce2a341398a9719662a440a286cb0efa0e6c30485291d320a9c55091a917710a9e55190691ba909ce5d68d3b153a2a8c548839b153e145c6dc8aa70f5e2a82133caa302fa2a44139814902862a9c5478487153e36e4133427382fa09cc54b8d3b05520a9c55384870f5e2eb2154ca91154236e41548a9e854f09cc54b82a704e62a5c69d8a9d014a2a4428b8cbc82fb002c0be42a984e62a5c153c0a50f8d09ce0058043054e2a7c54c839b197a3afc07a804b0102120c139801317850a9e1538a9d0062339a153c31306fa0fbc65991710016010c07b846318590a1e1f7837d195d09fe1d18a911b722a841f78ec1197a3044025827f152e01fc0408a9d0022004c3a18c3d03ea18241be81990ef61d7465b8561232909fe1f78cbd1822012c03f8a9d00220df418981990ac20d720bcc17901dd06c60e58407152e09fc1bc8463090e45ec54681b10d521b5414342a5a2e208441098a9b155205448a4428783360664132821101d6054454d427f84fe2a941c7917100320c4418e8325153a2a841f68e031f662a54554860922d509fe1cb8db2829f2a6413f8a97029e2a8a13fc1f9050e0254132800b00862a64392817107d609fc1548045054a2a7401e82a685530fac005801d00462a74153d06121662a841fa8a9e84ff0bdc354827f0e420a8c16c42a586f60e041c69101153e2a9455385811b6509fe00580430d521abc39086f519961fe48da8a8e8397072c77d426b9a2a2a9a0e5caa3032f2a640a7c26504f609d413e8271151a0f4c54d410781ee03d4239847d20710306109808880e70c748c44071829237c2005c073153e4664548826b0182002c54680710152051439f40e9a3362a4a060c26b00162a3415480c1152601cc54f8107153603a41038215152e466c55440e980162a340608a9301d22a641328107153601cc54f8469154a010c28981a10395041e0058a8d01822a4c03880a9197503a600580e9151903060838aa7029e082c54a8213155201c41028a97232e002c546821115360544365875101822a3c0398a9f09ba32b4550414f81822a3c0628017001e00540cb81990aea411a083c26b00162a340a98073153e11b413f40ed8b62440a060c073153e46640838a9b01da2a5c0a78043232e002c546814b00e202a436186e30182099464782f281830304549800b151a052c0768a97232e01cc54f80710152314423481a1154a072e5e58a1e820f03b454b80c11526002c5468269020d03b60768aa901822a4c0058a8d029601cc54f8071015209ac55183ef153225bc6188aa704ca09a478a8a9a820f053c8cb80ed1552002c546814b00e62a7c0388015054e1b0c15281070e922a5415181cb0b4616c45508317075d0a9e0398360829f465c0768aa901822a4c0058a8d00e62a7c10a820f15362a541349199054903b60608a9300e62a7c15380ed01822a4c0058a8d040e2a6c134826b029d03b61358073153e030454980ed054f466c54b40ed80162a340608a93029e2a641348a9b01da45a20cfcc9f1541053e0398a9f07fa002c546814b01d103b60398a9f07fa002c546814b00e202a4132826b1861030600a80ed0182465c7638a96818303fc076814f002a067c1058211040a2a5454d8a9701820a920cfc0ed0bfd053e0398a9f001600541fe8aa90426067c12a8437018d03b600a80ed042246840cb40ed84d6158454d85750af603b40398a9f15520ff400580ff20f22a340a580710152005c00780150d9631443a2846308da11a45538aa5029e2a5c6308ec1154609548238291143e2e5c3368c9f099a2a841ce87ae829f002c5468561153615ec55480ed00e62a7c1fe814b00e21b243bd82a5152a041c151814f1e450a96153810796d62a42076c073153e2aa41fe800b151a052c03880a904ca041c54b919721b2) (ReplayFast.packedGroup 6 0x20ec24d884485b30b647f4883485b312a478f42a99f6616d2152c08303310a1653f838b150509fe2e890f10b6509f636880cc84e714247d2426b8dda09ac80542718c62037488583310abd09ae8368faa84730d0c2674213858e3db2105c5d5037616e2102c01b0aa60704101c3b91a25073e341868107bd072e2ed8e1a838f0fc40aa87828363026c13f4197805a348a0c6c09d1a3505f61028c5b217208e20bdc5db09fa0fa2074c5f90c0210142dc40c18766010e2e98d4e803b37a46d784ff230d002e005801d152607c40ff81fd03ee2a5c5548a9b152a2a6417f861903b608ea00ec00b01d2287c8dd8a9b03e62a5c551819718b5002e074817b0016466454f80c1010246fc55485790c321252005c043237a010c00e8a8d0182022c04080e9143e068454b8a9905fe2a8c54881450f0630fc3548c3d211e002c54e8005000230c439f818f08c61e7c54f8107863a3382005c0c1011602040748a1f0016423c0228a9d071e0e1401e8aa5153e324c3368d1d1ab20c741508fb51db9010e00e8a8d0182022c04080e9143e2a6c0a88aa300862a4c13481068087010c54d817d1526007454681510182022c03f8c3f187a2a8c0c68a9d1caa1e9c54f8561050d06360058a9904e209f40c5c1711b7d05f6132801d151a2a6c0a880c1011602040748a1f1546041e3c18c3f18621aa437d8001000e423c0228191153a0e142b08d1d153d00760c58a93020e05f400e80c11522022c54c82771536051c0fe878282fb2a8c0be83ef07e2470454f418b8a1e041e08380431525041e0608a9102fa041c54f8487154e052455183f108f62a9429680e9143e0e3c29b801d011606340d8836b0316244a0d8c92d0317062c3c1418d81822a44551817d020e2a7c23d8aa5090e2a9c00e8463011603a42b08369154206340384107803a1cec06081b115222a8c0be8463011603a450f800b070a0fbc6fb90ab06be2aa45508561221e2a540fb86c1029209aa021cc5b036100760be80c101d2287c0d8801d1526072c32886a91546022c005908f153a316c0b882851b7d00763b787590d5203040d88a91154605f4231808b01d2287c54c8043154a0e3c2969059211e12bc00e8a9d08723b9454a8c9303ee2a7c1f786c10632390a021c0c115222a8c0be808b010203a450f800b008611ec239847d08ee19b40838a9f17762a9c1c283ef033e14a420b87b1153a0f043028ad10b320cb42a583be836303a40bdc0a7018105e625184a91305053e18e8370818303040a78a9301d20c6a0a7c0c101d2287c0bc81ed04262aa455183f30c1205ec54f81cf029e15842f4414f81d2287c0bc820b152a08440a78a9a82f705ec551817904162a541098aa9010e03048cb80e9143e42cc2c08a9d1b220b64550417b82f207b40b88aa300162a640bd8a9f0406071c2bf819e82f703a450f858102f606c45534203953a03a450f8a9902f2082c54a821115362a8c1ab8313074a080c0a7cef7029e2a42101c0e9143e002c02185610aea1e7c0838c3d054a2a320e3c00b153205c477b827d033f096c6df4179954603040748a1f02f22a7c1f787a70ac215ec55481f50c12073c2f441798b0205e402184090111030654b80c1033e2a4c2c08e00833f2a8c54b80430406067c1f982e8833f2a5c0e3819f152a07dc551917104e630fc37d8aaf04ca080c00580430112081c54d8269238509ce1018a970086390c10380888407067c54a816f03ee2a645519171152e03040e3808707d6101c2008409154e2a8455482030d42054c54642038b4e1b2c36487270e1217946e08605039a08f20cfc0e9143e2a645519171152e03040218c330406399477284070812181417f8a9d154e2aa45488a9b071607fc0a38ba88183067c02180c118662a52060ca9f038e03a450f8aa304e62a8464f8743182e0aa40608a9303ee2abc16d87c104ca463c54640c1953e071c0748a1f154609cc5508c9f0e7a1d240cf8043018232b455442a984e62a8454f8aa3033e010c1548ca715250aa60e380e9143e327c39e8c4902de07dc3e08c831552390c6e08207191109ce54f8aa307de03a450f838522e2067c0e3800b0086329c549827305520c1454a82411906081c5548a9b1c8646b461e86fb06be315c231826504d21e6a182c04318650aa60cf8043194e2a4c54f82a905d32aa4104808885b70fbc8b88a9905fe2a6c7218269235a1bec55742a987de03a450f838522e2071c0ff8a9905fe2a4454d814704062a5472d91ad187a479a101c20323b509ce0cf8043153e2f8c30c8aa91546186c30e868701d2287c7328a951bea134c553419f953e071c0748a1f010e0fac15482db033e320c1208aa9154618141398a931c02164c1748aa108062a9c6fa8e6515290ba60748a1f070a45c464f8c3d0eba430c20c8a9d07820d2c2288aa522de2a42139c1cd07d603a450f81db152a37d40b782e8833f0b6c1f581c701d2287c1828a931522025455182731552102c0cf8aa7187a37bc6fd8a9a84e703a450f81ff1532076c17f8a951c8637d43e08272833f03a450f8405033e2a8a182c2db046638042bd8aa9154603a450f8ded154e37d454a819721b10b6e0e380871a1e08f45548aa30c0a419418282db15250c160748a1f070a0fac0ff8a9905fe2a4454d81470f822a842018aa70f6246443b042dba19e)) (q (ReplayFast.packedGroup 6 0x24401a80e300d1012e5648ad9161202448318bf704c618e4319804b157a00d407180d100d5012e0a280ab143a0094093808f0196307c0a886d105ea1ae4379805100a6445c0b381cd0d4213bc0258ba6812302446298e5c81232c245fb811d159229ac0108095029a2d7c0a8809115b105460a380ab0196307c36682f70daa2d2c69b8c5b1655053672e814d20c62fdc175414d829a2fdc60282630c6e18cc8318035061e1a0c348868d027205641798215207616842cc83670b1d053601a81e31a65038e03f80a301422d2c5358bf704c618e43198c6703422caa068c4fd154e40ea067c33d1041024669c906315922bb4056802104c6093c0ba811d01961b34048808b011a025c55e8b4b006a078c0be8de500362cac5a083111c1502465648021023a2bb405680cb0da61abc5fb80e304c60114020809116ee033c5b4838116da11ec28740cf82ea00f40c34091871a033c01e8b68809702ac048802501961b3436886d50d7201440e88b41174243bc5958d3716bd01061bd81850082012c535404184c606145fb906320760c44127837b0306010421c8ac9004203445b6838116d241841a58b710782072c6a08aed16122b24056811f1a2a032c5bc86cd0e621692068c0cf16ee008481d8311049e11ec7cf8db7064a03f45b48aed16e2057c5848333015a2de408f85a501961b4c3a640cf870e0e345b68f9f16d10106564837b009629ac010804101a2033c08e80ab015a2b646a08aec80832c2436886b9039a0dec0258a6b1aa22af40ef81e316822d2c02081a1165630140ce819b16be2dec2c08b6d070e0e041fe8b7716d241845b885a7185205340aa815115da2de456c84771b6930a604b81ef223630a43698007019d19fe0f78c3e826304c4278867e87a70b1c2e6821f07a530b61f28ec307bd30ae30e858e983b17142d74bed859e2fb48494c179f6a006c2a98e3c97f32294254889e95533a5455441b5836a16da5f9c0f1018d2f768888910975b3ed45d64bcf807a324a5d6c655185635fa5d4c4271b3d2e8e2b98d1c9103031c76d42ad859e0ab243fc89f09e2279a425c87f09ea13b4440481193ea13b450241fd83fa07e458e47f98ff2212a3f2c84d1022058c3f241818c6618e40c04b99817e475a5c6d0e109cd2e26321892a970f141c68549138286244a5b5c5c91f7d1df62e5877c8b5b008c2d64141813a0502568c14501d52b1604e916e955313b47b34aa7876a450a552c5c320e12a8e31f917895430fcc65b4a9f89822ff2080c14d02012a761fa8e7695370f0c8e947af8a021eba28bc6910a2d2a661f791e4952f176c5f44a9583be2fca549c50720012a462eb8d24951f02348734a8d88ca42ba541c11f21512a0627d8d6a94ff17448844a7d8caa393a53dc255208515ae2df8f6a87d719042b543e387d60f8a53cc5c91f95208627e904a894b12944104a1f8a0632a250ac4fd1f59094e1298f8e93630c74193845e93073a6c82f496f97720f92394c0390e51244e047914a90ef052c87c4849806e0c7c1eb834e86070c0c343483b841e16c46b0437f82aa3842142c28514fe0e1c1c1837f14f90a16142883b071a0e24540483b970e0e3c53c4285850a2e22407ce7316d91fe67a2880e8eff13bc19c84a9224515be7998660891b12e42468bfa86b319241ac8541031e15ba3b5c647212d14be2848f0088df108c32084a909da196c3bf87b50f661ef438c876b0f023684736846f084a14bc0148145019602743688cc88fa313145fe46d98db201ea1d7c5c7075d1ebe261845a8f5b1a4c80c479b9ba619723bec4f31ec51de62a08fd48edf0b248434285850a2e323a8c4291ee6336239cc42f0c7518062dc85b3041e1802392cf211f8a20d2391c03b1d0d1c8628c85368e3f124c05a902484230a441498211054d08f6103823d00fa36a2389d0d91ac60afc10885fb82b20bc2246c4271af2116401d834f002e0c8c18e848d0926057c07a85fb1c791c4633982470f591c2e346829f1c411c26013833b0e72014a374c2030c6a431a30ac9b71362128c4d746038dce33c2137c47720cd00b610a816109fe04ec37d8d0309fe04ec374813f016e102c26d826f1a521a4c30a86870ca600b429dc2490c7509be0b084ff02761ba409f80b709b6340c205853b042a1a448088d950d0e09bc301802d1c7514ee29d904c8e0f1a446ca4705884619046b846fb82220bca374c21502c213fc09d811105dd18562058cf3092a4142016cedb0a7600b430a80a68dbb0fbc6a346cb828a059a364c4290772449422f46c18d1a40520cec57b03390d968ba8e2901e20d92350c2c7058621da313ca7d078a29ea30ec32906e117fe008801501c117be06c80d31db517a62ca8e388b5f19cc85b45ad871a149c62a90588b53338c60e8cd48b4b0fdc1d4458d8f56189c2ac458b81763d02155c5a90e3e0aaa2c4ccbf20a20ae22c2c5d51b4515a61248565a0e6402228bc5d91ce9144e019806a8a1f098c56c824f01f1134e1948374892b1a3c6ca447da07618ea239c5d31cf5072600c81c30392083c767446b8aa6080a228c5d91c61100e017804a87a73f642ad43af882618321d6c5071fb50da62eb868f17310d8632e822718e50d7e2f690a086af17c42f7432d86723af218dc3491d710c663138b9e860b088c88f42e9909220da16dc2d9109e) (ReplayFast.packedGroup 6 0xb1c4414f1585920b2c4624bd182322f426cdc0f502b2366c1314f078a123c1a789c0dd183e098c1a3833f20753c1e328836b096e109c38f8ff49df703746284ef1923e13cc493492f93020b3c4a749219de2246c2798920924724bc27689229de313bc27689169ddb265c276898c9dbb01441858161092d3b3e21890249d9b18e48184ec7926612a44934ec3995e40ec1314dcda09237344654ebd82c2057424748b19d7a0b1c16088b09d7b240416188b29d5f3abc44f8eb989e62252757c4f509ee27123fecf5909ea13cc43e47d58ffa13d43ea4adf85920b1c43643ff8b7e23ea1bfc3ff06fd17ee56f85fb17a93a6e01c801a9d2f098c74acc1323053a46314855891473e444514e8786722602741c16318e134262ed8d08912713d427988929cf713d427688a49cef13e45c6411584f204546ad4e73816a46ba730d03301c1396e02f83e49cab00d401c813e9c9f2e5c22c4e4184f213824f1ce41139a13cc4f14a158952127c4e342a99c060aa24c7c67312b505e60bc898f093e2612420ca150a4120de41b849f1081390e279888e9c8313b427789bc9c63172c84e4e2f8032004c0c3496991ea0b0c4b4410b89fe042c7174e2984920a64867828e9c4743340c34c6b849231aa643cc870525387e03e8fce9c3710a431d4e1189f6117a705cb97208d0b961728e0a9c1b094408b82e70575382e17380889a330a3c14982e51a3135360098d4c9c0f419c7254c87849209dc64380f69bfb037c6f74dfb863a3e4a6fbc52102b6139a02cc4fd1d46138402c82789beb444c22d4df1908e128c4284daf8ce636ba421c84d0946210a3a6d1850bfe03c43a64def81ae006a6f6c4f90a79071e0f981c69bd309e42b44de7816a0a4a6f1ca7b20ad375616490fe9ba710c48074d47816e0382086c24b030a35dc0868d469b930ce42af4db9830a006a5d4c4b517511c4627c8d5e8aaf155c3884db781fe431a6d7c2c31ed92e3e06e8b8f1de1368e34a8ba48bef17d42fb80889b430ca45e147038e063bf26c1c2370c3d35fe203861c9ae313c462f47958f0a1e546fe4d6b884e403a5b3cb9708b52af622580d720192aee22f842d885a10ac55cc185150b060c00d457b8af615c48934a27957a289c1e283c31571289e5b383cb1575189e3138a8507860f2c5134abd957a2dc41e38b68943b117c50e8427099d35a606e90629aab057424b4b8f81ba2e3a654cca9052d30ae31a863918552e3e31c8b8e9aa33bf410f87029a9f0ce440b4d478dce35a269dc2771d2134de69684e497d30fc420b478d8bae2fa23bfc4f306721dfc31186250f1a3af2692c77d1e49348e1d38a7e9a4329fc2ce4d1b8a9641fa68ac50b217d1c3e742870f0f1d08161a482049a1f431c08c8d730772174415a86030b6e340c678c0591d4533be0dd8f870415095e12b81c1057133ae67082b5218d339e2058cc499c3174c1dc82030b6e152c6794cd18cd21a1a665cd731e2218d466546ed89fe044473386ed01b22d02665c4fd0772080c87984e4999309e485d801a840b0d3c8638119040932fe18f834e99771b9c31d4cb982c6207265bc33912e532ce2e98be889170d0438b43798916194c1bc4caf81b240f2656c0b501ed32a68e380f68c4f189c5114ca787022cd20f3c1e7027d32662788e06992f0c4c19d476788461d9a649d0890f69323e06490b8991b36547e3430186021a1a644c5d71ad931de13081e91a9531ce349830e98d308846e84c6787022c5262bc2272275315627c849498a313ec6c14c418e5e3ec2619c3ef06b530c606e8a1c96931754343477f8b961dfa351c49f0d4613d45a442ad85820ab2614c14902cd2b6e8518ada9847092c8034c1f81ba387c8854ba18c9619ba5c4d12d1ac52dee2808f0696f316fc7064b4b88e618d46b94b49893e39b25a0c63904f2070415f4aed80763f0256cc1bb1aee0af431b825102c21f246b44ac99a8202f46da81571c812a9631d82b721e9083601e8d32830308340c047a3810e0bca307cfd70f46183a50ec50908c1239e040806c91bf171c71148dda066113c39446a5859e425c3528f0e91032374473849f11bd20862d38b488e1f1c3c55240718a5201c20fbc21f133d00be86b802f008e01fc3d3865303ee05c42ba825f08091d3632a84931d06143e31c85a483ef05c428781f68da719045c446cd87da0f1420b8c6900a91a86260850108c115fe5cb845e8a1f143c01781710afe15d412d84048b4b3f3481f450f84c6092486b44058c7609e621b827886570cac83943bb8c6a220213cc435003507de01781f6849f0fcc304841c83ef43540cc41af9aee3bb20cec3db1aad05be0b781f7035d05f62ea8553037216d20a8c4f90a710536202909882032a646aa8d2e80e30fb404e8071191903d60ac82b322b9038e217849081a30fcc8e5409185d63e6c6cc404b9f6a09e2020c3bb09ca139c68186350b750036564809120c6012c6a08aed015a2fdc131824f00822d2c6258de518b62af45a08b2b02de003407a8051810601f40ae8d211845003601281cd030a40ec188800d0d723544584404184c6093c0258bf700822d7c0ae80f48083098c1278bf715920244831804b1a822bb40208051157a04940808b4121a6378a020c263049e2fdc0489063009635045768ac9030a010407a807d008e2c243d48a6a80a3))) (q (q (ReplayFast.packedGroup 6 0xa7c12d84cd05fe10842ce8a6b099a1a443eb882300d201bc142857919fd1086348830d03061674210818503063c9c2bb857114511086348882320b6284c14285791e4d0bfe3e2829f04b62af485c80bb04660bfc625822f0c3646ac6b68d6309f213342528657001e004c01e859d10460a142b9857d06e2108431d465794d613343eb8823050a0dd432b83288faf29ac26684a51046061c60982850afa18745dd8421810a108408d8aab0fce1f7455487e08f8b2af413182450176418c348830b01ea0b341878c4b1596186c6b684eb0f8a1a44187861b09f235b23e2c4c90e4a2aac3f187d70f8a1f4a55ec0bb04c2097c5658e9694a32af45284ae58072336255ecb3707162cea52acabd161129360478c2486ef31341bb48219042068452a4821967a20845a749c99392293241cc2cb115502ee2d08c6b0176126441c84cc950f42e486685ff030d29ae7fd835094cf316c602830894bb005c00980e08fb70a144114333955641743ec87dd06661f6a52bc57d0c3902ee87680ba9453092c20241db83b63e5a512c2490ca60a3c17182490ca6321a511c3290035284e1a58bb107b638524e4c9c907160e1459949c9994e2ce2005c021003e002a4d5ca2314520df451245a794ae2a2c2d38a86934f296c1be8a5c908b02540b5480f87160e0457247d58176153c2d047a3901e2d9473e8a6a863711541a0831a8943213c25088448ed31da4535838314cd1da61c38e8c8a9f153c2618c6a8a9f1a3414f89ad0d820a7c2cd864b0c921d442a790b9219a09246a681831bdd192612590630a9a269a2b5c1831bf9153e14f8d9b0f463b822a6c6370a9a153c24ecdfd04c502ee24e89c90b4219244d78693053e19244d584230176092c2b58e9681771a4c32489ab084602ec2b5cb9b0ad626a205dc693053e02ec11e4649853e02ec42d883d0d26192412590631d2e03245cd8d830ed1192642384230c921f5470e4649884619245094c1984421c3a509c5bd0ce2150c19b8e1d183213d412387d68ed30cdc3b48e369393272414f885c939327244db8a13139213243928b77082a281a509ca13139313244e44b6596ca0df45324c4d810e31323d1c1610f4634a255ec38b160526ce13180391765161e2c382929073283c346829f135a0a7c3468839136642e4327844b08a62eec3438e2303ca0c3a4d9c66510720a7c4d9859b1e7a092c831818515793cf641c829f0d1a0c3c1858da91b362da60b08ee0936719943a88838934f112c31d4839817620e44d989a70d1a0a7c69f8337152e0d2c5b484150822273a69fce97049608f24d3c68d053e269c4d64c6b853e272634689ad8cde192c2cd49a7934e215a11ec30f047a0c2a4d3c4c3107231ac4ed829f098631ac44889a709860d2c25e902f1a7e272420889ac9a7f3cf47364c6b8a06130c14f80bb0d1a0c3c1858bb11a7e3a5c03e824b1b5102ee14f90b90492193c8c285ff017602d463582930c763efe2ba905490c7218c27b88d09f5b222427a898c9f5709445538fb48473362c11c8c50930b25f419c89849f4b0b2443a4871843e1c3a437c86f10e1163632e87b50eca1e1c2c64cb78632317a534ce47149126ee19a8cb68f6f0b3c3db49b99376128c4dc4a5594d229bc2d38a549f2313bc4a146a1a1a20e921a3c6a103060d1a18dc31b04c53e3e42c881ba0061ffa3efc7dd093e1f7a406c80b095220322e0c5c11035170e2e18fe49f1318cc7c3c4d11d992de65bc87b49f0b1a3c27c8e8a9ed706845a24eb99cf241840e5420d81ba083460f4995932a0ab249ec41511a522e616082c7117122fe45f82c31279360e27a8eb890df0b24160886e932b047c4ca431b8c720c6a67fc5d71b051dfe254877e849f027c12746a58c7e1a9218cc6210631240604e89008dbb025436e4aa789fa2a9a0c0c2b103012e661418b98952710ac5494bdf856a2f7a56fc3ed22d51236326848c927f102c8a640d183ea034218cc67506311b2627e86c890a7026c8d9418d8292063241bc83710a524061f78cfe8ad713cc2b548e18596238207cd0c5210603e2312d1150c4a387245dc8bb11820b0c49f48bb858e0b0445d487192020b14438487d95be21f416588be95bf0b1c1648860918f2b7c44482cb119521a643488c705962212434c2c7059221a27b3c2c112b530ae3188c2a9e8b194431b8f4520753cee31b86330c720cbc79d858e9ec71f3c01d8352904b0cdc19a88249eb70d1c70c4ddb923e13dc43a4931911213dc4c0443b8a86376c21d8698924b24c427689249eb3092c83180d71ad53d161b6858e9e8310bc8074f3784c23e142af4f33940613b44f94f259f3e403a767c01706da3b3a18dc24d1bfa0c6c81d4f23893214f416d48a39f22228c27b89ce868f0d1c19f8dfd172e454a230c45908c210ac6fe4f158a123c52790c54d06ce0cf421a91068a3312ec28c410b80fa042a5c7c4c10f5a2e3a721ce550487078c12149bf93c213dc4564519885e14647ad46a386621a8a44ec4fd0bb60fa41ef806500be0ec468391409107220c8aa8e429123227444d84f31121227627a84f7137d224e44989c109ee227278fc4b71af91f260ac87c885e3358c8af82f089cb045c78f84e50c7241b278fc11709cd044e00b800f1f523e840d9811301113c668368d989e2b03747fa4883a2aa2262433cf1510ce) (ReplayFast.packedGroup 6 0x1f5662686c08caf08cc3488be306e63b722c2c5a7045f038c0378585046608bc86682490cae3a5a3a6c4d10e99195e32a842719b108be34880e3061608bc04286570b0a08cc0718da904963a5a37dc4d11366123a11bc2630616058426890c0845f038c348830b0faa16141178237046602240378d0702c205648a3842f064a1bec5e490ee8fab161432b80e31a3e01bc11782370112134475e46578b0a01bc34880e30cae02141858da920c600e47ac859c8e2300f47cf46fb9ea627946c8465781c61a441858585045e08dc044815916d112962528a508b0b1a44071830e8ae315c42c2838d071e2d4a2c2ca5f0712296a2b8c65714c1153e2138c6481c7038c14c825b053e01bc2d0861b1ada16841198c130b3a153c27d84f909a1153e21786510c7615cc812451b970a0e2c5c0445b8ae645fa071c29f0b42038c1c0c6910f1905460a887e707020e2c5c1415196fe29c41c28b7c81c701bc12d829f0b3a16840718183030a17642a78ed681c701bc071869308b6146c0a8445b81c60a7c717806f04b6116c1df8d348a9f15c42a744218ffe063c42a40e38b0a096c14f829900de16742d086510d220c3437d84d10842304c7178c15085e038c62790248df701bc14f859d0ca2096c37d90dd19b636fa37dc06f04c2109c708458584b60a7c22d806e8a9f27446e9801a88b71674328854b0e710c6e5168acd07022b3a184c38b070a2d420f3ca2b145d04ee2a58f788177005c1a8406f880601bc22d8309053e04ec28581e7099231cc6ba80bb2172418c62c8138817701bc05d845b061204ec14f81e7099235d463982070636078c7d1431b80de116c184813b0d1a0a7c0f384c901b2142c12f8b9b0a72199467a8ae509b20f820f3c31b183d04ee0378309053e079c09d8c730a0a390c6a5413b80de0c2414f81e718e6116c05d80d301b204ec12482430a9e3b6c2cd413b80de036418481e7053e35d463982070a0a090c09d81590df5153e34686650a0a04ec31d84db0a71079e037830908b61324284868d053e03743438c1f007a079c2d3445b86120a7c3f180bb0b350dde5738ae3146d0c262d080bb817601bc1bb845b06123f7c1a5430986120a7c18d91451ff9116e03784cd099e3e347658ffc86ef02ec348806f06ee161406e854f08b5161605d86911a160d2a1bbc0bb00de0c26284850b069502ee03787d501760c241bb829f0b22307c6d88e2d09910dde5dc806f099a133c06e89b115222aec6a58e5511ce0dc2184c0bb0d221f540378309053e307c40784c886131a4403784cd01ba442c55d86310c6a39543438cc30e2102ee34887d51b2a01bc41486871d16186c7e383090fb602ec2c88bf506ed02ee3ed869110521f5403786870c360c246ca8e8b1f8e16145fb80ba8b0b1f6c34888290faa01bc343861b061236547458fc701b2161405dce2f017520a634887d51b2a01bc14c86871d16186c7178fc710460a141b88c4d06191f5627f806e8a9f10ac01e8517970e0d3a037c7d500de145c03787d50a9e1a445c38ffc8a9f153c1308c5100dd207e2f68d1a8827207c40b841310391f9e539837d14e91f562a7829f0b411f1601e831f09391da63b487c48c931f5442684111051161666187e68a9f01bc2a785850d22174473a45858b0a1682197c3bd065d16162c2882d00de166c346864b0fc6192411e482d80de153c2ea85a10d1a39d22c2c54f00de168485c829d0c9e114c2258bbb0b0a388a388c61322e518663888a488a9f18642a7869300de1404407c30f0c36357a30aca31101e18523f3ca250b39186630c806f0fce00f4699818704be113c0bb8bae8fcf01bc2a787e71b3e18c4349866f0b4120ae6008e0106111f9e0378eab0a9d185651a8a328a9f153c0378691170e18647178615007a0d3a30ac61500de133c6cb46158a9e1a4430c806f0c2a19bc3198e2f075a098c06f834f1b2d185630c806f0cca1d422a7c54f0b3e20ac3f344a189421852415c4cf0a9f153c03746198c322b2c2cd449da076127230ccacb0c311f5620784151059186630c8c730c321f543f3c5a10fc71a345d047d58b4e133a250cf9d0941186611990ed0faa2162252c4a5149e0e3459a44a5871e0e24525406f880612940378619053e1f8c2f6859c8fc701bc25287e30ba23b5a3f1c06f094a186414f87e31dca13342ce8a7f17721f6a3f1c9e50b39186634885d115960c3c30c8e9520c6098c6f286370b691f5e77185f285031a347a5828118c20c223e2cb6f1d1e29b2388cb27070a2caa074c0e90b69189e69d8e06894b129403785a10b360a7c2a5864b20c600e4730420f841e070a2f9c6e70b69169e14f868d061d12962d0829f0d1a26b414f868d00de13241998a8704790cce2ea871085ff00ec1a840bb989a0dc2037c4030f8a0a7c26680bb0d220bfc1868c3908422f4c199806f007a00d4252859c80df1f1405d829f099a0bfc348830d187210841998bd314d6167405d8691061a12943c6806e894b129426680a71a0e17cc76b85d710460a145288bb90fae189c2d3882a8faf068432bcb5516b10cce05d869105fe0c3455e87c5053e13342528c390cae003c009803d006a208c1428bb906e20f84042811b0665195e05d8abd0f8a0a7c26684a505fe1a441868c39084229ac32b836900de0ccc0ac8c130235195e05d8abd0f8a)) (q (ReplayFast.packedGroup 6 0x1442e58f611d7619742a187b50f0e157c198833914e629dc43f889b03060614274859313d1226e0288eff11c2226a53bceff112129ce7b080510ba2164c56089ec932b21d416588b68e5b0ce484443afa26a0eba222c33908891cae395872d132a1e62536c5cb1ba20f2489b4a678b9621fa530c54b208d297e27b887e904b172c19c858c8edb0b24160887a8b1b163431186210ed91d36412874c90c7218c27984f510c104560078114891710ac245457b8ca615ea1bfc20106fd296e04e902294ab0c5456f4a519a1e33ac6654a4f89522aa2020c0810081292e501877f13e522b62e585c513c116be45685af12d91eb63d68a458c86249a43fc31910fd110627983390882349251bc1f5204128d621490469467418472046cd81261b3246fc8df1fa2177484d4a31810e2ffa517c4c10a7928b628480db027d28ae0af8ee08327064c0744601877211cc27e820b0c02102c0428d36932b1884782495d877211cc8d38c2c90a312a442848a192562644450899512b928964ad898d13da1a9449347ad9d5e256c4e2889f13ea19cc162902a897712ec3d64a138d1e4542483c9070ce621fe43f8c5e920f241c3218cb6903f174440f498382a6260a4ebc9d713d92776221895a93af3bf447246f98f9e15520b7c6f902dd01e603c8fb293a3364472b85b68f4b177c3d243b3876602224d9c5c90f351e563ca8e848aab2eec2aa4243806a090a4d8cb8f00a126b62df89dc8c3f172c4eb422d8bb208b430f433f9b2e0cfc6c543bb8c6e0eea3b5ce810ed61e124d3c1a917c9258e2e589c0929b172c2e2894c893b06140c1849c8ed71c543b547d798261f5a3cdc2210f3523be06f8d6a915322a42788a0086132d5c18489a690d721ac27888ee87cf235c1f349579fc61eaa4a8c01100d10cbe197801a91f318d42a8834f08bd19265de88f88827192420948e780660382197c279065d072637381c90035180e00d83bd0c05195e06b80df00361f3c32b487f8c462f6a107c53f041d1a8673d887e8b0b1a841ef42ad855a16145c948c992c613b44ab48bf89e62542071c5c501c51f6e4a082c5111116160d480ff0dd104c64cd88a90fb604c4500451b8a36161446448b98dce386a2c2c51b0b09221e74f8b0f0716319a426c5d710870d0c85e482d9282091c488482b86723cfc196482982223c643764821906220f43bf8850902719743da881318bd0aee69c8d9902ba0aea409cf6d0b8a23f226ad06d09aa3662407c63306d63b32404d13710850cfe19f8dfc900b115437d47e79b22333c2d947db93360b2445447d596262c641c58a448e9b353c40c46fb94ba0bfa360c0df09d1195e06f8e4e8bff204c160880489cf044427f8435077a139a2ddc0871e8d08c62cf84ed1f7a3cca0e4c1c90461169e45c88be8b3f27d479689f28b0f15042ae4585859221aa28ec5cb0b9a23421b1c32506c61802140c0170501083e2e98d13041e16ca28dc2cb058e221a274cb971eb512d665c88088813146c53b43e194aa28ea1b6cd39194a0aea170c7ef05962fe2149caa700350a061de8e76846f102420085ba84630edc68941afa0a6138a084c109035d08ae2e285cb0b9a23620d7c2e11c95038e2e687f680df0ca424940518806038c0288acb04550146118824900de014407181af049a3fbc2cd423181c608ac565805100de168411580e30c9a093400c8017002610c42cd900f1db60db412582810c9a169c36082370462340c6aa424d83060614761422b8456038c0d78691061d08ae0d780510d22186c73141af80a2038c03781af04c603640c385a10c9a10bc5dd41af84be09340c380351cba0146028869301c60c3c115823300a201bc07181af0d260c2c74b80f51b3906be34981ae84570144071806f097a16820d7c4b521f50146071806f00a21a343268bfb035e42e486682490bfe39844d990751f7e0a4a0d7c051035e08ac346878c846f1f542d3422f807a29aa115c0e300de014434681af152e1a345fd8d3e80a3014411b818300de195412490cd2172038c117858b045626cc108422b8caa08ac3a6423780de014485c80e30caa08dc2138ae4846f092474b405181c616843488051061d05ee4108e2480a313a40d780e300a236440bd826318961c441f040518b4208cc34884e9045e038c037836f17c6014411b85a101c608cc117858682f706bc11784e902f63644625803917220f820bdc22f035e038c0378651189600e412f858719ea05ea274c0e309d21a44187822f01c601bc2c280e3045e13a412f806f0d22134437d830b1d7a14745f1458784be3a5a2c2cf8904c513a62cf806f045e038c2c28263007217fc274458580de19447c344e98ca2162c268871e845f06bc2838c890b4106be071806f035e42e486682490caa16143468bfb1cc226cc1498575105508ae1248e611366161a0d7c22f01c616140d7859b00de1a34704845b06da092c346823d030a40ea0d7c58501c608bc2d3806f0d1a2fec115824b20c600e407080b7035e304a115c68d14ce01bc3268bfb1c12195c11581850696166c21784e9092e147c3eacda90d8113a62178d3908ee26cc274903b077a3cea32bc68d047916162d0822f81c601bc348822f0c9a2fec2c88585049246144d984330421161611780e300de19342c8869117f616141198e970c72092c3ea8e2f0cad) (ReplayFast.packedGroup 6 0x13c0eb85b4887717343c38fa713ae3bf44b48ed913f90f961d988fd11e223942e284ed10350ece12b87b30f6a069402883b309320f941a18c3087cb06947e386590fde3b1c1338643048e36bc0d28fc71e6a0d9c21d8f328767069432c80510766037468082388767095c3da81a51f8e0d9c1d9844707ca22da223c7871d0a36bc4b543e58c863f9c47d43b389da3ccc2e188f0875f13b46d743678f0e0d8e74289f2861b23f477e8a0a85c3302418642d986ce0d8a12bc6610cba190c12b42c58772402a0dfc5d31b8a16cc0df83b2855f142c1dc84731e2204442728ce684cf2004401425792663b1c25684a3122a3404495420f8b9a2f6a0d2c2e1034a099c10786591f1e152c16c8202841f095c32c82e1034a0abc34a8a971026083a157c2e11f1e099c2a58257034a11cc1018d890bba06a4369865d0f6a1eec38d82ed058a0abc1568c5712d90abe38d876d133e22244a0882d183a0abc7d680ff22310b1649c8c571221083e17082570cba1eec17687b50e361e1c0d28f8f04ce152c10181a908e617743b68675041e40dc16283af055a21ec27a8906875f267c4d988ca858b24e44888b6b116d099e12b8659034a0b847c782670d2a32ca133c2e104ae3e9c0d28f8f04ce140c32e87b50f0e174c162895d118e19d429f8d850ab1099e0d2850304ae3e9c32e87b50f0e3e3c1d785d304ce18021d7c2e10eda095c7d38f8f034a19d42e9895d0a7e2e7a16cc2a12279095e1708f8f034a0ee453f8fa70cba1ed438d87190aba15b41998bd90662095c1d781b5144a0b6473d8e6d1142111a12bc1a505c23e3c2e980cf17b20d1427e83b906620ccc7d3865d0f6a1c6c3c38c2d203e0f942d782ad118e275c73d858d0b9a22f412b913e8b5f06941708f8f0666212c2d78e3f10ce16322d7c2e10b9a232a1f2cfa70cba1ed43c382e107c915767c781a50772196469043e587ca22dc7d3865d0f7e1cbc3da87871dfa31c4439816312590f964868efd11650cce5fe84c1066506d61dc84fd0ba610bc6a18c6d1ae6056c1f2805f01120d5c0da43eb8a820faa102c1bb05e104561028bd88087152c2e984fd075e0ff41dc8aa70086080c0dc801b022a396c2fb42e18f5a19743da87871d0a179c1708859034a0ccc02842e18cba1eec3c987b50bce0b8402881a50b5e280c455893713e63ccc25486c9141e171460e8d8712d60cc42ae46c99e4e17742c98779141116be0d282e10d9219ec33e83810cba1ed416285af1b0a44da364c65d0f6a179c17086c90fb61c6c3c38051034a171449c85db075e0ff41dc826712da16e412381a903720abc13c8db685c3179c4098ff705c1204e31186210c8622dc4998875132a17342788bda85c3179c02881a505c234046f886c9102620e419981a490270ccc4558a031932283a170c8131072069432c85e7102619f4539867b05c2206e6c2856e9027179c36486750fb70c6462f8e7b113e35c44f346758cea19e440946c9870206922f9c5cd10fd179e40d81a5190221622b6c5030929083e283842907721b245c68331002a083c2ac455d80a2176c067889c87fb01941a28de0877b177485043af8772082c677863514a10cce1dc85d3085234041a18a81218e056c42042c5837635946708cca84cf14fc5ec83310ab906962f98185075e0ccc0d28f8f13a6247c44a898102c60b2463182cd059e2e244a741a5875e069433d8267123e385c4ef4267834a19ec7b085f3030a060c1d7889513b20b142a5894f0376092c10582bf077a046400d41a5866623542e285bf00a20bd42f981cd075e247c45686430b2619744ec87bb031e150438087930ada068c0d28aa303ea025c1fe85e704ce08a22c3c3310b0d17ce1d783330be621f43ed45f3875e17cc470889b04560ccc46a45f3875e0ccc2f987dba30223522f9c67b1ec2223a2e0c2150be50ebe32c8333075e3e3c2e089bf0baa21bc34a8e748edb1db43ed486f875e0ccc2e58f61137e28bc453886f0cba1ed43c3855f066a164c41148a793320b244534a2f8b9623567ba887e9117231c43f45c186660ebc2e5888b10fe170431188d48b83172c32e87b50f0e157c19c8930875f0ccc2e089bf075e28bc2a18858875f0ebc2e58f7510fe06140c187e9058a201c1258d77145e14fc10584fb023213746644a2f9d761eb632187fe875f172c46a853f0c46150c32e8a4b0f6a1eec3c382ed0abe0ce43d689f5075e279a41cc83911f526fe2e583330e0f3dd443f87fb05961fa22e0c3330e0e1704470c59300a117062e58f611f4e170450448d58b963aec74e86431d8d1c1e02887070b2613ec2e58f6113fa1dfc4f64333866620c2447c8d50596223a44dc8950596236a199c33311c2061444d8183137e13a487649bf8b963abc43f89310672157c3c587bb0cba2f743218fa49263227c164898c91c30ccc44d85cb118e21fc4df8ddb1262190c1138a6c91373e1444d486f9f1e190c7d3835f10dd226e7c785d115820ccc75788c714cd0cce3ff864300a2172c75d865d0a861ed43c3855f06620ce41998a7710fe226c0c1818509d227ca199c5cb0ffe190c32e87b50f0e157c19880511dfe172c3ff88e10c8619743da87870abe28bc43f8339066629ca44cc899058a254a539c89f05962392517c64300a21a4c27583c90d0e1754517889318d2218a470c7ff0c86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150477e89210f0a091c32386991e521ce42798423138d03e614f82a502161a847ef8d1500ce01442ca80f90e16248c3f282210e0503e635080510b2a3bdc36280f91fbe345403386790cfa06ac16f89250a86091c2fc823115ba3c7415542df9832019a085c6a100ce07343fb810b03ae34547ef88c90f5a01441528595076e3a143c287911fae1f6a085c6a100ce0734085876d0cd63f1c0888c2304960b7c14f913d1da51fde03381cd0d42270c0eb879a8fcb27ec27689e88fb7254c276895e8f5b1a8403381cd1f8e255427689608e1727bc27689fe876f240c2768904839307240b9846a80cf019c837413d822206ec38540678d420edc0c28067027a060c3508eb9076d1e6e4ac84ed12c910de13c8faf0035065614d82490aca37a47a08194821f043c21b90c683af075c7e34779924e13b4499476d8eda22fc4a3476d89da3e4239ccf2910691cce32984048e3709e482342959f6a0a52387c2cd1f511c2e56c8e4c8c070464301410d840a359c10a810c888f109c2239174854b0a6c32780510d8a165415246c58e160142178c24b05e1179e12585e6818f18d431b80c6805b2edc016466b9f8e18766d68299227917de5f78fdd04b635a229dc29b04b50cae282849480170e14005804485c318ec5dd80c321690b163e7872882fb0b1c7b7406180c23e3c329875101ba01847c78249030617dc0c28b970662404c24c863b0a7e2e74330406193ca01840dd861c80c30b14170859300c2152c329853a80c3194c2f684270656152c0be80611c150b1608486590396164c15080dd0a1208340c282c48c3b3b8c27f8e548b9f0dcc2be8bc308fe18721e7c5c512ad082e6bb8637041507662e787870e1a1e6473883cf03b10dae1b586510e3d14d636284d28553437466d819e83d300d40f481868327380c0c982a889a70fb41e187b887f71b5439d846d07f64584754442b80460114898809515ed07de0fb842b0fd50b7604182dc8857089c10f87f688131024113822111811026471821f131107de11081f685bb01f4120425b84c2014415082dd04b61424335866d0d0e404c618842b007a0d3c1ee813e84b7014415084d30c96096c6eb8051054219b433584d304b6098416e8e690c96100c29a8725104601441758c91081114d628284030a691b260f2823a85bb0144150866d04c2362c02886c9054219ac26988230e4a0144201859105ba08ec7178f6500a21f542b887e5044e205216ec7250b222a5c16e46c980a20a843358dec8a6b208c1428d7f0a6919d626a85368c3f021c65044d380a20a8433682611b16096c02882a109a600f43338cf489a7096c20180510542134c41146018a5220722fbc509157502ee00780ba8bcf0ae410382f08b8701f469e44d3850a199c2694255801e095467a44118b86103c20888ec8b8724f446c445d8c6211722dacb2707f62cba197cd6f18ea07aa16cc2d9065d14ce0b185328b5f193c152419981e20c6c5d681988637195418d42e984aa0ba22bfc0d711dd0ece32983b28adb2b2c86681871c5e05dc835455d93e213b450044738ce622f20cac19508e50a96124855d17ee060c152455d8492304c2acd05718021e9c148808301ed142e1248bf701b2034c6619056854b0a9482a8de720ad0a96148828f054a32b218dc25520f5079e18d81e68977142406d8aed2215128e50384ed13ed018e1a280631bc111ce327845d8c6a18e46f141afa0ce28ac0d7444781e2305a220cce5069e117221dcbd91f7506be27d81ae87bf141c1ef42039ae611cc10190c71c3e056c78641af885206ba1f4c95b0e1e27ca1f2ca1513710ede47884ed11c90ece7ae80b520ad0ebe1288564865729fc5dc881e861b1ccc64b42e988662fca030c06114590b861958a7e85bb0d2c3a6841317150b162ec88f91b2a185c0be85b3197e15fa157c2dd1e0508f62e2861e8397069411e81091f1e19640e583b70542093212bc50b00c63caa11ecf8f034a142c6098e550dce3b8c10141d7858a18d4157410980a219640d281090d22075c28289b1097636543698f230cb61ed43c3871907023a1412b41d7834a08f424c900503ad08f6084869100a206940eb8f130a1203746ca8ff50da6196c3da87871a0a3a144ef85cb08523cda0ebc10907022082084c1a503ae2b840d28659021208f40eb902913b626c43308e9d0f6a150c38c825793e611044ef41d7821208f40c2818300a206940eb8f130a1203745cb857f1fea0cc436991370cba1ed43c38f370b96278211ec109034a095c11e82db9c5e141472a903b1dc6044415f423d8a0a3954349823d04c2352c036824305c1095e0d2810904ae12640df850901ba3ffc61886d30662202212bc1090456069433087b50f0e157c1988efb03af2084084c1a5021236ac06980d904c2093400c8eb8837f214441e4109834a142c028865902121a4c64089b1143e3c8c369865b0f6a1e1c7428858821301441d98333076604240df865905b61264028854b101e194439c41bf8cb21fbc12b87b50f0e3bf417441098766095c3da8787034a0f940eb81bf02120c320dfc54b055d04260d281090b9a174c12b87b50f0e3e9c738879b06623a742ee805d0a7e06fa0ebc2570f6a075c4fa8a05075e25b20ebc2570f6a10ec2a585cd0ba61eec176870d0f0e069428582211ce244ec19883e90bba) (ReplayFast.packedGroup 6 0x1cec00f83ef0796345c6978a991d42106464b812d025e17243b343a981da015c0ca808b014229241678b25006e0ea40228021158e0e7422a834b00be29aa1d4cb2b00ae03b459382cf164a0fbc0ca808b0d521acc3b183a9083210741e0844888f3118c23b86dd15a91126291873b006e0e740ca8cbf1652387c23190aa87531cec02b80ed01420b3c5928af101462c7c5248b2b164e0fbc302860916620e744298b2319e615843cb8c9f0892363c59442cf95e2028c58f80a114922cac59383ef032a022c040807f0046352402285610d521acc35687310ec60b3c3028609166233cc2fe8b230b46051c8d68a9b163a16c459442cf96562bc40518b1f07de065404590c316521374575814310a606c433f8b2316620b3c58e40ed80ae020407642df8a46387a076c475072e295c6d8405781da015a0a6c39708f211c46d040ed965601d659780718a522bc202bcb2f00ea2c9c0388ab115e22cac1f881950116052402b818d187e1d641df841714920f041e283cb16522c9401883a1197d015e16f8b2b07e213b452480a5163e07cc0f78b23163a142c3ad87490d6e015c5948317078a0ea202bcb2b011601fc2d8814d02e6358407681cd056a156402b414d87820f2c0a6831f1649142e0ca8b2b0116105c20e83c1078a18142bb8b2889db052428542df96620b7c58f8af1029202942858a48877f06543568a8e85bf2cac0ca81f50c12296c578407180ea2c9c59781951656028c58f8af105be01c459881f50c12296a038cb2915e2028c58f80a114922cac59781950bba01c41df8b2480e3134c1e1875b00e21d240f784ec877f2ca4578814901462c7c0508a49165606542a18b1d03de1f041df8a5a8a8700dc0ef8ee2877f158430291a685bf2bc40a480a3163e2cac1f8819501160b7c35486b30d5a1cec3b1867f077e105c1278b1d06220f040a68b3085bf2bc40a480a3163e2cac1f8819501160b7c20b841d049e0f043028b310aee2c7433f8543187a0efa2bbc14d15d215dc46b454395e20284524819507d3001482c43bf832a2cac0518b1f049e2cc41f8808b083a18140508a490f3e15848d342df95e22cac3ae8759187a06340518b1f01422924595808103ea07bc5988b1d0b620b7c1df8019062203b43cf85610b110b7e0518b1f03de2c740fa8543166101d659782df07d22ca419280751562028c58f81f503de2cc458e814d0a87017c41d4075965e2cac1f8819500ea1ae435f86ad0ec6116c58f80a50a8501d659782df07d22ca419280751492029458f8af103ea07bc5988b1d029a0f0475084fd158e44340b98e9a80eb01d4285cb2b07e2142c2aec6a90a2b1ddc28a455982422baa285c195151d0fa659583f1032a0fa43ae875b0d5a1d242858b1f014602945588543951e2922285cb2b03ea2cc476a83b689db1e5454d43e9832a2cac0458417078a0f0c5588b2501462c7c0fa83e885bf2cac59783f105be2ac40518b1f08b62bc459584a3831a1d6222dc1951656022c20e824f0c0a2cc42bc91a685bf0b7c57843e980e62cc21dbc07316490b7e5958b2f07e20b7c231818d032a2cac04586a90eb2105c1e583c5164a2ca45dc839521ce29220cacb2b01020dec0ca8b2d071e0e241c18a49164a2c9c052831d00e62c7c5788371166214b423181f5076e0b7e597814905bd0ede5958195165a0e3c52480a5163e0e0c5938389164a01cc59881f507e60dec578852d01422ac4304808b1a622b540a28e9919ae0f14170c22316510b7e59583f101163a4a0cac2df01020b842bc8bcb03290b8616f8b2b011602041f48b2f076e2c9468e831d1ab22e8c2b0845b0afa118c23d847115aa054c1708b1f01462ac4578852906fe2b1c01d8f4486ff049c613909085e701f403f8f9b1f6a0bca170cb2b166218240fa8b2f07e6022c0408e5106fe1dec59185e50b46060471282e11be50ede1db8b2a87d32cac16f8f0b164a0ede1c58bcb14910b7e1bd8b2b0c322c9c1be9069164909be575826f15a90b3e2d8818109b21e5c72942ad9dc62c72155c38d070e2c94118c073164d088e09084dd15d506ae6568ad4832b2924595861907163474592410b906a058c3ee40978eb21bbc04b852d02d6089c77440f987de026420b875d187a1ab48f3406781f208c403381950356042c10f8ea6832b088c0858265032a3e3c83786a10e163f7c2ae423184461a8403381cd032a3f1c08582651f1e41bc4648fdf0f35088e3508067039a06547e382310216019c0ca80f904463a9c0d58f3281f303e47764195a0de019c0e686a103ae042c83780f900ce0ee41558a7f04623bb40ca82ad0e3a1e2477e42ab84622044085906f01f2019c33e8eed04460b3c35382ac8217042c3bc419593fa13b44f6410b832a41bc03381cd0d42075c0858f33055608c2085c6a101f241bc08785d302150aae16f88108217042c6d1423192ce13b44ad41958d4241bc03381cd03ae03e40ca8f3304623bb4276821f07d106560ca86a120de019c0e681d70772043c53f859d00c7018c0e4423181f2019c776887112cd065683785d70d421a245d2410b8c9e0a6c1248bf70072065465d842f0ab103e6837810b01f2194c3508067039a0a641248bf70bde38ec28540f9821203e2085c10b01f219642cc410b9a0a1a8207cc4a3021603e4028859513c61b140338677054a)) (q (ReplayFast.packedGroup 6 0x30c524842b1a2e1ab455880a300b62c7c55284dd163a2ca41f6867e818704740018b2500ae007c57880bf032a2cac04580a501422c7c5588027079633a406886bb0d7a1afc37a869b0ec62a84598802d16460bdc0f9816904521034622401d873e38e2001c01d1492000c5e58b2c8173048469e8aea8007007452480a11562029458f8057003e2bc405f81951656022c03e852d01720474090822315d62ca4068915d07da1b3415182b700063ac458e40b9803a29240508ab100ae007c57880bf1656338c37b8763018602e418e831f164e2ca41e2890081872cac5788057003e02fc67186f10d6e14b400e8a4901422ac40528b1f011633dc02980fb078a0c7c59440bf828e05145918b9915a902e60508ab100ae18cc31c8025158e02e4846401d95e2007c5958081017e2b5400e8b2d0186041c59340c388d21b7201fc7a915d5007602b803f15e23c2c593810501462c7c05f8ad5028a2cac1f7808b025e1ab433f8b1d02fe007c31c807d01fa2c8c0d88b3103020ac449f80c31c920072097c057032a022c022802101d503f601f8af11e162c9c08280a3163e2cac1f780bf15aa051400f82f710a61bbc16f8844817f015c00f807d017e092407e40fb80ae01fc0e681d1163a05d401e8f9b0385034602b86370c6618e403f81cd03a203ea00fcb2b08c6007c59280d1149244c435486b30e761b543b18a99164e11d42438b2d15aa21dc575812f15e1050676a8b28825f14b4269816481a3007c592846300ae0654595808b00fa0294050812f163e2ac45788b27079611d42438b2d15aa14b40a2837f01a22b1c59881410d721aec61a86f510ee1b2c575811d1a79050602b8633165633a4697811d024207340e88aeb163a2f7c76f412f803e2c940508ab1004e2cac1e5846315321cf43a486b7025d007e595801f07e60fbc1188b3081f72a9458e401f9656007c5968c11149201ec578401f803e03ec24c80570c6618e4018814109260c74179414180ae18cc31c8283017e121c81240fb803e118c02b8b2b14922bc407d8ad50506121c5938cab0dea05040a18aeb056630220a0c52d011647140b540fb96562bc429682cd08c606540458a19028a03ec36f8c350ec61dd43798ee9082e12bc0b58ce30b8e13cc3b740fb95e205142318057032a2cac0458ad10f4221dc132800115d6370c17a8076803f007c57840eb84be2b1a00fcb23003e292407580ed98222cb2075c01f1492029458f82f703e6051c0768ab1165614b4526401f828e03b4558846300ae0654595808b003e01ec596852d00ee416435486af0daa1e0c37a81fd05aa244c78d80eb15d6047456a82b71a8103b659580a10146292458f8af100f6025c596407b88ea11e459340778a5a328c82c4057832a2cac045805701da2cb403d8a4903562ac40518b1f15e214b403b8b2501f60edc0a082c520b22c8c35782f7028e43a21dbc3f307de0fb45988b27165211fc24283d71c890b1607d81ab156201dc592803701da2cb403d8a4915e22cac29680a3163e015c0ca808b028241648b386b30c0a18243b18b31082e33cc1e08df90f2d050607d846300ee2c94578807b1492015c5958021158e050459883b7164e1b741628ad4876f01dc1db41418002001407d846301da2cb40d58ab115e22cac29680a3163e015c0ca81f5049e3acc3ae8ad5187a121c1ad8b2681f701dc59280ed165a01ec52481ab15622bc4595852d01462c7c02b8195011601f42248b2707de116c59881f50c12093c0a091670eb22b5401088530f0603ec5638b23028602d41458aeb0f9e136c394445b9656112459383ef03562ac403b8b25006e03b4596807b14922bc40518b1f00ae020404b8b231a52116c27c8d7a812f051c429809688b7020403e8d2919a643f427c853d0f2e1a4c64e84db1681112603b8b250102041a03bc0ed165a01ec52481ab15622bc4595852d01462c7c02b8195059e10ac35786b30dea1d8c12784d316622ca4192845b00ee211417a82f71646407c775857916e90b861f68b28858b02d42448481058906ae578807b1492007c0768b2d00ae0654595852d20b21aac35786b30d6e1bd43b1891315d606ac1e2816483570654595808b00a6105c1f682e080f703b45968057032a2cac04580a115622bc4296807b164a0f2c0d5822316520fb460341ab81422ac4595807b164a0f2c0768b2d15e214b40ca808b19d21aec35f86f50ec6105c03b8ce280f701ec593805701020c741ca85ce80f702845588af1014a2c7c0768b2d00ae2cac0458449164a00c40d583c1078a2ca426c8fb909ba2bac090814300f6040c05480b319762b5424491ae80f70fbc29686eb185e1b843b1807b0dde2b1410e816883572cac1f78af101422ac40768b2d00ae065403e89010eba1d6c61e87490d6e3a84563812f000a0d6c2318469035504be0508ab1025e2bc2224caf101422ac40ca8b2b01160f2c01389010eba1d6c61e87370d6e42b464b90a700a62b5421c8ac7023a3b9a076cbcb075203b45938057020a2bc21dfc463153104165588a49003e2cac1f7819501160efc05386b90dca1bcc3a5875d042e2a3c3548105082e244c1e6c3c505a32bac0b2c4dd1651041659583ef011614ac09783c5079a2ca426e8aeb0242050c0b281050f060b44895412f8116014c54e82e0825b2a3c35587350d52) (ReplayFast.packedGroup 6 0x608e8a4900da2cb4595801d06f604cc575814319c61bcc37886ad0dc6416400081028243118c075402780ee2c940368b2d165600740018027023a30ec5248af10242119409141218a4e1bd46558122804f2cac0368b2d0a4a143403b8b25007600740138bb315aa119c0908a49072a123c41f412186f60484091c393164d048604c8153178e0fec7794107804e351c2ac87e0820b05243ae875f09461ab437a8a8f108a2ac410c80b998962c7a03bc06d165a2cac0018077165e14941f88af11876292489885ad0d6604743b180c30f7101de03b8af0814b354c43b4077866201b400e800300ee2b540af8c3b074a101c243852080ef01dc050c0b3149101de0a28b2b00da2cb4296809d003a0dec0018023226201dc35786b305ea1bd43b186cb023a030c3dc841f07e6089c5988c83163d01ee00181b103e62cc46818b2280db2cac00180d100da2c94578809d003a0dec89886b30ec60284061807b165e14a45f4407b80f6029405c40c380060f041e58513156102960138a5d164a44c4354873b003a01ec26580a515322c9c2ca8b74814b009c0a28b2522621acc3b186af0dea027424c801d06f6019c0648003143202940828ab10a26030c1e08835108a107c16485c50ecd041603d91310d661d8c35586b7013a12641bd8a19025a04845938aeb080e056c29040c382c6009c59291310d621a6c04e8499003a019c0648003143200cc60685131a8e07341e08aeb152a030c0918c4b163a1d9c58f860b03de08a2052d1310d521b840138d17156200cc0708d470152040c57540a180da2c9489886af0dea1aa43708af1013a047468b8ab102662bac0a181670a522cbc03d80a480db0e7400e4049873a2c9200ecaf1020a007402884b50fb1007600180a121162924083801d164a047459580491a2e2ac2024c06d023a000c0198133026e2bac0978143136a012404e80031492008c89890950d521abc17a86f502ce10343c181ed043a090458f412f88a20d52083c0a1004e1342082c0a1003a2c940368b2a81432cb40138977165a009c3928659165a0074592846316560e240838a4922621abc3b980fb096100760508027003a1c9459640a1804e132400ec0a1003a292459580a1020a2c9c1c28af100f6180459740a188c604145938b2d025e292405083c116562bc41f7838712021d7461e86ad07d20d6a050c105164e0e1c0138003210a0c7c59480a121562ac43a08d5702661bd4578811d15d6050c0b2cce3165504be01d80030091041601d80271721011e01d8b90804f2cac0238b2d004e0414097881c8283118c2338371080e2cba097cb2b008e03ec59641078006422a082c00307120e3c5928a490076012207ed08b1491009e0238d97004e011c5968b2b07262c9c578852d01d620fa07aca8f0d5e1acc37a876301ea11945978af10a5a244c1e6890081eb2a3c07e86ae804f0dec0238b2d165610e4001846301ea2c9c013852f17560412013c04701ea2c9c680846306f62cb459584390006144c5588027164a0e84082ca49195603f63b984af01f714b457840279532009c1e5830c81eb0e4c6cb40eb88ca11a459780b99ce62b52023cb2b0872000c22a8b250172011c1e080c301a330ec52440c380da008c89886ab0e6a325c1cb8b2681732cac22a8b250147208c036c00306fa0e2c59381971491011e0238455164a2cac00184b7104e0f2c55880dd0a25011e22a8b25165610e4231806d06f60e5c5938313008e02cc5248023014644c2059c0031875011e22a8b2500060f2c55880330a262bc408e813315d602cc0238a488167050c04e846322621aa435786e10dea059c2948b2f014b39cc059406d88aa2c945958439000601b4593819717722924594838b004644c41e18315014501b622a8b2508a62cac1be806c814739ac355406d8006205c267841307962ac4019914500d902861c38cb1151d022e0018baa80bb024c8b2805280b7000c023405787961c22016c0031a2230445928aeb158e047c6428b2f005a0dec1cc8b2b0b6a0274294801f18a62ac2016ccbd0007015c0168aeb00062bc408f80ea805b015c001811d0b85000e0018af0803f0f2c7f58ce88007000c5978149165614a4045816700062cbc0a48b2b0a520fc428a86ee8007015c0ca8b2b003e2bc405f8003164a00b4524842b00461aa435586e10d6e0174575805b19d242540518ab080b7016c5588af100ba2bac08f8ac70066015c0018b25005a0b3c0ca8a4908561aa43988b2b1daa2ca4192903a80bb000c5928195005a292421586a90e622cac26e814080b7000c5928195005a292421586a90e622bc45958223028100b60168af100ae01f40508ab10172000c5928b2b01422ac40168057003e2bc405f8ce90d6a1b8402d8b9901ea2b5487b8aea80b72cac0508ab100062c9467486bb0dea029458f8057003e2bc405f808b196a2c8a016c003164a015c00f8af1017e0654595808b023a016c57580c3014a028458f8ab11c1e009c1e58ce900ba1aec35f86f50ec62a84598802d16460c1c17b81f302d225c43e1852d07de2cb41cc8b268187016c575811d00062c9402b801f15e202fc0ca8b2b149210ac0118d170d52425455886e10147028c58f82f716462e64059c10301662b5202dc11d00062c9402b801f15e202fc31b86330c720654595808b00fe))) (q (q (ReplayFast.packedGroup 6 0x10fc67480570d72002413e403180ea2cb43028b2b0126000456380250006034418e80e116520f141f6805300ba1afc1bd838f0ec6292420d80310d8e14948278b2e81c303440388075165a2cac0018af10a5a03ec09640d180ea2cb43028b2b164e2bc41f78001158e00941c1805d078a2ca4049852d158a1d7c37a81671226052457580b389ba2cba03ac605165600045638025016601d40688b2701c2304459240e187de0382068c09300022b1c012839908ea11ec5978ad5014a02ac36b86b7183633a402980cd164a0f0421c803119b901d605986051656024c0008ac7004a0344593839917722ca41e283ed00a61ad435f87310ec6106c0738f0b00e9039e1cc8bb916522cac76a8b2481a318145958001158e00941f780d1164a03861e5837d00b9034605980c380060e7c02640b38c0a2cac0008ac7004a29240598a8f00da1aa435983c50dc21d8c59480c3165e13745758a8315e1030e3d88af0816b0e445dc40b39656292468b8b250c0a024c1bd861900e20c747858b2907c62cbc6e783c50d721afc61a87630836148c052901d0b22133a052c001158e118c23d913915a9028e00183d71aae0c7c1268dfe81370e742318001158e026c038912908f62cbc56a815320be1b6c3578a8f1822292204dc09b165502860008ac7024e14a407d409b90462c9c1c180ed0c3101c61bd800300e2026c097407186f6000c5978071009a0282038c37b063e2ee405184d71656118c0008ac707e2029456a8071130502961bd800108f6025c6bc80310699028e1bd8bb908c6000c1e083d71562028c56a804d012d028e0008ac702a6417c36b86b71d422bc2050ca4901360dec5dc846300022b1c0108aeb01420f041eb8b2b012e2ac40498ad5024a029402940a1863e3b8467d409b86f644a40248b2c811b026c65a407788c611b48338ad4800b2f3c002405b80022b1c0af815b15aa2bc4575811f0d9500160028b250a462cac001805b1a56292202dc53516520e5c5dc40479c8e2ac2002c001158e001456a80ab164a2cac5968047149244c43558c1b1df1011e5928b2b165a0e240008ac7087e0e6c40c4005964a2cac596838900022b1c21f80290a6e0014282813909ba3964594400595e22c945968001158e10fc0008ac720ce1f7408f8aea8003016c0238005164a000456a80b51656030c6cb8ee7149202344738ab080032cac0598a49000202dc57580a3164e0014592807722620fcc3548b310daa349c2318876800300145928047165a000c000837b071a03f2000c0d115d602845788005164a011c02d80010a46000c05486af0dea244c5588033181a144c070848b0939034606880470a6e0002068c005008e016c00084db1b3e460a054c02320b1028e5958005164a000c1f7807701a100165958005164e011c596805b00060e0c051875d0d5a02a459480e715622a3c06840e787ae144a051c005164e028c0738047165a0e0c1f7803b0002148c0598a490132105c1e0835281cf016c52e40a9808e2cb41c18c3d024242aa051c439164e011c596838300b600042918003014602a452480e70eba1ab43b88a8f09662ac432c851306860da42d040e7808e2cb41c1810701ea2ac2054cb27008e2cb41c180eb074226ba051c0470e420002002c00501ce2922002cb2b000a2ac4054803b011a0f041e28b2920c20e4c66d408d808e2cb41c78a8f0d661d8c35786f5011a0004291841707e20fb45978b2909ba028c5754005808e2cb402d8003181a144c1eb83c116562ca41f680e7149202641c781070eba1d6c3568749008a001462581df075601cc0bd40e78076000c3a940a9863a011c5968003015202d405b8ad515d6052c07c8ab10726050407386df0ec6041c097c04d1491041e02d8b2b0006144c0238b2d0002148c04c838f020503e618e8393016a2b5405b8aeb029602a40238b2d0002148c0a080e7186a1bcc051c91315e101261c78b2a808f012407c80a3164a115402340a39656028c07cc3970093000c0008c3b1492148c5938049165618641f7809900ee2c9422a8107078203e420b85610eba1ab45478ab107ba140c6c6859c820f01dc592809900b6000429180031aae4214558831f151e2ca435983c523d901265938b2b000630ec52483ef009201de02d80010a46030c8988c950f71016e0008523023a01dc558803302662bc45758143020e2c94595809d02ce1bcc356913100b62922083c07715622bc40998aeb028604740008523165602740b386f70ec6041c59383ef19ae02cc30c8103083a086c1218b1e825b4674524410780ee2ac4000850500061f3480b8d8d07261682081c3c107ae0b8420b4077800204742918077164a02cc5248af1165603ec1bd8619071e0c743918b2c81f7023454781030d5e2cbc37a8c28812f2cac524838f0c3211ec5964027828a1b2c23480270ddd01de08e800301a2345c595406d951e023463c401d83da0222000cb2b00da2cb407d8077164a00741d08000804f1cec36a835b0012039a000cb2b15e2009c5978077164a00ec0368b2d003a0dec5248001012e041c5584097813a000c606851307820f5c59483ed082e1d743ad86ad0e92416400283ab1896077c7128b1f1a06025c591400194922cac5788027165e00741bd811d020600045584103813a2a3c35586af0d6e1bd46e7891305a1) (ReplayFast.packedGroup 6 0x2b1c035800b164e00c459283c3003a00fa018c3a1006100fe1e190a680630134023400b8006340c598816100122ca4203803f0112371c0f68207163a2c7c12786090ec229543bd8b250bca0c741ca8cf8800b2cbc002800b006201340238618807f00240018bb702c2371c712403180022b1c59780571492008404a80450d661d8c35486e10daa1ab401f80091652001459383f516560134558803700622b54055814501ca1e0c02e815b02c22bac59182d7198d00c6597803f009a2ac401b8b2b001600c44d78005164e002459483f5062e000456380571492008404a80450d521cec1ae86450d661d8c3568499000628640af805d028602fc0a38aeb164602f46da8d0305162cc43e78563003605b434b80af016218b4212405d80122ca41fa83170e760d74001878303da01ec0448b1f08162cc468685e1163a017420c4057818600fe0048b29000a2c9c1fa8317164a00fc3ad805706ba2cac04e90c300da1b0c0a1814504dd01b6302856103da17846c98b3080af1cf401fc009165216ac5954031800a2c9c0048b29000200c4563400b873a002a018c46308ee42ac0458ad480172c940048b2916560e8c52491310d521cc476a4005872e000423a8f0b080e0dc4193800b23c20012005c00b1b662cac0188475099d00c62c88412801711d4203837100022a4c00284c8801300045638af100160024558400b95e201d45978149007e2cac5788075165e14a41f8809d078200c4592806d023a002c02b86a90eb244c420b8071949201ae1bd8e46801700fc5958af100ea2cbc29483f100e22c9c04e83c1001601ac5dc841707320414524407580e22c9c578800b00022b1c89484dd06f601d2036caf1013a2cbc036852902cd01c65788b2b00022b1c0188b2501322bac0568143023e026c050809700e2000c0f6808902c22c8c10081fd03e62cc458f85b103ba25440e240a18002026401f83d90271026e1f7809d00521b6204cc4dd012f00fc5958031164a0df41f78af1013a0f040008ac7165e01b40a4852902ce105c08f875d15d630f403b8a9880e30ec401fcb2b15e200c4592800b00022b1c038803f08c611d423b8b2715aa0fbc1be8cfd01172f14848407587322bac3d48a48807f00fc5248d4500e2000426e84ff027100fe595806b00e22bc40008ac709ba00fa038caf1165602740188b25165e0fc40a4852900da059c08e8d4514921574898406d80622c9400586f30dde1ab402b9131149201b45938399177101b6377805700d600c459286f30d5a44c45248c3d165e2bc40058001153201dc1fd802d805a2b52035c031164a0dec1be8bb9164d01761e08dea80af118c0188b2500161cec36a8a99164e11d40528b2e80170004563800b15d602b402b8ab1165a01741eb8b2b164a01b4524809900d61b3a036c05d00ae2ac41eb8b2516560f045968001158e01b459390a70e6e1d744808af080db000c3e3406b823e2bc202ec057156200d40188b2500ae2ac4001806b023a2bc40008ac7165a002c57580ad028616a4595403180ae028c558400b801602ca00ec7370eba2402005cb2b165a0004563852500162bc40a4809d02ce1bcc61a90b115aa055c04e85250292059c37783a7000600c400e818c8017015c55883a71656002c0158b2d0a4a0fc40008ac7000604746a283c107ae2c94014843f0712017420b875d187a30d439b8771151a42c419d84b3164e2b5418881a5080235041bc8fb51a31017659580571562047404f80b88017292404c800a80af0004563800915e101360008ac70013049c004400b965a2ca40008ac7149200840018b2b071e14941f880450d521abc359873b0daa1d1c3b987632162105c56a83c100620134592843f151a12bc59384631ea643442d185610af2002c598808903da4322018c77707e214945948401006101365968b2b0a4a29241c783f100022b1c01080450d661d8c20b83c10d521b548588ad50006362c005808903da1f2c57580bd009a3edc85a404d94922cb4595838f00022b1c01080450d521ddc29283f1072600c659384650a21002e0008ac702ae00fc578400980622c7c02e8a49001200f40008ac7001602b457580ab15aa013463d81cd03a20ab2026c09720cd00c602e8001158e002c0558ad5001200c402681cd00ae0dec30c8097063a3e641b8405780ba29240008ac7001602b45758b2b004a01b41e28b2909ba2cbc0508af0809b29240008ac7001602ac56a80ad15d60024018804f18f60dec30c8097063a0dd41b88db50ca6187c72e8ac8801700245958001158e00940058b2d009a015c02e8a4918fe2a3a02ec08b0011015e1c18071164d01360058b2d00122cac0498001158e00940018b29078a014c35c86d1019a015c524805d06f6013202ec00900022b1c0128b2b165a2ca41e280571492024c02986bf0ec60fb40018417093639bc8ce8b2680af0e3c036400b9656024c0008ac7004a015c524800b1652311c6e7400b80ae29240048b2b012600045638025009e026c05a8b2718fe002a02bcc1100132cac0008ac7004a2c9467486b9187a1b44004838900ad00265958b2519d21ae43688c3d00022b1c012800900af2cb40658001158e02ac0568ad515d6397c83383bf164d002667486b90da2024c21f8cd50012015a018cb2b01260004563802500ea2cb40188b250712)) (q (ReplayFast.packedGroup 6 0x3b8c28d8fbb1fda358c166804700ba146c5de8f1710d631043c7405d91522efa026c78d00320d0c344859c809306f47bb4045802a2f4200cc03d0f1a1a3c0338331005e075c27e86910d1201147aa80491466006402e817302ee3ea483582cd1f1e013202ec04500921e34017868f03ae1a4434484fd1eaa28cc00c833102e6017202cc4df17a901163c6802f0d1e1a442eb805f0f1a1a3c27e802f0d22016427285d703ae30b40408cc50232387c217807f0c2e1a2400c831d067a0c8c2ce8045075e3da202fc4fd00b213940eb8c2d0102331408c8e1f1f36006c02f81731f51017e0eb84fd185a407c0bb8e3a80b30ec41da84dd00b210bc28f83b9076a13747cd8dd90caa366202ccd291f41012627e85d7077201245a584e5038201641ab405d9f520b34033804d0632017444086610f6a1e1c74288fa80bb1734033817d00ba05e47ab8f8310d1017662f817d1ead013628d8fed0c923eec0be80468093175c1dc86e908d616dc301811719e20d5a023c99b1ef62ef2022c6510c9a1672017ca970d1e00bc27e8047008a0134032804909b637dc08c8fdb0bae092c5428f41019e167202dc289054d015e4d08a0702c622ba026c045005e13f42eb8087009a011c032804909b61a447ed8119150a0bc406790730b39013601781df008d01266ad8639224209e2017c02f076a011426e8bd71b7100be1dc804509b20ed41d884dd002a003c12c913f20da0afc6e3823500be2a5c348868f012234a432a80f105d2029c2aa8261005e3d7a022c04509fa138421a804700ca3d5454240478bae3a8a022c4fd1eaa0ed455c403fa0c62f5405b918280630d1c0c186c0805b063c000402b9b4e159c84f874280531a2470440279cca179a010c5171ec9007653781a1169d002e77b80008013177c113860e800f24ec580400582b6031c00d400180022bc2001c2b520b50006001800502922cac026809d0a522ac400e8b2500020f046ab811d02ce1bcc003804d156200745928001078200dc005831d069d00060028b2b0a5202740048b2907ee05240008ac70042063461f86c319ae3a643778c351892047408f812b025205ac5758007009a2ac400e8b250006067401b8b2b013a0024594800507ee05242868001158e286418e802915aa02ac39f90b1004e118c5968b311ab218243038085163e2e9c6968ec50e1d00a6001804d15620074592803700d2073405e8d410036450415182b502da06b458e4021809a2ac400e8b25006e002c0028b2b0a5202740048b2907ee05240108ad50052001c0168b3103ea07ec58f8b1d00563b14302811d08363fe40b34007801601345588b27000e391c30c400780122ca418b86ad187a2cac04e8001158e30cc0039045149100b618e8ccf1f2619442c1848308f900a60268ab1003a2c9401b8005165614a404e814900122ca400186f30eba059c0b58bb5023a087403481e3163d00860f68005165614a404e81490006008458f80290c0a00ac5988027186a1bcc645816a804f000456380ab003a2c940058027000900ae0f6804d156200745928037000608040fd8b23163a37ac0ee83dd07b60c0c11f402980022b1c055801d164a00145958529013a002459483f70292106c3ae875f186a1bd484880e521623aa40b5846304ca2cb459382f505aa35642dd8b228043000456380ab003a2c940058005165614a404e800916520fdc0a48a371662008420d875d186a009e8488ea908c637ec593402180022b1c055801d164a00145958529013a052410e816b00e61bcc5938c351d510076005804d15620014595852900122ca429a8a68801700145958529013a002459483f700022b1c1bd800b164e00745928029062a0f0c29a841714921d741cc8737214a2cb200ec12300170dec0268ab1000a2cac294809d029200245948003062e002c592839d165a11946198741187a1bd43ae803119c5002e0048b29062e00145958529013a0fdc1e18535082e29243ae8007187a30ca003c0050002119403b846d005a2cb2002c009165200141f68b2a800b001459680071662002c1558a49009a01ac558400b800e2cc40058b23028e00145968b2f00022b1c001801d1492008404a9059007e1abc0fe86f51e1a011c02d401d80022b1c59780071662000c0058b23005601140fe8f0d02b62bac08f80ad02be2b540a38005165a2cac026852d0b522ac40138b25003a2c9a022cb2f000e2cc4205800b1646051c0028b2d00022b1c00187830dde011408f8aeb02b602241048b1f05ee05ac023c52d165501160a387830dde0592003c007009a2ac2003c005165a001c0248070807f303c82c4007800e2c940058b23040200145968b2b028e000c04e852d220a335c3b18031823a040c6ab401d872a391a003c00916520014596800b1646051c100801d14920004563800700d62ac404783c722661b0a003c005165a002c591800700570274595400780122ca40a38201003a292418a8001158e10fc0148c3f0d863574368873718921bbc19d83c1078e2ac40158d4520ee04740e6808d19aa2c7c0038deb1b822c7200ec38d012a303c054400b800a2cb459780091652000456380031656013404e852d1562340c598800b1492008429a838f20b2459c59286b30c121d8c58f81030485002e0268ab1000a2cb4595852d013a2cbc0048b290002) (ReplayFast.packedGroup 6 0x236a063c24b0e25030e32c81090b261a547c785d51cc60692049c94f00ab092c08640478cb2015406180930b9a031c3da8787008d015602a87e8818717340e687070126173406183311926031e330849917e237c2061cefb0125011e28480dd0abe0cc461880471439012e06e804b1b15030678a820d0a9e0a847fe83410692304c60b40bf8852139c088826b09763e6a049c0c1017e01540e68093058e37344638991131a265c7e3846f0a1a1bb2060c109039a42e414c90cd219e3b8c6d68249017e17340e680931ec20ecc4b440bf80ce17340e680bf0caa030485c8299219e032415780930586099c3308e9d0f6a18a438c89dc818302fc04982c7101a09242e68e9d0a7e38ea05fc1090396024c163899702122604053c77f1319024e03385f280ab04740d282cb0b9a073443f806709e2092402a805121720a6486780a701262e7a053c06709d606947b086230cba1ed43c3855f06623c041d989fc80ab0b2c2e681a510fe019c7b08e2f00aa1974049c63d0ea1015627880670b9a1ed43df87870e5e156c29f808b00aa264a045c0a718e101567b98a34806f172c01b80550596297a02ac8a50b9613bc445403790da172c27b888a804b000c1508025000a00dc02a8f7f1a6a02c4001808a80ab00dc05880031752022a01bc025006e02c4002800300aa06944db4055800a2ab40588003039a118c5848055160a0e0c0808b0b100a2c0a02acb090126015458183e11a5e0e2435a8b0b211611d4760901f161a2bf40e38b0080ab0c747be402588c6000c00280b11c26362c150808b158600dc55680bf160a03045838317004a07345848093078a015435c8c3d1866100c74440c1800600141508c5119b61f1205fc00508c6073423d8475017e3d4c6c8813b0e22314205fcb0715a62c340a98ac3155a00945848093078a015435c8c3520bd00de0588d45000a000c01b80c101862ea405f40c388aa3df418e87691045030600182a0806f000c1508e13016200140018d45006e02fe04583e1104500de6a290dd19b600dc00d831d1046432c74440b181ba00140288003000a02fc0608dab016103062848fe11f1e3eec1508e13084e442c1988a93135a04fc0278823105e213c277840f1c5635a42ff40bf8a123f84213910b1c2600145a486951b5602c4009831f0c2e09fa058c427221614240028f71069d022e0d2805680f301e43ea8389016101e603c8a3c800f0bac0034005896e060c19f4003800a0924001808b0caa109c5dd84b70df233040788dbe811712dc6cb40038006022c2ce4003830a02fc061800304c20c6a001c2491c7a19542138bbb0182342406180bf01e20a5c2ed850706360c04063840301160014709845f0776000c0ac81191a86327434a85db07821584302823521960cbc177884903da2f0406580cf019a2c6c57d8b170e9e2c52067ca47148228fc51c8a530e9d03360d090e315fd032e5778af515e62be4590874e818f03546d540c3849235aa060c427049236f432a834f09f6117c06b8728817f09242ba8e3c8007195407882e900060a5a045c0bf04923f8425c8655011502fe05f84b90492001432a842708ae1f3c2aa8595007a110205fc4b91f2a1a0c5fa40798faa0e3c05840058baa19542138249030a413409d85530aa2030485c80bf117203c4174800509ba01e414b80c30b6e44b46b740c3842a04647a140799c0601e42db40c1884e41342a885531bf902fe213904d0aa2092409d81850baa195485c80bf01e2360422384b706e62744042912d1c0635bc14b40bf884e09240c28655197502f63288ece81730cb4314807e805b0a7c3f1829d017200b43ff40b98fc6215205acde5227a076a059c4270e3d02c63ea8a43071a2c42057c7d30fd6058c3f940ad8216202a054c5811ded029e16385cd0e1a455c70240a5956a2882051c4eb0a7902862e5872c801316f4004409b877237dc6b940998d16130c280866f091a14ea04bcfe10d062fea048c4ab0add023e14d85ae811b1424733408b884e2eec32b407f89e6111203dc435050101de13281ca80eb17d40604073893e1c12037c43100dd01c6279882a80db131c028406b84961a2410285f1045901a62e382ed0eae1e2c71983350a7e237a02fc6711ea1017681386852059016e8668249053242e42bf8b9702e21172016cef700590166327804d8492375a00fc093003d012e262804985423c4a023c4c1096e131406e8238807f187408440358a023cba017cf6b14c5006600c802f0f1a1a3c0eb84fd007e00d40e783b90d22092c7f8806900fe17ea01ac01909fa00d201fc01909fa00fc01ac0351fe100fe1258019005e1e340e783b900b200bc3c6868f03ae00640e783b9008a0ed400d80470092092c01f81771ac2012c15c4047803200bc3c6868f03ae13f434886890bae10a4628871717b201140238f731c1a15a41ef83b1076a37f40248ff101123b8c0248c7d1886013c128849908520ae402d81771c36012c31e83a900ba3f9c5068549009901763fc8a3b03422bf2026c8ff07a62682023c78d0d1e00645ec86890d223e3c7dd8c51019200bc0eb8fed04962f5407f81311f1e075c28d80471ef63d32023cf8f0a36092c7b98ee31e9a3a1415c886b0f1e0b346204019805e1e3434781d70d221a24198801908520d041a48343022a011402685691f1e)))) (q (q (q (ReplayFast.packedGroup 6 0xc240f480a5007a09ec61c861502a202ac44382f718dd00f600880210026100c02286850d0200d414d85a10c263b240f4861b061202942ec8c13007600f42c789c90c6a478426684630a72079c2918c85110e18540a281a106fe26aa022c0350536167201ec6310caa47842664013802600ee010801108060a12009c0350536008400884cf09a2000c02884cf09a2153c2018013110d00d6010801108061e8a010c0350022011414d85a104c200f432982490f9e375c15480210a0e0da430b8ec9030e00ec5b34045807a194c12487cf1bae15ec0348ec9003500ee00184ce806b00d42cd4021807a008201ac59d05361a2402c8bfb0b5d004e02b8047015d004600980350076004418e8eef049200f45114011863a0044777824900a201140a78087146203bc14b4045801e02ec00181868077004c18e8eef04920114820803b09064132022c013008a15cc80e404580260c74777804d0c6a000c7f94035802605dc00a831d1dde092401a803b090618ea01dc14f010a03da01ac079002a004418e8eef04920144518818b052d004600880350aa601e40e08236806b004418e8eef006a003c872803b0fce262c705814f00ea337201dd0e5001e0c742a5912d13a1004618e8eef007600440228034802300ec18e8eef049201e4040840100fa05dc008863a80fb0c7477785a11f9205dc46e8bce8023004467a8cdb089a175c7e38c2c80f3004418e837306e2094c213835080770c74777803b01020dc40c1800304aa00d201dc31d1dde00ec04282e71e9e044c0db803480770c74777824900f20afc01d82630306067c0628bc10df100ee12482bf063a00ec05b8a8480f306cc044831d1dde09240db803500f2003c18e8a9501221be405d834f06de141c4b74079814e095201ac2491b7d004e01a83270026005c12483290aca193c2ce403580f2092401a808100f900d603c80c301960a6c05682e5080e168406684cd006a133a056c07900a2032c518824900fb05341b8407981863b44065827704ea0a6c124805104ca02b403e808502c20b9c65e8371178614dc2528463084e10cc4bb80790ae22ae466f40ad8186032c13b8eef049202b406780d1989e1242067c42f015901e60f8837700f244740d08c3715120fcc54540ad8186032c028829b17720dc41ba8ced1d7e021c17785a114fe14dc25082611b2e01e442e8e6900ce1fe431280ac81973bbc12480cb06e20dd404285810ae632a2065c0c30536032c066c36f0b39032e1b9824917821604241912e81873bbc12480cb0186167477782490d1216445fa837508f611c410840cb8b363bbc12480c3978215cc2c08a7b12ea3d740ae848301ed0306743898c804f0bac80f8026816b02d46b140a7830a2e5a049c18f0ffd02460f08ee280db092c414402d80da00b2034c017093a304a012c659021206940e5804900d2142404885cb014e009421482730662208c06084ef095a103c04986608183012432c8109014e01a40d281cb004a10a413980910b960cc44948ddc814f02442e580470212069403480490396029c46188b5119a190c19a865d1c7e1eec47582ed00c223b420882270c21029e0488047021206947c780690092196405380c10da5029e0d288cf09de172c2848335081e1974049c7b50eaa0f540278fd28123011c0e588db034a01a402481cb1f1e042432c8025085209cc86e8cdb012602444114093a16a06ec2ea8cef04161f242db4091834a072c03481090852142432c8025009202442678df48123069432c804900d204240e580251f1e10a41398093095a336c86e85d520c21b9c2d985b90bba06a405383eb130202444a48be51239024603481a50a123e3c5a481090cb20242053c97b128a2f9448c4093821201a40e58659004a24a432e87bb0f26271c48d8359021206947c78069039619642848b49139a0246030869480d3072c03489d3039601a44f38049134a019c2e58091104501a6034877f0092072c4d480690952293c19b86610c522e72034c0690092072c7c781a50212011c04989a3122e029c35280cc814f12b40e589170cbe1efc39787bb05da23447c789bd014e27042e28415016218341de8942814f0d7c4f289a71285024e04980491045024e2e584ad066a324c330406980ce01240e58f8f0212011c32c84a70126029c4bc88c1121625cc2e589bb0baa190c2078e3f0cb6261c3da87bb0eaa01a41e88d231311029e0e581090efe2602049c049021219642538067039625f44c289e70b9615ba024c093014e01240d24093834a024c024c1090cb20122058c2c10f6d024e05880c300ce072c02386d30cba1ed438c80cb07ca236c04986731e72247c4e289cb1cda108c2ab409383963e3c0d281090125033646880551285032e7c781a50212172c2c68c5f06720342061c1cb1f1e0694084804705821b4c32e87b50186028406640c38582024c46d40b1818602c406580cf12661dfc49340cf8b9604247c781a5008e190c32e87b5019e0b0439680cd819a2392067cf8f0212069432180670b96011c0678c5f01a3239402a898e819f019c41240cd80aa256a065cf15034902c606185cb0212069402380a7016214bc78383311c7e2312053c0c30212029c4cb40c38212072c4c081091f1e072c0d280470186236c48f89d91e1e1ecc38a90930125030e0e580470186) (ReplayFast.packedGroup 6 0x13c0c48f2f203627546a58e73225d017e1b48046808b0114030809501161e1c446805f017e0cc477d405f80be011a05fcf1711e502561958047003e11cc04a808b0f0e033c05f8751230209c205fc047011902562e8801f021e004c12b81c8811b460406e879881171ed401080899f1e0cac01240778a0a1a3c0098d951f1e00843da878701d626340508e8512fd014e01a805300be00843df872f0f760bb43da8077131a02844c0407780ee278405089f480ef004c1bd807711b62dac5ca83051d4a0fcc04e84170402051c34e4077803e033c050898f11ca07dc0ec405f81d6004a029c659009a2e3c06780530f6a19743fd86230c42017c107405380a6196415080cf0476017c3cc81f71435017e00f804b1de1014e2df85cd0b8a23f4282849511f500d601a8023834a004c01180070982460406080208047069401087b50f0e01dc011885f00be3a1473887fd1b0a2212011c0770112033c43681a500421efc39787bb0e021ed438687870b9a39c47d88efd18e2087c0d38e270632156c0ec81d50346008c04a80530a8e07e437e819080ef069401087bf0e5e1ed403b808b034a023427a88e4811b007c23980210f6a033c3cc85bf11ca460447d8d8911d21a8c5ec4077931a13d4465805f80421ed400f8daf128100ee742899c803f007c01280470076017c0338077011a219427b804511a5023600f80250076017c0338251011901de033825109de13c403b808d811a02fc06a80db0caa22e203bc04510c1017e02f80e3003e011c02f85cb0032236a02fc0cf10fd00ee00f802500421ed402380cf0076017c3fa403b803e3f1c0338045004a00843da87871d0a228a00fc2db003e069401087b50f0e094471d853f007600646c488f70ab500ee0d280210f6a1e1c8c0855a803f00ec00f4045800e004a01dc4290a020694061865300421ed43c3801310aa161c70c401f834a00843da8787003e0c6407a85cd1b4a00ec4c682131106004c2c980d9112500ee0d280210f6a1e1c2ad86230a7e157c6d2831904a2033c19b83390f32208c4418e970c4e194c2c980770c7600ec02240f5834a0c6401087b5019e1fc443180f50efa1fb207ac51d1e71007e3fd83690a46033c2e6887f034a00843da8787003e39c4742833117b2215a00fc677019e17340d280210f6a036487f87df003d036601087bf0e5e1ed4386898d060a0b346b181a90f39007e33b80cf00260dec0d285cd00421eec17687b50e1a1e1c87f81f71f5a29e489d8e71003e389a03bc0cf0872069401087b501b21e1c702855f09d6019c24a807681b31e1c742888d11223812067cdcd118e39a413080d9002619ec0c38ee31ec22f5c42a81330b2608ec0fb8b3d1566074c3fd40c19b2e1ed4198908880ef10e411580c1019e03ec34f843d0e55012e132864300ee01340848f8f004a069428284950cba1ed43df87870e5e03d4025822b0abe03dc07c83390b4e030407dc0cf05f103e645d840905f2263207bc26522b60ce449740f58c86099408481a5004a19743da8787009a01dc07580f522b603b449740f58c8601dc132804d004a06942828f8f092a19743da87870f661c542ea8183030a03dc136818f01de22b42af833101ea034c16c8cae81ef18ac123894d0ab503d632c864304ca042401281a50a0a19743d9871505d60a84131824504da04fc0f18c53005d03be29f854b047a156a076c5cb1b9103ae260900481bb236c27988e480db190c32e87bf0e5e09940e58f8f00da19f406e84f30f6e253a06ec7b712b502be254853080bb017463986930a0a31da02ec50503ca357a020c11109fe06ec09e82bd00ba01046834065889e0bfa024c1f503fe068a019c285074a208a009c0110099001e3e880070b26004c5fe84c1066600cc1a18065087623dc0248a07015e13c445740af8f561e247428a10809322bc16588fe80272ff42608013009101960038f21068615ac628403386863bea003c33317fa13041a18c510026166400c80dd07023e3c1508006802700cc2ed884318a60d0c6808507015e161426280651cf22aec06b85990306004a057c0330bb6210c032850706862aec057842d08b102be06b824908961592019c03306861f442148c511ee6092406b85650b3100ce54f8e3507620d0c628884d006600642838d010702037413081af198602bc14640e78492433414c8cc31eb902be2148beb015e3b84886811a81cb18d428740e1948a1972067c21f044e2362066c9d31d06236a026c659004a01342d040cb8b8a258a062c6431221030e7b88cd881772dcc56d8fc316ee2afc1e28908815f34a40ac84e2815b1e8c41140ab8022096a053c337104501fe19c8e9100fd02961f88c9a811309940d240818b2a004203ec389104501e60f98f3080eb1f3c1f34057892e1322003c057000d01a60b78aae80b3165c008404d80223e3c2e88011202e0692022c7fd06c2224a01ec8970d263c2201dc2cd03123ab2010c0210cba190442340218cba18fc42a802100763404008403b804200ec33084991a6a14647c0403b8042000c02387fa804300ec01086610a3220ca01dc65d0c7e215201ac04711e100860df8660803f0fcc00f40118022208a009c0190525004601a8261007600d475a80131426011401a84030026148c14d80210022099434086850b42184c30d8ec903ce)) (q (ReplayFast.packedGroup 6 0x1466c4003807a12e4001864d007602cc213803f063a00dc666403f80763e54341826117f500f625c80030c9a00ec059842706d602f41b7803d1f2a1a0c5fd825d178500f625c80030c9a00ec059842701ae037c792403b8c9a12e404b8d7d1cfe0aa425c8d7d0c9a109c0028ff2806f0214610907c800719540018427006e037c66c40378caa000c21380111fe63c7a01ace55012100b6016800680570e1c41140258716208a011c38d104500861c78822803f03941b24015813e005200cc2c117d9005e1908064802b0fcc51b4007800e2172009c21f121d003e00a800f002e0662003c0070852001c32c8013009a00945c781a48027004c2e580210f6a1e1c124855b1b4a14fc6dd8854802700644184007803e004c0d28007004a3b2c00c89e1002606940038f8f0212015400f801900260424011804b1211008e00f8013034a001c7c781090032247c321865d0f7e1cbc02a80b1129d007e00981a5000e3e3c084805500260424403801f09e6209416080c50cba02843da401f900e004c084898d058219cc2e581a5000e009476580e10f6a1e64493806d13e9004e01087b50f0e007c07680230026001c01a802b003e00843da8019115a253c40a83191baa010444a4035803e00843da87190f0e00ec01f802b00421ed43c38019000e00d474281e11b5a252a01ac01900421ed43c38013003e00fc4ed802b0e32001c742855b129618a46d6803703be076c01e89cf095200d201fc02b003e00843da8019007e02844a74035991e110a015c01f00421ed438c8787005600d401dcc8f017100de2758d5f00cd00d6009802b00460064456800700421ed43c38249219a060c6d280ef0e662762015c673003e004c01087b5003222b440a82c10f3213cc41840238032007c01087b50f0e3a1401087b50f0e03b44ef401f8032271400f8023005600841b387b4805701040034023803e004c32c80230b32001c0c2802b2172034c0c18de880573d9c4c6402380421ed43c3836300421ed4009801901961e1c6d2801f000e00843da8013131e38c44f3805d0032032c3cc898d000e061412480cb00421ed43c380070cb2060c2af80ef0b4a10141e4865313d620dc77a401f8026006406580210f6a1e1c00383191d0a156c6d2853f003e06140c180231c621e644f38891110601ec38d40238032001c0c2801f0026032c01087b50f0e156c29f8da510f2226485c86531cc1007e0098019019600843da87870ab614fc6d28007030a060c42a86531451004e0108765000e007c18c8023002600ac2e58f8500ce24c43d5402b802600644e240138046001c01087b50f0e007c00c80ed00260dec3028021130222540158f8513a500ae16487bf0e5e1ef43c084a902c6420429982fb05fa0fc40aa8078804700843da87870032008c0768830804700843da87871d0a007c003898d004619ec1608da513e6256c1af89ec804700843da83190032001c4e28e311d96279a00fc691000e08cc0114019839600843da87871d0a21645ec8035000e06d4009833d068a001c01a83690396006427e83b90702007c21b8043005500d632c8599000e004c0e582490ca6152c0c183fd080900ae27e8fab04f2431c6b98203013635045f5862f010e0a9c14b401f837211aa003c02b006a007c01b88fb0ba2042401087b50f0e004c85c90cd053235b43eb80c909d617b447a856d1b4a23a48c08073000e239201bc0350056007c08480210f6a1e1c2e680470026369462a8593141100d600f810916f20082015c01f021200843da87871d0a00d42e2802b003e042401087b50f0e099432c90b9219a0a6486781871dc6377c2af800102da05dc03485990ca6039c71482e3006e1bfc3a2803b0bba3d24656403b80421eec1768eb716860a1c2bc8b3e806f00843da87871bbe1eec176870104ca064410d8049227500d647e802b806e00d402385cd003e042401087b50f0e099432c8013219a0a64124837b219e304c0c38ddf1d0a156c000816d0a8a07fc01581910dfe1c9c01d85eb07e60fe45b68b710b3213645e0403b85321a4c7168b7b230900de01a801f021200843da87bb0e021e1c13290cd0532433c0c38e851dfa0124000816d03221bfc39385e2806b007c08480210f6a011c2e687190f0e00d485c90cd1c5e03247428efd141e282c6408a6113c2016c03f89f4806b007c0238693021200843dd82ed2276085c011c299061d007e3fd803b006e00843dd82ed00462dac00f4023806e00843df872f0f760bb43fd80470a4600d402983c100260dec01d80cf03ee447c17e8201028e007c5ca83f3013a1a7420b401f806e00843da87870ff6011c0118523006a014c009801f1d0a013c507403b8ff6011c022803700421ed43c38023003e004c01d804f821e018a022c7fb008e148c01a8052806f00d43fd80470a46072c0294035803e011401a8523008e22f402280350a46011c4368045006a148c01b8013034a00843df872f0f7a1e040238605019e232c278837b0a4619640b180cd05fa0bec0038219044a0b4c47287ef0a6602940574045809e011400f80951e6a022c067805f00ce0ffc3cc405f86d2013c022801f012a3cd404580cf0119013e00f80951e6a022401087bf0e5e1eec380808b0e1a1e1c06780470a0a004c124805f00ee3a147d88efd043e389c0d182cd03b2) (ReplayFast.packedGroup 5 0x1600380170b2e418c1668e4b016e358c0b9803900364364125800d016a44f400986830b2a198c2fc8dbf08c20054000818f04d227f400e859f000a01bc56d849b13f100160029062803b000400e8c5d15b90056831824b06da001c83182cd1c9602dc6b181730072006c12580130cc601bc3418dbf08c2024454a8075002a02d486c800d144e02ec48b89cb0936246a00ac00720c6358c0b98e4b016e00e400d824b0cc6235a009c2cd1ac6418c0b980390122392c05b801b0d0e13ec09a8a5c801b001c00682cd002a004c7258d6320c602dc0b9803909d2006c048903514b9004e00380150052165477b84c70b2e003401689350002063c012823b22fa22c40098a1b1272001c34580a3079d00960038029005a003400a8595126a3bdc000818f0a8212f48ac868b098e19bc3198b9b04c60324018915b084601c448f4015801a00b401480171921004e1108012801b00b4014800d05d6001c00b84c7049600a434586750a7900360038029097a1a2c00a8bcd006600ac2618a630076097c006802521c62d6c01ecbcf16b900ee003866514c6375c01bcb5b006b00945af402b800e19bc3258a6316c200ac0118b5d203a2d6a019c0070052005434585970d924542014c0070d162fd42638010802b001c014868b173600cc7c28007097a431456b8b450a4600d471c8c53181617a455b8b01234e0e840a28b5f16c62d6c1e58014806b001c12f802f0002002c325859501323d8c05480ac8067001c014868b1736098c31c86330f5e19bc263834b0e9a2d6a014c007168a07dc2c88ef7000200bc2cb8402804f436c0034017800e092c00b866d20c600e4332803b080600a40198027178202b2019c0070052005c336824b20c6199433480510022031c2fb85ef0c7600dc343803505e2358c0438215185645fc7a54029800e005c3369063005217dc0198037000e005c334859b1d16323201bc039026a14145eb858b099100ce00380170cda418c01480d30bee0044028824b057619943348bbb0e522f9c194859b1d163b2c26a80568053001c12580170cda418c01c86650cd20144008859b004e18ec66c806b1d162f842299182804f18d42258e60802f092c02880110576001c12580170156199c00184031bae00cc217806f01a1005e0039063004e005c3448029007a13ec1d680371ff900f637d822f229e0d2a00bc00720c6005c125859b175e192c2a68dd6804f009c0288011018e00042018b4d007a0684532807d1f1500f652c8023168d009e0288011004e02d201dc4551bad00de00380ab0cde192c8a2859a8007000c00340059a72329472540038c9a109c01d80df0006))) (q (q (ReplayFast.packedGroup 4 0x1a005cd8b04c20002002c00705360002001c007053e000600380050002000c0474005800e0004009805900221654002885510b620543d28858800b001c00080110b2a003c7108fc900721a0402c82490dce16947e6819302e60a542e080e88007001c04080018016001c2ca800d1806001c001801b0b220074002840314c60144000802916b600bc30f8b5f029e007a001c01d000a100c531800300522d6c5af90e3007900a600e8005080600d4531401b803a00142018a63006e001400e840314c6006c5ae802900062f3a00dc01d000a100c00d8a628053407401b40258b2e001a006c007001a007460280010126165442a401d80a2005c175400d800a00742018a63001a000477b858116ba006e8718b5e801b001c2018051000a00340178025003608ec5af8b61082613f43348bb0804b001c002840314c6021c0418591046a38bc5af8373003f438c5ae401d800e1654005c4210015006e002840314c600845af4015902a089c42d4005800e0b34002868d0615004e1528006800b001c0028081000e001412482cd0c9e0a4414780071c060044006808f0006388425f80f101e61a0434191851c0205c43d38fc9010e00e45f38caf003e07ac53e8133198900166488007059a392c6b19063002e02dc01c8005098a460c09a809119a1) (ReplayFast.packedGroup 3 0x1e0098007001e216a003c00b10aa216c00287ff1aa21fec27e8006801721540058017000a007c0158023005e00d42e5876a8017005c00280290062007420180a714e200045c080210016005201ac00b0e9900ce0058066803f002c00f403180160d2a017c00b138900ae00589268047002c4ad400d907a002e0058001801a000200ec0050039006e015802e802b001400b801d002a00a45bf4015800a005c00d8015170a008c53a4015814e007a001c003002900be0018dca805b000c02a402b80060b72014c0031921007e001915a800f4514003401b80060baa009c003102900462ca8006801f1644003400d8cda)) (q (ReplayFast.packedGroup 2 0x1fea001c8550006004c11385c50c0a0034002818303361ffc3f4818f0012006427a82c910b2201c6b282cd0036285c5d3400390aa002c302800500261ffc0018d51001200643fd8859005a201a005c001000f009442d4001800a005c0148013000e171400b88070582001c113867300022e9c27580270065) (ReplayFast.packedGroup 0 0x10022000400388550026000c00287ff1aa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27182 : (runProg 6 (evenMask 217) (s27182,get4 s27182 0) p27182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h109 h114 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4816 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),Z5848,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u71 Z2016 71),(R Z2876 u127 127)⟩,⟨⟨(R u71 Z322 71),Z4984,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,(R Z6864 u104 104),Z1378,Z1378⟩,Z2228,(R u126 Z3201 126)⟩,⟨⟨(R Z620 u5 5),Z5418,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1639,(R (R Z7444 u28 28) u80 80),Z1639,Z1639⟩,(R u126 Z2386 126),Z3512⟩,⟨⟨(R u65 Z856 65),(R (R Z5607 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z7772,Z1822,Z1822⟩,(R u116 Z2649 116),Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4847 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1195 20),(R Z6716 u80 80),(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2083,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z5028 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6895,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2247,Z3335⟩,⟨⟨Z654,Z5466,Z654,Z654⟩,⟨(R u65 Z1694 65),Z7587,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2452 u127 127),Z3606⟩,⟨⟨(R u20 Z976 20),(R (R Z5652 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u116 Z1860 116),(R u116 (R (R Z2718 u84 84) u114 114) 116),Z3825⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4871 u12 12) u76 76),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1233 u84 84),(R Z6787 u80 80),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R Z2157 u58 58),(R u57 Z3021 57)⟩,⟨⟨(R u65 Z428 65),Z5237,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1504 62),Z7064,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2279,Z3382⟩,⟨⟨Z705,(R (R Z5520 u63 63) u127 127),Z705,Z705⟩,⟨Z1743,(R (R Z7647 u28 28) u104 104),Z1743,Z1743⟩,(R u57 (R u50 Z2509 50) 57),Z3647⟩,⟨⟨Z1067,Z5714,Z1067,Z1067⟩,Z1924,(R u62 Z2780 62),Z3866⟩⟩,⟨⟨⟨Z290,Z4926,Z290,Z290⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6835,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R Z2188 u122 122),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z488 u76 76),Z5273,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1582,(R Z7267 u104 104),Z1582,Z1582⟩,(R (R u109 Z2342 109) u125 125),Z3441⟩,⟨⟨(R u71 Z751 71),Z5568,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u3 3),(R Z7737 u28 28),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2613,Z3694⟩,⟨⟨(R u82 Z1109 82),(R (R Z5751 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R Z1972 u104 104),Z2832,(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4826 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1165 71),(R (R Z5865 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2022 71),Z2888⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4990 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1385,(R Z6874 u104 104),Z1385,Z1385⟩,Z2234,(R u126 Z3301 126)⟩,⟨⟨Z628,Z5432,Z628,Z628⟩,⟨(R Z1654 u94 94),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u126 Z2393 126),Z3524⟩,⟨⟨Z917,Z5614,Z917,Z917⟩,⟨Z1829,Z7799,Z1829,Z1829⟩,Z2656,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4852 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,(R Z6726 u104 104),Z1206,Z1206⟩,(R u121 (R u109 Z2115 109) 121),(R u57 Z2945 57)⟩,⟨⟨Z387,Z5052,Z387,Z387⟩,⟨Z1464,Z6900,Z1464,Z1464⟩,Z2254,Z3351⟩,⟨⟨Z664,Z5474,Z664,Z664⟩,⟨(R u65 Z1701 65),(R Z7591 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2463,Z3614⟩,⟨⟨Z1023,(R (R Z5662 u63 63) u127 127),Z1023,Z1023⟩,(R (R Z1893 u5 5) u45 45),Z2741,Z3830⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4884 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6808 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2164,(R u57 Z3034 57)⟩,⟨⟨Z440,Z5245,Z440,Z440⟩,⟨(R u62 Z1516 62),(R (R Z7132 u28 28) u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2290 u76 76),Z3388⟩,⟨⟨(R u7 Z714 7),Z5537,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z7691 u28 28),Z1756,Z1756⟩,(R u57 Z2518 57),Z3663⟩,⟨⟨(R Z1074 u69 69),Z5721,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z1935,(R u62 Z2787 62),Z3875⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4933,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1358,(R Z6842 u28 28),Z1358,Z1358⟩,Z2198,(R u116 Z3114 116)⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5284 u63 63) u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1600,(R Z7303 u80 80),Z1600,Z1600⟩,(R (R u109 Z2347 109) u125 125),Z3447⟩,⟨⟨Z782,(R (R Z5580 u63 63) u127 127),Z782,Z782⟩,⟨Z1796,(R (R Z7743 u28 28) u104 104),Z1796,Z1796⟩,Z2633,Z3713⟩,⟨⟨(R u82 Z1121 82),Z5779,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R Z1976 u104 104),(R Z2850 u63 63),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4835 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),(R (R Z5871 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2042,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u7 Z337 7),Z5008,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,(R Z6886 u80 80),Z1390,Z1390⟩,Z2238,(R u126 Z3305 126)⟩,⟨⟨(R u109 Z635 109),(R (R Z5442 u63 63) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1659,(R (R Z7463 u80 80) u104 104),Z1659,Z1659⟩,(R (R Z2422 u45 45) u63 63),Z3545⟩,⟨⟨(R Z943 u3 3),(R (R Z5624 u63 63) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,Z1846,(R u116 Z2697 116),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1222,Z6756,Z1222,Z1222⟩,(R u121 Z2123 121),(R u121 Z2956 121)⟩,⟨⟨(R u1 Z396 1),Z5208,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1484,(R Z6961 u28 28),Z1484,Z1484⟩,(R Z2267 u12 12),Z3357⟩,⟨⟨Z675,Z5491,Z675,Z675⟩,⟨Z1712,(R Z7596 u28 28),Z1712,Z1712⟩,(R Z2477 u64 64),Z3620⟩,⟨⟨(R Z1049 u5 5),(R (R Z5692 u63 63) u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u109 Z1899 109),Z2761,Z3854⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u121 Z1274 121),Z6814,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2173,(R u121 Z3058 121)⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5258,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1555,(R Z7158 u104 104),Z1555,Z1555⟩,(R Z2294 u76 76),Z3415⟩,⟨⟨(R u7 Z722 7),Z5544,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u114 114),Z7705,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u121 Z2550 121),Z3670⟩,⟨⟨Z1079,Z5736,Z1079,Z1079⟩,Z1945,(R u126 Z2800 126),Z3881⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4953,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1369,Z6848,Z1369,Z1369⟩,Z2217,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z535,(R (R Z5297 u63 63) u127 127),Z535,Z535⟩,⟨(R Z1604 u127 127),(R (R Z7413 u28 28) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u62 Z2364 62),Z3470⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5587,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1813 u67 67),(R (R Z7754 u28 28) u104 104),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u116 Z2640 116),Z3727⟩,⟨⟨(R u7 Z1135 7),Z5784,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u7 Z1986 7),Z2855,(R (R Z4775 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4839 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z1187 20),(R Z6411 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2053,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z341 7),Z5016,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1421 90),(R Z6891 u28 28),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2242,Z3321⟩,⟨⟨(R u109 Z644 109),Z5455,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1674 1),(R (R Z7479 u80 80) u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u109 Z2428 109),Z3589⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5646 u63 63) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1853,(R u116 (R (R Z2714 u84 84) u114 114) 116),Z3818⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4864 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1229 u84 84),(R Z6781 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2136,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z421 65),Z5224,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6993 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2271,Z3375⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5507 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u50 Z1729 50),(R Z7613 u104 104),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R (R Z2504 u80 80) u104 104),Z3641⟩,⟨⟨Z1056,Z5708,Z1056,Z1056⟩,(R u109 Z1905 109),(R Z2770 u125 125),Z3861⟩⟩,⟨⟨⟨Z286,(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),Z286,Z286⟩,⟨(R u121 Z1280 121),(R Z6829 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2183 u122 122),Z3071⟩,⟨⟨(R u90 Z483 90),Z5265,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1574,(R (R Z7252 u28 28) u104 104),Z1574,Z1574⟩,(R u109 Z2332 109),Z3425⟩,⟨⟨(R u71 Z745 71),Z5549,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z7723 u104 104),Z1773,Z1773⟩,(R (R (R u50 Z2581 50) u52 52) u58 58),Z3689⟩,⟨⟨(R Z1102 u18 18),(R (R Z5746 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,Z1959,(R u126 Z2813 126),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4969,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1374,Z6856,Z1374,Z1374⟩,Z2223,(R u62 Z3191 62)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5308,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7422 u80 80),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u126 (R u109 Z2377 109) 126),Z3500⟩,⟨⟨(R u65 Z849 65),Z5598,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u67 67),(R (R Z7760 u28 28) u104 104),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u116 Z2645 116),Z3754⟩,⟨⟨(R u7 Z1143 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u7 Z1993 7),(R Z2872 u127 127),(R (R Z4782 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4819 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1158 71),(R (R Z5849 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u71 Z2018 71),(R Z2877 u127 127)⟩,⟨⟨(R u71 Z330 71),Z4986,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z6865,Z1379,Z1379⟩,Z2230,(R u126 Z3202 126)⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z5421,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨Z1641,(R (R Z7445 u28 28) u80 80),Z1641,Z1641⟩,(R u126 Z2388 126),Z3515⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5608,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1823,(R Z7777 u104 104),Z1823,Z1823⟩,Z2651,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,Z6723,Z1197,Z1197⟩,(R u57 Z2086 57),(R u57 Z2939 57)⟩,⟨⟨(R u71 Z363 71),Z5038,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R Z6896 u104 104),Z1447,Z1447⟩,Z2248,Z3337⟩,⟨⟨Z655,Z5469,Z655,Z655⟩,⟨(R u65 Z1695 65),(R Z7588 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2454,Z3610⟩,⟨⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),Z5653,(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,(R u116 Z1864 116),Z2719,Z3826⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4873 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1234 u84 84),(R (R Z6788 u80 80) u104 104),(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R Z2159 u58 58),(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),Z5240,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),(R (R Z7072 u28 28) u80 80),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2280,Z3384⟩,⟨⟨(R u7 Z707 7),Z5532,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R Z7651 u28 28),Z1749,Z1749⟩,(R u57 (R u50 Z2512 50) 57),Z3649⟩,⟨⟨(R Z1070 u69 69),Z5715,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1925,(R u62 Z2781 62),Z3868⟩⟩,⟨⟨⟨Z291,Z4927,Z291,Z291⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6839 u28 28),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2189,(R u116 Z3102 116)⟩,⟨⟨Z493,Z5274,Z493,Z493⟩,⟨Z1585,Z7268,Z1585,Z1585⟩,(R (R u109 Z2344 109) u125 125),Z3443⟩,⟨⟨Z774,Z5569,Z774,Z774⟩,⟨Z1792,(R Z7740 u28 28),Z1792,Z1792⟩,Z2625,Z3696⟩,⟨⟨(R u82 Z1114 82),Z5769,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R Z1973 u104 104),(R Z2847 u63 63),(R (R Z4747 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4828 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1167 71),(R (R Z5867 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2023 71),Z2894⟩,⟨⟨Z334,Z5002,Z334,Z334⟩,⟨Z1386,Z6880,Z1386,Z1386⟩,Z2235,(R u126 Z3302 126)⟩,⟨⟨(R u109 Z629 109),Z5433,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z7449 u28 28) u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u126 Z2394 126),Z3525⟩,⟨⟨(R u20 Z922 20),Z5615,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1831,(R Z7808 u104 104),Z1831,Z1831⟩,Z2657,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4855 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,Z6740,Z1210,Z1210⟩,(R u121 Z2117 121),(R u57 Z2946 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5053 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1469,Z6928,Z1469,Z1469⟩,Z2256,Z3352⟩,⟨⟨Z665,(R (R Z5480 u63 63) u127 127),Z665,Z665⟩,⟨(R u65 Z1703 65),(R (R Z7592 u28 28) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2469,Z3615⟩,⟨⟨Z1032,(R (R Z5671 u63 63) u127 127),Z1032,Z1032⟩,(R Z1894 u5 5),Z2744,Z3833⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4885 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6810,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2166,(R u121 Z3046 121)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5246 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u62 Z1520 62),Z7145,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2291 u76 76),Z3390⟩,⟨⟨(R u7 Z716 7),Z5538,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u114 114),(R (R Z7692 u28 28) u104 104),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u121 Z2544 121),Z3665⟩,⟨⟨(R Z1075 u69 69),(R (R Z5724 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1937,(R u62 (R u50 Z2789 50) 62),Z3876⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4935,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1359,(R (R Z6843 u28 28) u104 104),Z1359,Z1359⟩,Z2200,(R u116 Z3115 116)⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5293,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1601 u127 127),(R Z7322 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2348,Z3449⟩,⟨⟨(R Z783 u12 12),(R (R Z5583 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1799,(R Z7748 u28 28),Z1799,Z1799⟩,(R Z2634 u52 52),Z3716⟩,⟨⟨(R Z1126 u94 94),Z5780,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z1977,(R Z2851 u63 63),(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4836 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),(R (R Z5872 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2044,(R u116 Z2905 116)⟩,⟨⟨(R u7 Z338 7),Z5009,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,Z6888,Z1391,Z1391⟩,Z2239,(R u126 Z3306 126)⟩,⟨⟨Z637,Z5447,Z637,Z637⟩,⟨(R u1 Z1663 1),(R Z7464 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2423 u45 45),Z3550⟩,⟨⟨Z954,Z5633,Z954,Z954⟩,(R u116 Z1847 116),(R u116 Z2698 116),Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4859 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1223,Z6757,Z1223,Z1223⟩,(R u121 Z2125 121),(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),Z5209,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R Z6982 u28 28),Z1485,Z1485⟩,(R Z2268 u12 12),Z3359⟩,⟨⟨Z683,(R (R Z5493 u63 63) u127 127),Z683,Z683⟩,⟨Z1723,Z7605,Z1723,Z1723⟩,(R Z2480 u64 64),Z3632⟩,⟨⟨Z1051,(R (R Z5704 u63 63) u127 127),Z1051,Z1051⟩,Z1900,(R Z2766 u125 125),Z3858⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4896 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u121 Z1276 121),Z6818,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2175,(R u121 Z3059 121)⟩,⟨⟨(R u90 Z472 90),Z5261,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1556,(R (R Z7192 u28 28) u80 80),Z1556,Z1556⟩,(R u109 Z2323 109),Z3417⟩,⟨⟨(R u7 Z723 7),Z5546,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u114 114),(R Z7707 u104 104),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z2551 121),Z3671⟩,⟨⟨Z1084,(R (R Z5737 u63 63) u127 127),Z1084,Z1084⟩,Z1949,(R u126 Z2806 126),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4961,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1370,Z6849,Z1370,Z1370⟩,Z2219,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z538,Z5303,Z538,Z538⟩,⟨(R Z1605 u127 127),(R Z7416 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u62 Z2365 62),Z3471⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5588,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1814 u67 67),(R Z7755 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u116 Z2642 116),Z3729⟩,⟨⟨(R u7 Z1137 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u7 Z1987 7),Z2857,(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4840 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u20 Z1189 20),(R Z6495 u28 28),(R u20 Z1189 20),(R u20 Z1189 20)⟩,Z2054,(R u116 Z2917 116)⟩,⟨⟨(R u7 Z342 7),Z5017,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1424 90),Z6892,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2243,Z3326⟩,⟨⟨(R Z646 u69 69),Z5457,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1675 1),(R (R Z7482 u80 80) u104 104),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2432,Z3591⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5648,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u116 Z1854 116),(R u116 (R (R Z2715 u84 84) u114 114) 116),Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4866 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1230 u84 84),(R (R Z6783 u28 28) u80 80),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2141,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z422 65),Z5225,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6995 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2273,Z3376⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5508 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1734,(R Z7623 u104 104),Z1734,Z1734⟩,(R (R Z2505 u80 80) u104 104),Z3642⟩,⟨⟨Z1058,Z5710,Z1058,Z1058⟩,(R u109 Z1911 109),(R Z2771 u125 125),Z3862⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),Z287,Z287⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6831,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R Z2185 u122 122),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z484,(R (R Z5267 u63 63) u127 127),Z484,Z484⟩,⟨(R Z1577 u63 63),(R Z7253 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u109 Z2334 109),Z3427⟩,⟨⟨(R u71 Z746 71),(R (R Z5550 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u3 3),(R Z7733 u28 28),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R (R u50 (R Z2582 u18 18) 50) u52 52) u58 58),Z3690⟩,⟨⟨(R u82 Z1103 82),Z5747,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1968,(R u126 Z2818 126),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1375,Z6857,Z1375,Z1375⟩,Z2224,(R u62 Z3192 62)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5309 u63 63) u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z7429 u80 80) u104 104),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u126 (R u109 Z2380 109) 126),Z3501⟩,⟨⟨(R u65 Z851 65),Z5599,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z7762 u28 28) u104 104),Z1818,Z1818⟩,(R u116 Z2646 116),Z3756⟩,⟨⟨(R u7 Z1145 7),Z5843,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u7 Z1995 7),(R Z2873 u127 127),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4824 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1161 71),(R (R Z5851 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u71 Z2019 71),Z2878⟩,⟨⟨(R u71 Z331 71),Z4987,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,(R Z6869 u104 104),Z1381,Z1381⟩,Z2232,(R u126 Z3207 126)⟩,⟨⟨(R (R Z623 u5 5) u45 45),Z5424,(R (R Z623 u5 5) u45 45),(R (R Z623 u5 5) u45 45)⟩,⟨Z1650,(R (R Z7446 u28 28) u80 80),Z1650,Z1650⟩,(R u126 Z2390 126),Z3519⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5610,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1825,(R Z7787 u104 104),Z1825,Z1825⟩,Z2652,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4849 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1199 20),Z6724,(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u57 Z2099 57),(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5041 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1455,Z6897,Z1455,Z1455⟩,Z2250,Z3339⟩,⟨⟨Z657,Z5470,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z7589 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2459,Z3611⟩,⟨⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),Z5656,(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,(R Z1866 u104 104),Z2729,Z3828⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4874 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1235,(R Z6789 u80 80),Z1235,Z1235⟩,(R Z2161 u58 58),(R u57 Z3032 57)⟩,⟨⟨(R u65 Z431 65),Z5242,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R Z7078 u80 80),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2282,Z3385⟩,⟨⟨(R u7 Z710 7),Z5533,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,(R Z7688 u28 28),Z1751,Z1751⟩,(R u57 (R u50 Z2515 50) 57),Z3651⟩,⟨⟨(R Z1072 u69 69),(R (R Z5716 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1928,(R u62 (R u50 Z2783 50) 62),Z3873⟩⟩,⟨⟨⟨Z292,Z4930,Z292,Z292⟩,⟨Z1341,(R Z6840 u28 28),Z1341,Z1341⟩,Z2194,(R u116 Z3105 116)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5276 u63 63) u127 127),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1590,(R Z7273 u104 104),Z1590,Z1590⟩,(R (R u109 Z2345 109) u125 125),Z3445⟩,⟨⟨(R Z779 u12 12),Z5570,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1793,(R Z7741 u28 28),Z1793,Z1793⟩,Z2629,Z3708⟩,⟨⟨(R u82 Z1115 82),Z5772,(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R Z1974 u104 104),Z2848,(R (R Z4748 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4831 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1169 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2038,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u7 Z335 7),Z5005,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,Z6884,Z1388,Z1388⟩,Z2236,(R u126 Z3303 126)⟩,⟨⟨Z631,Z5438,Z631,Z631⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z7450 u28 28) u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2401,Z3528⟩,⟨⟨(R u20 Z924 20),(R (R Z5616 u63 63) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1833,(R Z7823 u104 104),Z1833,Z1833⟩,Z2658,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4856 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1212,Z6741,Z1212,Z1212⟩,(R u121 Z2119 121),(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u1 Z392 1),(R (R Z5055 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1470,(R (R Z6936 u28 28) u80 80),Z1470,Z1470⟩,Z2259,Z3353⟩,⟨⟨Z666,Z5489,Z666,Z666⟩,⟨(R u65 Z1704 65),(R Z7593 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2472,Z3616⟩,⟨⟨(R Z1044 u5 5),Z5676,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z1895 u5 5) u45 45),Z2757,Z3835⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4886 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6811,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2167,(R u121 Z3047 121)⟩,⟨⟨(R Z462 u12 12),Z5251,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R Z7147 u104 104),Z1553,Z1553⟩,(R Z2292 u76 76),Z3412⟩,⟨⟨(R u7 Z719 7),Z5539,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,(R Z7693 u28 28),Z1760,Z1760⟩,(R u121 Z2547 121),Z3666⟩,⟨⟨Z1076,Z5733,Z1076,Z1076⟩,Z1940,(R u62 (R u50 Z2790 50) 62),Z3877⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4936 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1363 u28 28),(R Z6844 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2207,(R u116 Z3117 116)⟩,⟨⟨(R Z519 u3 3),Z5295,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1602 u127 127),(R (R Z7357 u28 28) u104 104),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u62 Z2360 62),Z3456⟩,⟨⟨Z811,(R (R Z5585 u63 63) u127 127),Z811,Z811⟩,⟨Z1805,(R (R Z7749 u28 28) u104 104),Z1805,Z1805⟩,(R Z2635 u52 52),Z3722⟩,⟨⟨Z1129,(R (R Z5782 u63 63) u127 127),Z1129,Z1129⟩,(R u7 Z1981 7),Z2852,(R (R Z4773 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),Z6031,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2047,Z2908⟩,⟨⟨(R u7 Z339 7),(R (R Z5011 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1392,Z6889,Z1392,Z1392⟩,Z2240,(R Z3315 u127 127)⟩,⟨⟨(R u109 Z638 109),(R (R Z5453 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1666 1),(R (R Z7469 u80 80) u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2425 u45 45) u63 63),Z3572⟩,⟨⟨Z958,Z5636,Z958,Z958⟩,Z1848,(R u116 Z2700 116),Z3801⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4861 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1224,(R Z6759 u104 104),Z1224,Z1224⟩,(R u121 (R u109 Z2126 109) 121),(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),Z5215,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R Z6987 u104 104),Z1487,Z1487⟩,Z2269,Z3372⟩,⟨⟨Z685,(R (R Z5502 u63 63) u127 127),Z685,Z685⟩,⟨(R u50 Z1724 50),(R Z7607 u104 104),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R Z2501 u104 104),Z3633⟩,⟨⟨Z1053,(R (R Z5706 u63 63) u127 127),Z1053,Z1053⟩,(R u109 Z1902 109),(R Z2767 u125 125),Z3859⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u121 Z1277 121),(R Z6819 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2177,(R u121 Z3060 121)⟩,⟨⟨Z473,Z5263,Z473,Z473⟩,⟨Z1558,(R Z7217 u28 28),Z1558,Z1558⟩,(R u109 Z2325 109),Z3422⟩,⟨⟨(R u7 Z725 7),Z5547,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u114 114),Z7708,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R Z2556 u114 114),Z3672⟩,⟨⟨(R Z1098 u18 18),Z5743,(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z1950,(R u126 Z2807 126),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4965 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,(R Z6851 u104 104),Z1372,Z1372⟩,Z2220,(R u62 Z3181 62)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5306 u63 63) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1606,(R Z7417 u80 80),Z1606,Z1606⟩,(R u62 Z2367 62),Z3472⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5591,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1815 u67 67),(R Z7758 u28 28),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u116 Z2643 116),Z3732⟩,⟨⟨(R u7 Z1139 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1990 7),Z2863,(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4842 u12 12) u76 76),Z35,Z35⟩,⟨Z1191,(R (R Z6551 u28 28) u104 104),Z1191,Z1191⟩,Z2055,(R u116 Z2922 116)⟩,⟨⟨(R u7 Z343 7),Z5018,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,Z6893,Z1427,Z1427⟩,Z2244,Z3328⟩,⟨⟨Z652,Z5459,Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z7568 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u109 Z2438 109),Z3593⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5649 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u116 Z1858 116),(R u116 (R (R Z2716 u84 84) u114 114) 116),Z3823⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1231 u84 84),(R Z6785 u80 80),(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2147,Z3018⟩,⟨⟨(R u65 Z424 65),(R (R Z5234 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z6996 u28 28) u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2274,Z3378⟩,⟨⟨(R Z703 u94 94),Z5510,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1739,(R Z7633 u28 28),Z1739,Z1739⟩,(R (R Z2506 u80 80) u104 104),Z3644⟩,⟨⟨Z1060,Z5712,Z1060,Z1060⟩,(R u109 Z1914 109),(R u62 Z2774 62),Z3863⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),Z288,Z288⟩,⟨(R u90 Z1317 90),Z6832,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R Z2186 u122 122),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u90 Z485 90),Z5268,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1580,(R Z7256 u28 28),Z1580,Z1580⟩,(R u109 Z2336 109),Z3428⟩,⟨⟨(R u71 Z748 71),(R (R Z5558 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1788 u3 3),(R Z7734 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R (R u50 (R Z2584 u18 18) 50) u52 52) u58 58),Z3691⟩,⟨⟨Z1105,Z5748,Z1105,Z1105⟩,Z1969,Z2825,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4980,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R Z6858 u104 104),Z1376,Z1376⟩,Z2225,(R u62 Z3193 62)⟩,⟨⟨(R Z545 u67 67),(R (R Z5311 u63 63) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z7434 u28 28) u80 80),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u126 (R u109 Z2382 109) 126),Z3505⟩,⟨⟨(R u65 Z853 65),Z5601,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z7769,Z1819,Z1819⟩,(R u116 Z2647 116),Z3757⟩,⟨⟨(R u7 Z1146 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1996 7),Z2874,(R (R Z4803 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1163 71),(R (R Z5852 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u71 Z2021 71),Z2881⟩,⟨⟨(R u71 Z332 71),Z4989,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,Z6870,Z1384,Z1384⟩,Z2233,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z625 u5 5) u45 45),(R (R Z5430 u63 63) u127 127),(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z7447 u28 28) u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u126 Z2391 126),Z3522⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),Z5612,(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨Z1827,(R Z7798 u104 104),Z1827,Z1827⟩,Z2655,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4850 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1200 20),Z6725,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u121 Z2112 121),(R u57 Z2942 57)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5050 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1461,Z6898,Z1461,Z1461⟩,Z2253,Z3341⟩,⟨⟨Z663,(R (R Z5472 u63 63) u127 127),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z7590 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2461,Z3613⟩,⟨⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z5659,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,Z1871,Z2735,Z3829⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z6792 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2162 u58 58),(R u57 Z3033 57)⟩,⟨⟨Z436,Z5243,Z436,Z436⟩,⟨(R u62 Z1515 62),(R Z7097 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2285,Z3386⟩,⟨⟨(R u7 Z713 7),Z5535,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,(R Z7689 u28 28),Z1753,Z1753⟩,(R u57 (R u50 Z2516 50) 57),Z3661⟩,⟨⟨(R Z1073 u69 69),Z5718,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1931,(R u62 Z2786 62),Z3874⟩⟩,⟨⟨⟨Z293,Z4932,Z293,Z293⟩,⟨Z1352,(R Z6841 u28 28),Z1352,Z1352⟩,Z2196,(R u116 Z3106 116)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5278,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1591,(R Z7283 u104 104),Z1591,Z1591⟩,(R (R u109 Z2346 109) u125 125),Z3446⟩,⟨⟨(R Z780 u12 12),(R (R Z5571 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1794,(R Z7742 u28 28),Z1794,Z1794⟩,Z2632,Z3710⟩,⟨⟨Z1118,(R (R Z5773 u63 63) u127 127),Z1118,Z1118⟩,Z1975,(R Z2849 u63 63),(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4834 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),(R (R Z5870 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2041,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u7 Z336 7),Z5007,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,Z6885,Z1389,Z1389⟩,Z2237,(R u126 Z3304 126)⟩,⟨⟨(R u109 Z632 109),Z5440,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z7461 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2408,Z3534⟩,⟨⟨(R u20 Z926 20),Z5618,(R u20 Z926 20),(R u20 Z926 20)⟩,Z1836,Z2665,Z3783⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4857 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1217,(R Z6743 u104 104),Z1217,Z1217⟩,(R u121 (R u109 Z2121 109) 121),(R u121 Z2955 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z5056 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1472,(R Z6942 u80 80),Z1472,Z1472⟩,(R Z2264 u12 12),Z3355⟩,⟨⟨Z667,Z5490,Z667,Z667⟩,⟨Z1706,(R Z7594 u28 28),Z1706,Z1706⟩,(R Z2475 u64 64),Z3619⟩,⟨⟨(R Z1046 u5 5),(R (R Z5679 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R (R Z1897 u5 5) u45 45),Z2758,Z3840⟩⟩,⟨⟨⟨Z247,(R (R Z4887 u12 12) u76 76),Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6813 u104 104),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2171,(R u121 Z3048 121)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5257 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1554,(R Z7153 u104 104),Z1554,Z1554⟩,(R Z2293 u76 76),Z3413⟩,⟨⟨(R u7 Z720 7),(R (R Z5541 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1761 u114 114),(R Z7696 u28 28),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u121 Z2548 121),Z3668⟩,⟨⟨Z1078,Z5734,Z1078,Z1078⟩,Z1942,(R u62 Z2792 62),Z3878⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4952,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1368,(R Z6847 u28 28),Z1368,Z1368⟩,Z2212,(R Z3120 u122 122)⟩,⟨⟨Z531,Z5296,Z531,Z531⟩,⟨(R Z1603 u127 127),(R Z7411 u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u62 Z2362 62),Z3469⟩,⟨⟨(R u1 Z823 1),(R (R Z5586 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R Z7750 u28 28),Z1808,Z1808⟩,(R Z2637 u52 52),Z3725⟩,⟨⟨(R u7 Z1132 7),Z5783,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u7 Z1984 7),Z2854,(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4838 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,Z6407,Z1182,Z1182⟩,Z2052,(R u116 Z2909 116)⟩,⟨⟨(R u7 Z340 7),Z5014,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,Z6890,Z1393,Z1393⟩,Z2241,Z3317⟩,⟨⟨(R u109 Z641 109),Z5454,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1672 1),(R (R Z7474 u80 80) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2426 u63 63),Z3579⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5637 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u116 Z1852 116),(R u116 Z2709 116),Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4863 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1228,Z6760,Z1228,Z1228⟩,(R u121 (R u109 Z2128 109) 121),(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5221 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R Z6992 u28 28),Z1490,Z1490⟩,Z2270,Z3373⟩,⟨⟨Z696,(R (R Z5505 u63 63) u127 127),Z696,Z696⟩,⟨(R u50 Z1726 50),Z7608,(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R (R Z2502 u80 80) u104 104),Z3635⟩,⟨⟨Z1054,(R (R Z5707 u63 63) u127 127),Z1054,Z1054⟩,Z1903,(R Z2769 u125 125),Z3860⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4898 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u121 Z1279 121),Z6825,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2180,(R Z3069 u127 127)⟩,⟨⟨(R u90 Z476 90),Z5264,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1564,(R Z7248 u28 28),Z1564,Z1564⟩,(R u109 Z2330 109),Z3424⟩,⟨⟨(R u71 Z742 71),Z5548,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z7713 u104 104),Z1765,Z1765⟩,(R u50 Z2566 50),Z3675⟩,⟨⟨(R Z1099 u18 18),Z5744,(R Z1099 u18 18),(R Z1099 u18 18)⟩,Z1957,(R u126 Z2812 126),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4966,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,Z6852,Z1373,Z1373⟩,Z2222,(R u62 Z3182 62)⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5307,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1614,(R (R Z7418 u80 80) u104 104),Z1614,Z1614⟩,(R u62 Z2368 62),Z3475⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5596,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1816 u67 67),(R (R Z7759 u28 28) u104 104),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u116 Z2644 116),Z3750⟩,⟨⟨(R u7 Z1141 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1992 7),Z2864,(R (R Z4781 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4846 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1193 20),Z6713,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2056,(R Z2928 u104 104)⟩,⟨⟨(R u7 Z344 7),(R (R Z5020 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1433 90),Z6894,(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2245,Z3333⟩,⟨⟨Z653,(R (R Z5463 u63 63) u127 127),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z7578 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u109 Z2440 109),Z3594⟩,⟨⟨(R Z969 u67 67),(R (R Z5651 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1859,(R u116 (R Z2717 u84 84) 116),Z3824⟩⟩,⟨⟨⟨Z141,(R (R Z4869 u12 12) u76 76),Z141,Z141⟩,⟨Z1232,(R Z6786 u80 80),Z1232,Z1232⟩,Z2151,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z427 65),Z5236,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6997 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2276,Z3380⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5511,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1740,(R Z7645 u28 28),Z1740,Z1740⟩,Z2507,Z3645⟩,⟨⟨Z1064,Z5713,Z1064,Z1064⟩,(R Z1920 u69 69),(R u62 (R u50 Z2777 50) 62),Z3864⟩⟩,⟨⟨⟨Z289,Z4924,Z289,Z289⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z6834 u104 104),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R Z2187 u122 122),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u90 Z486 90),Z5270,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1581,Z7265,Z1581,Z1581⟩,(R u109 Z2339 109),Z3430⟩,⟨⟨(R u71 Z749 71),Z5567,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u3 3),(R (R Z7736 u28 28) u104 104),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R (R (R u50 (R Z2586 u18 18) 50) u52 52) u58 58),Z3692⟩,⟨⟨(R u82 Z1108 82),(R (R Z5749 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R Z1971 u104 104),Z2826,(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4981,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1377,Z6859,Z1377,Z1377⟩,Z2226,(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩,⟨⟨Z599,(R (R Z5312 u63 63) u127 127),Z599,Z599⟩,⟨Z1637,(R Z7437 u80 80),Z1637,Z1637⟩,(R u126 (R u109 Z2384 109) 126),Z3506⟩,⟨⟨(R u65 Z854 65),Z5604,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z7771 u104 104),Z1820,Z1820⟩,(R u116 Z2648 116),Z3760⟩,⟨⟨(R u7 Z1148 7),Z5847,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1997 7),(R Z2875 u127 127),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27182 ok27182)
