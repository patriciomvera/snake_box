import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s19823 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125356540198966) (lf 286725) (lf 286725)) (node (lf 175926223011888) (lf 12751831052) (lf 175926223011888) (lf 175926223011888)) (lf 128108608659657) (lf 1138728)) (node (node (lf 11879456909) (lf 9150593976835685220424) (lf 11879456909) (lf 11879456909)) (node (lf 14698504387) (lf 127557308317776) (lf 14698504387) (lf 14698504387)) (lf 8121147447) (lf 16644137080)) (node (node (lf 127005875298467) (lf 138002265882632) (lf 127005875298467) (lf 127005875298467)) (lf 1761367) (lf 3162383) (lf 14362001436)) (node (node (lf 16040452263) (lf 138002669486160) (lf 16040452263) (lf 16040452263)) (lf 1004422578034032798) (lf 3408225) (lf 864785692092792876))) (node (node (node (lf 4630814725) (lf 1053944574500307002) (lf 4630814725) (lf 4630814725)) (node (lf 1017928978064244931) (lf 12752027684) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 9224444023324234498250) (lf 900822189384204346)) (node (node (lf 119857371897994) (lf 15033172052) (lf 119857371897994) (lf 119857371897994)) (node (lf 1062963874826322060) (lf 114355115524166) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1693419988264583256) (lf 1035922479140667420)) (node (node (lf 1400875) (lf 138002668584982) (lf 1400875) (lf 1400875)) (lf 66526963769431) (lf 3457321) (lf 94563637493800)) (node (node (lf 1466419) (lf 4697800712) (lf 1466419) (lf 1466419)) (lf 7181492323) (lf 3482023) (lf 11543412780))) (node (node (node (lf 1400971) (lf 126456320278586) (lf 1400971) (lf 1400971)) (node (lf 44535120453701) (lf 11409227818) (lf 44535120453701) (lf 44535120453701)) (lf 7449960551) (lf 119856096297044)) (node (node (lf 1843345) (lf 125358687682646) (lf 1843345) (lf 1843345)) (lf 14966989007) (lf 1711431637323710524) (lf 963872580610506780)) (node (node (lf 8633913991695749628042) (lf 1130517866820010022) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 9224371956933029609626) (lf 3506497) (lf 12885426216)) (node (node (lf 104465887019174) (lf 1044928579017981960) (lf 104465887019174) (lf 104465887019174)) (lf 130307766132901) (lf 3375485) (lf 7084387493895012302902))) (node (node (node (lf 1695883) (lf 126456722931776) (lf 1695883) (lf 1695883)) (node (lf 57730333810761) (lf 1556568) (lf 57730333810761) (lf 57730333810761)) (lf 2023635) (lf 1053962168901124186)) (node (node (lf 8338730055520019054755) (lf 125359358771296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1008921229322158224) (lf 3187075) (lf 963880277192015900)) (node (node (lf 1062946280693858444) (lf 1130514568956166192) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510338135) (lf 3244369) (lf 15435874344)) (node (node (lf 4362575917) (lf 107758045659144) (lf 4362575917) (lf 4362575917)) (lf 1108016365787996386) (lf 102263641554972) (lf 1026920777310175286)))) (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (node (lf 17248559295) (lf 573462) (lf 17248559295) (lf 17248559295)) (lf 128108541542600) (lf 963864887586111532)) (node (node (lf 14027202705) (lf 136352864600136) (lf 14027202705) (lf 14027202705)) (node (lf 129207314768067) (lf 15972810840) (lf 129207314768067) (lf 129207314768067)) (lf 7986798679) (lf 125351036780572)) (node (node (lf 1035927981061849222) (lf 138004279394312) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 52232641372183) (lf 3293455) (lf 1053962166686400540)) (node (node (lf 35737416605737) (lf 138002265882694) (lf 35737416605737) (lf 35737416605737)) (lf 1585320401457348696) (lf 3375461) (lf 8633941012189639344172))) (node (node (node (lf 581639) (lf 8412679170193105797178) (lf 581639) (lf 581639)) (node (lf 55531042021381) (lf 107763280150566) (lf 55531042021381) (lf 55531042021381)) (lf 9224444022773874507946) (lf 12483387450)) (node (node (lf 2080595991) (lf 1117018059967332436) (lf 2080595991) (lf 2080595991)) (node (lf 1695823) (lf 127550328864838) (lf 1695823) (lf 1695823)) (lf 140754200477928) (lf 837769590141796380)) (node (node (lf 90068884478223274941366282) (lf 1130494776941264932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526426865737) (lf 3178801) (lf 1026920777309929512)) (node (node (lf 1532083) (lf 765696601867108360) (lf 1532083) (lf 1532083)) (lf 15369789603) (lf 3473779) (lf 8486484153190006341676))) (node (node (node (lf 9887652990688889487364) (lf 981890277923520576) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 48933703852103) (lf 1044928579018358826) (lf 48933703852103) (lf 48933703852103)) (lf 131407344877774) (lf 128652189450324)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (lf 16040845519) (lf 2105581) (lf 12482723868)) (node (node (lf 24741897609229) (lf 16845717546) (lf 24741897609229) (lf 24741897609229)) (lf 6510321755) (lf 3162439) (lf 125351037141032)) (node (node (lf 1531963) (lf 13153894408) (lf 1531963) (lf 1531963)) (lf 1062975421309026468) (lf 3473789) (lf 8412553067204515938358))) (node (node (node (lf 1433759) (lf 1008916274136907848) (lf 1433759) (lf 1433759)) (node (lf 127557309112516) (lf 13153910852) (lf 127557309112516) (lf 127557309112516)) (lf 2056371) (lf 1053965467436007520)) (node (node (lf 10773096719422698307588) (lf 128657893703776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 5704933395) (lf 3514795) (lf 117653516222492)) (node (node (lf 7449485359) (lf 1130534360165761072) (lf 7449485359) (lf 7449485359)) (lf 105784551419033653416149022) (lf 3424597) (lf 7084369473998944649260)) (node (node (lf 106115691405487) (lf 122052099489800) (lf 106115691405487) (lf 106115691405487)) (lf 1108016365720846502) (lf 9328820252) (lf 8412679167994082541622)))) (node (node (node (node (lf 1597579) (lf 8043645209526441345082) (lf 1597579) (lf 1597579)) (node (lf 4765294659) (lf 91269800181786) (lf 4765294659) (lf 4765294659)) (lf 1925227) (lf 1053936880133685292)) (node (node (lf 10256777044239291965446) (lf 14362001492) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15906513099) (lf 936856480001867844) (lf 15906513099) (lf 15906513099)) (lf 16712130775) (lf 819749693805658140)) (node (node (lf 22542605918217) (lf 138001461116940) (lf 22542605918217) (lf 22542605918217)) (lf 135254830145746) (lf 3326231) (lf 1053965465221333020)) (node (node (lf 11215908654132681310224) (lf 1130517869235929162) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 15101321425) (lf 3506533) (lf 7896107278036934131756))) (node (node (node (lf 79791760605864921497911300) (lf 8486484160886587736122) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15369543875) (lf 11140792358) (lf 15369543875) (lf 15369543875)) (lf 7315693613) (lf 981894679258415176)) (node (node (lf 1564831) (lf 16643981396) (lf 1564831) (lf 1564831)) (node (lf 7449747535) (lf 1071984262045827160) (lf 7449747535) (lf 7449747535)) (lf 2056427) (lf 981884780365135900)) (node (node (lf 129204227498147) (lf 1130496976098770982) (lf 129204227498147) (lf 129204227498147)) (lf 52232909905947) (lf 3522871) (lf 102260219002920)) (node (node (lf 12550824099) (lf 765703198936973320) (lf 12550824099) (lf 12550824099)) (lf 15772442819) (lf 3408249) (lf 8412724198492798189612))) (node (node (node (lf 81605370723245044590002182) (lf 8265123235300205346880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 48933166964745) (lf 11811881008) (lf 48933166964745) (lf 48933166964745)) (lf 1076488969238724782) (lf 981902375839809622)) (node (node (lf 11476967587) (lf 8486529214475047567450) (lf 11476967587) (lf 11476967587)) (lf 1513262256791076880) (lf 210014640652382) (lf 981890277923356700)) (node (node (lf 95119232770189) (lf 1130514568553513002) (lf 95119232770189) (lf 95119232770189)) (lf 6510321693) (lf 3293511) (lf 1008926169741606952)) (node (node (lf 105015911211163) (lf 720904) (lf 105015911211163) (lf 105015911211163)) (lf 61029942616103) (lf 3383707) (lf 864791189650931766))) (node (node (node (lf 1187857) (lf 1117002666804412488) (lf 1187857) (lf 1187857)) (node (lf 127557309112516) (lf 14898937926) (lf 127557309112516) (lf 127557309112516)) (lf 1126035161941164210) (lf 1053967666459263076)) (node (node (lf 15369347237) (lf 128658162139236) (lf 15369347237) (lf 15369347237)) (lf 14698569923) (lf 3211529) (lf 126450682986524)) (node (node (lf 11879702699) (lf 16846028880) (lf 11879702699) (lf 11879702699)) (lf 123710025162911) (lf 3490135) (lf 100067101294636)) (node (node (lf 105015911309487) (lf 1044949469739221000) (lf 105015911309487) (lf 105015911309487)) (lf 66527500755017) (lf 125353654517788) (lf 8634058111277509328950)))) (node (node (node (node (lf 2483101701) (lf 963872580610719802) (lf 2483101701) (lf 2483101701)) (node (lf 14161584323) (lf 91270471270436) (lf 14161584323) (lf 14161584323)) (lf 61030076604459) (lf 1026920779927552054)) (node (node (lf 50031738724379) (lf 1035947767908483156) (lf 50031738724379) (lf 50031738724379)) (node (lf 15906513093) (lf 936856480538820676) (lf 15906513093) (lf 15906513093)) (lf 16577650871) (lf 963864884028997660)) (node (node (lf 26940786647049) (lf 138000520839190) (lf 26940786647049) (lf 26940786647049)) (lf 53332287348821) (lf 3162407) (lf 15301640220)) (node (node (lf 105564995961004) (lf 1130525566220091472) (lf 105564995961004) (lf 105564995961004)) (lf 1153045214564942032) (lf 3391851) (lf 981879282807242796))) (node (node (node (lf 352267) (lf 8412724206189379584058) (lf 352267) (lf 352267)) (node (lf 98531217785703672605851654) (lf 96768432144426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941733) (lf 1117002667811340360)) (node (node (lf 14966841503) (lf 8412724221582542372950) (lf 14966841503) (lf 14966841503)) (lf 6375989319) (lf 958525) (lf 1116992771199516700)) (node (node (lf 6862972516324592599178) (lf 138001461329958) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122610245066907) (lf 3350935) (lf 1053944574500093992)) (node (node (lf 1396180759362289702) (lf 1071947978161569800) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 107598678076773038304280644) (lf 3506553) (lf 125355869110316))) (node (node (node (lf 1433745) (lf 119859653066816) (lf 1433745) (lf 1433745)) (node (lf 44535120437257) (lf 13154893892) (lf 44535120437257) (lf 44535120437257)) (lf 679987) (lf 14362402902)) (node (node (lf 12013854883) (lf 128657491050586) (lf 12013854883) (lf 12013854883)) (lf 15101206729) (lf 17249018049) (lf 1053947873035026460)) (node (node (lf 792728653582860428) (lf 16845766704) (lf 792728653582860428) (lf 792728653582860428)) (lf 1843421) (lf 3244363) (lf 1026943867054456872)) (node (node (lf 1126002723126591642) (lf 122058542137352) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 108203214755541699262988326) (lf 3506559) (lf 9150449851752004452406))) (node (node (node (lf 3288473609) (lf 8412697192288196706376) (lf 3288473609) (lf 3288473609)) (node (lf 99740291233317385788735498) (lf 122059347443786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023543) (lf 15436144742)) (node (node (lf 88858040197222780681601030) (lf 136355146301546) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 102762974726248130400632900) (lf 3178765) (lf 981902372551442460)) (node (node (lf 11745452199) (lf 16846274670) (lf 11745452199) (lf 11745452199)) (lf 8265145767599913156766) (lf 3490139) (lf 8043618180232095678508)) (node (node (lf 864796144299262110) (lf 855774098549407756) (lf 864796144299262110) (lf 864796144299262110)) (lf 66527500738601) (lf 94567328481320) (lf 8634085132875273601078))))) (node (node (node (node (node (lf 548869) (lf 8634112154473037873206) (lf 548869) (lf 548869)) (node (lf 21475369020) (lf 8560226075896518934540) (lf 21475369020) (lf 21475369020)) (lf 136904835915977) (lf 136348770959400)) (node (node (lf 14026940557) (lf 125357748158536) (lf 14026940557) (lf 14026940557)) (node (lf 15772246211) (lf 130855843250256) (lf 15772246211) (lf 15772246211)) (lf 974951) (lf 100059182333980)) (node (node (lf 127005875364007) (lf 138002668584968) (lf 127005875364007) (lf 127005875364007)) (lf 52232775721031) (lf 3211535) (lf 1008926169741606940)) (node (node (lf 16040583343) (lf 138003609010270) (lf 16040583343) (lf 16040583343)) (lf 1843297) (lf 3440993) (lf 8043645201829859950636))) (node (node (node (lf 73735) (lf 12482936890) (lf 73735) (lf 73735)) (node (lf 1613893) (lf 93469628776486) (lf 1613893) (lf 1613893)) (lf 9224444023324234498218) (lf 981886982677020730)) (node (node (lf 981886983952621706) (lf 1117015860944044116) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1062970472298791052) (lf 999913472794427462) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1693419988130267224) (lf 1053936877918584860)) (node (node (lf 58827831877675) (lf 138003608223766) (lf 58827831877675) (lf 58827831877675)) (lf 66526426882121) (lf 3522857) (lf 981879282806915112)) (node (node (lf 3959873587) (lf 111055640641544) (lf 3959873587) (lf 3959873587)) (lf 15504023779) (lf 3359091) (lf 1116987273641623596))) (node (node (node (lf 1663115) (lf 128655343566906) (lf 1663115) (lf 1663115)) (node (lf 48933166964805) (lf 122057199960106) (lf 48933166964805) (lf 48933166964805)) (lf 13503516619794991923246) (lf 123154362794068)) (node (node (lf 1843393) (lf 9150611998930776129622) (lf 1843393) (lf 1843393)) (lf 16040730831) (lf 2105595) (lf 981886979388424220)) (node (node (lf 1417261) (lf 137999850078246) (lf 1417261) (lf 1417261)) (lf 9224362949183415074970) (lf 3522881) (lf 13422362664)) (node (node (lf 135252682399922) (lf 11811553288) (lf 135252682399922) (lf 135252682399922)) (lf 128108474179749) (lf 3391869) (lf 7379535399074901999670))) (node (node (node (lf 1302663) (lf 128655746220096) (lf 1302663) (lf 1302663)) (node (lf 48933703852041) (lf 14899724382) (lf 48933703852041) (lf 48933703852041)) (lf 2023603) (lf 14630871130)) (node (node (lf 1351717) (lf 9150612004428334268512) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 3227907) (lf 1026930672914726940)) (node (node (lf 1433647) (lf 1130517867491098672) (lf 1433647) (lf 1433647)) (lf 6510338127) (lf 3342673) (lf 15704342568)) (node (node (lf 4362575901) (lf 1044942872669356040) (lf 4362575901) (lf 4362575901)) (lf 1071984270166999206) (lf 109960223064092) (lf 1035927976699134006)))) (node (node (node (node (lf 1335431) (lf 7379562422871689527354) (lf 1335431) (lf 1335431)) (node (lf 17248559281) (lf 720918) (lf 17248559281) (lf 17248559281)) (lf 1117020816129425608) (lf 981879286095626284)) (node (node (lf 1812127763) (lf 1008923970718318676) (lf 1812127763) (lf 1812127763)) (node (lf 8634058124478159274122) (lf 127558247841886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798647) (lf 128649974317084)) (node (node (lf 1035927981531652230) (lf 1130496974353940492) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 103367511432038939215151174) (lf 3162391) (lf 14630469660)) (node (node (lf 91880723694654925561987088) (lf 138002668585030) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1585320401457348688) (lf 3391845) (lf 105564659515436))) (node (node (node (lf 1368199) (lf 117660227125306) (lf 1368199) (lf 1368199)) (node (lf 11953940559313576148996) (lf 11140644902) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1941613) (lf 12886007872)) (node (node (lf 6375596059) (lf 1053968763756265556) (lf 6375596059) (lf 6375596059)) (node (lf 5436465227) (lf 1044946171204403274) (lf 5436465227) (lf 5436465227)) (lf 17181909238) (lf 864791188308672540)) (node (node (lf 102816082665643) (lf 1130500274499485732) (lf 102816082665643) (lf 102816082665643)) (lf 66526963769417) (lf 3309873) (lf 1053942375476805672)) (node (node (lf 1466531) (lf 104463939616776) (lf 1466531) (lf 1466531)) (lf 15772475619) (lf 3539315) (lf 8634058105779951190060))) (node (node (node (lf 11611021453) (lf 1008911876090396736) (lf 11611021453) (lf 11611021453)) (node (lf 57729796874311) (lf 12752126000) (lf 57729796874311) (lf 57729796874311)) (lf 131407344877742) (lf 1106004)) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (lf 1712209) (lf 2105565) (lf 900825483422728220)) (node (node (lf 26941055082509) (lf 138001461362730) (lf 26941055082509) (lf 26941055082509)) (lf 6241869909) (lf 3211591) (lf 128649974677544)) (node (node (lf 1414163272303001642) (lf 573448) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 1062977070777794724) (lf 3506557) (lf 8633913996089433210934))) (node (node (node (lf 1695903) (lf 1026930672914825288) (lf 1695903) (lf 1695903)) (node (lf 13960290500) (lf 13154058308) (lf 13960290500) (lf 13960290500)) (lf 1859795) (lf 15033491552)) (node (node (lf 11611185315) (lf 9150639026026098540640) (lf 11611185315) (lf 11611185315)) (lf 6107619411) (lf 3547567) (lf 119852807913500)) (node (node (lf 3154468903) (lf 2056382) (lf 3154468903) (lf 3154468903)) (lf 123710025195735) (lf 3490133) (lf 7379517379178834346028)) (node (node (lf 106115691405471) (lf 127550328717320) (lf 106115691405471) (lf 106115691405471)) (lf 1908841) (lf 117656804573212) (lf 117659958689846)))) (node (node (node (node (lf 1597603) (lf 105565599039546) (lf 1597603) (lf 1597603)) (node (lf 5033730115) (lf 93468823470106) (lf 5033730115) (lf 5033730115)) (lf 61030211084331) (lf 11543863340)) (node (node (lf 84023517546408279781031942) (lf 1117010363385823316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14027415693) (lf 107758045675588) (lf 14027415693) (lf 14027415693)) (lf 16712130743) (lf 837764092583575580)) (node (node (lf 26940786663433) (lf 1130514566540247052) (lf 26940786663433) (lf 26940786663433)) (lf 16510542034) (lf 3490077) (lf 15033171996)) (node (node (lf 106114751783085) (lf 138002265997386) (lf 106114751783085) (lf 106114751783085)) (lf 17248821471) (lf 3539301) (lf 8265042159511796252716))) (node (node (node (lf 9740205152083120300038) (lf 8634058113476532584506) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15369576645) (lf 122056931524646) (lf 15369576645) (lf 15369576645)) (lf 15906726117) (lf 1008916277022687304)) (node (node (lf 1826975) (lf 8412697199984778100822) (lf 1826975) (lf 1826975)) (lf 5302214727) (lf 2056411) (lf 1008906378532012060)) (node (node (lf 129205167038635) (lf 1130500274633703462) (lf 129205167038635) (lf 129205167038635)) (lf 52232909840411) (lf 3359035) (lf 963872580610506792)) (node (node (lf 1466533) (lf 11140382728) (lf 1466533) (lf 1466533)) (lf 15772442787) (lf 3424633) (lf 8634085127377715462188))) (node (node (node (lf 1187979) (lf 8412697187890150195264) (lf 1187979) (lf 1187979)) (node (lf 57729259986953) (lf 127555160834096) (lf 57729259986953) (lf 57729259986953)) (lf 974947) (lf 1008923973335646294)) (node (node (lf 12013838499) (lf 125358956118106) (lf 12013838499) (lf 12013838499)) (lf 12396644407632502259728) (lf 25636552814) (lf 1008911876090232860)) (node (node (lf 130303739125925) (lf 1130517867088445482) (lf 130303739125925) (lf 130303739125925)) (lf 6241820701) (lf 3342663) (lf 1035947767908483112)) (node (node (lf 1126004372998078634) (lf 15570108424) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 57731273252903) (lf 3408255) (lf 8043645207327418089526))) (node (node (node (lf 1140957193) (lf 8265105225299742343240) (lf 1140957193) (lf 1140957193)) (node (lf 1663051) (lf 15570108486) (lf 1663051) (lf 1663051)) (lf 991349) (lf 15301959780)) (node (node (lf 125355869642914) (lf 136354743648356) (lf 125355869642914) (lf 125355869642914)) (lf 119861130453186) (lf 3227913) (lf 128649974677532)) (node (node (lf 11879702695) (lf 958552) (lf 11879702695) (lf 11879702695)) (lf 122610245099727) (lf 3277145) (lf 7084387488397454164012)) (node (node (lf 105015911309471) (lf 122052099637256) (lf 105015911309471) (lf 105015911309471)) (lf 66527500754985) (lf 128652189450268) (lf 119858981978166)))) (node (node (node (node (lf 4630585349) (lf 981886979388637242) (lf 4630585349) (lf 4630585349)) (node (lf 15235326147) (lf 855777398694952996) (lf 15235326147) (lf 15235326147)) (lf 13355938164705535475786) (lf 1053942377691824182)) (node (node (lf 50031738740763) (lf 14630469716) (lf 50031738740763) (lf 50031738740763)) (node (lf 14027366541) (lf 8560226106682844512324) (lf 14027366541) (lf 14027366541)) (lf 2039929) (lf 981879282806915100)) (node (node (lf 57727649128457) (lf 2056214) (lf 57727649128457) (lf 57727649128457)) (lf 48934106603593) (lf 3227943) (lf 15435874332)) (node (node (lf 97318457409680) (lf 1044912086343319560) (lf 97318457409680) (lf 97318457409680)) (lf 1859683) (lf 3285391) (lf 1008900880974118956))) (node (node (node (lf 614411) (lf 123157785346106) (lf 614411) (lf 614411)) (node (lf 98531217821735768226848774) (lf 855780697632538666) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906676909) (lf 1117002668079775816)) (node (node (lf 1581215) (lf 123159664394326) (lf 1581215) (lf 1581215)) (lf 7449731143) (lf 893021) (lf 864793387331960860)) (node (node (lf 8633859947400709554314) (lf 1130511269750145062) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 122610245001371) (lf 3375425) (lf 12482723880)) (node (node (lf 1396180759362289686) (lf 11408850952) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 107598678076773038304280612) (lf 3539321) (lf 126455380754476))) (node (node (node (lf 1695889) (lf 123158187999296) (lf 1695889) (lf 1695889)) (node (lf 57730333745221) (lf 1556550) (lf 57730333745221) (lf 57730333745221)) (lf 13651122103079349665842) (lf 14362435670)) (node (node (lf 15235080355) (lf 9150639022727563657306) (lf 15235080355) (lf 15235080355)) (lf 14027399313) (lf 17248821441) (lf 12885426204)) (node (node (lf 1062946280693907620) (lf 138001461411888) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1826911) (lf 3293515) (lf 1053965465221333032)) (node (node (lf 4362575931) (lf 130854635290632) (lf 4362575931) (lf 4362575931)) (lf 131407277777123) (lf 3539327) (lf 7896107283534492270646))) (node (node (node (lf 5435957257) (lf 119860189937736) (lf 5435957257) (lf 5435957257)) (node (lf 13893198019) (lf 127556905664586) (lf 13893198019) (lf 13893198019)) (lf 991351) (lf 15436177510)) (node (node (lf 88859811084653856798556166) (lf 138000118136840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12544308438262711230546) (lf 3195149) (lf 1008923970718318620)) (node (node (lf 12819226795) (lf 138001864179780) (lf 12819226795) (lf 12819226795)) (lf 1008928926708973726) (lf 3162463) (lf 8264979109117012951084)) (node (node (lf 864796144030826654) (lf 91268860657676) (lf 864796144030826654) (lf 864796144030826654)) (lf 57731139051561) (lf 105557411561479) (lf 123157516910646))))) (node (node (node (node (node (lf 548883) (lf 126456051843126) (lf 548883) (lf 548883)) (node (lf 175926223011888) (lf 11140382742) (lf 175926223011888) (lf 175926223011888)) (lf 136904835899593) (lf 819749699509993516)) (node (node (lf 1450129) (lf 126457259802696) (lf 1450129) (lf 1450129)) (node (lf 15772377291) (lf 14898937944) (lf 15772377291) (lf 15772377291)) (lf 974935) (lf 105557411561500)) (node (node (lf 819750800901554310) (lf 16845045768) (lf 819750800901554310) (lf 819750800901554310)) (lf 52232775720983) (lf 3244303) (lf 1026940568519524380)) (node (node (lf 1450033) (lf 138004280098920) (lf 1450033) (lf 1450033)) (lf 53332690018385) (lf 3490145) (lf 8412580083304722071596))) (node (node (node (lf 188423) (lf 8043744288718243676218) (lf 188423) (lf 188423)) (node (lf 55531042021443) (lf 96768163708966) (lf 55531042021443) (lf 55531042021443)) (lf 9224444023324234301610) (lf 1053944576715079738)) (node (node (lf 1279072875734867994) (lf 1035953265466703956) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1062970471896088716) (lf 1044949469739221062) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 141303956300009) (lf 11543085084)) (node (node (lf 58827831894059) (lf 1130496975293464602) (lf 58827831894059) (lf 58827831894059)) (lf 53332287332425) (lf 3244331) (lf 11543085096)) (node (node (lf 3691405331) (lf 5905760264) (lf 3691405331) (lf 3691405331)) (lf 15772459235) (lf 3391859) (lf 8043744281021662281772))) (node (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (node (lf 57729259987013) (lf 127554758180906) (lf 57729259987013) (lf 57729259987013)) (lf 131407411994831) (lf 125353654517844)) (node (node (lf 15101075601) (lf 8634112172065223917654) (lf 15101075601) (lf 15101075601)) (lf 14966972619) (lf 2056429) (lf 1008908577555300380)) (node (node (lf 26941055131685) (lf 1130525563401519142) (lf 26941055131685) (lf 26941055131685)) (lf 9224371956382669815962) (lf 3547567) (lf 1117002666804314152)) (node (node (lf 135252212596902) (lf 1044931877552914440) (lf 135252212596902) (lf 135252212596902)) (lf 1062977070778040516) (lf 3416479) (lf 837769591886659638))) (node (node (node (lf 1433735) (lf 136352327729216) (lf 1433735) (lf 1433735)) (node (lf 57729796874249) (lf 15570813032) (lf 57729796874249) (lf 57729796874249)) (lf 2056419) (lf 1117012563415990362)) (node (node (lf 55528088969251) (lf 8634112177562782056544) (lf 55528088969251) (lf 55528088969251)) (lf 5839167571) (lf 3252619) (lf 13422362652)) (node (node (lf 3288719403) (lf 1130525564072607792) (lf 3288719403) (lf 3288719403)) (lf 6510338079) (lf 3375445) (lf 16643981352)) (node (node (lf 4094009373) (lf 114354578571272) (lf 4094009373) (lf 4094009373)) (lf 1108013067185963174) (lf 109960491499548) (lf 1053942375477051446)))) (node (node (node (node (lf 1597575) (lf 864793388674187322) (lf 1597575) (lf 1597575)) (node (lf 140750441922736) (lf 14898937878) (lf 140750441922736) (lf 140750441922736)) (lf 136355080093896) (lf 1008900883859898412)) (node (node (lf 10256632915856606773254) (lf 1026938369496236116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14027415749) (lf 130856782774366) (lf 14027415749) (lf 14027415749)) (lf 7986667575) (lf 327708)) (node (node (lf 8486322024707295297670) (lf 1130500272888872972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 135254830145746) (lf 3227927) (lf 1117012562409111580)) (node (node (lf 11215841098488869093392) (lf 138003608223814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 123710025212113) (lf 3424613) (lf 9150449846254446313516))) (node (node (node (lf 9740061023700435124228) (lf 8265123232001670463546) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 13490495683) (lf 111061815083046) (lf 13490495683) (lf 13490495683)) (lf 7315742821) (lf 109960223162440)) (node (node (lf 6375596055) (lf 15435874388) (lf 6375596055) (lf 6375596055)) (node (lf 5436465223) (lf 999913472794493008) (lf 5436465223) (lf 5436465223)) (lf 16712122600) (lf 100061195714588)) (node (node (lf 129204361732267) (lf 138001461313572) (lf 129204361732267) (lf 129204361732267)) (lf 12691900407449987498056) (lf 3359031) (lf 12214255656)) (node (node (lf 12550856883) (lf 1071941381091704840) (lf 12550856883) (lf 12550856883)) (lf 15504007363) (lf 3252619) (lf 119858310889516))) (node (node (node (lf 94567664820362) (lf 12885590080) (lf 94567664820362) (lf 94567664820362)) (node (lf 44535120453641) (lf 11811733552) (lf 44535120453641) (lf 44535120453641)) (lf 131407344681134) (lf 1138772)) (node (node (lf 2886000675) (lf 8412724223781565628506) (lf 2886000675) (lf 2886000675)) (lf 12396644407632502259728) (lf 1941725) (lf 105558753935388)) (node (node (lf 97318390292645) (lf 1130511270018580522) (lf 97318390292645) (lf 97318390292645)) (lf 6241869853) (lf 3227975) (lf 688168)) (node (node (lf 1414163272303001626) (lf 13556596744) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 1892455) (lf 3539325) (lf 102266795671606))) (node (node (node (lf 1695919) (lf 1053952271081701448) (lf 1695919) (lf 1695919)) (node (lf 15570903236) (lf 13959299142) (lf 15570903236) (lf 15570903236)) (lf 1859763) (lf 15033524320)) (node (node (lf 125905692565667) (lf 136354475212896) (lf 125905692565667) (lf 125905692565667)) (lf 14698602707) (lf 3383707) (lf 123151745450012)) (node (node (lf 7449468971) (lf 2056262) (lf 7449468971) (lf 7449468971)) (lf 123710025195679) (lf 3539285) (lf 819749695819005996)) (node (node (lf 106115691372719) (lf 999910174259494920) (lf 106115691372719) (lf 106115691372719)) (lf 66527500755045) (lf 117657073008668) (lf 8412697182392592056374)))) (node (node (node (node (lf 106663500660870) (lf 8043681238323460374586) (lf 106663500660870) (lf 106663500660870)) (node (lf 5033746499) (lf 12751945754) (lf 5033746499) (lf 5033746499)) (lf 59930565173323) (lf 900819990092513334)) (node (node (lf 1269787) (lf 1008926169741606996) (lf 1269787) (lf 1269787)) (node (lf 13624713357) (lf 999906875724578884) (lf 13624713357) (lf 13624713357)) (lf 16577781975) (lf 864785690750451740)) (node (node (lf 57727649128487) (lf 1130517865075179532) (lf 57727649128487) (lf 57727649128487)) (lf 16510599383) (lf 3522845) (lf 1117015860944044060)) (node (node (lf 106114751766673) (lf 1130525565817438282) (lf 106114751766673) (lf 106114751766673)) (lf 15101305041) (lf 3359079) (lf 109962706092076))) (node (node (node (lf 106507) (lf 119859250413626) (lf 106507) (lf 106507)) (node (lf 125357748953282) (lf 127554489745446) (lf 125357748953282) (lf 125357748953282)) (lf 1941739) (lf 13422878792)) (node (node (lf 12819095707) (lf 8634058128869695373398) (lf 12819095707) (lf 12819095707)) (lf 6375989323) (lf 2056379) (lf 1026920777309929500)) (node (node (lf 129205167055019) (lf 11141029926) (lf 129205167055019) (lf 129205167055019)) (lf 12765570287955625001034) (lf 3391803) (lf 981886979388424232)) (node (node (lf 1458340) (lf 104464745021448) (lf 1458340) (lf 1458340)) (lf 1876069) (lf 3449251) (lf 123156845821996))) (node (node (node (lf 1187975) (lf 8486484164185122619456) (lf 1187975) (lf 1187975)) (node (lf 48933703852101) (lf 130853695766576) (lf 48933703852101) (lf 48933703852101)) (lf 974931) (lf 1008923973604081750)) (node (node (lf 15235063971) (lf 8634112174264247173210) (lf 15235063971) (lf 15235063971)) (lf 14027448521) (lf 25636552798) (lf 1026926274868150300)) (node (node (lf 97318390243469) (lf 1130525563669954602) (lf 97318390243469) (lf 97318390243469)) (lf 15101305051) (lf 3162443) (lf 1053962166686400552)) (node (node (lf 1126004372998078618) (lf 15972810760) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 61029808136231) (lf 3441023) (lf 8412580088802280210486))) (node (node (node (lf 3288473613) (lf 117661166649416) (lf 3288473613) (lf 3288473613)) (node (lf 12175256455500754599946) (lf 15972810822) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 958565) (lf 1117018061242564708)) (node (node (lf 56628540153895) (lf 128658296356966) (lf 56628540153895) (lf 56628540153895)) (lf 51132995625029) (lf 3260681) (lf 688156)) (node (node (lf 12819243183) (lf 16846143582) (lf 12819243183) (lf 12819243183)) (lf 122610245099679) (lf 3359067) (lf 837764094328520748)) (node (node (lf 864796144299327662) (lf 127550328864776) (lf 864796144299327662) (lf 864796144299327662)) (lf 57731273269289) (lf 1138716) (lf 8412724203990356328502)))) (node (node (node (node (lf 2483134469) (lf 1008908577555513402) (lf 2483134469) (lf 2483134469)) (node (lf 14161633475) (lf 96768029491236) (lf 14161633475) (lf 14161633475)) (lf 13355929156955920744490) (lf 12214919222)) (node (node (lf 120409073901723) (lf 1026943867054456916) (lf 120409073901723) (lf 120409073901723)) (node (lf 1062970472298791108) (lf 999906875724726340) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 13872496543863466164312) (lf 1008900880973791260)) (node (node (lf 10920940892388331929636) (lf 16845881366) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 66526426882133) (lf 3309863) (lf 15704342556)) (node (node (lf 105564995960976) (lf 84664140349448) (lf 105564995960976) (lf 105564995960976)) (lf 6913040483) (lf 3309935) (lf 1035922479140995116))) (node (node (node (lf 1155211) (lf 125356808634426) (lf 1155211) (lf 1155211)) (node (lf 98531217821735768159698950) (lf 12752076842) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941677) (lf 117656804573268)) (node (node (lf 1843359) (lf 9150593984532266614870) (lf 1843359) (lf 1843359)) (lf 7449862223) (lf 892989) (lf 900822184887795740)) (node (node (lf 8633913991695816810634) (lf 137999849930790) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 9224371956933029675210) (lf 3408193) (lf 981890277923356712)) (node (node (lf 11437512780695877238806) (lf 104465013489672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 107598678076773038304034852) (lf 3187075) (lf 128654404042796))) (node (node (node (lf 1302667) (lf 9150593972437638709312) (lf 1302667) (lf 1302667)) (node (lf 48933166948361) (lf 13557547082) (lf 48933166948361) (lf 48933166948361)) (lf 2056439) (lf 1117010364392734806)) (node (node (lf 12013887651) (lf 136354072559706) (lf 12013887651) (lf 12013887651)) (lf 15101206673) (lf 141303889002688) (lf 1116998268757737500)) (node (node (lf 1062946280693907596) (lf 1130511270421233712) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53332690034775) (lf 3178833) (lf 15033172008)) (node (node (lf 4094124077) (lf 107756837699592) (lf 4094124077) (lf 4094124077)) (lf 135805726957799) (lf 94567328481308) (lf 109963377180726))) (node (node (node (lf 5436219409) (lf 8634085142770878251080) (lf 5436219409) (lf 5436219409)) (node (lf 14698537163) (lf 130855440597066) (lf 14698537163) (lf 14698537163)) (lf 8121147495) (lf 15704612970)) (node (node (lf 88859811120685952352403462) (lf 2056200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12544308438262509879364) (lf 3244301) (lf 1026938369496236060)) (node (node (lf 16040452267) (lf 16845881414) (lf 16040452267) (lf 16040452267)) (lf 1008928926708908190) (lf 3277151) (lf 8633913990591875072044)) (node (node (lf 860289795624386718) (lf 855777397084340236) (lf 860289795624386718) (lf 860289795624386718)) (lf 66527500509225) (lf 117656804573224) (lf 9150593966940080570422))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 128655075131446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953575601) (lf 1556502) (lf 12953575601) (lf 12953575601)) (lf 136355080093924) (lf 94567328809004)) (node (node (lf 1712273) (lf 128656283091016) (lf 1712273) (lf 1712273)) (node (lf 129206509461699) (lf 15570108504) (lf 129206509461699) (lf 129206509461699)) (lf 974903) (lf 119852807553052)) (node (node (lf 1035923583015338118) (lf 138003608223752) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48934106488855) (lf 3260687) (lf 1035947767908483100)) (node (node (lf 26941189365801) (lf 138004682752110) (lf 26941189365801) (lf 26941189365801)) (lf 12986944728738600517712) (lf 3514795) (lf 8486367059599694495788))) (node (node (node (lf 319495) (lf 8265105217603160948794) (lf 319495) (lf 319495)) (node (lf 55531042054213) (lf 12752044070) (lf 55531042054213) (lf 55531042054213)) (lf 9224435015574619766954) (lf 12482723847)) (node (node (lf 1302559) (lf 15301640276) (lf 1302559) (lf 1302559)) (node (lf 1062970472298741900) (lf 122052099637318) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 140754200477928) (lf 1116987273641295900)) (node (node (lf 90067113590792198824411146) (lf 16845586458) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 66526963769429) (lf 3326251) (lf 981884780365135912)) (node (node (lf 1499315) (lf 122052099096584) (lf 1499315) (lf 1499315)) (lf 15369789635) (lf 3424627) (lf 117659287601196))) (node (node (node (lf 9887580933094851559428) (lf 109964048269376) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 40136939708425) (lf 8560226092389193351210) (lf 40136939708425) (lf 40136939708425)) (lf 131407411994799) (lf 126452897726548)) (node (node (lf 123158188507280) (lf 126458199326806) (lf 123158188507280) (lf 123158188507280)) (lf 16040714443) (lf 2056413) (lf 1053944574500093980)) (node (node (lf 26941055131661) (lf 1130500274902138922) (lf 26941055131661) (lf 26941055131661)) (lf 1810525) (lf 3195205) (lf 123151745450024)) (node (node (lf 135252682399910) (lf 1556488) (lf 135252682399910) (lf 135252682399910)) (lf 1062977070778040484) (lf 3441021) (lf 8043618185729653817398))) (node (node (node (lf 1695879) (lf 963880277192114248) (lf 1695879) (lf 1695879)) (node (lf 57730333745161) (lf 15973466222) (lf 57730333745161) (lf 57730333745161)) (lf 2056403) (lf 1026943869671735392)) (node (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (lf 6107603027) (lf 3318163) (lf 1117002666804314140)) (node (node (lf 3288719399) (lf 1071953476190060592) (lf 3288719399) (lf 3288719399)) (lf 6376087639) (lf 3391829) (lf 6863008545114027376684)) (node (node (lf 106115691405495) (lf 5906153480) (lf 106115691405495) (lf 106115691405495)) (lf 1108016365787996326) (lf 9060384796) (lf 12214501430)))) (node (node (node (node (lf 1335435) (lf 7896071256936496496698) (lf 1335435) (lf 1335435)) (node (lf 1597507) (lf 15972810774) (lf 1597507) (lf 1597507)) (lf 136355080077512) (lf 1035922481624170540)) (node (node (lf 10256777031044682629126) (lf 1053959967663112276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14832771275) (lf 130857453863016) (lf 14832771275) (lf 14832771275)) (lf 16712130791) (lf 136347495235612)) (node (node (lf 26940786663461) (lf 16845471756) (lf 26940786663461) (lf 26940786663461)) (lf 14899929298) (lf 3277079) (lf 1026943867054456860)) (node (node (lf 11215908654132681342992) (lf 138004682096710) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 141302345490641) (lf 3457381) (lf 900814489111822380))) (node (node (node (lf 9740205138888510980100) (lf 8412697184591615311930) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125907571876035) (lf 114360350015526) (lf 125907571876035) (lf 125907571876035)) (lf 7315742765) (lf 963880280480464968)) (node (node (lf 1302683) (lf 15704342612) (lf 1302683) (lf 1302683)) (node (lf 6376005711) (lf 1044949469739286608) (lf 6376005711) (lf 6376005711)) (lf 17181909224) (lf 963870381587218460)) (node (node (lf 102815948431523) (lf 1130514568150859812) (lf 102815948431523) (lf 102815948431523)) (lf 1794139) (lf 3408183) (lf 900822184887795752)) (node (node (lf 12282388643) (lf 11006148616) (lf 12282388643) (lf 12282388643)) (lf 15504007331) (lf 3375481) (lf 9150566939844758159404))) (node (node (node (lf 385055) (lf 117660629778496) (lf 385055) (lf 385055)) (node (lf 57730333745223) (lf 111062486171696) (lf 57730333745223) (lf 57730333745223)) (lf 131407076245678) (lf 136348502523988)) (node (node (lf 11208532131) (lf 123159932829786) (lf 11208532131) (lf 11208532131)) (lf 1513254010252492816) (lf 140754267504860) (lf 963875879145439260)) (node (node (lf 97318390292621) (lf 138000118366250) (lf 97318390292621) (lf 97318390292621)) (lf 6510321749) (lf 3260743) (lf 14362001448)) (node (node (lf 1414163272302936090) (lf 13959299080) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 61029942616135) (lf 3359103) (lf 7379562420672666271798))) (node (node (node (lf 7600842271574581133446) (lf 13422461000) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15570960585) (lf 720966) (lf 15570960585) (lf 15570960585)) (lf 1728691) (lf 1117015861950873696)) (node (node (lf 15369281699) (lf 126459138850916) (lf 15369281699) (lf 15369281699)) (lf 14430134467) (lf 3178761) (lf 125351037141020)) (node (node (lf 7449468967) (lf 16845979722) (lf 7449468967) (lf 7449468967)) (lf 123710025162959) (lf 3359063) (lf 8043600165833586163756)) (node (node (lf 106115691372703) (lf 114355115524104) (lf 106115691372703) (lf 106115691372703)) (lf 57731273498665) (lf 119856096296988) (lf 8486484158687564480566)))) (node (node (node (node (lf 872488965) (lf 109963645616186) (lf 872488965) (lf 872488965)) (node (lf 13624713411) (lf 122056126218266) (lf 13624713411) (lf 13624713411)) (lf 59930565173291) (lf 100064886947894)) (node (node (lf 32437539397651) (lf 1026940568519524436) (lf 32437539397651) (lf 32437539397651)) (node (lf 14832771269) (lf 1044942872669372484) (lf 14832771269) (lf 14832771269)) (lf 16577781943) (lf 94563637493788)) (node (node (lf 57727112241161) (lf 138000118136854) (lf 57727112241161) (lf 57727112241161)) (lf 135254830145746) (lf 3178789) (lf 1035953265466703900)) (node (node (lf 864788446912544912) (lf 1130534361910591562) (lf 864788446912544912) (lf 864788446912544912)) (lf 17248821457) (lf 3457383) (lf 9150485875051465343020))) (node (node (node (lf 221195) (lf 9150566947541339553850) (lf 221195) (lf 221195)) (node (lf 98530627489893313900199942) (lf 130853024677926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726061) (lf 13422911560)) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (lf 7449731147) (lf 958573) (lf 12214255644)) (node (node (lf 129205167022243) (lf 16845684774) (lf 129205167022243) (lf 129205167022243)) (lf 12765570287955625000986) (lf 3522875) (lf 1008908577555300392)) (node (node (lf 1499191) (lf 909818389160312840) (lf 1499191) (lf 1499191)) (lf 59930162520133) (lf 3473785) (lf 9150593961442522431532))) (node (node (node (lf 1302673) (lf 8634058116775067467840) (lf 1302673) (lf 1302673)) (node (lf 57729796874309) (lf 8560226095687728234544) (lf 57729796874309) (lf 57729796874309)) (lf 811091) (lf 1053959969877868630)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (lf 123709085573321) (lf 17249018081) (lf 1035933474257109020)) (node (node (lf 130304007577765) (lf 1130534359763107882) (lf 130304007577765) (lf 130304007577765)) (lf 1810651) (lf 3195211) (lf 14630469672)) (node (node (lf 1126004372998013082) (lf 111063425695752) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 108203214782563847118798886) (lf 3473791) (lf 105565330604086))) (node (node (node (lf 5435957261) (lf 9150548940839411433544) (lf 5435957261) (lf 5435957261)) (node (lf 12175328513094792527882) (lf 13556711498) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 958549) (lf 1053968765970890854)) (node (node (lf 56628540203047) (lf 136354877866086) (lf 56628540203047) (lf 56628540203047)) (lf 51133264076869) (lf 3326217) (lf 136347495596060)) (node (node (lf 16040468655) (lf 16846225512) (lf 16040468655) (lf 16040468655)) (lf 1008928926708973774) (lf 3391835) (lf 7896044227642150830124)) (node (node (lf 864796144299327646) (lf 1071978764487606280) (lf 864796144299327646) (lf 864796144299327646)) (lf 66527500738633) (lf 136348502523932) (lf 8486511180285328752694)))) (node (node (node (node (lf 4630618117) (lf 1026922976333430842) (lf 4630618117) (lf 4630618117)) (node (lf 15235375299) (lf 855780697229885476) (lf 15235375299) (lf 15235375299)) (lf 131407411765419) (lf 12214951990)) (node (node (lf 102265185853578) (lf 1053965465221333076) (lf 102265185853578) (lf 102265185853578)) (node (lf 990906280788394124) (lf 1044942872669519940) (lf 990906280788394124) (lf 990906280788394124)) (lf 1693419988264583272) (lf 1026915279751708700)) (node (node (lf 10920940892388331929608) (lf 138002265882646) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 53332287348809) (lf 3424553) (lf 16643981340)) (node (node (lf 105564995944592) (lf 12750864392) (lf 105564995944592) (lf 105564995944592)) (lf 7181475939) (lf 3342703) (lf 1053936877918912556))) (node (node (node (lf 1269899) (lf 8634112156672061128762) (lf 1269899) (lf 1269899)) (node (lf 1646665) (lf 111062083518506) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 117657073008724)) (node (node (lf 1581201) (lf 8486529212276024311894) (lf 1581201) (lf 1581201)) (lf 14027448523) (lf 761917) (lf 102260219002908)) (node (node (lf 8633913990596238000266) (lf 1130514568285077542) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 9224371956933029675162) (lf 3440961) (lf 1026926274868150312)) (node (node (lf 135802505322663) (lf 999892582073188360) (lf 135802505322663) (lf 135802505322663)) (lf 128108474425509) (lf 3219847) (lf 136350985551916))) (node (node (node (lf 1433739) (lf 125357211287616) (lf 1433739) (lf 1433739)) (node (lf 57729259970569) (lf 13960200272) (lf 57729259970569) (lf 57729259970569)) (lf 2023651) (lf 1008926172627337306)) (node (node (lf 15235113123) (lf 8486529217773582450784) (lf 15235113123) (lf 15235113123)) (lf 123709085524113) (lf 3162371) (lf 109956800512028)) (node (node (lf 1062944631225090188) (lf 138000521019440) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510338139) (lf 3211601) (lf 15301640232)) (node (node (lf 4094124061) (lf 936856480001851400) (lf 4094124061) (lf 4094124061)) (lf 131407277777063) (lf 100064886702108) (lf 981884780365381686))) (node (node (node (lf 1187981) (lf 123158724870216) (lf 1187981) (lf 1187981)) (node (lf 15772278987) (lf 13959364688) (lf 15772278987) (lf 15772278987)) (lf 8121147479) (lf 16644104312)) (node (node (lf 100617059360931) (lf 16844898312) (lf 100617059360931) (lf 100617059360931)) (lf 12544308438262711230532) (lf 3326221) (lf 1053959967663112220)) (node (node (lf 12819226791) (lf 138002266832970) (lf 12819226791) (lf 12819226791)) (lf 1008928926440472734) (lf 3318163) (lf 102266124582956)) (node (node (lf 1581121) (lf 855780695619272716) (lf 1581121) (lf 1581121)) (lf 136904835916005) (lf 1105960) (lf 8486529194683838267446))))))
set_option maxRecDepth 524288 in
private def p19823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x260a5d2c4f30ac12e8e08d825316c7008c5b14ba1861223fa5cfcb8b12952e76280805097370a4c4bf4b99971e252a5accb590a012e5e4c3816f12712e361ea8b8c96a32d4407d4b93972625aa5cac06b00d214c22d2c5c50b4a116a5c9c06916912e461e68450971f05944ad4b8d848e08e25b0c3cd020d2d1615e8b44925712c425a892b128e01045b045538a72154a0a7c03d096212d40a7813c95db0b4c5768500971701045bf4b8989e613f2046c08b01192e1e0ba81f8824f00e40934b5788e62d5a5c2c1e1040b06241024b8383b608025bfc4b1096a2dfa29ac5d309ff171429a41558ac614e427f404d807a02040aa804c970316cc29f4b7f81ae05e40a04b7d893e2dee26085b10b8a170a290c5a10a4113a6274856a963b2c741c44b5788f6127a59ec5d30aef17142bb4927924e25aa299cb730a66174459e45b38b6a16ca2b3c5c50acd249e5ab892696f312141b084d496ef032409f4b7587da2b6a5b9c1a303992dc6258818316cb0b0c226453189621132294c16502ce24c2272c02512aa253c29880ad16c91386258844a8323009c0b480510a0a139428d850109c214a425a8b4d036e06440fa4b13808205ec25a84b1027a05040a180c9162506460ff81908a5714ac5a644f38b5a13ca5b7c2bb127923fe012805111fe024a5b5c5d10a652d5603581fc969312d4234845d016207140fe4adf927e0f544c444fb8b7e13ea0c6cb490319173e2e784d4929311cc59485cf89822b7c2e744ed89da173c26a49258776116c5aa85888a5714ac28d4519896a12cc46b884101321c6a273c5190a3a138427384ef0aa22522481c4e50a0a014247dc90302d212d42598b69124a253c47d82bb11ae210404d8b6380a2140428284e109ca13bc2a6894996d600c248dc5ad0a99243e1628380920f033407d437b842a0c2411e40f9804e12d425880f9169a03244a3817b0281063e15d895e82c30dec0b08b4f031e2522298c08b16ae24920c7c95912f20dec0b0817f096a02c40fc890f123600ac29880a9004a01d40a381ff02da00e44838b6300de0aa40c74b638966016c062837d12ea1eb41af87b4920f12c40218611083225ba298c531124d240602182bf00dd0dee058837a91ff1434295c5ad0a090dee0bf807f007a2d8c0158979096a07e403781ff0a622d9c0a18b6916de249c4ac81690552246c012837b00f2063a1bdc025055212cc258846708ba23fc47d852b057e0b041bd8901062e241c20c8309116914ae0b48903031f0144284818f09ce14aa5b7c91b0152249a5b6c0a90156248a5b5c00304712da601b80391249240e03e807912052d9e01e804c8a1716f42854b47805a01445a384ee96cb0c240494b63896a12c406b81409627059c01384b500a22d2c28281ff09ca07d428d81b701f1062e0c58b1301f1058626284b5096205740b0804102f62d86068814096bf16f42a44b5d855a00a405580510a02141427084e50aba1534166835d046d2d6e05884b502ea081c0fc4b4388d2117401581c516852d6627084ef00592d5e05a853096ab17442d14b4f896a12c40208b4e96a7174c2ccc5c50b312d4628e805109ce14225a7c17b02792d3606680f89697062c5a4c0510a522d1e2de8500968b0ae44c74b43896a018c03281fc968300ac0bf80cf02092b46015817f019e041a298c4b50966028e01f80a283ef11ec56841f583ee01a40fa44eb89d614c206dc0d901b611c259fc403094d13a627485b8967b14ec1014b3b81320292594c47b09a90e2e260838b1652170a59cc49309552c8e2498b22966f161427485418a82080a59ac4bf04052cce58380148ad30e2423b82e50b0615a417d4b3181a203ca597c48709a914b62e8852c965b01b41bf4b2b817207ea594c5c50b01128623984a0964f0d5c2674b2589222c8e26c84aa8b4f169c22d45698b6a15a22bac5d10ae92c862ba85d10b5d15be18585650ba215ba58fc43506ae0a1414e4b1d8b6616d42c14b1b890e06e2069c0d301a2076258cc1d503b20104068817b02752c5658a89ef0496279a58bc4d7095d2c5613089f1049e2792589c5190b7a14a20ecc4b503b12c4602b805b06f90986130824913d52c3e2a78b0d8b36143a585c1a903692c26260858d0b6a171a583c0d301aa11c2582c35905452c0e22f846b06212c0626c84ae95ff123c256437b865e2b9c1bd457b8b7a15ea57ec359054d2bee02a8063018d2be621e84ce95ef0b041704af580d2031a579c40f0812123c25584c308e12bc611b8aef859a1524576c5bd0ab92bae0758014862b05dc227430f862a11841874395872e0e54267438d871e0e342674ae985820b8402b837c86f72404199890686ef0dec035837695cf02cc1c882c106f92b96177846f15c206d2571c4c10402170c2e2853c95c303bc00a4adf8ba2170256ec0d702712b6e239849f07762b662d8858b8b8a162a56bc43d15ab0d6426742df86920cda16bc2d705be01ba569c47308f60f941f483eb087e2b4624f8acf89a62b362d78acb8ba2173a564c4d709552b1e235846107ca0f840c08104958b2b14450831d11752b16190832711212b0e239848109412b0656081db03c61b22560c6db03be204a55fc1e303ca1e2a55ec6db03c21a9255dc42f0ec52ae60d181db03952ade1a4835d156b0bac19a4ab381ea047224ec4730939) (ReplayFast.packedGroup 6 0x2341648979008a05b416282a900da00dc0538023096a026c02885050b5a153428d8937019a0f5411c80fd129e25fa022c08d059201140748b8b02c2252a074c08d05920b04022824d12f20b14154806d00c20254232845d096212d41f484c7027a050c074809b032223ee25a884081d305bc01b802301d2258449f8113031905be0b4816f1265131e01189471262044c1ea88fa808b023416282c1008a131c0a78b5b1295131e5ad8910808b131c2628045054524be2598ae712c5143e258850e92070964166400d808612cc258828b042e00342628173125e01bc0408afc8a3309444c945178ba61342287c17708990b4611b830106ee0e0c16940e9806e008c02885050b5a153405384b3042a0b4449980e900da0e04180823704a2250a074c0410a0216f428b84b1096a04f40a08143019203444948019023203a2168c2150082008c02885050b5a153405384b3096212d41ea8239047a0c041c0806d058205044b180c91311064625884b50882210a0a7c171029d02364ba850f03220234039807b0a322e6a046c2d10a1e06444bc816d168a02ac01b802300a214042de84f90aba02340b0895b12fa240c48a8b9a811b143c5a2803701560b44046819112f205b401180510a0216f42ae80a702e624bc4c68970922b051c47f42dd80b606720c8c08d05ba064403c807300f62e6c0ba89148323143c04682d105ba25e402184b3096201b41458217041e058c5a280ab006e008c02885050b5a153449d8175032225744a6c3d5126d24ee2878979004625f449c8b8d12f50b7604682dd00f201cc03d8b9b16b6245216ec2d10a1e25e40b6808d168a02ac01b802300a2140428285bd0b5a15744ab81910a3605b402180a7096612c41af8903129a0a3415f828b001a083c037893b05ba1104474419192f225f449e819112bd255e2878b45006e02ac168897902da008c02885050b5a146c28085bd0aba0234053892f12ae2636481896c92af25344c5494f836e07f2497c043096612c4497494d82da029c01184b51282260406683d503fa06dc07e492f857e0224485cbaf0515240e1268bb485a3143c1688b8b129614665ad816085a3143c4bc808d00862d140558037096612c448182d100da058c0bd8171051625f449c895b042e0f5403c8113132225ea168c9030a1e25e4046890b05a205bc49b42d1896612c402184b50282004c14582bf08ba11941f48b45015600dc01180510a0216f42ae835f0a320b444a083d51315240e046850f168a02ac01b802312ae24c44a5816f129a242c481892e929b143c4ab893102de252c4a7808d008612cc258806d02ea0a2c107821716d22532497c50d014e12d40fe81b709ca245a48ac90d0526258a485c043014e12c425a807100f201cc03d890b0282002c03782bf12c6053c48a48ff802e0122046c3330a1e2d140558037132e0234497895112fe05fc0ba88ff131924be0468333125d23fe03c8bb6811b143c199899711fe25440b68b45015600dc011808d00a201e44b0891396b625fa046c3330156029c01184b50a0a16b4286897f03fa06dc04648ff8a1e0ccc4cb8b45015600dc47f807900e625840a78912931b24fc4b0819182260642497c17b12fd23fe01184b1096a01045bf8141127e03440b7892f00a2044400c8b588a1f23fc28782c7176614c2287c8ff17662ec447f8bb30a1d08e61558023042a093411c450f91fe26644c6898316da143a273cb4d16ba139a287c4b5014e07f412688ff132a085415580230962143c11c8b5d879a112a491c05116c61402287c1b70046153c2cd850f011b023449148ff806e12cc25880ab066623fc02f806d02c605dc0c0818302fa2d744a5897d12fe256c146828b00f2083c4ae8bb9879a11224aec0230572240c49d490d80f201cc486493b8046153428d8239048e24ec4ae80cd022603ea4a6c0ab006e008c4858947129e24c44a68073002e0ae40898247130f261c0284b638b7a2c4e2ae82ce9323091c5b1498982262d4247fc4b116ca12c42268b13066602ac01b80a7096a0aa4163898912fe26440fe892300f606dc045830911fe05945db4b13866602ac258844d006e12c425a806105520b1c4bf899112a201ec5bf8141127e0344497811116262ede5ad8960976b0d7c1664bb38306260a5d8c2c30a612ebe006806e96bb00dc26384b3098a12c45d78043058e0a2c1078217054e01145d8816303062e6c5ae897c976312c45d68baf866625ba5d6c2c708992ea60c1844c974f01fc0374b95896a0104258817d0282004c25982c705152e4e16184b102fa11325b4c03716bb01ec1268b5c930f14142798030814f249c058897d016602c4053807b00e62e4c5c58b95174e252c48ec46708ba0c5c25984b1130624744c3898112220c241498b6911692e9e05980b1014e01ec0398b9b9306260448883331735242e4aa890b12a60ccc1498950814f029c058897c9247248c199891e814f029c4934b69883225fa053cb9517262e2c259845d0962119c05880b3174e252c4c380a7123a0c5c184897f08320ccc45a4b61929605b44c340a7815e2e4c5c58b691752029c0118b95130e252c0b6805100d601a4031805d096612c41458b61042e25ea5d5c309123d09e620c827896c314142d6854d041e004c011824716c208e25d4cb95057625e25d3c0b30162)) (q (ReplayFast.packedGroup 6 0x7f40db8001006e008c2588113169a14742bf850900a202ac41f844c81f30234000801903062dc405384b503fa06dc0fc81ff004612c44a9804116fe2d3c0a08941028603240898167031500664be812501f2000407d8037004602342a5801917162e6402885030b7e155c28085bd09f200344c0897904f225fc1498915122104965cf801881f3000407d8037011a152c00c8b8b173212c40c08981058611441e683df12fa2e8c4c2401992fa000407d8037004603e45cb80510a0a16b428d808d003224e44bc811307aa241a00cc0f9172e000407d808d006e008c25884b51272252c4bc811300820f5400c40f9800203e407dc1910a3103e607d80f90a962e3c04680370046014449c85050b5a146c16180230962044c5dc890681f703e45c9894a81f300044c0408d8a962562027c161126625a4259846508ba131425884b507aa0fa446a88310ea6044402781210832048c4b087a905260572027c94702f624aa000c00105520ab4158898f01360ab44be4033822624da00cc18d16a2050c5bb400192da152c006846508ba0064000816101f1000600c8001049a00340538023096600cc28c897907020df40468301070624ea019c01900662e2c027403380320034232845d01f1006600084b11752152c00084c7014e12cc00c851907020c0407d4019849a152c01b8023024a2e3c02885010b7a13bc00c8939022600ca092c019024a059c49c4125800200dc01184b100a2252c5ca817d172208ea00cc54b12b500062a5800d096612c40008b8b00320584092851912f2252c162897f08322362092c54b00022e2c00c8161009f2d84027401985922db416382c900022e2c036824d0a96003405380230966117425884b508ce05ac0fe81b7062e0aec00c8165047222d409288248033093401b802300a214142d6854d0a1a14c44ba8019175508e611c8964857725544a88917042a139418485110aa608da0b5c2c700da152c01b802309620aec5cf8001801a119422e800101f30fa44bc808d896612c446c844111ad013e01b802300a214042de855d049a0b3a000c06d049a152c0538023096212d41648001009e02ac28c894512ca07e40fe811303fe06dc04684e712a902360368061096212d40a0813d0192050c0c54001859201b42a58037014e008c25a891303fa06dc000894512ca044c0b380510a5603e2000c54b00020484046852902d624ca046c06d058e25bc00cc0370046014428285ad0a9a12c40464001896a01b448982c700c209342a58037004612c4000814101a203e42708167127e24a400c8119006213bc2de854901191386036854b004624cc4b0892b042a0064088803109de16f42a4823704730c2448c40f9896201b403084b5049a029c0fc81ff000204f40a182c70046014428285ad0a9a146c07c84e116960f340898239127d03e6053806d096a07f40db8061126624ac08880f8800312c44a3893102ce044c5ae8000922701b4030824d0a9600dc01184b1096a244c4a5814101a224e44ad892d02ce044c00c898692270b1c036854b006e008c25882bb971e0aec02848fb8586262a41fc2c9058626622a8c03d00860a8a2a5cb5b12d509e610a82788a6308dc00282150126247a28cc0ab13050aee5ae823b8a0a16b42a6823912fd07de23981f682df06444c141638a96053e2df855681fb01040b8806e8003008c02885010b7a13bc018800116a102365ae8238808b24440a7894a8007008c001400d811a003403c807b03222d6c497400d808a003426380fd02c205ba07ecb5b02dd0036006816312f205bc5ad846508ba12c449e80fd12bd05be006897c82c70114006897d013712c45d4400d811a011400681630136131c0b08190800700bc00182368137058c0068045011a00dc01184b30a3225e415d823b02de15342d6850500a2026c573845d08ca0fa44a083d511f5064625981908a33058c022808d096614c40c1819195ce26020b1c00d09660234053804506fa0e0c1c08301006e008c156824d03222e2c263897902c2252c0b68162898f06042984191849a0ab400684b3011a029c022837d07060e041808037004603ec4bc816f02c7058c04d883f00a1058e0c8894c81f7093415680230a62058c0c1817d129624e44ad80cd022603ec11b820f042a25744bf40fb896215442bf851d177203ea006c08d0a32250c05384b3011a01141be800d1226008c022808d0966029c1c0830106fa0e0c12682ad098d24ee1e6893a928702344a7851989662b9c5ad898084770aec25980a707020c040118943041e08544ae8adf0a3208ea4aec4b309620a2e021828a92af2d0c0374943857612cc05383810602008c11b823d04a20f544a1494f808a143c4bc894f07aa2d6c49c494f8046011404684b3014e0e04180837d0706143c4bc824d129b0aec49dcaef047520fe15d8aec898f085457842d18aba0b4a07ec3e9022603a63b084410ec501164b6808d058225c404682c912f20b141548037004612c425a824d008a05b407e80e902c225fc20c88430136248a07ec08d058a25bc07e808d059225e402284b1096a106442140fd811a0b1448982a9006e02341648979008a05b4011809b00a214142d6854d0a0216f42ae824d0966085416840e9811a011416280e912de0234164845d08ca0fa44bc84b1096a10644a6883e81d3) (q (ReplayFast.packedGroup 6 0x14542ea494180be014c0cd490392060be22d3c4730b4d24fe0bc80d7020d24f622083df0ba624c249dc42f02460d145b581ca9273033c0834933823628d2498c48309a524be04280b300dd24b60b8814d1257034409c492995b2127a493c1e10405247e48f806f007e0762492cb3d066d24865d282ce923f01040bd806e923b10d41544917875a244e24b8470833f065421e804b02b906660cf80590331207e0f381ad02d50f661ec8ac08e6703d451346e98d7e078c40644b9897e0c642b443d988c606d44898491097e12e40f281df07b21ba439989150eed1cce248891308c606d425c81e503be0f6437480e301e212f448b873310520fbc40f8839873a0eea40fc4bf0b22138c41586ff85ca0c6417d46e981c612f440c877501e21cc440f83ef073a0eec2c486b395962de21ecc4b903be208c23c84931226118c0da84b903be079435987cd09220f6406188268d67030c3bd46af80ae066a1ecc2e501c612fc25e80f101861cdc41c80f507de0e741dd85890b222b2c26284e309aa0f6418182fa8d3b13142c444b99226124425f80c3017602fc2be858507d612e436086bf122a1b1225cc463036a038c24884bd03ba12e437486970dda03c45bc86ef0ba60e742c583ba8973077423181b501c6124c24884bd08f2118434e85eb0bda1abc34c8aeb034603c437e839d09720eec17385890df22b2c26a84d306b611040b282890dfd1a7634e89170d651a7617281dd01c6068c48b84b90d3a03c438744b9897a12e448cc39d1249245e25f89149227123c48981df0e35245618c836116f217661c485010bb1244e247884092230bb411d490d82f607ea484c2c9089d241e48182fe920b11b41e4490389c6108247fc4d7099d23f624884aa91f7176426a4039885a00e245ac43f09a520fe24c8316904b0b6458f47538932070a2e8c13303b117362e984d48b970e940c545c986ae0a140c845c7875200522e2c32708f61284276c47b09da16ba2e1c47b0941160e0bd81f881f70d5c07d45818b02160c2b385c18b660bec22a84a08b7f0ea41d380148b7b11fc25085b59702080a2d6c5b3158516ae21584ce8b5304cc15445a796f612722d1c13302d51686099859f835205aa01dc0d1027500e601d8039083916762d984a0883b0e7c20e459b89b6133a2cbc03d174d16561ab81d2867b0f5c26f833c8a9b021c2a64093804a0c241bd8b0f0125163e1d5818a8b1b0dcc17681908b0f10f41524339867202822c2cb01162e031a2bfc2ed06aa0dac0c8457d815e027a298c4330a6115e605c837e81f30ecc07c45738416133a2b8c2e7066915ae0d381b48ac702240ce4557886a08e22aac3a50789154e0bb819a8a9b0e440634549835a07622a3c1eb00dd1516227844d0a870eac11c4539843208d229bc2c9030514c61d282388307060c227452b835207620e3c4f3006101e603c8263038d14a621a84ce8437108c28482028433086c10c84708a1f02ac28741c785620b3a0e0c1c108c6071a291c07b12050dee15a837a8a3f0fac58a451d896a2c6228dc03511fd098613182608063008c018402d804600b2017c023005d012601a8048825300e40944277807609da11bc029046d08f6014823c81270094049408f804a023a048c025012109d601d8274808f00d402342ff88ee0bfa17ec47705f90bee23b82fa893f11cc24f44a388e6128a17cc47705f1146655f8abc877b11d41de43b988ea0ee21ddc475077514562da85a68a2716d428f45118b6a16321efc5c507bd001e2d680068a1f16f45ce42bb8b7a0aea286c5bd0aa914262a285428a0f151429b45058a8a148a281c5450a2914062c3858489cf161c2bc44e58b0e15c2271c5870ad513862c3851289bf16842cb44c78b42163a162c5d1058913162e88594898314e42cf44678a72158a22dc57f0b3910a62cd857c884f166c2b944258b7e151a211c5cd098110862e584c087bf170c26043458b8213021a1c5c909810d062e384c0867f16ac22d433d8b52116a162c5a308b5001e27180068577137c003410580560412154c4b108450436015810c821300ac08441078056041a085c02b0215050602081408273010409c413b808204ea09ec041027909e60208adc827f010409f41d5896a075211dc4b3067d08e6258842683af12cc1a041d389660d0a0c8c4b30679063e2588424831b12c4214418b896210820b7c4b503ad05ae25a81d2814300fc050409f807e027a0b2c4b3068905860008904824b000448440fb8872133a07cc3b10029029e26d8ad4813710f40ad408d89b62b5a028c37d06fe0bb41a1404f89960832022c00111f900ce06780f28033141c02840018002249a006cb5f09dd0006053800d000201c403c807b003200cc4868963007a0114027895e808b060c161895680672d6c00cc00d000200cc00c807b12fa01cc0c8891c8067000403c895b000201cc0224019800201e400c82c30a1e256a00cc00100f62602000c00d0a960064000808d12f205840198b6f022603ea046c00100320aa404d400192fa006400082b902dd00ce0c789688033152c006808d003203e44bc8161006603ee259846508ba12c43aa844107d21d4a07cc4b10032060c00080a7096a07f404680f902ca03ec5b281b7006e2504263892111f620fc04580a9174103ee04680f902ca029c00c84b50306) (ReplayFast.packedGroup 6 0xe5c1ca89cb13a2090c4e4829905c10e561cb854b047e019c02a82e1072a29bc12e829914d10e561cb824704a229ac14cc29907290e5e4c7898b072d099e1f38a9304ce2a5a1f3c25d04be2aa21c9c24704a6094454f438f84a209341298aae80030f9c1ac8000852f019402a83928003251c14b83e7071e262c12882470002133c14c83911539262e128824d14fd0a5e4a38297072f29bc1318a6c852f251c1f38391052d0e4e57c819a852f0e3c0008aa704ba098c54a8aa3052e262a1c7c38f049a09441c9839715590e3e5378a7104c60e3c5364947928e263a4c8c4ed16ad263e4e589d10492273a4a3c3e70722251a4c6c9eb0486278a4a3c30f128e19624c5c299099d258e1a5896287cf0f9c33549899312098c1328aa893132a841338aa4930f127416285ae87cf0e0c1f34985848a277a4bfc39f085a0eea1f3c97f047e019c02a82e107cd260e1d183c68c9711ac22f831287cf192c48a83e713dd2606207840d07460f221f3c32b064a193a1f1c3e708be0f8a4bfc64b047e019c02a897f05c229fa4bfc64b047e019c02a825105c229b2325c64b1396098c537497d88f613424bcc2850315192e48a82490496090433f84a30b6216bc2b38acb0c960d3c17c845509a9109610a82748457006c017822b084a13c220bc431082d2596249841492930b9417c464d89261932482c06700c60dfc482837c928f27cc4d3830713d1245648a8a8514e228341838945861e196248ac06700c60dfc1be8491120b0bb4189467194e20f545464669965e1986100865f8a12176a32bc14d032d044608981111439195621d80f10ca324140da464d8056069c0e2464187460f9231fc9cb02262932001c4f50a9e0934001458d88d611bc070455b8422090c11b41c7859a071c2b0445b81b60412221c2770886116c2ad452785de087e10f847089830d5c13e858c825304a429384c1088518a625a84ce8c3f1264238461b844e185e1cf83b88c1b0d3c48a4609850a0a922f6c3a30bd9181e1a4835f0669150e1178014898b010c020854286f3181c091860909b2187c4ae860d0ce619ec01e804112a613142c483791071131633d867d0742122c30080f5098a184622083d68c13048c304895d080d183e5118a2d083228da304c60700be003c082861f0c0219ec07a8a348c0f181c1f586010cf60fcc58086808c0f017c02e8607091e07f402f806100860104340860114ba0fe43398a3d0a6219f4226841914cd181e1f58123082a1a0430083f912ba19ca2fac48f082b1364254437981c610f40af41238c520de426d8415024612ac30586110822018402f805d091e183c22881fd0882299a091c4db00be017402086070c1a17cc09185f48c0f136c47e806100ba00fc303832f013212ac3058381142e182409183670cad1826020803f1425181e26d860702461824306c4ab0c17018402f80430082117c24785c08c13010c01f866106aa074c23084aa8c0f017c02e80410beb07f451e4415882a1a022f8c35909b614a21bcc41506f21a022f6c4010789177e1e3846d0369105e07383bc86f3177c1bc8b250bd90de62f885df082e2c94030805d007e19441bc85f4882f136459284168be3010c01f835b0be20d5c0eb45f18bbe181c59285f08c0f2c9432845f186be19522efc30100c2017c02e85df06f207f42f88a628beb026450b45f186c20d9c32f45e9801e04122efc30109b2105e255806100ba010c01f846106fe059220ac61f082a17d420b864d03460d4c4bc4417882e018402f80430082030c334843512b5177656584d28b5b010c0208531007a004421a897c8b57138c17c4417882a105c2ef85e9069e0c9c0d181dd08e6010c020893b0be614c42f884310b59105e20b8617082e0d441c1841503ba11cc2d5843108460f7c28385b115860c8431f85dd0c82181604c8b728bbb010c01f82ed129205922e0c44f031916ae2408351070607742398043008216ac1ef85b1094217044a285310c8917060d18351127516ae0218041085e19142988648882f0d4420a81dd08e6010c0208327082e16ac24084a10b6216bc1ef8acb085610bc2188671116a063a2d5c61b0b81105e02180410a620c9c1a881dd08e6105c30f457f87be16c42514417958616c44ab83de882b259430286070bba0d4c0ef81a30902105430684db0c1a0d4c0ef848108e60d642d5894707be02642d8857f09420c74304441588e6010c0208327094216c41ef842b0c1616941cd82390c22105420b8a3e8c17010c01f82e305ce1654305494788e6251a4bec2a505460b6411a4947928e108a4aec03d008210ec4ae497b892a0c4a4bcc473127525c62ce8340828b05240a289fe92df018402e8043007e25341bf81d692db27e40a38a1e92d30e7c1dd496580be01740fe896a8b830d3c2e045ad8b5a0d022e0c473064e10841a084e30b81258e17382fa87b70f6c238496185da16524afc15d00be014c0ce495d81e2057a4adc545031d24ee0ee893a8aff010c305857f0c19255e33e842f0c2525561fc860092a719cc216867c8a5f13fc29749478a0e2dca275c4eb0b75186e0218041085e10c44a3861a92a30b84151494986b625224a7c35f066d2536021803f05da074a4a5c017005e2e2428d49478a621862320c641064e197a4a2c649064e19a24a1c43f031d13a627482fa8a2b)))) (q (q (ReplayFast.packedGroup 6 0x43c4d94bc383b629c25e0c9d3177f294c0898a34977b0d6c4a34bbb893207125dcc8a111760c6c43f49c3944a04444e14bb790220d9c4074bb581660dfa5d9c0b103f1045608a8a25022e270a5d8c743110a0fcc4444b1b834603d458d411b80c607e40e04115822a046c4d94947928e25f22a3c1e90a8d2ebe23a861705ee29b25d5c3f90e492e9e14884ce974b016402b81fa88370e7c20d4ba387ee0fe43a14ba185b209aa59fc3f90e81053e0a7855e924b123c26b8b3e89a312141b382eb124a1342471c1e111c52e7e190888c973b125423889a1875a26825cdcb6100292e661fc875c89db0d9c2764b97802603ca5a7c459066d17561cf842d169d16765bc859d0ba9145e0f0851695b310b456c4b4f87f22d3a54ac35f15292e5617783ad16a52e4e1778916967b0d3c1af8881167a2cba5c8c4e9094525a6073896909452b6624e896995b225a2214c56705f5006600c842906d12e3e24282eb06ce249426a490b8086242a5c6c55904e917662ec84d496cb2d94217842d0f712e2e1af8361116d0f5e07a83d695bf0b5456f4b8980260bca2c8c3250b212c2623a8b0888b7060422d4b8180b60dfa567cacf09412a9e1a582e7154e0f225bfc2ef15c125461778220929f2b2c45a491385de11c2486c4ed094517161af85c4917b136418c832511fa21d2449c223132d14960ec890d03a9145e0c48668824f0f7c28b40cb8196001c292812691170e8c489488185ce253a43bc8af085e1e82438c49506fa0b241f44869807a010c029806112a1219e434887710ce21c2439cb7f02d521a64348873110121a644588a3064621a2439c31d065221ca440c881063622f2438c893063e21c24b8c47312e105be01f804102dd2dfe0d8801496f701b402d819a96ef11044984b7591b210bc3d64b7191f210bc3df4b6f87fe12b25b6c42f0ee1198633084d2943b0d9c50e4b69885e1ed2556c43915592bc61758af096cb23c421887bc95db0d7c5764b6386be2cba5b0c497075e11c25aec1d903aa05ec09d43498da20d2436948b986ce22e25adc46d02d52c7658e84a096b32b6424e4b53892a11c22a0c4e10a812d46101865f165d2b761af85d51651238e0c48ae2912b11044718b5312611bb644a8349069a1bb244ac89506a21baa494cadd0619185e21689290c2d16ae21883de8b23089c30b85ab0b211c0e1a98702956f2adc24e470386960d3c381490385ce240a5a7c0e715b52d3619387f49697124423845118a2220e25a4c36109a1171e1ce847d16e913962e383c68617140427284e3090a0c2a5a2c3610b9d0c2e17283610615240e23b8902907f0bb441f4b4386522b0a30dc3f70c352cee21f8abe96430b9417d421f843a087a58cc31d064e22e2471c3a10882106a0adc18502b5230e471831911852c5624a83e0961f05ac05a80a096130e7c2168afd96120eea55bc5b10aee2ada57cc49507d11b8e04c86e295e30d9c19a4aef80d607ea576c3611165167623d859c8c73000431c4ae78cd60d8432c4adf85b601ba56ec46b07c12b5e1778014883b10b420e4abf890e134a55ec4950619251e4a385d490fb0c9c194887c955f0c9c194887e955b08cc2f64aa984460f22293c08705c10a2e293828a954f088c17e4a9d87fe0e8c54e4aa389220c3254fc1f303852a7624783e0952f11044424a7b8882239a475c4411159219e190832b10cd0e3e173860708f629ea185c2f9061609041c34261871e098246dc8eb06be236a54acacb165d248e03e892294f72c8424f4a718b6a2b0a536c3df0b622d5a534c3f31321178e00085e2949b035c0bc814090ef0c94193831910ed27a605780c6938310b438c496d885a238229acb730a6a134a221c42d114d071e03d81c6856f0adc221400380f6000a0a2c14512d9024e056809287cf0b2c4f4439583be270200ec01d07290e4e12983e684cf0e4c133461b885a186a304c3570c110dee044819a805300a41bd4999855626624c9c0b7132516b61ac85ac8dff0d3c37f454d8166153228dc0730a352916032802b169225aa2e5c4330b9528fe26b88fc867302dc19c427982f209e251ec2c902fa01ba50fc0cf0209287624284d0942f0fbc07384311071284e0678108941b0e9421983c6941711bc0e249ff835207524fcc2c901720df2374c6e903b6077c36646cf83b6077c36749f394f62a3c20c8a4493d3093412f451f892e0e8c1f0438f871e147a4c4c1d9029a1472130c38f13e209844fa438f871e26224e4c0b7013d27061a68b3a93430ebc00a4999842609d2329c1d903f9112e21a83b10506062a224c44900da112a321c6530c860c8431e4653864e0c74329499786960b9c17c498f86960b9c4c7499589a22b342504993867602824c7c56705f1262e10189858a7e251e2d98b56928b019403181fa84cb02b4184808e84bf099412c825f154909965488265152d18fe1ab82a28bfb05445b3454b892a0f921f3c24b13090e5e0a389c0872b052c02442998532272c12e8a688533094412189c884b711fc250400184b60a64000835b061e00ac1ca8a6f141628c45288309022617f21cac00106b60c3c0158251141228ac31f83050bf9096e000835b04b6279c4d283091289096e1ca8000849f093c12d89dc872b0d6c187839513420c1432c439586b60c3c18186588533152c11f806700aa) (ReplayFast.packedGroup 6 0x19ea0fcc2e5063a0bea052c42109c202920cbc63707fa18020acc67312aa0022086c0430082155a02ec437098900a6231846d07c1003e1f5825304bd002601483eb0d020c5c004800f0926017c029803d008206744df84a8801f01740048493062e018402f80530086010400783eb032e069c0da84a9070203cc26481070a8a147a02ec009062e043402f805d028a07e2086c3170012124c030805f00a6010c01e8041001e0fac25484c906f206742a28107021a057454e8032821b04340ac400980120174030805300be17a418b837887030fac2fc437987d6017c029819d0bf2180218bc3eb12ca14ac2fa83788127017c02e809282cb0bac19b405180e6252a014c05100520fac3408493094e0fac2498165099612a20b2c43910d208cc4fa4145808200fc2a4410d807a01040a240938a5607e2014c0290cf614ac028802913960fac1e983cf01260fbc301896500be01740fc8061089e276a049c05f00ba003c33a896503f2041c4da40518052272c04983d3021a059433b852b00be01740fe805082cb010c0208164821b017c030844e8127017c007810d00c20174020803f01261144045846d0ca626d2049c05f001e043402189b70082024c4dc83cf0cee059621a818e8117018402f804300821702028c05f00c20104208845101160142049c9b1083226e2045c9bd0832276a028c04313ad00a602f805d008200fc045802908c6125c329402980a20e042ac808b079a272c02f805d0086010401f83eb0b5a0f84235846d07560c5c32981b70cfa00a44f683090cb500a601f8093083227dc01489ac8127010401f809313510146030805f0086010401f83eb00a2075c0b284cd08c211ac2a283e080a32584259806100ba010c01f805092c3010c01f83eb06aa074c230846b07c216b6030805f008601041f58545099212a434045598116018402e8043007e0fac2ac838112c20dfc1aa81d308c211ac1f085ad17512586021803f12c10e061f583810d011bb616c826e8ab30f344e58043007e26744d389a306660ae410a82750ab2246c11e83031349022e4e5808b0d0101461ab80508703018402e837d0dda0e02045c3cd008600fc4eb89ab0116267c01489d88117123c1f5808b094f135c253408b808601844b5805d007e301a014c0a901160c245ed8028937f13240ae452b808200fc29540938116024c4df4c0780a230161ab837c89cb10e42724c0388c606d2600c43907891b1660086c5069e1afa600c35106a62072425c2f10b29186e42583510d990fde1fb861a8def1bdc1a7871490a30d441a786ee9037206c1a6834b0d7d206e361835310350d261a48351069a2142439c015025e21ca5ffc4b5096620ca5fec041008614c25fdc48b16152fe60f2835107bd2fde1ad85c88e8f0cac3a3412b825605aa006c00d027909b6136829b04dd006e03d801a8b6b12042da46438c8619725fac43707560aa2245c133026e03ca1ebc48b07ad056e0ed8ab9040204840ad40d9820a03640da49c981ce25fa2cac595139206425f9c1ab03692f5621d80f1130513ae24083f317aa13ac5ab41d5816e07525eac0f517a92d661af897c8c37186c1948b588adf2524172856e8397068c0e54ba985922ea21e5c43907952fc61408220806301cc0184bef88ee0d4c1ef4bed87da2fb43b243ed97de1d7c1f6876097df0fcc1fc88ee97db23cc1f788f687f70fec47945e98bd201ba047c08b011d2fae1fc868c97bf02d40e8809e8fb70cbc05043c78936103a017c017005d0b76240847f0fb505e61d183ff078d035e06b8179020905ce0b9819c82ef05dc16e8314870f0af41588386837b10cc5ef4025804a009c0de4be9850a1652376c4d70dd92f9e24884ac8b3b0c842ce4b9185ca0c745c84a1b834e286c5e345158a2a13525f2c1e30405175e26f85d697c70a240c84be1869a2f4e0ef83de964f12cc5934bbf863a2f4c2e145f9822a2efa2adc3d507a229ca0acc041007a05642fc42378572156a09ec2b3042a08da06fc13d0272037c0c542098412133a5efc3a505512f761d585a897b7153c586808e97b3197c5674a6794ce0f5452d4bd784e6062a54dc24715352c761a78327163913a6274849c97ab068c0dc4bd38b622f462b38948922310fc0fb47038b5204cc5ad45a9886e16a2337c3010c86193c18c866e80070ab400146ed8922129a20dc42d083501d638186ec803b01d400e4609886a182243ec35512210a862498ac8853f0a84266829e8037096400d802e8b5711d42d545b58b6a127a1c4c351071121b643e886d0656227a13cc2a904f20fa24fac03d00860a9208cc26713c204644fa49038696240a5e7c49707c92f360d68bba922712644894a3b93fe02c42924a1b819e2eea48bc1a7122d24461b5891093fb00fc02081d8828b051451d89fd0296286a5bfc04316fd075605c81d48c3f0bb430f4bcb82e205dc1544b7f842e00520a0c17b028126be5bf89ae97932744528811314610cc627f85a5066207325e3cbbb0ea62f160bf81068aff11cc2bf4acf83b6080a4e1c1db16e526be0d3861e8f6f0a0414e42458512172a08cc24513cd044608c89af022228623c7c793064e1e3a3d1c1ab0029046e015806502351e5e3cb87b7064a1e8a08cc119138506060c08106932b11ec56745fb88f6265208fc0270046047c2fd41198232)) (q (ReplayFast.packedGroup 6 0x11ac1ab82850b822f7c0eb420780022a4c5f1801481f3000407c400b886a2c9a000c00100162c942a68ae71229019e078843b0bbd019621c80a68017002c2ff406394de28c41ea8a8880ab11bc4de402b85ca10a2005c54d00561784187800b00ce018c602402b800200ac5e4820714c1002e01580010016082c1be854d0bc22f22005ca450056002c14b84cf00aa04541e0843d01e5015603280550bc50a5e5228297130d178e0ab819a8bc319bc321437d861e1534033806306fa0bb41ad866b12f6241423c867f163a29a432345bd886e0aa22c2c1df17dd153606180008a4b10dc267411b8902282a002c1e314e1000657d80010c56046c00285e703c6262c1f586ec823700142c2864e800b00042c2862b000a2bec2fb81e306a6046c17382e50cca197412dc36b061d046e101853d0ace0bf41118ba0800b16f4335862b0236096c002862b00c6078c0ed85eb0bc20c3c0d4836b04db02bc2924005800218ac0158945140e296c51389c713160fac08b826d04de28042a6800514c5046e315811b0cb2096e18e825b0b6216ec2b38509166a07e22dec38315f5000630a862b0b0a18e4000811b0bc618bc30e81e30b7918562c28639000218ac30a85e303c618d4538463d86a62efa31ac61d061e0d6c4ec462d86a607e230ec61d06520c8c31e461d8c5e0c7431645858c9a18d42c2840300ca018c0fd802b0c3a19e439985fe8b0b018c02a85848c6b000431a411b80562f3408d448b8916167a4c3c02b022111a6172898688b7255423585c887cb04dc0ec4197832e27c454d8aa4805311b4231846908de0f9422d802887cf103c1f2419787ce065c4f54b4984663002559c3ef1565293e20c8a4e968f219c54343fb87f62cfe5d1888307fa1d7a1fdc88907f61d9258fc099171d05560c487be80930aac166815500912bfe4898014851f0a3c5d34acd892e2a860d381c294130c0c5044a9f8086245c00a4a9d89662a4c2384a9995ae25ea549c2f100292a46193874c922f087448b4a8f861e0bb41be4a6d83c6086a169c85f167e2192158c2b105a5278620289e0816702cc1cc4333866626d252bc5e9058e16a2523cac511da232c18c88b0947b23841b088c0941711cc5be450f808228f201bc0370a1d280e182808e85c3015c03582e093ff2b0c5668abe8f270ca4193879286230bb4188455b951e156c51a49238562248a4fbca471406051c52b46af80d21aba4f7c22d0f6d0ace04482e082c70acc0b1813c814b078c05249ed96ce0a8a4f3c2850999278e5068233081914be1af84d485bf2dcc2978b1a839b13fc2bb81cd08b20b7a4f0c2330aa915062a0839487af0c9c4b142b782da104c15b43a187420f5a4efc6d3064e1b324edc35f056927660008b510c291aee21682648667111c2c742b581320d3435d42418c0605fc1204019806e0ccc15a801893af0d4410d4931959624c230dc61b06a60d3c36949bf900210b440349bd88c60c4a308c4830c210c2618d8308926712145a441978496065a425c28110951096089893285670acc212425989b209624dcc43d164d26de0a88b30805f01cc0174031802e00c211bc303046d24a62588bfe8aab10cc2aa487185da21c22c8c34f0b211ede1ab87b68c3f12cc30f4881869622020d7c1af16c102a61c28a5e811f02a4047425582fa107c01d424188c2282a07bc0f704820944124824313bd03de07b892904ba09544f249299522098c4ee40f781ee2a4a32fc4d9134d0c2e1b0823c86130d3c18542b9892a24a2132c47314d9096624784aa847b2cbc32f8be481ef0964550409188062bfa016c8f7088223e2002c073002e00b4277850b16be00d401180ad057209941848b47000a024407b823c8c230e84308486b88ea11dc43549b58472062c4d8c17d089d26b61d18b52935704dc07040db838607140bf80da9353035c2cf81d902fe02d40fd49a7836a118c255475383ce06b43a944a9886612a24d2c1a30b49268e07181b4933f0bb42e4499d81c615aa45aca1b0ad51826019856a88a70e6c22988b5055112262e0846b17d10cfe1ce8489067d020e1d285c1087212a430480d102a2020a4bcc23307951aee59485d309fe15dc5a781cc8d271aec34a81db0d251aee0f081dd0d75241e23b890692d7069c48b8b9a815f02bc050496585e22b824b0c239052a057a4aac43512f104fe0098139027e05f4225494b892612b2451c1ad153d1bde0d387528d7b26bc5bf83c88cf719d408080150cef0bbc1894675834e2eea32dc1e303b61b0a32bcb8b119d180e230846f038506060c082a884b3090412c89e682e300ac0b845f981122bda0ddc1bb060a2cba2fac1e10b5517a621b813304711706142855681072d9c02c8083163e04ea2d6c6f706a60d444514559899613242a4c29d0a8b0a940418b668a3f112422782c70471138613f84cd886a163a0b8c0cf0431041e0b8865681b7036c08344a9874a0f22253c35905c10676042819c88a313dc233852287bb023417042138556084c13b4219843200521edc05900b6113a094c16d02510e061ee83da848309044f0824d15310906120824713dd0b3e0aa82ce813b02744ff437983b202d40b54115822a2f0218bc37d12de01ba12fc1e303b61af20cbc24d0482278a0acc35911fd00260ac8009155a097a004c1970011097e004860107e6) (q (ReplayFast.packedGroup 6 0x178e2f180c30ee60fb23adc73b07f220f22f1c8b909362fb42f183f907da0e4c00489a113061d6c4c381df0e761e142e286d70ead1ec638e81e50f791dce24d82d303c6260a2f1c3ed0ee620f438c81a9096a12fc081800907d607943dc89af130e1e1456185e30b62193c2b381f913791dce0ef87188e1f1c3c0f287b08ddb1bb436481dd0d491bb60ef81e50efd1b5e1d6822d05e22fc21f6c3ed11720fb41c98aad0fed0fb637687730dae0fb43b9c6ed12e211cc48a896b0dda25e41a883df0b6212043b984a08ddb030c24d86ed17da1bb448a8945128625ac1a989db88e629b24ecc44113fd178e00985e2925f24bc39249798eba0fcc473491587260fac556891501e225e24dec74f07f223024c3c8a707f21d32376c97107d61bb41c9497187262ab436bc89d117212044d78971130e1b5c4e049af9342206419383f9114d26865cc88e0930f23c41fc87628daf22e408183eb16ca261c45388e113420c9c56185b90dae140455e835b0711268645c898711c2229c56288c1158616c42b386fe930f0fe421687628c730bb41b58abc84fb0d5c21e82a7053a012c13e85470c71260e5f5871892d71a341f9871a8fef040c3fb872c9173040c40083f90e59227644e86f506a2228244ec34f06a61c4a402c8a7063a23023fbc3f3100904ae095806e8f47167c1bc81fa8f0f2bb445c478583521e8a36bc0290bc61b5607581b48c972c6432546938d261e1436a46a18f0e1a840f086d68f0f078c0f287868fc71fdc19387e2817302e4187486b83d6167a320c4950c812146428886b11390e4e4b583f084af1e540f286e4800b0014400400f801e0e4c4ee825713c91e160f2878492d72cfc443c88701de0e8c00483eb12ca0052443c103110d1f363b881dd0f99221e1f5802903691d6e34681e50e491d563b881e50d6d1ce6443842f0f291a2e3ad87390d1607343aa496584623002151c04b054525163a683f31159245640e83f31229250e3a083f310c115be125856e84d308cc16c826883db07b40e0492f87e61eea3b9c77310332a443ae477387e6239c19388ac820720641f88103046620641f8810307d61dcc4bc491595761c923b9c3eb020630041d38772903b23d421787ba87e30fc43a183f311090fc61fe83f10ec1206608183a300120fac21c8c01130608c42f54181927e06020f9c1f303811dce00485ea8d3f2064190881c8d2707840f1869e85af1a4c16b81df03ca1dca45cc8b91199240602b8b808d83078c360484197a2174a325cb9f11390f8636083670d850dc61ab86bd03210b5e0f1869284e311ac5e741038936040c5f6426f83ba2102081c2710206126c1374271820612641f5897b061e192c17683e113f21bda081c49b17da24540618102818b0314037410389360dc416983f90e9e0fec48a83f9034e125c00483eb12021cec25a8b0b114619645e7810302e20b5c138490187f21a340d38009039224bc08089430eae0d9c480494386b2212c00a492f892e071248ac37107f21d742c0c74f0c1a1d320e1c1ad03ce070a1b8c49b17da126c2c0891504df0fec00483eb12f611ac1878bcf06e2040c16b826e923f08b414e42b583be0ad248ac8c10e32229c18e83530b8616c42b381f8921b06245c14905869a2c7a480c1e3056921e61a9834b0e0920fe21f89948b03238438c8351114e0c9c2c0883f0711191e35e8646907f0d6c1af8a3d107e234a439c361064217ea435c85106a61c3a405c1a70f4717dc0da473383c62fba229c3fb08a517fe177864e88a717fc441847b08a61e5444385d50e85114e12d843503522d5c2d78acb0bfe177c441847b036a038c5fd845315b51b8614485e88bff2d5c2d8858b110617fc443897f01c62c2c12d45ff8dc2096c099819f086e06a42cf837903d217fc373c1f704fe250a371c4b501191b8642383fb16ae16ec2848be50dc907360ef8b6306be02640e685d28c0b077c4ed445b83ca16aa12fc36b0621096e44483fb10de097c370845b063a2abc12d887488b7205c441886f094616c427f87dd16e6072c04a81210dca2fbc24485e0866310fc1ad845a84bf22241fd86e104be0cc443780c3155d0cc643587dd0902205c0d184a30b6213fc5b9860510de0cc443d46e1902e077c37246df887e048448e4331921a12742d88567132e0d2c19883b704c9097e1fd825e8c0b1b8c43c425f9112097c5ab85b109fe1f7440b887b0c0a1b922efc5df1105143e28786de8a9b1114223806e84bf097c2a6880a8b27016457a450f8dce0c74370450581ce285c0c485930a0a2aca000c0010a1d1b2e0008a9c8d7b0004549467f80022bfa33dc001153d19e60008a988cdf0004599466b800219ea332c00112c919760008ad68cb300044d0464f80022e72326c0010d79191e000896a8c87000448042198002086231cc00110e516fe00085be862f000418b463580022dfa317c001135d151e00085468c5700043d1461d80022b7a272c00109c9150e000854281fb000407e4615800224ba2ffc001123d165e00085968bef000457545eb80022b822f3c00115c901be000806e85af000416b4015800200522f1c001158d178621688868bbf10c43ca454d83b6077c3654537813e075a13cc3ab04f112e61ae84b8885304cc5ad85e887ab0df40e88be886fb10d414285c1031e0eac29b42978b92) (ReplayFast.packedGroup 6 0xf0c07883ed042e15cc1a3847b01ee095e39c82570b4d037e184849b0186219c0b083cb01e202fc5b3840d078603bc566867b03ce0a7c06180de87970c241f6849b078e0dee0618b46854b0fb424d8b46835706d40d58b0b0ad60f2c0ad823102460052082c06100da0afc1528015020a00ec1f4804f06ae02843294217881e03c41bd806d01860aca0cbc635042e03bc11a400f801e065a20ec26713190fde0368a1e863f2e2c20e430981860c7c43389730b5a2224476871f119622c41b0848506122a144808af714fe110c47983f702b610840f287be88870b942c882270add037e293843902b601b415f82c301be29dc544841914810c7e12c8449063e29ec5dc8a88863f0964224865f04b22c0418f886f152e22f4544431f863e091c1e18408863f0c9418f8890883b22ec1b38656883701b45aa4413891a2d121fbc15b16e1091e53589d1048e29ba1dcc8e905fb232430688ae84bf126412f42f791360d3437a42f58d9a0d3442442c590f2225c1a686ee83f31c6404c88d2800b001440381f9000a0b120fcc00503f20fb40ad81a116da09920fcc00503f20b163f383530d6d07e600283ed03f226fc132422987da1aea0fcc00503f21f540f186b483f312f400283ed073e06940d4847b13462b6a0d2c6a90f81068634886aa82e72d343f040258fbe0d3c1a98710800b0014012871d09020fb40b6c49f02bf16ec2848be4825f010401e895e82370fb4132402b8b16159c1dc845705f900964318005804a00141f68519131500160ad8005090200941f6849f0b5e2b2c2d884ff0056046c216815f1079046e240849f0b5e10f408d8ac102da0d642d8873314161fdc162812f0342068c3cd864f103505b6240849f0b7614240b6411b8902127c2dd85090b6213fc2c58173034a2b0408d842d12da20f41938bc2834b1ba4221811a82db2f9437a402b890200941f6849f0b6200ac0b6898a80570fb424f85b10b1600ac4bf415f82be2ae20b9c8510d8a106c4bf415f88262afa012c02507da120424f86db0b610096012815b92ba047e07886550462250a04fc96505fd026e1a9896a804b00140ad83ed10be120424f85af0a5a16dc29085b10b32162c21e884d06b2050c239839f07ee185c4bf8453044608a411280e305b20a7405e8273083a048404d8185004a16944d281a5023e032a012c14308b20b9c174802510b2032c43e81c9013d056e1f6884d0902126c30d84dd1372216417384e9064e216a070c1f70826072a002c48107da126c487849f0b6216ec27f8509000a2b14070815b12f20c8c18e83290a1e24543c8415b887203c40ad808110460c74415412f885a2eba070c3ed121e001409783ed01c2262a097c12f085a2012097c481093e16c40978a0b02be0c7439982f70c2e1bf20afc805087a120424f85bb0a1216c427f839f15b6038c0ad8b0b104504be0f18773063a1c02070c1e303c21e5c18e8698800b243c1f6800501c204bc1a98481093e16ec28486a5170a1a32097c0050902243c1f6849f0b7614243d08b850e990386002848107da127c2d8856701c210bc43b81f90f4d03862408519141500ae0718b0a800b120448783ed093e16ec28485b109fe0014078843b02b600ac04080e106a61b22070c481093e16c427f843b0b761424078812e805712041f6849f0b6213fc21d85bb0a1203c40ad856700560204411402b887603c40fc80e110550016240890f07da127c2d88005097e12ec0af87f700560bd20afc43d0902127c2dd85090b6213fc3fb8ad90056038c097c15b104500ae0d489a315b1001648783ed025e00ac2168005138100ae240849f0b621ccc0158700825f120422187731415038629582ff0b7e2aa2040c0f112ba10e40d486550b7e08c400a812f0136057c070808102e5106e071815a82db12f43fb40cb8072106c20e816d01950c8e448832310dd25e61198ba092e327344ea84191375243e1f6890e92d70d2c36846db92d61b6a487c481093e16c42b3890f0db525ae407884d0a322fba487c84d06a6243c427496981e2257432a81b5045e18aa4b2c2230ca9243e0fc884c8f1f2c3c0ec44e58f1e17ac27240b7867602dc48743cb887226041e5494d88ae13a24a2c42f12d1250e31581b4925f06243d34923880e2a1a308c0f50c2124562178732910f2d0406b859e90e3044c525484b89ba26e2407c42f0f150bd624082f48f37276438d479783c6078434b46a983c6076c354469183c607843484641885e2fe2229c49b08a50b7e0ed82de856301f415844e58f1e1392200c4010c8117c625885f08f270d5c425478f874e25920ddc48503751936021864c8cd71254335416982d2248a3c4c46b10e10cfe23a833e82df05bc00a477d86ae16523b4c1a7178d1b3e36787968b2310b42c846cf8f1e1e4c195879a8d8f07943cf46a38d4607940ee86c68d471df40ef86a28d831b3c36087888d571aac0f287688f831f040ef86aa8f131b3c40747818f020794366449d893a1e240f286d8893b07840f186a287d311b4231846f04422eb41f442f5893a16bc16281a314e2204a162c473073e185c17a82c48fef217c45387330e31193e259894d05da193a3efc89f06a21bca2f1c5e306a60d2c35845e38fbe0d3435643ed8bc60fb41f5806687db0fb43fb892f03ca25aa3fbc8870bc51dce37a81e31099))))) (q (q (q (ReplayFast.packedGroup 6 0x289c0878a4a840b0a144aa89b507b60b0c4f641cf82b615ac5858439039e003c1198650839f0014254823304460e9416b83dd16ae16c42d785bb09fe159c5658509039e08141f4840b06521f3c3e1890d0ed5102e5ab85bb0a120fa42d88567000a0e944cb81f7087e25543e9876f121a1f1a1f4c7d10eda24343e2420585ae00141d284a9044608cc1ee8b570b6213fc2b385af1596073c21c820507d20ca40fb843f123a255409081cb154e20521f4c2d7000a0e941028b570b7614242d8856709fe265c0fb843f123a255409081cb0ef22e14408420596ae16ec28485b109fe00140fb843f123a04840e5880d040a1dd20e7c47b000a134c21f891d12aa048420581cb039e0fa4341440b8e621cbc39a8329132d0fa604c872687cf2ff410e800487bb0fac50683ec87a704c44b043d18f6a0d3c3d043c7878e1d92143c2870ec50f3e5fe85eb09510f2e0f189d6878f055443243b996ba04ec05043a383521e3a1cbc1db0a65098e2bf826314150e1e07a883086f720ec0ef871286c7209c0ef86fa8693039c09441098212284c5f94339918622a2191c61d053d0c564f184a88613095c1a48a0a85ef0fac2aa83ec85eb07f447042e782661e3a170c8f9085a23ca16ec323063a0ca443a42b3859226d2154c2f706a60d2c385425b84b60d4c1a6879885330cd455a828b85ce223213dc1fd08620c9c3d04271907a10c43bf41939386064c55c42678d3e0c74193882684c711f424087e284b71a5c1a5869a84af1e2c218885e848f0e1c1b185fa8327048404a8488829b05343c6814d032504ee034813b06f108361118824841300ec3d1403d807a1efa0fec4310f6906ce21886a4835f01b457741ab85de2d2a0cbc8eb115d0656230845f044104fe1d8813f009d064e0f186a68137026c17a417d886a155c0be818a82c31e5c3c0414d83ca078436e4139896214a2092c1a90c5604fc092412988ea2bf2092c46d009e18aa091c7bf03ca1c7a03ac79306ae25bc00a406582720412027c2830aad011637881e50f3900f621888f2801f030c022804f164a003c2b5806501e203ac21e804f0932069c29c803d0246286a01ec03d00ea21a2091c1a71726005208cc4c5054d0196027800f0ad6019450d40758086014c03084a7053d019600781a70ad6013c03a843911160e8c077864d025221a426282ed008200f4029805f00c200242958941094e113414f820904ce019436789f704c627141cb899a80cb002402080650cf901d62b5803301e6103c13881ae80cf0584307404d8786102a007c123024a103427281fd024604942068067001e08d408c8246801f013c22f83fb1426038c2068b97001e045412b804d00ea0a643b2814d094616c42c5876312fe1d7a0a6c3290e8d01d63c98ae9061d01362068a13001e04541308256801f2e5c21e804f08be11840d9840d07f6064c0ca814d020a147c00782e1056617e432184c1044201d405082231312013454589f311b621b425185b10ace0bfc41087e509d622aa026c9f30355003e5cb814d032a064c026843d08be06cc00781970c7e08345878988801f013c4a8800f0f6e09ec485886b04b5019e0fe81b3024604942068a13009e14e433b866f0bee0bb403381150232095a033c04d16f60acc14f828b062a10d403341fd809e01540da41238022014c030852b024625741ee840f046a07f2092c04f092a049415480ef01aa033c1f34125836a049401442a983660a92133c63b0c42179431986050c61093e295878480cb2aac0328a4882330464133824f08390a9e25882a4825303bc15240cd819a04a2152c5ff00290a662d4848b14ae060a143c42d0ebd095e2298744848f114c44440bf817e26ca10ec52b02450836130825a83d30a64123417b82f60f441e98a7482f728ac1e78a3680cf083402084e51661013e033804f02f607a450683fb0be22d1a0f4c067024a05ee033865e817f28ac1268a2e80cf019c29580bf09ca019c295804f01f206a45fd886b03b2170405041058a3e0aa205fc1e9081a04141e083bf01de019c0d4852b009e00540bd8135017e02ec0378445050e062a0f4c04f00ce04141df83c107fe07a409a84d9078603bc2958015017e02ec255806f08c20a1c11041e98b3e06f40f4851e820b019c0d4804f0962103c20483ab091e2fec238859f10d6076419c82970141019e082804f043a019c0778555032e14c42e5817d82fa04e210ec10516020fec1bd420d8552063c02180f883fb003c12d4105820a103c07880ef009e2ff42068015036604fc0bdc4b10a6206f410e8380820b041402784d9041a02c459184ab08c2118c22f848f083607f4579818302f60f041544105809e02144968257020a103a12bc0f104ad04160428259020a102412bc5530379085e601841484130f0c06f4149943227ec0a48a2283571a2c395416182c2044c4b841619472293c52a404f8186013a092c1ab081d013e02783b8820b197c580825901e2102206fcb970469019620c8ab0809f0c2424d83ed06f6013c184849b03560f1a027c3090796013c1f6812500ca0a92027c3cb01de03c4184849b07860f0420680bf01862d9c06f8217020a058402782a682c30c2424d886702c203c41e083c304120d1c1f680f705ba095a082c0bf16ce030c05d81050a4d085e184849b0186219c0b083cb0782) (ReplayFast.packedGroup 6 0x8b4027828302a204b419142478966191a120c4b10a4908962588437122e163a05cc97b0c06090418780b906de0304037421d802208d44fa41f383e62ecc0e041fd8756153458a41a58566062a0d0c283002904ae141822d07622542072c44b123a04dc00a40cb84fe151a03bc4310691009604c8880800f126c1da8007000a00941fc88b917da0b4c34680cb0eae0d344ed843100ee03343ad81a908b1033604c83968197078c24d83b517da0eac45c80090072261c2e9875b06a60a5c2d58076804b001c0658005004a03341d58435098a0f52065c12b16ae16bc5658007000a00941d580cb01ca06940d081e303b62afc59783e1087e105457c41a1800e0394065812b000a00941d581f7132210fc5fa80d715f22edc36081df06ce1b42072c007000a00941d580e508d216d440940e5800e0392065c12b000e001401283ab076a0b5c065846904e20aa413240cb8256178c065412b800e001401283ab12222552012c007000a0094095816f835204e614b82e68257001c560812b0b6a001c430881309d61d02095c007034a03964c587d6804b001c28c8007000a126c01284dd02720d1c065800b08f60ed42da83088197001c0d0848a804b001c01280cb035202f413640cd876a0e8c0038bfb0009032e065800705ae16d400382d7004a178c24540cb804a001c23d83b5000a095c22682d70136282a012c359000e001421a80250409022e56580088073064c20c8954804b26442358bf680132afc1988b2e800f126c1da800700120fe41f685f108f622e43468bed0eba0eac1a88819094216c422d8077004206cc251875680430eac14b87930b8204c400a400782de00945ab85b10b1625fc071814301162c2c5ab85b10b1625fc23d86170042166401c842d0b72140423a80c3113a0f7c5e9837b0c4e1cec41182bd064e0394112832f048e001c274408b82de009423d861704462d5c2d885b7087a0e7c26f85670d1a1adc37a86110e36022c36484b5013a029c38583d70e25022e37a8b570b6211ec23a81a3134a0dfc171897b0e01001e1748007171a032a012c16f0116030c0668024813b14ac007843d013a07f2066c0cd11d222bc2e288d8819b003c21e809d13de093a04ec52b0352003c16a82db0a8e02740954025811605bc13d80c3043a050c5ab85b90a02009447488af064e091c42181df019a1d8a10ec0c30ff208743f885c50fc908761da80c3043a077c3e589bf0352003c0da824f01c61b5c2e3880284f7022c38e421d8ff226fc1a8826483fb27bc13e416f81162d5c2d8858b08ea0ed45b2816f03fa08744bf80e301862d5c2d883d117a62c2c3bf421d82de07f404583b516ca2d5c2d8821d01861ecc1a881a908f61e7c19381b501c6253456d421d8d462fbc3cf41fd82de0ed40458b6516ae16c423d81e517de07f42ea874c83fb2d5c2d883b501162d940b781e517de11d45fc80c3113d05be352808b0e3a11ec2ea868c81172d5c2d8858b02de12f40fe836302de0df40ef85f1043a09ec21a808b098a0eea045c36302de0df40ef85f1043a09ec04583bb83660af21b1c16f06fa077c2f8821d04f60d8c23682e710750d8e0b7837d03be17c410e827b097e10d45ab85b10aee0eec26281b3105a07dc21f858f17ea09cc06b8af915e20d8a1ddc5f1011620ec0d9c1a903650df61be85f1043a09ec5ab85af159611ec297870a86fb17c4389427b850a0d5c4b7829704f611ac2ca427b8b8211f409886bc843b17c40b78b570b660ed410e827b03ca077c1be8add09110df62f8844d0ef509ee5ab85b30e262b74385421d843a17c40b784bd16ae16c42c5827b03ca077c3da81fd08fa2554176843f10e60f543bb427b8be22d5c2d8858b0e2607f423e895505da10fc439870083fb0e6c23689a3077506e65ac83e90c0d06ce09985a314ae067c2a3416f8be222742f8843516ae16c42d5826502de123413d81b303720af429581fc83732d5c2d7852d159611ec0d1846916c606e41d5875701ea235a15ec47b106a208c1af8b1c83670ed40d987ad039a1134138427b886a1ed4336837d03fb04cc2d0819f0dce151a0b7c1fd02de0a5c1be8b570b6216ac20884a704f607dc06682bd132109ee13d847d12aa0bb421f88731055129e39d827b08d10df63ae84a710750a5e09985a106fa0a5a253c46909d60eac473416f8ff6129c0b7827a894f11f44aa82ed087e21cc3f5427b850a11ac3be41fd86ae25bc1328b570b6216ac1da848b03fa1c9413d826508222d5c2dc8501048e0334138816f07ab170423e81370d7905be23583b107660f540b740cd96ae16bc29685b109fe11ec0fb81cb034613ac06681b88947073439d448d96ae16bc565847b0fe614bc3fd448b96ae16c42d58770891311343bc447d92aa172421f8bbc88d32d5c2d884ff03ee1b7c0e5445982662f7422387a288a71b1c379444d97f60e8a221c8391262162220ec2730c0d106e081826486e306c41b841bb959614b40dd4419887e141c2ed8abe882b035c5fa4371876626aa027c3b1009d081e0ef85408157014c1b840198156006201fc03f040d0f561ea829686ff11cc18e846883ab07541bf440b89da223a03bcbab0f7100fe01f804303ad012603b804887d310fc5eb4105903e24fc0e040ff81fe04121edc28512aa0d5c2f489b5059201ac29b410f9442)) (q (ReplayFast.packedGroup 6 0x15c09e401780060e0c00d40038076000c14989b313f600dc5148031047e014c1f58a2b0422005c00e80e3006208fc01784f109f601cc01b8a29003e227449a8051008e08ac0a181e5076a10c45988a23028e04742898340803b01cc50c805101ce08aa00bc031000608fc4fd802f09e213ec01d82bf002e007401b8a29006228ac108823f005e13bc5af8a31046e28cc018823f005e13c427d84ef00e6008c01b8a29003e00d401d80030596227449a8051008e08ac0a181e5076a10c407989930192034c50882bb012e0e2c39b405393f6014c08a80310076000c49b823f051e01440a1820b0331014e51a89fb000600ec15f8037006208fc00b805300b60ed40288143166203cc51180d5028e28940cd807105222f2c1f6407183322c043b2405b80e628a411f822b042228aa029c23f13f600bc27884fb002e007650c8051003a050c0a48a250d5e03f201dca2d006208fc5028a3114560c1c09e854f161a023c0298162806f000c4d98a2b14622814183805a800728145178a31007628cc018823f14560c1c4d9803700060cbc586808f14220cec0b18a2c807728bc1578a31070a00c45028071136608fc01d4071860a02b4285857b14060da4029ca11065e02ba01dc07b055e0e14168401b88a2006a018c031145228c44d9825d011500c65158031146200ec519830300a500ee0188a31145600ec517824910ea015e1838a0480770b045da4031860228ac51889b300ae2c3400b803b0061016e14d828d13f60034516405789ea0944001802f145e0a6c4fd405390ea09444d940498c5617ac0da403b801e27a201bc003161a023c0578a10806328440478a04801b0944006802e802f07440188a2900a6016c00b80590c2a28944d98a31017e021c517802f00a213bc27b81430296051c28684671432288c03c803b146e104420f8213145900c6029805b002e016430a8a25136628c405f8087145e00bc02884f70286052c0a384671432288c03c8b31007628dc1e1841f00620aac5164017802e00dc5154031817e021c5178071124200c201bca33006e28b402b805900b6021c517859713f600d44d98023010a289405f80490286052c0a38a191446095451b836502d1012602b805900b6021c517859713f626cc15780bf00e20b3c28d4037810e28bc0428a2500ae016402d859713f626cc15780bf042a00dc28d84fd09f2246c286813d06ba09d201bc087145e02fc03880590286052c0a38a19144600ec20882770a1a2c4a00bc087145e28cc15780bf00fe27ec04289b3144a005c0888a2d006e01240c381c6822326cc00b8085144a0ac40438a2f055e02fc03882cd038e157c08884fb0a36050c0a383b0856328dc1eb8087145e02fc158856109e60dea018c4250061074603f89fa806f26cc00b8023144a021c51782af017e01c402c8049059a071c0a181470aba04445118037125628440e88a2687af021451240bf810e02fa1d8c25514450dee01789b286630d6c0818990865b17ac1408558807f0e942e08137007d07de2d78acb16520cc40fb43118f26202a0f3c405001d0506526856b01a205040e0410583ce0412122ca6314b60c0c53041c383521e8a0bac1a902e906161818243046e153c213832c819f207c0d689fd03862fec21980cf0ad500a6506843301de00a408c408b81161b92087c43f03ed022e0458889001e211c0f1898b0116222423d8743001e211c0f183eb02060fb41fd8bb107c21e540c48661087e0f8c06b81bc81171b940c2887f021e220c23a8637001e211c04587dd034e0f2c43785e10bbe1834258880b10ea0ec40d5408b830a21fc1a8810f110611d411e8be514da0d7c29d85e1011621ea0ddc8fd098615ac0d382bd172617da0c2c4d7021e2c5c2558179891e1022087c10f092605e447e8b2516de211c3a18885048a120c26a85db0a122e141bd879482f3043c150887f10ea1834437410f8fba05e440b81a3001e07d41888875021e14ec0dd8a60821f1d0c007884702f207d440b8b83121a061408743118e8605e400781f50fba12445b783d7110909161ad84d710fe0d841af887510f6124418841798fba12d42438637001e06a45858743108e1b94078886f03c60d4c2f585bf0f2a11dc0d581890a2e21d43308ae306ce10fc39c824510f5043e3ca80f1087605e4084810e87d32f645bc43e181e2073a1edc441085a110a1ebc0f50212289a1eac99d12fd07b60f6885e87771eb40c4875686430c4c18782ed16210b561908ab6840b0d5c21a83db04090a7e2e8846d0bd106e611984a9074a2ab421c89b50a62016c16a85fd053d053e1dd814f133106062d885af0aee2b2c0dc40ff927e03fc0c043d181ae0f8a1ddc2ab0a450ea65c48b0687471e840c4884c82af055c0cc439f8e9e24bc427439786aa02bc51d417582d605d43d1437f88ea11dc3a4437d88722b52161c2c3089d07de08181f682bb160c5c3815c83db1d7c0c487b8819f16fc077837b05a6019603280cf03d90dee078856a86df24fc5e2816a86c710ec1d480ed079107e60fc883c869310144a5432391261552067c0cf03010c26407886285d30ec437082e685b719ac45a42d383ce04140e1c49703850af63048674856710c4392427f888212f422141278882049a13ec841126509ee21a85c9050a0692138c475123109b62a6891c82a3) (q (ReplayFast.packedGroup 6 0x15e20c3c6590a9501fe0d18475090e0b941b08b79063201fc209417b83ea2e940114179850606e20bac3bb10b105ae4688925119904c60758101026216320b4c2590039054e0a98b3082c7237c3ac80f50fe90586243853480ef078403b415b83ca01da0a5c62f039d052648b8014828b135c4d34143828623dc0a48493034e15ac0758144829305240a188f70ad6124c0d38033038905260a188f70ad6124c0d380ef028b0dbc0e2414380f605140a181490f76062401c41498b76142408281450d4208040a1414587c2040c03d81490b62162c0a281a7101615ac17480e3143622fc4bf88c4829301ec0a4814b09da23420a5c14900f6050c0d382e7029610b40ad84ed0e0d056e0f1811b069a235a0a5c4ed11a9052614b88ef11ea01ec2d8858b02060f520a1c10510c1023e0d489a880bf0fe4004400b8016001c0a183b50ad6038c598881f0206023c44e805f086211ec03d826515b616c40ee84570ace099c17d86be811f050c1da82bd000d002e24d800700be050c0a481e113be1374369868502c2023c2e2849d00161b420a4c103113a051e218826480bf001c21881e50206010e44e826480830104021805f00c2256a09ec043034101de1ce83ef00ed04a632e8312823b0f0c29c4109887e16f201fc109023a136425783eb0252197c061814701c6227401f860d027a22ba01fc65f01c6051c061803f0252047426c84af07d62c8c47487fb0c221a744bf4129828e04a426c84ab08be118412c83b504f61132094c65f0252051e0a384d9095e003c061840511c1051e08484d9095e003c202813f8c1a229a094c11d073a038c26c84ab07b2042425783eb164604a408e839d08ea0ed407184d90956182c08484af07d611e4591803f01861fec450883b01ea0b940d18271067a0bd421f844b0bed04a61c1889d025210c426c860d0fce208c37a87a1039a26e444d4109823a136412c88fd16461fac0848031007d04f613f8b0882730c6c590411d823a0964456411d89b2096447e88c704b2183406188e6822710b44604107958a030c0898805000a041c08e831d115d04764648139023a041c00241398226201208ec0c31589044e562897905b904460618004820f01ec2d8858b07da0f5207ec0f10369039e0ed821a81ab100c4a540c994f62392043cb1702f22b22004c03f0e821a340f180090eba0d44042808b010e1cec0d4874d064a03243af8227120e0acc09c8286819300243ae80290eca021c39d874d035212d430085bf009206ac306874e810f00243ae868d06a200e439686010392068c3a68477019201240ad80d5010e1c9206ac15b027d0326042808b00121d74192803f0e821a340f1835100721cb43af8227120e0bfc14385650ada2dac2818193072a1d5a043c93b0ec5021601f874100721cb4014876500121d740428580807f00a43b280090eba2c942c0403980521d9459180290eca15ac3a080390e9e18044a58a1b07fe06ea01cc0090eba1a340f182030d6614ea014c0290e9e00242ce875c805300243ae860100521d0400782db0e9a001c3af81cf01de179c00a83a7045e088417b8273071e0a043ab4029801220642e185bb0a122f9434640098186021c3a0868d0e5a078c01f87650902001c01c875f0eae0f84392874d00120804334853f06ce16cc3a7849f07d609a4014403f810e1a340618039007e1d5c39d834d147e1d3c5c78095035228ea00bc487002d00de4fe8036817f11fc16a40af869615c2056c95d07cd029622284e0812f11bc1dc408f87f2251201fc0390eae1a3404c834d147e2e3c3a74039807e1cec01c808f0ec900e60618741010e1cb400380050ebe0e9401c403f8d1a1d34061874106aa021c39681e3011e1d9400380050ebe073c0788725001219a41ad803e811f1a343a6835308ee030c3a083550966078c26b88ff134e12ac58b842b0782038c24783eb06821d7c2888760810f021c150876500f616c42b3825f0e9e1a34316874c810f1a343ab80c30e82021c103873a810f0a843b2807b035a1d5c300856b09da1e3c068874f0cd62f1a042cbe711fa132c51f875d010a08f4346408588061d8402b835b06be1d5c176819104e6172414388950ec501fe28a85d3076e2f4203dc10316ad00a61f5810307da0fc401483fa80131cb43008143078e0014004843103da0e9403d83eb05ee0f745a4822301160fc45a1832900f216c44c783ba80131cb40a183c703c20014004860102860f1c0f083eb000a001c0f683a505ee0f745a4822301160fc4194807912060eea004c481093e16bc565826500120d2c1dd407b82860f1c3968481093e16ec284892680f3279c25881250cca0e0427240738ab20df2038c1090061016e1ff8bd480af10145f34053888218442eb8abe80a30e9c1e4404790e2271a01dc17b0ab500de2a3816a806b12141b084770b9d00c607a8002805f0d4c0524023820e05d200fc9d50226295200ec1090005006e0f38216802f07840c48660801b2da44744003945628c40068a290486000c00b8a2f05b22814183887507220c3a00bc00d14520ab400b89b2801b28c40018a2b003628bc14d89fb003a28b44d9800d06060e44519401d80360a34517401b945628c4124801d0ac213cc00d8a2d052a0dec4fd401d945628c412482ad00060e0c4d9807b0599006e51882491236) (ReplayFast.packedGroup 6 0x170a08dca8f12f5045e18d808a81ef06dc03888f681e72fec2cf40cb8e0604cc21b818f033e032a06fc2eb126613442e980950aee107414f40d5887e076a067c8e10b3a230204ec00f002a01d4116809c810703dc135808a809b004c0264037826a00da03cc357003501ce3f286ad0c821db2026c393019e0f84056847b093e16c42b3800f033201e40268a5307461d32026c49b019e0f840d680ad039e049400784b101de022c1e1840d01060a9400a828300e6013406f407989360f840d681cf01160ca4079807901a9037e00d819906ee294406f8a8481e70e94102840d0646006a06ac9630035033e00380b3801e126c1fd809b83ce11ec35a816d0fa9025e53981171395016e20284330789006e067803f00b6006c067870b01aa026c04b8475124a02cc079873d0e461d4421883ca81e702cc38580d5019e006c04d892500b6025c42c889d03761eb204bc0970fd9026e02d88d30e1602cc08d80f310aa026c0ad878281e7046c06a870b016603cc3b787ef0bc6056a079c11b0e1602cc079835304b6141444c40f3823602cc0dd80f30f51046e042801a81e7035405987ad0fe6141442c40d58166033c00d805b033205d44ac80d5092615ac50d83a901e502ce067801b0122049c06781a70ad603ac059889b1672135c467860d178e22da059c0cf0122006a04bc3cd04b2100c0b5885317ca0c2c11e853b11660d6c5658b3b057100c626d80b2803700c446e808b00b6006c44d8325010e233a00dc89b0e16022c00d800f10b20d4c1138be50a7a159c17f401b80b6006c38282c5001e214c00987ed01162d445f2835b0a7a159c09c82fb11660b8c551405b8062237408d8013012e016c093c00911ae01c43f9411b92d2025a067c03111b9025e01888dd012e006c202805713c22ab41348b75113a226c45b88d911ae0c7c23b8485024d025e00482a9001e216444d87ad002611dc00d88e3170a2dd429e86630fe613fc00b843f089606f409081cb106a01960d580148063050c00d82a900622dd408d4031812e002415481430062006c41a8065000e1fcc46984eb019d019641a87ad086a01ec20d85bb08621424469890d039e03bc1d28aad00ca216204bc1430036022c0078096828705a40e0807b0b7614240188835159e050a0e0c16900360aa420d416987c2001c46941498206262a0a1c0db10b100c601883b5089a00c400d88d9055208a2018c8d3006206b41f68b570b5e2b2c46c8b77019f2ab446b40318062004c00780cf03ce1fb2067c00f0116006c1f08097801221641dd83fd130a0802018c44d039e14ac0bc85ea803700c400d88d28063033c46e870b03c6079401881c90036001c585844d05a6025c42b40fd8122004a067c70b007e078c42c40318cb600c40ef87351022033c41b8b2302d209641c387c6819f00c40ef8735003620bc31180fd019e12f423d800707f215ac071809701d62b6c2e3883312520e6c41884370292043c0c5403181fa196c00d84bf097a17bc34386d10e0a00c4386800707f201ec0d3856b0b62038c075858b0b8e25fc3838709054e1be45c886ea80631a1c591816904b21ac407a8706803700c432d80fd07c203c40a181df0da2006c38641439022006c41b40fd819e1a6c0ef8778819f07740f286c280631c2c07e81c103ca078c3d58783019e10cc007876f03c21ebc0e788870062050c2f684010f32088c31e87a4806300c439141e183ca078c3c1849b04b207a40a141c1838203f60d480fc838307040f081430e1607a60f281e30f5e1c8c3c18b2302d203d43b741e183c207940f187af04b21e0a0f0c69b0e1a078412c86d0838310440d481cf07c203bc1dc41438f520794383409780f616c42c5841107da038c4bf8097105e1c140f182d310a5025e0d3807b0b5e2b2c20883e101de1de425a8b77012e222c0a14141885604bc06dc56b01e207044a981a7028211ac232845f0cb2036a0a0c56b01d6005410781c101e207a41e6824705a6050416d80c303de0c7c1bb89751486052415b8a7883df2c8c170810305b6030c18f894683d315ac075801501e204143c98b230856069c5f6840712ee029c33f8377063e2a2a0e0c42b038201042b580eb002a07bc0a880128383010456680f901fe07020d5c3b3026e06c40d585c1161d079e0db800710be06dc0f481e316a206dc0f381e917ca120429d894f0a7e16cc56181b7000e0d6c1f5849b17da0ae440241e9800e1c620f3c1b7000e12040b6871883b70eac1e8891c83a3192c19c41c7888223c20dfc1330352076404a8b3c837711d421888e2835b003c0098004835706c41f2404d865201320aec15d0efd05fe0578ab5112105c61ac821d05b21542062c00d064e21da059c0b301890576217884281bf0d9c1cf404d86562282024c2c90af100ee25881a701de0efc5fe867e8027022c0f481a7001e05c42498497002600ec04981bf036a0134130829b09ca037c0ae806903e500ee0b884970926069c0da804d14ca040c0d588f6802705c424b81a7002600ec1b781c0807705c42498497161601340a181bf007607c416182608027004c0244171834e003c55081c5012605fc25a8171161505fe55081a7038a05fc0078bb2809314ac024823483570fd4004415d801e10f40ae40d9943e03620d0c5f71285066e1778aa28327141c0e54189835e)))) (q (q (ReplayFast.packedGroup 6 0x14052843507560434010849504f2111c02e82d90c720d64018804480bb010c0304053808600140d4805d00e6014c5fd81d880a70eac08680a500a601bc003849b086a12c405381a9012a01d40ea81d10b8616c42bb8065050a06ac0554075875612c40d4849508e20bb405040738086001402e81eb01e5019600d889d0f0e0cdc0b2828a80bb0034021800700ab079c40040538756043402c8069026a09b2010c00d000a0eac02e802117ba111c09981b3038500860218007001a014c24a8021000a12c404683ab11c2229c569832701ae04244ca405380420014258808d0086001c24d81d10b8616bc5658b290086001c00280210962023451e40218042003402180458036001c0f382c50f921ad415a8b1f06b60c3c3f44021800a0174010400d834e01340028435001a0eac24b84b108e2011402f810f13ce0bca022c043000e003403d85af159600141d5804512aa10fc51e897c808b22740028045001a0eac24b84b108e20b8c03d85b10aee010c003801b17121e1c19a8273089a05f2022c005008a017421b806500990116002800d008601741d58497096211c4171807b0b5e2b2c2d88577000e04c4365889d00361e1c19a8273099a10fc4be400d800a0eac2588913021a202c00284b10756187c021849708e20b8c022847b0206014c44e800d05ea282a029c00509620eac0218007086a029c0f686930c3e006c03d85bb0a12080405c4045800a10d41d5801b030201ea006c043000e1c3a002c00500860152002c005013622741f6800d008a027440e826304de1eea022c00d000a026c02a802907c20fb45ab85b70b5e137c29680450f7a014c58d8770808b0fb4022884309d6201a022cb570b6e137c44e842f008a098a029c6110ecd011630887cc801b01541f08045000a026c02a83ed00522d5c2d8800d0f6202b41f6875500a601cc473400d913a11cc1ef800d12ae01ce25a804d039e1714119801b065a03ea022c005013622741f6802908e622845ab85b10b6e137c04e8073032e21dc1ef80450742114a002c005009a01545568105039e03bc1f0809b00f616c42b3889d08e61bb41ef80c510ee258c03a801a800b015421c8055013602f41a383e1000a01ec2d8847306ae006c060851907bd030600685c510ed02f602a83e1000a01ec2dd85090b62126c04d8473113a137431482d707be0c24567815c813b0f8402a409b80aa25e40264055800e015405e809b013a030c34940bd81360fb405e8265000e0d4c38c409d800e1c6444e800707da09940f287b881372d9402ac055000e23c202ac09b013a01341f68b570dc6001416c85b1000e1fdc215867300aa006c4f7880a80ab001c27680551181027604d83ed16ae16c421e817102220c442bb800700360b1406082db0139030600d836703f2059204ec00708e61bf4414811317c1026e04d809d07da126c05e85c50036212c003871906a22d5c2d8847301b62f4c41e8753019d02f600388a6813b001c04e801b01771714453409d800a001c1f68b570b6213fc239871910020d4404e883d03be03845e9409d8ce606a436a809c8137001c4704043955a0132008c99f0035002e21e82350539001e021800b000e01ec2d8858b020615ac071897f0022202c12785f30c9218940a085848023001c081807b0b62162c005856b01c625fc0758043009a10f424d8011045a02ec05e87b705b2026a05ec1070b62159c00d8963081502ee33c8768813726e404e84dc8087013400580070086013e21e80410ad6202c225804f02a201ac4d840659016017e16c83590506247a021c4b1001610f400381a70082125c1d584710262005408782248017002c003861302061a943d0835305b62e443d340398322006a005c00b0186010c01c800a80870194003807b0b76142456780bb0706017c04d83b504ae010a032c0650efd02ee05d8039809a001c03d85b10b16040c0608039017a1a5434289c9082e083436c4039800e01ec2dd85090b6201940638101170a17d41a9873100f616ec284890d0071040600380c1018e01ec2dd850900ca04041a987750e420e8c5c1410180f616c404d83b508e60f7c5b281f700f5031e42683530f16040c04d81468183006c003809b076a02e405ec0070136052205dc00b0f6902e612b80bb1099019605c8007076a14ac2b58b9700c902e6003807b0b7614242d8858b020602e42b580e3109a25fc3cf8b850e9502ee1a5841a817314ac1da80070ad6038c5cb8015000e040c03d85b10b1625fc1da809b03562d945f7871c81370ed4003810300f616c42c5856b05ae038c5cb852b12fe00540d5849c80ab015403080c30dee22d404980b880c3015424c80610ea6228c19080c680c3015405e86750176026c02a81010932046c0308128817b01542c98bb30ded026e45a805580aa02f406080c3000e079c30c800501361ca41f583f303fa1ffa02ac007027201540b1801c80ab001c09c8667024a049c05d849512f6015418786770f1206d40d080328273049409381390176001c0a1864502b6125433b831302360c3c4a183f70f11056e3a4801d01ea22920a1c481064e2c741ad814306be006a0a1c49b05da2af42e483ed124504e624d800702e61f843fa872908f62c741ad835f00360bb455e87ff07e6248a093c00703ce1f52092c00703fe079c0b986b502be) (ReplayFast.packedGroup 6 0x13400281a9096a00dc5ca83ad00ea00341168053097201b405f822080030034029889d006e11dc000842109c6004437f8074802300dc23b800d113a00040298345002e00b401c804d152a01ec00b802d1616038c01c804d087a003444e803708ee00041a184c70016003c44380f1002202bc018897f07d6061c5f64017801a014c44e803708ee01ec000804f00c2108c1ef83450a0e174c2ba802500f200d403a801b012a2dcc00b401b80f6019400d835b165e005e16d804c801b030c005c001008a00dc0388477001601dc073804e80170004022803700c201c40f184770012029c57140018002003c006803d006e0004057842d006210ac0388077009e01840048013081e013400b8095013203cc1ad8043018a03cc258835901820e340054017897a0b7c0b080d50159000600b800d015e00dc01e8001009a00e40278021005201d201cc2d300ed00a6006803d0392036c027805307d201c2010c00d015e10b4018803d00f6017c405400180ea1214172807b085a00c425884bb085612f40108079018a00a42cd82d900ee2c14027804b034600042c7818f015a04840c9833e8003068c25b842b097a10fc55f81610ba602542d280cf073602f400082388053031403c807500a601fc0278077019617a4214846b009200e2010c4b10042014c03f804f00ee037c21f80ca80430d642cd8077009e24140304017801a02bc2168031096210ac25e801700f600f4026801100420d642cd807700e2013c06680608043003401e8037015e10b40188053037e013c0e68060802301e403280c500220904063806f09ba0254010812d00a2063c236843f005205840274021802201bc03980790c3a031400882a3013d005e00680af085a00c4095807b101600f2006c00d0856008400b803b00ba01e403284cf09ba01bc2be801a807701c40308017040e013a00bc077002d0086030807b001a047c0078233155a10ac016809b009e00842f883150aaa014c01d81cd009900861d284b1018a0044298817d034a0374046400d801a00c4217802100f6047a006c4bb0856003401b807505ca01641ac8055013a0d9c040843f143a174c2bb833504e61522040c00d006e01d402a8367090a0e9425d842b031609cc040817e813b003401b807500aa12ec1118233022e25242b28575013a09cc578409d897601d411180370466045c4a485651596003402a85cb087e287202ac4bb0856031405280550b96045c1118485087e25242ee856480b301d401b800d0856014c04e80c50b9610fc02a822300b1015606280790a8a0152052c0c5037102765238053006e01d425d835d0ad100365fe842b013a03c40068014813b0e941b180ed07a5022e04e80d70116273a04ec0f513a5023603289ac80ef05bc03b408189ce23ea03bc081011a0114057847500e229b4030405580f2031414e402d81f6005c0828009000a013200bc0fb015a06a42958045096a029404e8199005a0024010807100ee02bc1d28433002e18bc07f83710cfd005e0388021009a005c21f8054805b02b4018809b005a11244b3893c81f706a425a8101135a019407b80fb035210cc09b81188203040425a81a9172a125429580fb08e20ebc00a40fb80ca03ec5854101896a06a424a83ab08e201945fd80f7835203da07dc1a90a3a03ec09d87da81f706c406980d106f21f6a07bc3790fb60762060c06d0182031a04fc073013e0c5a07ac0e5150103ce03c80c5019d022e125808a81cb093404540e184a2022a06bc2530115028e19780a2803708ec00d40cf83ae006a063c1d300350316142801a81830a2400d40bf8502006a05ec36d0035027e1b9801a80e70dd400d406f86d6006a036c2f100350196176801a80bb12cc00d405986320172014c0590051017e21a805e80b70e9402d4035869e00d202ec34f04f9015608680e480a301b41994045806e0d4c0304043801e022c021805100e608f40324043864a010c022805503c62cdc1c44045864a227424385d880870c9444e8043008a01bc59785170ba601742b380bd013e089c05740bd864a227417c84550bb102ee35a868901ea1c5a05cc261011502ce1f783da800b001407b40af800a23ca056c00511ed02ae0028184814f00140aa40a5800a053201ec005007902860028122813b00141e3402d800a00b204dc00516e1023600282e080f700143404075800a232a039c00510b901c6002886480df00143474065800a1c52030c0050e3d017600286a680ab00143ec4053800a23b2028c0050ff9013e0028844809b00144044045800a1b72021c0050d7100de00288b08063001447c4021800a1efa006c43904620142003c1c711dd00160268021001a00140278005086a01342588031014e25e40cc802102060034003849b080e07b45294031800a00840068031040a0a141ab846b06620642018c01b000a001c01883a5006d00c600d8005086a010402680210962001c0188273037200de05d88e08063006c03d85b10aee001c01888a111c202bc0e7862f063d00c608180070b8a02fc453814b112100860268005004208cc0bc83ce805301b401b4021801a001c4778007100200340388028801b010c00380050936008400681d10b8616c42bb8031107e1332018c89d04e60a1400d878705310036021800d000e030c02a402180a6010c003800d0166)) (q (ReplayFast.packedGroup 5 0x3c0048013069215ac071801501660bf200ac13f1181003e000800300262f9c20188b48017000407e80038002000c0058019003e006c0488093035e07ec0fa8b2b089e02d458581a906f2034c00a819b118e00a4010800117f6150c02d4003801e006400188c7003a008e5308319115900760078019000e239a001c01d003e003c085800300022c940ce8046803b0214005400f80020244005c01f01b2002c4e3800f003e000c00480470ac6007200cc0190016007c1e6810b0006299c4e383cd14b603941618a5e8033000400f83cd0216000c0118b2500322cac4848a66803300040118b25003e066c00c809303f607d405a8b0b01a6005200cc3cd0046006400f810b14ce000a00cc00111fa132402b8b2509220c0400f810b0006009c0bb844f08920b0c03581af058e297c5308a5d14c6292c581830d04720e1403e816700ca2fec00c80a31429008e00083cd003e009401f8023089e06bc16482448047008c0124029941e2a341828a888047000401f801f079a042c001800714ce06240114025879a0094000801f000e00fc22788bb058606bc1648a6301522982012c01f079a042c0018a67000200fc05881fa8047000c0318671060a2822010c007019218340cb400b801e002c0fa401f800e006c2c9401d94be039452d401b807e0002008cb230001003600083490025001e0618011000e002c0fa801a800f000400380c300220034564848f142611740428003008e055c0ac40078002030c58b840500220034564848f1426118c1f5847908be117451f84d702f607d40d78183003a133c215815314760b641cc835b016e06340018021003e019c0cb80070e3a0d4c011802b0b99008e111808280430004008800d01862b242478a130706135c51f8b1708ba11e423181af030607d400e84cf080a054c07b8a3b012a0b641cc80b708be0634001835b08560fac07180e90042275453e814f150500861bf84d50ba6162c1de80bb0e7e00bc3a4401d8002004406181f51592118c1cb401b938e29840708a5a802f02ac531401185420002006c1450001002e004800100260034247801d1616002c007808f012e045404580890045003600084ad001700040d4852b096a003c00981b5001a03c407785eb07860f0400885930412005c26784a5043e151400540178002132c255813d0329004600081a9096a003c009839711fd003600680870001003600081a9036a003c009852b096a164c3d180d1166226dc00a800d0956047410f84cb0b0d00360d4846108be2bca005c0b90786020a002c0691659000600080a100c2077c027824f00020284005800f00c2077c02780090072) (q (ReplayFast.packedGroup 2 0x2c004800f000600440d38493000e2ce426484c3001a03ac0978219002a2b4449c8a6114b629640028016801b002c00680330029002e2b580028013002400780150016231c5688022802b000400181a709260712004c0010006069c24983cd16721324004804101f203fc0e2400d801a000a004c0010006) (ReplayFast.packedGroup 0 0x2000c00980910002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19823 : (runProg 6 (evenMask 217) (s19823,get4 s19823 0) p19823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h80 h84 h90 h94 h99 h102 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u75 := (R u80 (R u76 (R u74 Z573 74) 76) 80)
  have u68 := (R u80 (R u76 (R u74 Z583 74) 76) 80)
  have u92 := (R u80 (R u76 (R u74 Z584 74) 76) 80)
  have u108 := (R u80 (R u76 (R u74 Z585 74) 76) 80)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19823 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5496 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z6992 u28 28) u31 31) u92 92),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,Z2695,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z363 71),Z5691,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u102 Z1902 102),(R (R Z7761 u28 28) u92 92),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z3022 57),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨Z958,(R Z6008 u68 68),Z958,Z958⟩,Z2189,Z3382,(R (R (R Z5026 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z1174 71),(R Z6584 u31 31),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2453 u127 127),Z3759,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5547 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1706 u99 99),(R (R (R Z7522 u28 28) u31 31) u92 92),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2766,Z4376⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R (R Z5771 u56 56) u106 106) u120 120),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨(R u102 Z1973 102),(R (R Z7823 u99 99) u108 108),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R (R Z3094 u28 28) u64 64),(R Z4932 u78 78)⟩,⟨⟨Z1023,(R Z6216 u75 75),Z1023,Z1023⟩,Z2248,Z3512,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨Z1235,(R (R (R Z6757 u68 68) u75 75) u99 99),Z1235,Z1235⟩,(R u57 Z2518 57),Z3830,(R (R (R Z5274 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5578 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1819,(R (R (R Z7648 u28 28) u92 92) u108 108),Z1819,Z1819⟩,(R u63 Z2836 63),(R Z4560 u106 106)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5804 u56 56) u120 120),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,(R u71 Z2012 71),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4970 u78 78)⟩,⟨⟨Z1075,Z6432,Z1075,Z1075⟩,Z2345,Z3618,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z1388 u75 75) u92 92),(R Z6827 u68 68),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2599,Z3873,Z5418⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5644 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1835,(R (R (R (R Z7737 u28 28) u31 31) u92 92) u108 108),Z1835,Z1835⟩,(R u121 Z2956 121),Z4636⟩,⟨⟨Z859,(R (R Z5840 u56 56) u120 120),Z859,Z859⟩,(R Z2081 u120 120),Z3318,(R Z4993 u78 78)⟩,⟨⟨(R Z1128 u94 94),Z6512,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u63 Z2407 63),Z3691,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨(R u62 Z1515 62),(R (R Z6859 u68 68) u108 108),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2660 u99 99),(R Z4066 u78 78),(R Z5467 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5506 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z1642 80),(R (R (R (R Z7250 u28 28) u75 75) u92 92) u99 99),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R Z2715 u84 84) u120 120),Z4220⟩,⟨⟨(R u71 Z370 71),(R (R Z5705 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1914,(R (R (R Z7765 u28 28) u92 92) u108 108),Z1914,Z1914⟩,(R u57 Z3032 57),(R (R Z4915 u78 78) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z6024 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2207,Z3388,(R Z5032 u78 78)⟩,⟨⟨Z1193,(R Z6632 u99 99),Z1193,Z1193⟩,(R (R Z2477 u16 16) u64 64),Z3775,Z5243⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5553,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1732,(R (R Z7589 u28 28) u92 92),Z1732,Z1732⟩,Z2771,(R (R Z4412 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z5777 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1977,(R (R Z7828 u99 99) u108 108),Z1977,Z1977⟩,(R (R Z3119 u92 92) u122 122),(R Z4952 u78 78)⟩,⟨⟨Z1046,Z6352,Z1046,Z1046⟩,Z2256,Z3545,(R Z5096 u84 84)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z6767 u68 68),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u121 Z2542 121),Z3839,Z5287⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5609 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1823,(R Z7683 u108 108),Z1823,Z1823⟩,(R (R Z2872 u120 120) u127 127),(R Z4576 u106 106)⟩,⟨⟨Z811,(R (R Z5811 u56 56) u120 120),Z811,Z811⟩,(R u71 Z2023 71),(R u126 Z3201 126),(R (R (R Z4976 u56 56) u78 78) u120 120)⟩,⟨⟨Z1082,(R (R Z6456 u28 28) u92 92),Z1082,Z1082⟩,(R u62 Z2351 62),Z3642,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨Z1447,(R (R (R Z6840 u28 28) u68 68) u92 92),Z1447,Z1447⟩,(R Z2611 u122 122),Z3877,Z5425⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5665 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R Z7741 u28 28) u92 92) u99 99),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u121 Z2960 121),Z4660⟩,⟨⟨(R Z885 u26 26),(R (R Z5847 u56 56) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u57 Z2093 57),Z3337,(R (R Z5012 u78 78) u106 106)⟩,⟨⟨(R u7 Z1139 7),Z6532,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2423,Z3710,Z5209⟩,⟨⟨Z1581,(R (R Z6866 u68 68) u99 99),Z1581,Z1581⟩,(R Z2665 u99 99),(R (R Z4084 u78 78) u106 106),Z5475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5513,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z1663 1),(R (R Z7322 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2719,Z4240⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5758 u56 56) u106 106) u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u102 Z1953 102),(R Z7798 u99 99),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u121 Z3047 121),(R Z4922 u78 78)⟩,⟨⟨Z973,(R Z6068 u31 31),Z973,Z973⟩,(R (R Z2238 u75 75) u108 108),Z3430,(R Z5038 u78 78)⟩,⟨⟨(R Z1207 u56 56),Z6656,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u80 Z2489 80),Z3782,Z5249⟩⟩,⟨⟨⟨Z164,Z5561,Z164,Z164⟩,⟨(R u102 Z1744 102),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u62 Z2790 62),Z4484⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5786 u56 56) u106 106) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u7 Z1987 7),(R Z7851 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4958 u78 78)⟩,⟨⟨Z1056,Z6404,Z1056,Z1056⟩,Z2308,Z3579,(R (R Z5105 u84 84) u106 106)⟩,⟨⟨(R u121 Z1279 121),(R Z6806 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2550 121),Z3859,Z5292⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5625,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1827,(R (R (R Z7693 u28 28) u92 92) u108 108),Z1827,Z1827⟩,(R Z2877 u127 127),Z4592⟩,⟨⟨(R u65 Z843 65),Z5823,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2054 u38 38) u56 56),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4983 u78 78)⟩,⟨⟨Z1108,Z6472,Z1108,Z1108⟩,(R u62 Z2364 62),Z3649,(R Z5165 u84 84)⟩,⟨⟨Z1487,(R (R (R (R Z6844 u28 28) u68 68) u92 92) u108 108),Z1487,Z1487⟩,Z2620,Z3881,(R Z5433 u106 106)⟩⟩,⟨⟨⟨Z334,(R Z5670 u106 106),Z334,Z334⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R Z7751 u28 28) u92 92) u99 99),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R (R u121 Z2964 121) u122 122),Z4680⟩,⟨⟨(R u90 Z908 90),(R (R Z5857 u56 56) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u121 Z2126 121),Z3352,(R (R Z5016 u78 78) u106 106)⟩,⟨⟨(R u71 Z1158 71),(R (R Z6552 u28 28) u92 92),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2434,Z3722,(R (R Z5219 u56 56) u120 120)⟩,⟨⟨Z1590,(R Z6876 u68 68),Z1590,Z1590⟩,Z2674,(R Z4100 u78 78),Z5484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5542 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1694 65),(R (R Z7491 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2735,Z4348⟩,⟨⟨Z609,(R Z5763 u106 106),Z609,Z609⟩,⟨(R u102 Z1962 102),(R Z7808 u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z3060 121),(R Z4928 u78 78)⟩,⟨⟨Z982,(R Z6192 u75 75),Z982,Z982⟩,Z2243,Z3498,(R (R (R Z5044 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z1230 u84 84) u120 120),Z6680,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2501 u108 108),Z3803,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5566,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1788,(R (R Z7633 u28 28) u92 92),Z1788,Z1788⟩,(R u126 (R u102 Z2815 102) 126),Z4506⟩,⟨⟨(R u71 Z751 71),Z5796,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1995 7),(R u62 Z3190 62),(R Z4964 u78 78)⟩,⟨⟨Z1070,(R Z6416 u31 31),Z1070,Z1070⟩,Z2334,Z3613,(R Z5111 u84 84)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R Z6817 u68 68),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2581,Z3863,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5629 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1831,(R (R (R Z7733 u28 28) u31 31) u92 92),Z1831,Z1831⟩,(R u57 Z2947 57),(R (R Z4610 u56 56) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z5832 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u102 Z2067 102),(R u126 Z3303 126),(R Z4987 u78 78)⟩,⟨⟨(R Z1123 u94 94),(R (R Z6496 u28 28) u92 92),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 (R u102 Z2388 102) 126),Z3665,(R Z5172 u84 84)⟩,⟨⟨(R Z1498 u94 94),(R (R Z6853 u31 31) u68 68),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2637,Z3885,Z5441⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5681,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1897,(R (R Z7756 u28 28) u92 92),Z1897,Z1897⟩,Z3018,(R (R Z4698 u56 56) u120 120)⟩,⟨⟨Z938,(R (R Z5869 u56 56) u120 120),Z938,Z938⟩,Z2157,Z3372,(R Z5021 u78 78)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6568 u28 28) u92 92),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2449,Z3739,Z5227⟩,⟨⟨(R Z1603 u127 127),(R Z6950 u31 31),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2681,(R Z4124 u84 84),Z5490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5499,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z7029,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,Z2700,(R Z4184 u84 84)⟩,⟨⟨(R u71 Z364 71),(R (R Z5695 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u102 Z1903 102),(R (R Z7762 u28 28) u92 92),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4906 u78 78) u84 84)⟩,⟨⟨Z961,(R Z6012 u68 68),Z961,Z961⟩,Z2194,Z3384,(R Z5029 u78 78)⟩,⟨⟨(R u71 Z1175 71),(R Z6592 u31 31),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2454,Z3760,Z5239⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5548 u56 56) u106 106) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1712,(R (R Z7568 u28 28) u92 92),Z1712,Z1712⟩,Z2767,Z4392⟩,⟨⟨(R Z651 u73 73),(R Z5772 u106 106),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u102 Z1974 102),(R Z7824 u99 99),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R (R Z3097 u28 28) u64 64),(R Z4933 u78 78)⟩,⟨⟨Z1032,(R Z6224 u75 75),Z1032,Z1032⟩,Z2250,Z3515,(R Z5065 u84 84)⟩,⟨⟨(R u57 Z1248 57),(R (R Z6758 u68 68) u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2535 121),Z3833,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5581 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1820,(R (R Z7649 u28 28) u92 92),Z1820,Z1820⟩,(R Z2848 u56 56),(R Z4562 u106 106)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5805,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,(R u71 Z2013 71),(R u126 Z3195 126),(R Z4971 u78 78)⟩,⟨⟨Z1076,(R Z6436 u108 108),Z1076,Z1076⟩,Z2346,Z3619,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z6829 u28 28) u68 68) u92 92),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2602,Z3874,Z5419⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5647 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1836,(R (R (R Z7738 u28 28) u31 31) u92 92),Z1836,Z1836⟩,(R u121 Z2957 121),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨Z864,Z5841,Z864,Z864⟩,Z2083,Z3321,(R Z4996 u78 78)⟩,⟨⟨Z1129,Z6516,Z1129,Z1129⟩,(R u63 Z2409 63),Z3696,(R (R (R Z5187 u56 56) u84 84) u120 120)⟩,⟨⟨(R u62 Z1516 62),(R Z6861 u68 68),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2662 u99 99),(R Z4074 u78 78),(R Z5468 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5509,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z1652 80),(R (R (R (R Z7253 u28 28) u75 75) u92 92) u108 108),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R Z2716 u84 84),Z4224⟩,⟨⟨(R u1 Z398 1),(R Z5754 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1923,(R (R Z7766 u28 28) u92 92),Z1923,Z1923⟩,(R u57 Z3033 57),(R (R Z4917 u78 78) u84 84)⟩,⟨⟨(R Z968 u84 84),Z6056,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2210,Z3422,(R (R (R Z5033 u56 56) u78 78) u120 120)⟩,⟨⟨Z1203,(R Z6636 u99 99),Z1203,Z1203⟩,(R (R Z2478 u16 16) u64 64),Z3776,(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5556 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1735 u38 38),(R (R (R Z7590 u28 28) u92 92) u99 99),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2772,(R (R Z4458 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),(R Z5779 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1981 7),(R Z7838 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z4953 u78 78)⟩,⟨⟨Z1051,Z6360,Z1051,Z1051⟩,Z2259,Z3550,(R Z5098 u84 84)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z6770 u31 31) u68 68),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u121 Z2544 121),Z3841,Z5288⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5610 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1824,(R (R (R Z7688 u28 28) u31 31) u92 92),Z1824,Z1824⟩,(R (R Z2873 u120 120) u127 127),(R (R (R Z4578 u56 56) u106 106) u120 120)⟩,⟨⟨(R u1 Z817 1),(R (R Z5814 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2030,(R u126 Z3202 126),(R Z4979 u78 78)⟩,⟨⟨Z1088,(R Z6460 u31 31),Z1088,Z1088⟩,(R u62 Z2354 62),Z3644,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨(R (R Z1469 u31 31) u61 61),(R (R (R (R Z6841 u28 28) u68 68) u92 92) u99 99),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R Z2612 u122 122),Z3878,Z5427⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5666 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z7744 u28 28) u92 92) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,(R u121 Z2961 121),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R u90 Z895 90),Z5848,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u57 Z2095 57),Z3339,(R (R Z5013 u78 78) u106 106)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z6536 u28 28) u31 31) u92 92),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2428,Z3713,Z5210⟩,⟨⟨Z1582,(R (R Z6867 u68 68) u99 99),Z1582,Z1582⟩,Z2666,(R Z4086 u78 78),(R (R Z5478 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5518 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z1666 1),(R (R Z7333 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2723,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z519,(R Z5759 u106 106),Z519,Z519⟩,⟨(R u102 Z1954 102),(R (R Z7799 u99 99) u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z3048 121),(R Z4923 u78 78)⟩,⟨⟨Z976,Z6080,Z976,Z976⟩,(R (R (R Z2239 u75 75) u99 99) u108 108),Z3456,(R (R (R Z5039 u56 56) u78 78) u120 120)⟩,⟨⟨Z1210,(R Z6660 u108 108),Z1210,Z1210⟩,(R u80 Z2490 80),Z3783,Z5251⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5562,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u102 Z1750 102),(R (R Z7594 u28 28) u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u126 Z2803 126),Z4488⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5790,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u7 Z1990 7),(R u126 (R u121 Z3156 121) 126),(R Z4959 u78 78)⟩,⟨⟨Z1058,Z6408,Z1058,Z1058⟩,Z2310,Z3589,(R Z5106 u84 84)⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),(R (R (R Z6808 u28 28) u68 68) u92 92),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,(R u121 Z2551 121),Z3860,Z5294⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5626,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1828,(R (R Z7695 u28 28) u92 92),Z1828,Z1828⟩,(R u57 Z2939 57),Z4594⟩,⟨⟨(R u65 Z845 65),(R (R Z5825 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2055 u56 56),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4984 u78 78)⟩,⟨⟨Z1109,Z6476,Z1109,Z1109⟩,(R u62 Z2367 62),Z3651,(R Z5167 u84 84)⟩,⟨⟨(R Z1495 u94 94),(R (R (R Z6846 u28 28) u68 68) u92 92),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2623,Z3882,Z5435⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5673,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1871,(R (R (R Z7752 u28 28) u92 92) u99 99),Z1871,Z1871⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5860 u56 56) u120 120),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,(R (R Z2131 u73 73) u106 106),Z3353,(R (R Z5017 u78 78) u106 106)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z6553 u28 28) u92 92) u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2438,Z3729,Z5222⟩,⟨⟨Z1591,(R (R Z6878 u68 68) u108 108),Z1591,Z1591⟩,Z2675,(R Z4108 u78 78),(R (R Z5485 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5543 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1695 65),(R Z7503 u31 31),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2740 u61 61),Z4356⟩,⟨⟨Z615,(R (R (R Z5765 u56 56) u106 106) u120 120),Z615,Z615⟩,⟨(R u102 Z1963 102),Z7810,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3071,(R Z4929 u78 78)⟩,⟨⟨Z989,(R (R (R Z6196 u28 28) u75 75) u92 92),Z989,Z989⟩,Z2244,Z3501,(R (R (R Z5048 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),(R Z6729 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2507,Z3823,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5569 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1790,(R Z7634 u31 31),Z1790,Z1790⟩,(R u126 Z2816 126),Z4508⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5799 u56 56) u120 120),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,(R u7 Z1996 7),(R u62 Z3191 62),(R Z4966 u78 78)⟩,⟨⟨Z1072,Z6420,Z1072,Z1072⟩,Z2336,Z3614,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z6819 u28 28) u68 68) u92 92),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2582,Z3864,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5635 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1832,(R (R (R (R Z7734 u28 28) u31 31) u92 92) u99 99),Z1832,Z1832⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4612 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),Z5833,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u102 Z2069 102),(R u126 Z3306 126),(R (R (R Z4988 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z1124 u94 94),(R Z6500 u31 31),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2401,Z3668,(R Z5174 u84 84)⟩,⟨⟨(R u62 Z1504 62),(R (R Z6855 u31 31) u68 68),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2640,Z3886,Z5445⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5684 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u102 Z1898 102),(R (R Z7757 u28 28) u92 92),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z940,(R Z5984 u68 68),Z940,Z940⟩,(R Z2159 u10 10),Z3373,(R Z5022 u78 78)⟩,⟨⟨(R u71 Z1169 71),(R Z6572 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2450 u127 127),Z3750,Z5228⟩,⟨⟨(R Z1604 u127 127),(R (R Z6961 u28 28) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2682,(R Z4137 u84 84),(R (R Z5491 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5500 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z7217 u28 28) u75 75) u92 92),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2706,Z4196⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5699 u56 56) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u102 Z1905 102),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4908 u78 78) u84 84)⟩,⟨⟨(R Z964 u84 84),(R (R Z6016 u68 68) u108 108),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2196,Z3385,(R Z5030 u78 78)⟩,⟨⟨Z1182,(R Z6596 u31 31),Z1182,Z1182⟩,Z2459,Z3762,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5551,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1720,(R (R Z7578 u28 28) u92 92),Z1720,Z1720⟩,Z2769,Z4408⟩,⟨⟨(R (R Z675 u10 10) u16 16),(R Z5774 u106 106),(R (R Z675 u10 10) u16 16),(R (R Z675 u10 10) u16 16)⟩,⟨(R u102 Z1975 102),(R Z7825 u99 99),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3102,(R (R (R Z4934 u56 56) u78 78) u120 120)⟩,⟨⟨Z1038,Z6248,Z1038,Z1038⟩,Z2253,Z3521,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨(R u57 Z1251 57),(R (R (R Z6760 u68 68) u75 75) u108 108),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2538 121),Z3835,Z5277⟩⟩,⟨⟨⟨Z247,(R (R Z5584 u56 56) u120 120),Z247,Z247⟩,⟨Z1821,(R (R Z7650 u28 28) u92 92),Z1821,Z1821⟩,Z2863,(R Z4568 u106 106)⟩,⟨⟨(R u80 Z804 80),Z5807,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u71 Z2018 71),(R u126 Z3197 126),(R Z4972 u78 78)⟩,⟨⟨Z1077,Z6440,Z1077,Z1077⟩,Z2347,Z3620,(R Z5136 u84 84)⟩,⟨⟨(R (R Z1391 u75 75) u92 92),(R Z6837 u68 68),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R Z2607 u122 122),Z3875,(R Z5421 u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5650 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1837,(R (R (R Z7739 u28 28) u31 31) u92 92),Z1837,Z1837⟩,(R u121 Z2958 121),Z4642⟩,⟨⟨Z868,Z5843,Z868,Z868⟩,(R u57 Z2086 57),Z3322,(R (R (R Z4999 u56 56) u78 78) u120 120)⟩,⟨⟨(R u7 Z1132 7),Z6524,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u63 Z2411 63),Z3707,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨⟨(R u62 Z1520 62),(R (R Z6864 u68 68) u99 99),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2663 u99 99),(R Z4076 u78 78),(R Z5469 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5511 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R (R Z7254 u28 28) u75 75) u92 92),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,(R (R Z2717 u84 84) u120 120),Z4228⟩,⟨⟨(R Z514 u12 12),(R Z5755 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u102 Z1951 102),(R (R Z7767 u28 28) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z3034 57),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120)⟩,⟨⟨Z969,Z6060,Z969,Z969⟩,(R (R Z2236 u99 99) u108 108),Z3425,(R Z5034 u78 78)⟩,⟨⟨(R Z1205 u56 56),(R Z6644 u99 99),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2482,Z3778,Z5245⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5559,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u102 Z1739 102),(R (R Z7591 u28 28) u92 92),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u62 Z2777 62),(R Z4474 u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1984 7),(R Z7843 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R Z4956 u78 78) u106 106)⟩,⟨⟨Z1053,(R Z6368 u31 31),Z1053,Z1053⟩,(R Z2267 u12 12),Z3572,(R (R (R Z5099 u56 56) u84 84) u120 120)⟩,⟨⟨(R u121 Z1274 121),(R Z6778 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2547 121),Z3854,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R (R (R Z5614 u56 56) u106 106) u120 120),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1825,(R (R (R Z7690 u28 28) u92 92) u99 99),Z1825,Z1825⟩,(R (R Z2875 u120 120) u127 127),(R (R (R Z4580 u56 56) u106 106) u120 120)⟩,⟨⟨(R u1 Z823 1),Z5817,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2052 u38 38),(R u126 Z3207 126),(R (R Z4981 u78 78) u106 106)⟩,⟨⟨Z1103,Z6464,Z1103,Z1103⟩,(R u62 Z2358 62),Z3645,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120)⟩,⟨⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z6842 u28 28) u68 68) u92 92),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2613,Z3879,(R (R Z5428 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5668 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z7749 u28 28) u92 92) u99 99),(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,(R u121 Z2962 121),(R (R Z4664 u56 56) u120 120)⟩,⟨⟨Z897,(R (R Z5850 u56 56) u120 120),Z897,Z897⟩,(R u121 Z2121 121),Z3341,(R (R Z5014 u78 78) u106 106)⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2431,Z3715,(R Z5212 u106 106)⟩,⟨⟨Z1584,(R Z6871 u68 68),Z1584,Z1584⟩,Z2668,(R Z4088 u78 78),Z5482⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z5524,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u1 Z1672 1),(R (R (R Z7353 u28 28) u31 31) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2725,Z4322⟩,⟨⟨Z599,(R Z5761 u106 106),Z599,Z599⟩,⟨(R u102 Z1957 102),(R Z7800 u99 99),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z3058 121),(R Z4924 u78 78)⟩,⟨⟨Z977,Z6084,Z977,Z977⟩,(R (R (R Z2240 u75 75) u99 99) u108 108),Z3458,(R Z5040 u78 78)⟩,⟨⟨Z1222,Z6664,Z1222,Z1222⟩,(R u80 Z2495 80),Z3784,(R (R Z5255 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5563 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z7595 u28 28) u92 92),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u126 (R u102 Z2806 102) 126),(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),Z5792,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1992 7),(R u126 (R u121 Z3157 121) 126),(R Z4960 u78 78)⟩,⟨⟨Z1064,(R (R Z6409 u28 28) u92 92),Z1064,Z1064⟩,(R Z2316 u61 61),Z3591,(R Z5107 u84 84)⟩,⟨⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R Z6809 u31 31) u68 68),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,Z2560,Z3861,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5627,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1829,(R (R Z7696 u28 28) u92 92),Z1829,Z1829⟩,(R u57 Z2940 57),Z4596⟩,⟨⟨(R u65 Z847 65),Z5828,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u102 Z2057 102),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4985 u78 78)⟩,⟨⟨Z1114,Z6484,Z1114,Z1114⟩,(R u126 Z2377 126),Z3661,(R Z5168 u84 84)⟩,⟨⟨(R Z1496 u94 94),(R (R (R Z6847 u28 28) u68 68) u92 92),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2632,Z3883,Z5437⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5677 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1893 u38 38),(R (R (R Z7753 u28 28) u92 92) u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u62 (R u57 Z2970 57) 62),Z4688⟩,⟨⟨Z926,(R (R Z5863 u56 56) u120 120),Z926,Z926⟩,Z2141,Z3355,(R (R (R (R Z5018 u56 56) u78 78) u106 106) u120 120)⟩,⟨⟨(R u71 Z1163 71),(R (R Z6560 u28 28) u92 92),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2440,Z3733,(R Z5225 u106 106)⟩,⟨⟨(R Z1601 u127 127),(R (R Z6879 u68 68) u108 108),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2676,(R (R (R Z4112 u56 56) u78 78) u120 120),Z5488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5544 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z1703 65),(R (R Z7512 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2744 u61 61),(R (R Z4358 u56 56) u120 120)⟩,⟨⟨Z641,(R Z5768 u106 106),Z641,Z641⟩,⟨(R u102 Z1971 102),(R Z7812 u108 108),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R Z3092 u64 64),(R Z4930 u78 78)⟩,⟨⟨(R Z992 u28 28),(R (R Z6200 u31 31) u75 75),(R Z992 u28 28),(R Z992 u28 28)⟩,Z2245,Z3505,(R (R (R Z5051 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z1233 u84 84) u120 120),(R (R Z6748 u68 68) u75 75),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u57 Z2509 57),Z3824,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5574 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1791,(R (R (R Z7643 u28 28) u31 31) u92 92),Z1791,Z1791⟩,(R u126 (R u102 Z2818 102) 126),(R Z4554 u106 106)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5800,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,(R u7 Z1997 7),(R u62 Z3192 62),(R Z4967 u78 78)⟩,⟨⟨Z1073,(R Z6424 u99 99),Z1073,Z1073⟩,Z2342,Z3615,(R Z5119 u84 84)⟩,⟨⟨(R Z1365 u28 28),(R (R Z6820 u31 31) u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2586,Z3866,(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5636,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1833,(R (R (R Z7735 u28 28) u31 31) u92 92),Z1833,Z1833⟩,(R u121 Z2954 121),Z4614⟩,⟨⟨(R u65 Z854 65),(R (R Z5835 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u102 Z2071 102),(R (R Z3315 u120 120) u127 127),(R Z4989 u78 78)⟩,⟨⟨(R Z1126 u94 94),Z6504,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2402,Z3689,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨(R u62 Z1509 62),(R (R Z6856 u68 68) u99 99),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2644,(R Z4056 u78 78),(R (R Z5451 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5689,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u102 Z1899 102),(R (R Z7758 u28 28) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z3020 57),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨Z943,(R (R (R Z5992 u28 28) u68 68) u92 92),Z943,Z943⟩,(R Z2161 u10 10),Z3375,(R Z5023 u78 78)⟩,⟨⟨(R u71 Z1171 71),(R (R Z6576 u31 31) u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2451 u127 127),Z3754,Z5231⟩,⟨⟨(R Z1605 u127 127),(R Z6973 u31 31),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2686,(R Z4154 u84 84),Z5492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5503 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z1640 80),(R (R (R (R Z7248 u28 28) u31 31) u75 75) u92 92),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R Z2714 u84 84) u120 120),(R Z4216 u106 106)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5702 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1909,(R (R (R Z7764 u28 28) u92 92) u108 108),Z1909,Z1909⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4913 u78 78) u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z6020 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2198,Z3386,(R Z5031 u78 78)⟩,⟨⟨Z1183,(R Z6600 u31 31),Z1183,Z1183⟩,(R Z2475 u64 64),Z3763,Z5242⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5552,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1726,(R (R (R Z7588 u28 28) u31 31) u92 92),Z1726,Z1726⟩,Z2770,(R (R Z4409 u56 56) u120 120)⟩,⟨⟨Z705,(R (R (R Z5776 u56 56) u106 106) u120 120),Z705,Z705⟩,⟨(R u102 Z1976 102),(R (R Z7827 u99 99) u108 108),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R Z3118 u108 108) u122 122),(R Z4935 u78 78)⟩,⟨⟨Z1044,(R (R Z6256 u28 28) u92 92),Z1044,Z1044⟩,Z2254,Z3525,(R Z5094 u84 84)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R Z6761 u68 68) u75 75),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u121 Z2541 121),Z3837,(R (R Z5282 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5595 u56 56) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1822,Z7680,Z1822,Z1822⟩,Z2864,(R Z4570 u106 106)⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R (R Z5808 u56 56) u120 120),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,(R u71 Z2019 71),(R u126 Z3198 126),(R Z4975 u78 78)⟩,⟨⟨Z1079,Z6452,Z1079,Z1079⟩,Z2348,Z3633,(R (R Z5150 u84 84) u106 106)⟩,⟨⟨(R (R Z1392 u75 75) u92 92),(R (R (R (R Z6839 u28 28) u31 31) u68 68) u92 92),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R Z2608 u122 122),Z3876,Z5423⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5663 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1838,(R (R (R Z7740 u28 28) u31 31) u92 92),Z1838,Z1838⟩,(R u121 Z2959 121),Z4652⟩,⟨⟨Z877,(R (R Z5844 u56 56) u120 120),Z877,Z877⟩,(R u57 Z2089 57),Z3326,(R Z5000 u78 78)⟩,⟨⟨(R u7 Z1135 7),Z6529,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 Z2413 63),Z3708,Z5208⟩,⟨⟨Z1580,(R (R (R Z6865 u68 68) u99 99) u108 108),Z1580,Z1580⟩,(R Z2664 u99 99),(R (R Z4082 u78 78) u106 106),(R (R (R Z5470 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5512,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1659,(R (R (R Z7256 u28 28) u75 75) u92 92),Z1659,Z1659⟩,(R (R Z2718 u84 84) u120 120),Z4236⟩,⟨⟨(R Z515 u12 12),(R Z5757 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u102 Z1952 102),(R (R Z7768 u28 28) u92 92),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u121 Z3046 121),(R (R Z4919 u78 78) u84 84)⟩,⟨⟨Z971,(R (R Z6064 u28 28) u92 92),Z971,Z971⟩,(R (R (R Z2237 u75 75) u99 99) u108 108),Z3427,(R Z5036 u78 78)⟩,⟨⟨(R Z1206 u56 56),(R Z6652 u99 99),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2488,Z3780,(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5560,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1741,(R (R Z7592 u28 28) u92 92),Z1741,Z1741⟩,(R u62 Z2781 62),Z4478⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5783 u56 56) u106 106) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u7 Z1986 7),(R Z7844 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z4957 u78 78)⟩,⟨⟨Z1054,Z6380,Z1054,Z1054⟩,Z2295,Z3574,(R Z5103 u84 84)⟩,⟨⟨(R u121 Z1276 121),(R (R (R Z6796 u28 28) u68 68) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2548 121),Z3858,Z5290⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5622 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1826,(R (R Z7691 u28 28) u92 92),Z1826,Z1826⟩,(R (R Z2876 u120 120) u127 127),(R Z4582 u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R Z5820 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2053 u38 38) u56 56),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4982 u78 78)⟩,⟨⟨Z1105,(R Z6468 u99 99),Z1105,Z1105⟩,(R u62 Z2360 62),Z3647,(R (R (R Z5162 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z1471 u31 31) u61 61),(R (R (R Z6843 u28 28) u68 68) u92 92),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2619,Z3880,Z5431⟩⟩,⟨⟨⟨(R u71 Z333 71),(R (R (R Z5669 u56 56) u106 106) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,(R u121 Z2963 121),Z4666⟩,⟨⟨(R u90 Z899 90),(R (R Z5854 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u121 Z2123 121),Z3351,(R (R Z5015 u78 78) u106 106)⟩,⟨⟨(R u7 Z1148 7),(R (R Z6548 u28 28) u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2432,Z3716,Z5214⟩,⟨⟨Z1585,(R (R Z6874 u68 68) u108 108),Z1585,Z1585⟩,Z2670,(R Z4092 u78 78),Z5483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5529 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z1692 65),(R (R Z7359 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2726,(R Z4332 u106 106)⟩,⟨⟨Z605,(R Z5762 u106 106),Z605,Z605⟩,⟨(R u102 Z1961 102),(R Z7801 u99 99),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u121 Z3059 121),(R (R Z4927 u78 78) u106 106)⟩,⟨⟨Z980,(R Z6188 u75 75),Z980,Z980⟩,(R (R Z2241 u75 75) u99 99),Z3488,(R Z5042 u78 78)⟩,⟨⟨(R Z1229 u84 84),Z6672,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u80 Z2500 80),Z3789,Z5256⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5564,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1787,(R (R Z7596 u28 28) u92 92),Z1787,Z1787⟩,(R u126 Z2807 126),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),(R (R Z5793 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1993 7),(R u62 Z3188 62),(R (R (R Z4963 u56 56) u78 78) u120 120)⟩,⟨⟨Z1067,(R (R Z6412 u28 28) u92 92),Z1067,Z1067⟩,(R Z2318 u61 61),Z3596,(R Z5108 u84 84)⟩,⟨⟨Z1341,(R Z6812 u68 68),Z1341,Z1341⟩,Z2566,Z3862,Z5296⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5628,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1830,Z7725,Z1830,Z1830⟩,(R u57 Z2945 57),Z4608⟩,⟨⟨(R u65 Z849 65),(R (R Z5829 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2061,(R u126 Z3302 126),(R Z4986 u78 78)⟩,⟨⟨Z1115,Z6492,Z1115,Z1115⟩,(R u126 (R u102 Z2382 102) 126),Z3663,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z1497 u94 94),(R (R Z6850 u31 31) u68 68),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2635,Z3884,(R (R Z5440 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5678,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1894 u38 38),(R (R (R Z7755 u28 28) u92 92) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u62 (R u57 Z2971 57) 62),Z4696⟩,⟨⟨Z935,(R (R Z5866 u56 56) u120 120),Z935,Z935⟩,Z2147,Z3359,(R (R Z5019 u78 78) u106 106)⟩,⟨⟨(R u71 Z1165 71),(R (R Z6564 u28 28) u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2448 u127 127),Z3735,Z5226⟩,⟨⟨(R Z1602 u127 127),(R Z6882 u68 68),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2680,(R Z4114 u78 78),Z5489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5545 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z1704 65),(R Z7513 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2761,(R (R Z4360 u56 56) u120 120)⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R Z5770 u106 106),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R u102 Z1972 102),(R Z7813 u108 108),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R (R Z3093 u28 28) u64 64),(R Z4931 u78 78)⟩,⟨⟨(R Z995 u28 28),(R Z6212 u75 75),(R Z995 u28 28),(R Z995 u28 28)⟩,Z2247,Z3510,(R (R (R Z5054 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z6755 u31 31) u68 68) u75 75),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u57 Z2512 57),Z3825,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5577,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1818,(R (R Z7646 u28 28) u92 92),Z1818,Z1818⟩,Z2825,(R Z4556 u106 106)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5802,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,(R u71 Z2007 71),(R u62 Z3193 62),(R (R Z4969 u78 78) u106 106)⟩,⟨⟨Z1074,Z6428,Z1074,Z1074⟩,Z2344,Z3616,(R Z5121 u84 84)⟩,⟨⟨Z1385,(R Z6826 u68 68),Z1385,Z1385⟩,Z2590,Z3868,(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5640 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1834,(R (R (R Z7736 u28 28) u31 31) u92 92),Z1834,Z1834⟩,(R u121 Z2955 121),Z4624⟩,⟨⟨(R u65 Z856 65),Z5838,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2074,Z3317,(R (R Z4992 u78 78) u106 106)⟩,⟨⟨(R Z1127 u94 94),(R Z6508 u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u63 Z2404 63),Z3690,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u62 Z1510 62),(R Z6858 u68 68),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2646,(R Z4064 u78 78),(R Z5465 u106 106)⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5690 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u102 Z1900 102),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z3021 57),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨Z954,(R (R Z6004 u68 68) u99 99),Z954,Z954⟩,(R Z2162 u10 10),Z3380,(R Z5025 u78 78)⟩,⟨⟨(R u71 Z1172 71),(R Z6580 u31 31),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2452 u127 127),Z3756,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨Z1606,(R Z6983 u31 31),Z1606,Z1606⟩,Z2694,(R (R (R Z4178 u56 56) u84 84) u120 120),Z5494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19823 ok19823)
