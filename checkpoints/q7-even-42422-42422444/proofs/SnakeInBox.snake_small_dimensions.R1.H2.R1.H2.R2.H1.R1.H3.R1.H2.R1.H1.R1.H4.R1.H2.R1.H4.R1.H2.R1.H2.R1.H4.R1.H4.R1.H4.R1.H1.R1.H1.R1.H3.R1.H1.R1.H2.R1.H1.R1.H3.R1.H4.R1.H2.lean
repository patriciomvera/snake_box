import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s18856 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150639002936354357302) (lf 90117) (lf 90117)) (node (lf 16040583343) (lf 720658406972850198) (lf 16040583343) (lf 16040583343)) (lf 7181475939) (lf 900818890580885556)) (node (node (lf 94567664820362) (lf 1117002666804412488) (lf 94567664820362) (lf 94567664820362)) (node (lf 35738356244535) (lf 7969885260326791331908) (lf 35738356244535) (lf 35738356244535)) (lf 69826572574823) (lf 9150404799263056248856)) (node (node (lf 100615582834835) (lf 765688905285599240) (lf 100615582834835) (lf 100615582834835)) (lf 44535120453701) (lf 69826438225983) (lf 136347495596060)) (node (node (lf 1318945) (lf 999917870841004040) (lf 1318945) (lf 1318945)) (lf 16174948553) (lf 3244337) (lf 98962086985780))) (node (node (node (lf 1597575) (lf 1116994970223018042) (lf 1597575) (lf 1597575)) (node (lf 12550856883) (lf 7969885235038023893014) (lf 12550856883) (lf 12550856883)) (lf 61029808136231) (lf 1035933476472012864)) (node (node (lf 1695879) (lf 9150639012831959007304) (lf 1695879) (lf 1695879)) (lf 7084410014100092207262) (lf 140203773452495) (lf 8412616101106624823320)) (node (node (lf 48929945329673) (lf 882787994900283400) (lf 48929945329673) (lf 48929945329673)) (lf 14564270277) (lf 3227907) (lf 7379562415175108132908)) (node (node (lf 124256760709283) (lf 5682272791614206427148) (lf 124256760709283) (lf 124256760709283)) (lf 6376071191) (lf 3244369) (lf 9371972909123995729972))) (node (node (node (lf 10000375941) (lf 1080969471202000960) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161174) (lf 7305766425083811184672) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1974503) (lf 136347495645195)) (node (node (lf 10805715085) (lf 139646433181780) (lf 10805715085) (lf 10805715085)) (lf 13624713411) (lf 974899) (lf 9150611964845915668504)) (node (node (lf 102264984453258) (lf 2550431752) (lf 102264984453258) (lf 102264984453258)) (lf 43985633099844) (lf 3260687) (lf 7084369478396991160372)) (node (node (lf 102816082665643) (lf 765688905688498188) (lf 102816082665643) (lf 102816082665643)) (lf 66526426865689) (lf 774702708119928856) (lf 864791190053584950))) (node (node (node (lf 221195) (lf 9371981922920320254016) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 972885277557686310) (lf 1531963) (lf 1531963)) (lf 60480320979018) (lf 9150359763266782461976)) (node (node (lf 14161240211) (lf 1117021358502264922) (lf 14161240211) (lf 14161240211)) (lf 125357748953282) (lf 8523800679) (lf 1116992771199516700)) (node (node (lf 4228112411) (lf 114354578391048) (lf 4228112411) (lf 4228112411)) (lf 14966989007) (lf 3195173) (lf 8486367063997741006900)) (node (node (lf 26391299260428) (lf 7305631310497920057364) (lf 26391299260428) (lf 26391299260428)) (lf 17114587343) (lf 6040027147) (lf 100061598613558)))) (node (node (node (node (lf 155659) (lf 8412580091001303466042) (lf 155659) (lf 155659)) (node (lf 11215908654132681342992) (lf 765694402843934742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15772459235) (lf 1116991672963498036)) (node (node (lf 253963) (lf 1080973869248626760) (lf 253963) (lf 253963)) (node (lf 69823350956063) (lf 8191327254005001420868) (lf 69823350956063) (lf 69823350956063)) (lf 69826438291503) (lf 9150422813661565763608)) (node (node (lf 819738705199775878) (lf 936825693675814920) (lf 819738705199775878) (lf 819738705199775878)) (lf 44535120453641) (lf 69826371108926) (lf 1117018059967332380)) (node (node (lf 10625473221738958618640) (lf 666609713080860684) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1728595) (lf 3309887) (lf 1080962874132299828))) (node (node (node (lf 1335443) (lf 9371972912422530613306) (lf 1335443) (lf 1335443)) (node (lf 3557179412) (lf 7010483408616565243930) (lf 3557179412) (lf 3557179412)) (lf 16040911075) (lf 1035937874518523976)) (node (node (lf 7600842271574581133446) (lf 9372062992111659581512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 9371806279240076607646) (lf 8855513644349823500462) (lf 9150485864056349065240)) (node (node (lf 119307817394327) (lf 999881586956746760) (lf 119307817394327) (lf 119307817394327)) (lf 50032947060803) (lf 3326211) (lf 9150485875051465343020)) (node (node (lf 55528894275589) (lf 7305586270103599759372) (lf 55528894275589) (lf 55528894275589)) (lf 6375923735) (lf 3260783) (lf 8855491096656953032756))) (node (node (node (lf 73735) (lf 1035933474257272896) (lf 73735) (lf 73735)) (node (lf 16711688375) (lf 7674737335355692335136) (lf 16711688375) (lf 16711688375)) (lf 16712081637) (lf 1117019160485757030)) (node (node (lf 1204243) (lf 1144039658134208596) (lf 1204243) (lf 1204243)) (lf 14161600707) (lf 2023651) (lf 9150638986443679940632)) (node (node (lf 15944730714125) (lf 108856349065224) (lf 15944730714125) (lf 15944730714125)) (lf 5436465227) (lf 3162391) (lf 8412535051706494795828)) (node (node (lf 6862972516324592599178) (lf 7969885229540465754124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16711884953) (lf 900803497418096664) (lf 9150449851752004452406))) (node (node (node (lf 1269899) (lf 109956800544840) (lf 1269899) (lf 1269899)) (node (lf 34088820293658) (lf 1071961172301299760) (lf 34088820293658) (lf 34088820293658)) (lf 131407411962059) (lf 8412526029114077249560)) (node (node (lf 46731190542357) (lf 9371981942711529554020) (lf 46731190542357) (lf 46731190542357)) (lf 125357547602052) (lf 7986798647) (lf 1144016568389681180)) (node (node (lf 6375858207) (lf 936853181466918920) (lf 6375858207) (lf 6375858207)) (lf 16040714443) (lf 3211559) (lf 9371810779537410097204)) (node (node (lf 1417356) (lf 855765297221992468) (lf 1417356) (lf 1417356)) (lf 1827025) (lf 136348502523932) (lf 1080963973643927606)))) (node (node (node (node (lf 548899) (lf 900822185693216826) (lf 548899) (lf 548899)) (node (lf 3691421747) (lf 891795194289373206) (lf 3691421747) (lf 3691421747)) (lf 1876069) (lf 1035927979182309430)) (node (node (lf 1187975) (lf 8634103157169387765832) (lf 1187975) (lf 1187975)) (lf 140200686117051) (lf 132507192090855) (lf 8412580072309605793816)) (node (node (lf 18143619768341) (lf 81367081844744) (lf 18143619768341) (lf 18143619768341)) (lf 48933166948361) (lf 140204243271902) (lf 1144050653250650140)) (node (node (lf 12953329809) (lf 7010429357724455305228) (lf 12953329809) (lf 12953329809)) (lf 14161559698) (lf 3293511) (lf 1035926877187555380))) (node (node (node (lf 872488965) (lf 9372062984415078187066) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 765696601867206682) (lf 1499191) (lf 1499191)) (lf 16577781959) (lf 6040485899)) (node (node (lf 3288473613) (lf 136347495645260) (lf 3288473613) (lf 3288473613)) (lf 4362584096) (lf 62129856716849) (lf 83568924196888)) (node (node (lf 972865490711134356) (lf 972862187813158920) (lf 972865490711134356) (lf 972865490711134356)) (lf 99740291233317385788735498) (lf 3260681) (lf 1116987273641672748)) (node (node (lf 10846928735012479320070) (lf 6272586616372495335436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5973385289) (lf 3252619) (lf 9372026952319524274228))) (node (node (node (lf 1237127) (lf 1026926274868363328) (lf 1237127) (lf 1237127)) (node (lf 1581237) (lf 1071961172301299748) (lf 1581237) (lf 1581237)) (lf 2040037) (lf 83568521084952)) (node (node (lf 10134659219) (lf 1117024657037197396) (lf 10134659219) (lf 10134659219)) (lf 46734143692867) (lf 1859763) (lf 1116987273641295900)) (node (node (lf 15944663597068) (lf 108856349081608) (lf 15944663597068) (lf 15944663597068)) (lf 5302214727) (lf 3162395) (lf 7379535397975390371892)) (node (node (lf 8633913991695749628042) (lf 7231799298206673846292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 51683154083914) (lf 1116976279800709144) (lf 8486403093894271664182))) (node (node (node (lf 42334217707533) (lf 1053952271081635912) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015911211163) (lf 936857579513495600) (lf 105015911211163) (lf 105015911211163)) (lf 130857656139978) (lf 6863008534118911098904)) (node (node (lf 810731505810817156) (lf 9150639029324633423974) (lf 810731505810817156) (lf 810731505810817156)) (lf 6912811079) (lf 17114783927) (lf 1144019866924613660)) (node (node (lf 14966595743) (lf 936856480001851400) (lf 14966595743) (lf 14966595743)) (lf 1712209) (lf 3326247) (lf 8486403092794760036404)) (node (node (lf 3154468903) (lf 7674737328758622568468) (lf 3154468903) (lf 3154468903)) (lf 14966988961) (lf 900814488306286599) (lf 1116992771199811638)))) (node (node (node (node (lf 1204357) (lf 8633977048683239768122) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 7305793441184017317910) (lf 3959873587) (lf 3959873587)) (lf 6778552356) (lf 1116994971498381370)) (node (node (lf 1302667) (lf 8855473093253559795784) (lf 1302667) (lf 1302667)) (lf 140200551866551) (lf 140203907735783) (lf 9371810764144247308312)) (node (node (lf 48930482233367) (lf 972858889278226440) (lf 48930482233367) (lf 48930482233367)) (lf 13490512069) (lf 1148553160883421374) (lf 8412535047308448284716)) (node (node (lf 2885984291) (lf 7674512144379207122956) (lf 2885984291) (lf 2885984291)) (lf 396363501956268052) (lf 3244363) (lf 1144013269855060020))) (node (node (node (lf 1409392645) (lf 8633977051981774651456) (lf 1409392645) (lf 1409392645)) (node (lf 531458844581576742) (lf 972865486348124192) (lf 531458844581576742) (lf 531458844581576742)) (lf 16711999717) (lf 136348502523988)) (node (node (lf 5435957257) (lf 1117024657037197388) (lf 5435957257) (lf 5435957257)) (lf 4765294659) (lf 7583957040) (lf 1026904284635807768)) (node (node (lf 85232590831888008332066826) (lf 882793492458504200) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 44535388921925) (lf 3244301) (lf 9150620983040286703660)) (node (node (lf 58827831877675) (lf 6272613637970259607564) (lf 58827831877675) (lf 58827831877675)) (lf 5973286937) (lf 105562176487435) (lf 8486340043499488362550))) (node (node (node (lf 79791760533807327459983364) (lf 8855464081656258527296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1581209) (lf 972886377069330468) (lf 1581209) (lf 1581209)) (lf 2040009) (lf 7379472332187444281368)) (node (node (lf 10403111059) (lf 1117018059967332442) (lf 10403111059) (lf 10403111059)) (lf 55530505183301) (lf 8523817079) (lf 837769590141796380)) (node (node (lf 2214846487) (lf 882798990016725000) (lf 2214846487) (lf 2214846487)) (lf 7449731143) (lf 3211553) (lf 864790089602433076)) (node (node (lf 24741897609229) (lf 693635709696950292) (lf 24741897609229) (lf 24741897609229)) (lf 1826911) (lf 105557411463179) (lf 9371846809433940754486))) (node (node (node (lf 81000833945388945089052676) (lf 1026930672914825288) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104466155389082) (lf 7969876249829001691198) (lf 104466155389082) (lf 104466155389082)) (lf 1071985919098699946) (lf 8412535036313332006936)) (node (node (lf 98966248267908) (lf 9372063010803357253738) (lf 98966248267908) (lf 98966248267908)) (lf 1035937878814244998) (lf 8121139288) (lf 1117002666804314140)) (node (node (lf 12819095703) (lf 972886377069330440) (lf 12819095703) (lf 12819095703)) (lf 101553901283135817486237712) (lf 3260715) (lf 9371846808334429126708)) (node (node (lf 7449468967) (lf 5903651740395191353366) (lf 7449468967) (lf 7449468967)) (lf 14564335777) (lf 1116987274916986924) (lf 9371972910223507357750))))) (node (node (node (node (node (lf 155653) (lf 9150666024534118629430) (lf 155653) (lf 155653)) (node (lf 62126769446959) (lf 7010483406417541988374) (lf 62126769446959) (lf 62126769446959)) (lf 6778806339) (lf 98965375320116)) (node (node (lf 94567463469188) (lf 1144024264971288648) (lf 94567463469188) (lf 94567463469188)) (node (lf 69823350956091) (lf 7969903274725300846660) (lf 69823350956091) (lf 69823350956091)) (lf 62129856897071) (lf 9371765728147973521432)) (node (node (lf 100615985504407) (lf 76969035268104) (lf 100615985504407) (lf 100615985504407)) (lf 48933166964805) (lf 69826908110942) (lf 126450683035676)) (node (node (lf 35736342749213) (lf 5534689831825006821388) (lf 35736342749213) (lf 35736342749213)) (lf 14027399313) (lf 3260721) (lf 1026919677798547508))) (node (node (node (lf 1204363) (lf 1144016568389894202) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 8191246163922941165590) (lf 12282388627) (lf 12282388627)) (lf 65427854647335) (lf 1116998269764829248)) (node (node (lf 1433759) (lf 9371999941716876279880) (lf 1433759) (lf 1433759)) (lf 9371810785588751548590) (lf 140203773452463) (lf 8486403077401597247512)) (node (node (lf 48930482233353) (lf 891795194289242120) (lf 48930482233353) (lf 48930482233353)) (lf 972891882211819716) (lf 3260675) (lf 864785692092792876)) (node (node (lf 55528894275619) (lf 675616912335618060) (lf 55528894275619) (lf 55528894275619)) (lf 5973270551) (lf 3342673) (lf 8634112153373526245428))) (node (node (node (lf 13221601413) (lf 1116998268757835840) (lf 13221601413) (lf 13221601413)) (node (lf 1499317) (lf 7305793446681575456800) (lf 1499317) (lf 1499317)) (lf 16711999689) (lf 136348770959450)) (node (node (lf 14026940557) (lf 1035953265466703956) (lf 14026940557) (lf 14026940557)) (lf 14161584323) (lf 811059) (lf 9371972893730832941080)) (node (node (lf 837756402512576650) (lf 93461307228168) (lf 837756402512576650) (lf 837756402512576650)) (lf 42336164282380) (lf 3293455) (lf 7379517383576880857140)) (node (node (lf 129204361732267) (lf 7305793435686459179020) (lf 129204361732267) (lf 129204361732267)) (lf 66526426767385) (lf 810731505138958360) (lf 8412580088802280210486))) (node (node (node (lf 352267) (lf 9150639008433912496192) (lf 352267) (lf 352267)) (node (lf 34638576050203) (lf 936857579513495590) (lf 34638576050203) (lf 34638576050203)) (lf 60480320978986) (lf 7379508360984463310872)) (node (node (lf 1220629) (lf 1117024657037197402) (lf 1220629) (lf 1220629)) (lf 109964384813188) (lf 1040503) (lf 1144014369366392860)) (node (node (lf 6375596059) (lf 118753161773064) (lf 6375596059) (lf 6375596059)) (lf 16040730831) (lf 3227941) (lf 8633941016587685855284)) (node (node (lf 1417386) (lf 7969714097152671875092) (lf 1417386) (lf 1417386)) (lf 17114587295) (lf 125353654517788) (lf 1026920777310175286)))) (node (node (node (node (lf 286731) (lf 8486367067296275890234) (lf 286731) (lf 286731)) (node (lf 11216124826914795126800) (lf 82466593603606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15772475619) (lf 837769595577647158)) (node (node (lf 647199) (lf 1117002666804461640) (lf 647199) (lf 647199)) (node (lf 69823216705591) (lf 8781623064364780814404) (lf 69823216705591) (lf 69823216705591)) (lf 110620845065368920025317422) (lf 9371783742546483036184)) (node (node (lf 819742003801809030) (lf 972854491231649800) (lf 819742003801809030) (lf 819742003801809030)) (lf 48933166964745) (lf 140204310388959) (lf 1117019159478976540)) (node (node (lf 10625612834976808763408) (lf 666609713215078412) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 696403) (lf 3350935) (lf 1116991671688134708))) (node (node (node (lf 1597587) (lf 9150620990736868098106) (lf 1597587) (lf 1597587)) (node (lf 3557064724) (lf 7305631313796454940698) (lf 3557064724) (lf 3557064724)) (lf 15504007367) (lf 1117002666804314119)) (node (node (lf 1187857) (lf 6040485964) (lf 1187857) (lf 1187857)) (lf 1581121) (lf 9372026984762097385646) (lf 9371846792941266337816)) (node (node (lf 14563877015) (lf 882790193923571720) (lf 14563877015) (lf 14563877015)) (lf 58829979623499) (lf 3178761) (lf 9371846803936382615596)) (node (node (lf 10773132750418740527108) (lf 7969669056758351577100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 531476438982475846) (lf 3285391) (lf 9150639001836842729524))) (node (node (node (lf 188423) (lf 1080969471202066496) (lf 188423) (lf 188423)) (node (lf 1499289) (lf 7969885240535582031904) (lf 1499289) (lf 1499289)) (lf 16175112393) (lf 1117024658043895920)) (node (node (lf 1543675923) (lf 1117019159478976596) (lf 1543675923) (lf 1543675923)) (lf 15235342531) (lf 2023635) (lf 9150666008041444212760)) (node (node (lf 18143888187405) (lf 118753161674760) (lf 18143888187405) (lf 18143888187405)) (lf 5436465223) (lf 3227927) (lf 8633895980591412068404)) (node (node (lf 8633859947400709554314) (lf 5903633724897170210836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 136354006106264) (lf 83568521052171) (lf 9371810780636921724982))) (node (node (node (lf 1400971) (lf 109957203198024) (lf 1400971) (lf 1400971)) (node (lf 34088820228122) (lf 891820483057057840) (lf 34088820228122) (lf 34088820228122)) (lf 131407411962027) (lf 8486313005409049673752)) (node (node (lf 46732801155093) (lf 9150639028225121796196) (lf 46732801155093) (lf 46732801155093)) (lf 125357748953220) (lf 974903) (lf 900825483422728220)) (node (node (lf 10805829787) (lf 972881979022753800) (lf 10805829787) (lf 10805829787)) (lf 14966972615) (lf 3227943) (lf 900818886621462580)) (node (node (lf 3288719403) (lf 7305793440084505690132) (lf 3288719403) (lf 3288719403)) (lf 1826977) (lf 136348770959388) (lf 1116992771199762486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900822186095870010) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959857203) (lf 765694403246637078) (lf 3959857203) (lf 3959857203)) (lf 55531981545509) (lf 1116992771199516679)) (node (node (lf 1302673) (lf 9150611991234194735176) (lf 1302673) (lf 1302673)) (lf 140200686117047) (lf 140203907735787) (lf 8486367048604578218008)) (node (node (lf 13745439023113) (lf 882786895388639240) (lf 13745439023113) (lf 13745439023113)) (lf 48933703852041) (lf 140204243271870) (lf 7379508371979579588652)) (node (node (lf 864779649745617040) (lf 7231790286609372577804) (lf 864779649745617040) (lf 864779649745617040)) (lf 48933972254741) (lf 3342663) (lf 1053941275965472820))) (node (node (node (lf 1409359877) (lf 900825484228100160) (lf 1409359877) (lf 1409359877)) (node (lf 34638307680295) (lf 7010528444612839030810) (lf 34638307680295) (lf 34638307680295)) (lf 131407143526599) (lf 126452897726548)) (node (node (lf 5435957261) (lf 1117018059967332428) (lf 5435957261) (lf 5435957261)) (lf 4362469408) (lf 7584202832) (lf 1026904284635758616)) (node (node (lf 1269787) (lf 87963346403336) (lf 1269787) (lf 1269787)) (lf 113263322349706) (lf 3293449) (lf 8486529189186280128556)) (node (node (lf 10847144907794593103878) (lf 693631311650439180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8120901717) (lf 3187075) (lf 9372062981116543303732))) (node (node (node (lf 1630343) (lf 1035933474257322048) (lf 1630343) (lf 1630343)) (node (lf 1482905) (lf 891820483057057828) (lf 1482905) (lf 1482905)) (lf 1876169) (lf 83568923738136)) (node (node (lf 10403094675) (lf 1144046255204073556) (lf 10403094675) (lf 10403094675)) (lf 46734412128323) (lf 1728691) (lf 98962086723612)) (node (node (lf 17594132365324) (lf 114354578309128) (lf 17594132365324) (lf 17594132365324)) (lf 6375989323) (lf 3195163) (lf 8633913994989921583156)) (node (node (lf 1417261) (lf 7969669061156398088212) (lf 1417261) (lf 1417261)) (lf 51683154083866) (lf 98965375057948) (lf 8633977046484216512566))) (node (node (node (lf 42333143932933) (lf 1080973869248512072) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816351084699) (lf 972886377069330480) (lf 102816351084699) (lf 102816351084699)) (lf 130857656139946) (lf 7084369463003828371480)) (node (node (lf 83572884127876) (lf 9150666050922397696102) (lf 83572884127876) (lf 83572884127876)) (lf 98531217785703672605851654) (lf 2039929) (lf 109956800512028)) (node (node (lf 10671579287) (lf 972885277557686280) (lf 10671579287) (lf 10671579287)) (lf 62127843434573) (lf 3162411) (lf 8633977045384704884788)) (node (node (lf 4228243499) (lf 7969885233938512265236) (lf 4228243499) (lf 4228243499)) (lf 1777873) (lf 94567328809004) (lf 8486529194683838267446)))) (node (node (node (node (lf 1335429) (lf 9150485882748046737466) (lf 1335429) (lf 1335429)) (node (lf 12550840499) (lf 7674728322658879438870) (lf 12550840499) (lf 12550840499)) (lf 15369781444) (lf 900825487650652224)) (node (node (lf 1695883) (lf 9150620998433449492552) (lf 1695883) (lf 1695883)) (lf 140200551866543) (lf 140203773485287) (lf 900803493458673688)) (node (node (lf 48929945346057) (lf 720658405899026440) (lf 48929945346057) (lf 48929945346057)) (lf 119311039013063) (lf 3162371) (lf 8855256905078282829868)) (node (node (lf 2886000675) (lf 7969660049559096819724) (lf 2886000675) (lf 2886000675)) (lf 46734747664404) (lf 3260747) (lf 8486529193584326639668))) (node (node (node (lf 2483134469) (lf 8855337980866691924032) (lf 2483134469) (lf 2483134469)) (node (lf 531458844581576726) (lf 891800691847512096) (lf 531458844581576726) (lf 531458844581576726)) (lf 15504023753) (lf 136347495596043)) (node (node (lf 3288604689) (lf 1144050653250650188) (lf 3288604689) (lf 3288604689)) (lf 5033730115) (lf 16175194321) (lf 1116976278525394968)) (node (node (lf 85232590957989897410068490) (lf 891800691847462920) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 44535388921869) (lf 3162383) (lf 9150638997438796218412)) (node (node (lf 90067113590792198824411146) (lf 7305631306099873546252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8120901657) (lf 109960223064075) (lf 8855274924974350483510))) (node (node (node (lf 9740205138888510980100) (lf 9150611986836148224064) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2040001) (lf 1071961172301299750) (lf 2040001) (lf 2040001)) (lf 1117024664420122824) (lf 8412490000317058220056)) (node (node (lf 12013723795) (lf 1144039658134208602) (lf 12013723795) (lf 12013723795)) (lf 55531042054213) (lf 8121147495) (lf 864791188308672540)) (node (node (lf 4228128799) (lf 936842186350477320) (lf 4228128799) (lf 4228128799)) (lf 7449862223) (lf 3244321) (lf 864790090139303988)) (node (node (lf 26941055082509) (lf 6272613642368306118676) (lf 26941055082509) (lf 26941055082509)) (lf 8523604059) (lf 109960223064092) (lf 100061195894838))) (node (node (node (lf 81000834017446539126980612) (lf 1035937872303784008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816283967642) (lf 7969885257028256448574) (lf 102816283967642) (lf 102816283967642)) (lf 1957999) (lf 8486322012608304431128)) (node (node (lf 30238650343447) (lf 9372063014101892137072) (lf 30238650343447) (lf 30238650343447)) (lf 1035941177416278150) (lf 991320) (lf 1144024264971190300)) (node (node (lf 14966579351) (lf 999907975236206600) (lf 14966579351) (lf 14966579351)) (lf 12396716465226540187664) (lf 3309867) (lf 98961684267060)) (node (node (lf 7449600047) (lf 6272586621870053474326) (lf 7449600047) (lf 7449600047)) (lf 122060287901856) (lf 819754097556504628) (lf 9150620988537844842550))))) (node (node (node (node (node (lf 286725) (lf 9372062982216054931510) (lf 286725) (lf 286725)) (node (lf 62126769446957) (lf 7305631311597431685142) (lf 62126769446957) (lf 62126769446957)) (lf 7181492323) (lf 98962086723595)) (node (node (lf 253969) (lf 1026930672914874440) (lf 253969) (lf 253969)) (node (lf 69823350956087) (lf 7969930296323065118788) (lf 69823350956087) (lf 69823350956087)) (lf 69826438324327) (lf 7084387477402337886232)) (node (node (lf 6715326495144419672198) (lf 882782497342062600) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 40136939708425) (lf 69826908110910) (lf 136347495645212)) (node (node (lf 35736342732825) (lf 5682263784414951669772) (lf 35736342732825) (lf 35736342732825)) (lf 16174948497) (lf 3309873) (lf 1035926877187506228))) (node (node (node (lf 1335435) (lf 1116994970223067194) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 7969930271034297679894) (lf 1482805) (lf 1482805)) (lf 531485236082262086) (lf 1116998270033264704)) (node (node (lf 1695903) (lf 9150666034429723279432) (lf 1695903) (lf 1695903)) (lf 9371810785588751548574) (lf 9372026984762366017742) (lf 8633977029991542095896)) (node (node (lf 10268893333) (lf 936831191234035720) (lf 10268893333) (lf 10268893333)) (lf 1663051) (lf 3293443) (lf 9150449846254446313516)) (node (node (lf 29140078338053) (lf 6272568601973985820684) (lf 29140078338053) (lf 29140078338053)) (lf 6376022087) (lf 3277151) (lf 8855473082258443518004))) (node (node (node (lf 13221666949) (lf 105559156752448) (lf 13221666949) (lf 13221666949)) (node (lf 16711606453) (lf 7674728328156437577760) (lf 16711606453) (lf 16711606453)) (lf 2040039) (lf 1117018059967332359)) (node (node (lf 14027071633) (lf 1080989262411497556) (lf 14027071633) (lf 14027071633)) (lf 15235326147) (lf 679987) (lf 9150620972045170425880)) (node (node (lf 18143888236565) (lf 3221520392) (lf 18143888236565) (lf 18143888236565)) (lf 43985633050636) (lf 3326223) (lf 819754093865517108)) (node (node (lf 129205167038635) (lf 7969876222341210996748) (lf 129205167038635) (lf 129205167038635)) (lf 16711885001) (lf 819738704393715736) (lf 8486367065097252634678))) (node (node (node (lf 614411) (lf 9150666030031676768320) (lf 614411) (lf 614411)) (node (lf 32439015923739) (lf 972886377069330470) (lf 32439015923739) (lf 32439015923739)) (lf 60480320782378) (lf 810731500911099928)) (node (node (lf 29139004465171) (lf 1144050653250650202) (lf 29139004465171) (lf 29139004465171)) (lf 1026930679425286276) (lf 8523800631) (lf 864793387331960860)) (node (node (lf 4228112407) (lf 882809985133166600) (lf 4228112407) (lf 4228112407)) (lf 13893198023) (lf 3309861) (lf 8855301945472603127860)) (node (node (lf 11611226252) (lf 765693303332306964) (lf 11611226252) (lf 11611226252)) (lf 139652943691934) (lf 128652189450268) (lf 1035927976699134006)))) (node (node (node (node (lf 548875) (lf 9150449853951027707962) (lf 548875) (lf 548875)) (node (lf 11216124835161333678096) (lf 891795194289356822) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15772442819) (lf 100064886997046)) (node (node (lf 647215) (lf 1144024264971337800) (lf 647215) (lf 647215)) (node (lf 96111964126363120197550110) (lf 7969930297422576746566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 110621361578709332299202606) (lf 7379562404179991855128)) (node (node (lf 819742003734659206) (lf 675621309442588680) (lf 819742003734659206) (lf 819742003734659206)) (lf 48933703852101) (lf 140204310388927) (lf 1117021358502264860)) (node (node (lf 12953329823) (lf 6272559594774731063308) (lf 12953329823) (lf 12953329823)) (lf 6107603027) (lf 3162439) (lf 1144013269855010868))) (node (node (node (lf 1597603) (lf 9371981919621785370682) (lf 1597603) (lf 1597603)) (node (lf 12148170901) (lf 765696601867190298) (lf 12148170901) (lf 12148170901)) (lf 16577847527) (lf 1117002667811340360)) (node (node (lf 1140957193) (lf 131948912214092) (lf 1140957193) (lf 1140957193)) (lf 35738356162593) (lf 9372022478413690945710) (lf 83568521478168)) (node (node (lf 14563877013) (lf 891797393312530440) (lf 14563877013) (lf 14563877013)) (lf 99739700883462732043010058) (lf 3211529) (lf 1116987273641558060)) (node (node (lf 10773348923200854310916) (lf 693631310845132812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 531476438982475798) (lf 3309935) (lf 9371999930721760002100))) (node (node (node (lf 319495) (lf 1116998268757901376) (lf 319495) (lf 319495)) (node (lf 2039991) (lf 855777391849848868) (lf 2039991) (lf 2039991)) (lf 1974501) (lf 1144050653250650119)) (node (node (lf 1812111379) (lf 1144040757645852756) (lf 1812111379) (lf 1812111379)) (lf 14161633475) (lf 2023603) (lf 9372026936926361485336)) (node (node (lf 17594132414484) (lf 104457765699592) (lf 17594132414484) (lf 17594132414484)) (lf 6376005711) (lf 3277079) (lf 8855256909476329340980)) (node (node (lf 8633913991695816810634) (lf 6272568606372032331796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 52232909840411) (lf 83572212531224) (lf 900819986669961270))) (node (node (node (lf 1663115) (lf 1026930672914759752) (lf 1663115) (lf 1663115)) (node (lf 32438948806682) (lf 936856480001851440) (lf 32438948806682) (lf 32438948806682)) (lf 131407411765419) (lf 8633886957998994522136)) (node (node (lf 46732801187861) (lf 9150666049822886068324) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 17114800375) (lf 105558753935388)) (node (node (lf 10805829783) (lf 1071961172301299720) (lf 10805829783) (lf 10805829783)) (lf 16040714439) (lf 3260711) (lf 900818887158333492)) (node (node (lf 3288719399) (lf 7674728321559367811092) (lf 3288719399) (lf 3288719399)) (lf 14967054545) (lf 810742500255236140) (lf 1144014369366638646)))) (node (node (node (node (lf 1106053) (lf 8412616119798322495546) (lf 1106053) (lf 1106053)) (node (lf 3557187619) (lf 7969759134248457289750) (lf 3557187619) (lf 3557187619)) (lf 6778798148) (lf 1116992772206690358)) (node (node (lf 1433745) (lf 9371972920119112007752) (lf 1433745) (lf 1433745)) (lf 140200686117039) (lf 132507192090831) (lf 8855301930079440338968)) (node (node (lf 48929945346069) (lf 891794094777597960) (lf 48929945346069) (lf 48929945346069)) (lf 396360752573235268) (lf 140204243140798) (lf 9150395803058917769260)) (node (node (lf 1335331) (lf 7305577262904345001996) (lf 1335331) (lf 1335331)) (lf 48384216547396) (lf 3162443) (lf 1080962874132348980))) (node (node (node (lf 2483101701) (lf 8412616123096857378880) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 7969876230037792391194) (lf 34638307581975) (lf 34638307581975)) (lf 135805726941383) (lf 126450682986507)) (node (node (lf 2214731785) (lf 1117019159478976588) (lf 2214731785) (lf 2214731785)) (lf 12953575585) (lf 7584202800) (lf 1116976278525345816)) (node (node (lf 50031738724379) (lf 87963480621064) (lf 50031738724379) (lf 50031738724379)) (lf 128656686538890) (lf 3178765) (lf 9150611975841031946284)) (node (node (lf 10847144912193109417990) (lf 7010456379322219577356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5973385241) (lf 3219847) (lf 837769591886659638))) (node (node (node (lf 40133852209157) (lf 1080969471202115648) (lf 40133852209157) (lf 40133852209157)) (node (lf 2039989) (lf 972885277557686308) (lf 2039989) (lf 2039989)) (lf 2040049) (lf 1116976278524887064)) (node (node (lf 12013707411) (lf 1144050653250650196) (lf 12013707411) (lf 12013707411)) (lf 55530505150531) (lf 135255098540210) (lf 1053941275965161500)) (node (node (lf 1302559) (lf 118753161691144) (lf 1302559) (lf 1302559)) (lf 7449731147) (lf 3277083) (lf 9150422829054728552500)) (node (node (lf 26941055131685) (lf 693635708891643924) (lf 26941055131685) (lf 26941055131685)) (lf 51683154018330) (lf 100064886702108) (lf 8855337975369133785142))) (node (node (node (lf 42334217805837) (lf 1117002666804346952) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466155454634) (lf 972891874627551280) (lf 104466155454634) (lf 104466155454634)) (lf 130857655943338) (lf 7379517368183718068248)) (node (node (lf 98966248267922) (lf 9372063008604333998182) (lf 98966248267922) (lf 98966248267922)) (lf 927851487757353094) (lf 8121139288) (lf 1026930672914726940)) (node (node (lf 12819095707) (lf 909835981346619400) (lf 12819095707) (lf 12819095707)) (lf 62127843418185) (lf 3195179) (lf 8855337974269622157364)) (node (node (lf 7449468971) (lf 7674755343157132083220) (lf 7449468971) (lf 7449468971)) (lf 1777825) (lf 1116987273641295879) (lf 8855464076158700388406)))) (node (node (node (node (lf 1597573) (lf 9371846811632964010042) (lf 1597573) (lf 1597573)) (node (lf 12148170915) (lf 7969876227838769135638) (lf 12148170915) (lf 12148170915)) (lf 1892455) (lf 105558753935371)) (node (node (lf 1302663) (lf 9371981927318366765128) (lf 1302663) (lf 1302663)) (lf 140200551866527) (lf 140203773485263) (lf 900803493995544600)) (node (node (lf 18143619751945) (lf 82465788182536) (lf 18143619751945) (lf 18143619751945)) (lf 14027399367) (lf 3187075) (lf 9150404810258172526636)) (node (node (lf 12013887651) (lf 8191020978444014092300) (lf 12013887651) (lf 12013887651)) (lf 48384216432660) (lf 3342667) (lf 8855464075059188760628))) (node (node (node (lf 4630683653) (lf 9150485886046581620800) (lf 4630683653) (lf 4630683653)) (node (lf 12819292311) (lf 7305676353091263610912) (lf 12819292311) (lf 12819292311)) (lf 1892581) (lf 126450683035659)) (node (node (lf 5436088337) (lf 126450683035732) (lf 5436088337) (lf 5436088337)) (lf 5033746499) (lf 16175186128) (lf 8486529178191163850776)) (node (node (lf 86871821664394) (lf 936836688792256520) (lf 86871821664394) (lf 86871821664394)) (lf 42336231399437) (lf 3211535) (lf 9150666019036560490540)) (node (node (lf 90068884478223274941366282) (lf 7969714092754625363980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526426865737) (lf 9060319243) (lf 9150422830154240180278))) (node (node (node (lf 9740205143287027277830) (lf 9371972915721065496640) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 2039961) (lf 891820483057057830) (lf 2039961) (lf 2039961)) (lf 1925227) (lf 8486276976612030644248)) (node (node (lf 14161207443) (lf 1117019159478976602) (lf 14161207443) (lf 14161207443)) (lf 55531042086981) (lf 991351) (lf 100061598367772)) (node (node (lf 6375612447) (lf 107756703318024) (lf 6375612447) (lf 6375612447)) (lf 14027448523) (lf 3277089) (lf 864790090541957172)) (node (node (lf 26391299309604) (lf 720657307461222420) (lf 26391299309604) (lf 26391299309604)) (lf 8523604047) (lf 5637373963) (lf 1080963973643862070))) (node (node (node (lf 774698310208405636) (lf 1053952271081701448) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 855786745484361882) (lf 7969930293024530235454) (lf 855786745484361882) (lf 855786745484361882)) (lf 62129856929895) (lf 8633895965198249279512)) (node (node (lf 3691192343) (lf 666609712007053320) (lf 3691192343) (lf 3691192343)) (lf 1035941177349128326) (lf 2040025) (lf 136347495530524)) (node (node (lf 14966841503) (lf 972891874627551240) (lf 14966841503) (lf 14966841503)) (lf 14027448521) (lf 3178801) (lf 1053941275965358132)) (node (node (lf 12819226795) (lf 7010456384819777716246) (lf 12819226795) (lf 12819226795)) (lf 1859683) (lf 837768496066019380) (lf 9371981917422762115126))))) (node (node (node (node (node (lf 548869) (lf 864793388674187322) (lf 548869) (lf 548869)) (node (lf 62126769446929) (lf 7969714098252183502870) (lf 62126769446929) (lf 62126769446929)) (lf 15504023779) (lf 1116991672695062580)) (node (node (lf 647185) (lf 1053952271081750600) (lf 647185) (lf 647185)) (node (lf 69823350956079) (lf 8191291225207982391364) (lf 69823350956079) (lf 69823350956079)) (lf 69826438291535) (lf 7379535382582227583000)) (node (node (lf 711652314142883974) (lf 891789696731021320) (lf 711652314142883974) (lf 711652314142883974)) (lf 48933703852103) (lf 69826907979838) (lf 139646433181724)) (node (node (lf 35736342732817) (lf 5903624713299868942348) (lf 35736342732817) (lf 35736342732817)) (lf 1080978823360086160) (lf 3277119) (lf 1053941275965423668))) (node (node (node (lf 1597579) (lf 9150611983537613340730) (lf 1597579) (lf 1597579)) (node (lf 3557179428) (lf 6272613645666841002010) (lf 3557179428) (lf 3557179428)) (lf 531485236082262054) (lf 1026930672914726923)) (node (node (lf 1695919) (lf 9372026963314640552008) (lf 1695919) (lf 1695919)) (lf 9371810785588483047582) (lf 9372026984762366017710) (lf 8855337958876459368472)) (node (node (lf 10805780631) (lf 972859988789870600) (lf 10805780631) (lf 10805780631)) (lf 50033081294923) (lf 3318163) (lf 8486403088396713525292)) (node (node (lf 55528894341157) (lf 675616913140924428) (lf 55528894341157) (lf 55528894341157)) (lf 6376022039) (lf 3318163) (lf 9150620987438333214772))) (node (node (node (lf 1105927) (lf 1026926274868314176) (lf 1105927) (lf 1105927)) (node (lf 1581239) (lf 7969876233336327274528) (lf 1581239) (lf 1581239)) (lf 1892553) (lf 1117018060974129252)) (node (node (lf 114359947894924) (lf 1117018059967332436) (lf 114359947894924) (lf 114359947894924)) (lf 13624729795) (lf 64877763379250) (lf 9371981900930087698456)) (node (node (lf 18143888236557) (lf 107756703219720) (lf 18143888236557) (lf 18143888236557)) (lf 1695823) (lf 3195157) (lf 819754094268170292)) (node (node (lf 129205167022243) (lf 7674737324360576057356) (lf 129205167022243) (lf 129205167022243)) (lf 14564270233) (lf 837753102903230488) (lf 8855301946572114755638))) (node (node (node (lf 1155211) (lf 9372062987713613070400) (lf 1155211) (lf 1155211)) (node (lf 34088820293674) (lf 972891874627551270) (lf 34088820293674) (lf 34088820293674)) (lf 58830449360938) (lf 810731501850624024)) (node (node (lf 29139004497941) (lf 9150621013826612281444) (lf 29139004497941) (lf 29139004497941)) (lf 1026930679425286276) (lf 974951) (lf 1116994970222805020)) (node (node (lf 6375596055) (lf 891817184522125320) (lf 6375596055) (lf 6375596055)) (lf 14966972619) (lf 3162407) (lf 9150449850652492824628)) (node (node (lf 11611226252) (lf 765693303735009300) (lf 11611226252) (lf 11611226252)) (lf 1827033) (lf 136347495137287) (lf 1053942375477051446)))) (node (node (node (node (lf 286739) (lf 900822185156345914) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 972859988789985302) (lf 1466419) (lf 1466419)) (lf 8634112179769926238370) (lf 1035927978913873974)) (node (node (lf 81605370723245044590002182) (lf 8486529204579442917448) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 96114251522628260181950494) (lf 110621361574202983892762670) (lf 864774696976515096)) (node (node (lf 1253401) (lf 720657306387382280) (lf 1253401) (lf 1253401)) (lf 44535120437257) (lf 140203773386943) (lf 1117024657037197340)) (node (node (lf 12953329817) (lf 666609713886167052) (lf 12953329817) (lf 12953329817)) (lf 745555) (lf 3227975) (lf 1026919677798596660))) (node (node (node (lf 7158066364012550996100) (lf 9150666026733141884986) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148162708) (lf 84665616859162) (lf 12148162708) (lf 12148162708)) (lf 16040911047) (lf 136348502523980)) (node (node (lf 2214731789) (lf 136347495596108) (lf 2214731789) (lf 2214731789)) (lf 4362584112) (lf 1974385) (lf 1116976278525280280)) (node (node (lf 14563942553) (lf 936833390257324040) (lf 14563942553) (lf 14563942553)) (lf 99740291179273090748661770) (lf 3227913) (lf 1116987273641623596)) (node (node (lf 56628540203047) (lf 693631310979350540) (lf 56628540203047) (lf 56628540203047)) (lf 1777753) (lf 3342703) (lf 9150666023434607001652))) (node (node (node (lf 581639) (lf 1144019866924777536) (lf 581639) (lf 581639)) (node (lf 16711606425) (lf 104457765781540) (lf 16711606425) (lf 16711606425)) (lf 16711983305) (lf 900803493189877784)) (node (node (lf 1812127763) (lf 1117021358502264916) (lf 1812127763) (lf 1812127763)) (lf 1613893) (lf 1859795) (lf 9372062965723380514840)) (node (node (lf 17594132414476) (lf 107756703236104) (lf 17594132414476) (lf 17594132414476)) (lf 7449747535) (lf 3293463) (lf 9150404814656219037748)) (node (node (lf 8633913990596238000266) (lf 675621311187435540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 50033349713947) (lf 1116976279532273688) (lf 8412616117599299239990))) (node (node (node (lf 1155085) (lf 1035937872303718472) (lf 1155085) (lf 1155085)) (node (lf 105015911276715) (lf 972885277557686320) (lf 105015911276715) (lf 105015911276715)) (lf 129207851638955) (lf 9150395792063801491480)) (node (node (lf 83418980732527781374738436) (lf 9372063007504822370404) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 5302198343) (lf 17114783975) (lf 1116998268757737500)) (node (node (lf 12819112095) (lf 891820483057057800) (lf 12819112095) (lf 12819112095)) (lf 16040845519) (lf 3309863) (lf 8412616116499787612212)) (node (node (lf 4228259887) (lf 7969876226739257507860) (lf 4228259887) (lf 4228259887)) (lf 14967054497) (lf 819749699509993516) (lf 1053942375477100598)))) (node (node (node (node (lf 1138821) (lf 8486403096093294919738) (lf 1138821) (lf 1138821)) (node (lf 3557187603) (lf 972859988790083606) (lf 3557187603) (lf 3557187603)) (lf 6778798116) (lf 1116994970222804999)) (node (node (lf 1695889) (lf 8634112164368642523208) (lf 1695889) (lf 1695889)) (lf 105015911309471) (lf 132507192090799) (lf 9150449835259330035736)) (node (node (lf 18143619768329) (lf 936830091722391560) (lf 18143619768329) (lf 18143619768329)) (lf 119310502125765) (lf 140203706269886) (lf 819749695282135084)) (node (node (lf 2617548835) (lf 7453151215494289850380) (lf 2617548835) (lf 2617548835)) (lf 48384216547348) (lf 3195211) (lf 1116991671688183860))) (node (node (node (lf 4630585349) (lf 8486403099391829803072) (lf 4630585349) (lf 4630585349)) (node (lf 65425170161703) (lf 891800691847495712) (lf 65425170161703) (lf 65425170161703)) (lf 1108016365720846534) (lf 136347495596039)) (node (node (lf 3288473609) (lf 1117021358502264908) (lf 3288473609) (lf 3288473609)) (lf 12953567392) (lf 62129789599792) (lf 1143997876692221976)) (node (node (lf 50031738740763) (lf 87964151709704) (lf 50031738740763) (lf 50031738740763)) (lf 1053955576127045770) (lf 3195149) (lf 8855473077860397006892)) (node (node (lf 1400875) (lf 7305604284502109274124) (lf 1400875) (lf 1400875)) (lf 8120901705) (lf 83571943604235) (lf 8412553067204515938358))) (node (node (node (lf 9739988966106397196292) (lf 1116998268757950528) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16711590041) (lf 936857579513495588) (lf 16711590041) (lf 16711590041)) (lf 1974473) (lf 6715389545532692463640)) (node (node (lf 14161191059) (lf 1035953265466703962) (lf 14161191059) (lf 14161191059)) (lf 46734412161093) (lf 2023543) (lf 1116991671687872540)) (node (node (lf 2214846491) (lf 93461709930504) (lf 2214846491) (lf 2214846491)) (lf 6375989319) (lf 3178785) (lf 7379562419573154644020)) (node (node (lf 26941055131661) (lf 6272586620770541846548) (lf 26941055131661) (lf 26941055131661)) (lf 50033282596890) (lf 102263909990428) (lf 9150485880549023481910))) (node (node (node (lf 80999653353768227677749252) (lf 109957203263560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 104466155454618) (lf 7305793463174249873470) (lf 104466155454618) (lf 104466155454618)) (lf 129207784521898) (lf 819738700702728216)) (node (node (lf 98966046916740) (lf 9150666053121420951658) (lf 98966046916740) (lf 98966046916740)) (lf 8486430125394151096454) (lf 991350) (lf 1035937872303685660)) (node (node (lf 14966579355) (lf 936857579513495560) (lf 14966579355) (lf 14966579355)) (lf 62127843418129) (lf 3244331) (lf 9150485879449511854132)) (node (node (lf 4228243495) (lf 8781623037976501747732) (lf 4228243495) (lf 4228243495)) (lf 1712289) (lf 1116987274648551468) (lf 9150611981338590085174)))) (node (node (node (node (lf 1204359) (lf 1116994970222952506) (lf 1204359) (lf 1204359)) (node (lf 12148170899) (lf 7674737329858134196246) (lf 12148170899) (lf 12148170899)) (lf 56631493189671) (lf 105559156588551)) (node (node (lf 1433735) (lf 8855491107652069310536) (lf 1433735) (lf 1433735)) (lf 140200551833759) (lf 140203773485231) (lf 900803494398197784)) (node (node (lf 48930482233365) (lf 82466593488904) (lf 48930482233365) (lf 48930482233365)) (lf 14564270279) (lf 3195139) (lf 9150422824656682041388)) (node (node (lf 15235113123) (lf 8781316788803793485836) (lf 15235113123) (lf 15235113123)) (lf 6376071239) (lf 3178833) (lf 9150611980239078457396))) (node (node (node (lf 4630814725) (lf 105558754033728) (lf 4630814725) (lf 4630814725)) (node (lf 135802505322647) (lf 891800691847594016) (lf 135802505322647) (lf 135802505322647)) (lf 16712081639) (lf 128652189450330)) (node (node (lf 5436219409) (lf 136347495645268) (lf 5436219409) (lf 5436219409)) (lf 13356277955) (lf 974931) (lf 8855464059666025971736)) (node (node (lf 102265185853578) (lf 972865486348091400) (lf 102265185853578) (lf 102265185853578)) (lf 44535388872717) (lf 3244303) (lf 9372062976718496792620)) (node (node (lf 90068884532267569981440010) (lf 855760899175383052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 48933972287513) (lf 83572212072472) (lf 864791189650931766))) (node (node (node (lf 106507) (lf 9150620994035402981440) (lf 106507) (lf 106507)) (node (lf 1116998272919437464) (lf 936856480001851430) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 61030076604459) (lf 8855211858086892765208)) (node (node (lf 12013756563) (lf 1144040757645852762) (lf 12013756563) (lf 12013756563)) (lf 46734412128261) (lf 8121147447) (lf 1053942375476805660)) (node (node (lf 2080595991) (lf 108856349163528) (lf 2080595991) (lf 2080595991)) (lf 14027448519) (lf 3178789) (lf 8412580087702768582708)) (node (node (lf 26391299309580) (lf 7231844334202947633172) (lf 26391299309580) (lf 26391299309580)) (lf 12913288357382577569822) (lf 9328820252) (lf 1116992771199696950))) (node (node (node (lf 79174300680324) (lf 1080973869248577608) (lf 79174300680324) (lf 79174300680324)) (node (lf 1564735) (lf 7674737355146901635140) (lf 1564735) (lf 1564735)) (lf 69826572574827) (lf 8855256894083166552088)) (node (node (lf 84022336846697872777953286) (lf 76968229961736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1646665) (lf 2089087) (lf 6040485916)) (node (node (lf 8191210140627843104918) (lf 999913472794427400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16174948559) (lf 3211569) (lf 1116991671688069172)) (node (node (lf 16040452267) (lf 720658406167543830) (lf 16040452267) (lf 16040452267)) (lf 6913040483) (lf 864790088797028363) (lf 8855491097756464660534))))))
set_option maxRecDepth 524288 in
private def p18856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102c23841ef83de0ab42a18589051929ae5b58a73062229aa5b5c305061629ba5b4c06907c202a400f813c96cf0f1c1fd4b658496043221ac165046a03fa219c433086a1352165c0a303250b2616582c909a915d603181f304c615d256ccad903652d260208b4896c70e341e84b61832e2b745afcad903612d76028817901512d6e24e851088eb124c23a4b3783e2066c031804d0a7e150c2b5857b166d2ca6020807e963b014458e4a9b82fa2a6a24ac495015115660bc8051165101e60c480790a6e156259fc36f167d2d661b582fc9537080454d4b5786d60bea5aac40908ed2cfe2878b3e96a70d7c5a34b51867e01e25a7c12702152d361af82f49697084c1334b49818601fa5a3c2bf05e92d160208082968708641344b4189fa0f2a59fc20109552cf628783e4965f2cbc1504b3b857e0bf259cc19b15c615cc59bc1b1037e08c413082a0966b03f40d84b3382f2042a598c52f00b52cbe1008510965b05e4068c0d102092cae2878201054d2c7e13f82b09633098415582a0962714bc02b42c58066015c298855d03110b0e16282c309a92c3e10882268b6b02c401d81db0b692bd61ba834095d30c7c17d4ad3822e2b922bcc0410af116d602f8af48b6701345694567809a159a28ec04f0a3916c60ac8ae8801f07bc00745af80ca2c4a2d6c159163d15be0ac856e8b570d2c58c405b8092016a02bc04900ad01660248058836301340d8407b80be01ea0dec063037904e603081388277018409d42f3809e0bca03bc05f00ed0cbe032832e836b01340da40ff809603fa196c065065901e602f8078837f018c0df433180ca0cc2290c5b10a41158e2d885628b4f16cc587451b8b66146a2cac5b30b29162e2c585ae8b47162c2d145a58b4e16b22b2c5a70ac915862d585a48abb16ac2ae451f8b6a147a294c5b50ac1004e29480128a4b149400945238a46004a290c5210025147e28f80128a37146c0094acf809a2b3a572c0cf00962b9255ac06b15692ace0358ab2866701b4199408380ce020a0e8c06b03a1072603581c8839701ac0e541cd80d607320e7c06b039d0bde02982f6820b0144082410d80a2043203ec06700f902060338080820f01440834a9580d22a5209ec06902790506034814085f3014c17c42fb80a60bea54fc2c7153d2ca61008b00964f13a42634125824a2c8a592c05102da049c0824b2381a20426028810895ef02dc57b459d82da042e028810a8af3030403fc06700fd1556030855485fb014c17e4555827606fc2bc85548b13169c2c445518b16167229ac5350b661542590c05f0162076c01d8076963f032c08880fe963b05b405445758aea06fa2a0c4e30a090f3e1e784c6836701340d9408f8a82023a372c38f152d1b6636c82850dc916362c6852a96270af458945678ace023a567c1f1159d165e2da8596866b01b419a453b8092023c29d85b30a56016c0028ad2866f01b419b4b1b846a000a58bc34900920af458b4b1980922c5e18482f28a8b15140474b15811e14ec2d9852b00b52c4e22f8330962309942634b0f8a76023a1d2c3a5098d2b4e56981b295bb012456e4b0d8a5e160202ec04900b92b7601a80568adf045c05a81ed0005003e156820c8007012400185a70ade06c4007800515b9000e02485330a9e000a2b3c5670369161e2d5858695c3004c0478ae10a3d15ee2d3857a961701440bd81068b27162c2c9453d8a7a023a2cfc08f06f6167c29d41bb80c606ea2bcc5ab0af12c261e083968a87150c0474b07842608a2582c219051609a2581c21304d12c061b180a895ff084c1134575811e2b842ba45738b6615ca2b5c5b10ad514be2d8852e95ef013457b4afd848e0aa257bc03300ad14de2da853695972b2c1054aef8ad22bae2da85748acf2bbc2b54527809a2bda28ec5670ade1474293852b0b222baa29fc53f011d2bae575805a8b1f16c42c74afb82f22be6028823d02152bde0cd81b28007015c00180fe95eb01dc1048af38a6e16d42bf4af180da0d740544aed95da023a2a5c5b10a952bbe2d8853e95db15042a680fe8b0b149c2c24aeb800e0bca2a4c5b30a912ba60258035016a045c564c057011e2b242954ae78b56155256ccad90acd2b960af80fe95c716cc2b345538b6a154a2c6c5b30b192b862da853c827f01a409f4adf811e14ec28e855703112b7607f805715b7152456cc5b30a55151e2da854695a301ac5684a9d80da2a7256bc5270add2b56200846095a715bc04785270a852b460fe81cc959f066c0d84acd84122b2e047857d159316cc29d4ac789c214120a1c06902850a9626c84f685470a9405182a2958b12642894ac389b613d2560c13502992afe1c583968757139c17883aa957b13942834abb871e0f4a55cc0fd04752ade2768512881f1354014802b081d2ad60cf81ff03952ace0fe81c8956313941428238955f0ec4556c38b07292aae00c802b05c52aa64e281db14dd2a9e148827695330b1c54c4aa580da0d9416383369547082c2b385b30af90bd602982f48a9b16ac2a64aa1885610c426a409b813602840174a9f80a60d9417a4a9d86ce0cda54dc36f01510e4606b83908b3f16cc2cf4a9980da0d941994a9786560f421c1c32b07ad0df61be8383015113e626e83bb09f12a56070813c9527081425c4a9184320a041334a8f871e0f420eec20503b9) (ReplayFast.packedGroup 6 0x25d409e814892eb024400a807e927b018c0cd851e8167014c17f893d12ee02cc5318978925b0bfc5a040b380a624f44bb812d05fe028404e80910042007c00a83e712f604f4171833300fe24b44b78975120e00f40594079829601e249ec3f300a60144491897907420fa44bd493b80a624e649c893d060224ea48bc30112a5242648483011209095e4ae830112c104b60968b9504ae007c00a83f313d2245a4dfc051124224961808924922f26fc48b412d84ae0fcc096830f13da095c02989fb13e127ae11a856e80f7076c03d412d93da2e5412b82ff00a613f44f5812d079527464e8811713bd27b617f825713da2d025e6c2310acd27b612b8b95060a0c2409683f313d92e5617f8a3096fb065c0d84b5183722a42598c48108492ae62408915850a2b1a12bc2ff0042007c00a82e304ae2cc407b825301e5095e00f8015122a03dc0798257157124560298b51122a0c444f54b5186160c0c4894b3180a624644f9830513dd2b660cd85b2958b069c115452783e2149a4edc9db070d2ae61db83b10c71298e1868a3112dd295e4be8301146225ca527c5290afd2936181895e948b0e1c010801513b528ce2b581b29463008400a82e294570ebc5bc4a1594860c2452249fb803e00544f4c12d01e5279e2608228936b014c53289b514c5279652c831314ad278627d85ce936f07dc58d4149936e28ac0a489ba936f052c0a289b693b7113417249d980a60144502811313c1275e0cb8534939b0e341ca4419834e10622c4c011000a16221ccc2db07160e624e0c30f143126fe02989bf06120c3c4f549bf80a62454180891293732b7429581af0b4d26d6029830706262542494c05300a2260449483a312f526ce27084810a0526c61428abc935b0a4415b463f89ce2e5229ac1ed0b65147628e81b2819b088413b40b38166058c0a483cd16a214d4066461183f206ca2d0cb310b41026e04d82f68c1b0db417b413985820cca066c0cd029204e2305c4f10a25180e1e6813a84e3018c030895b04e224ba2fec13507a5126624c85fb89de14422fcc2db0be7100420a45ef897e0e5a2f6c4f1052614522f2c2d90829178e0b78ba68bbf0ffc20a45d780ea0d122eac47d080a1182041c2850561010e02180828ba72b6402d45c781d22f2a274c4e9080a131a2e2c4ef1589170e1ba84b28b8313745be45bf85ba10520a3c2dd0729019e033814703ca17bc12c82510bda170410c85f301d608a2194c4df09ed0266108809884db0844114406780ce051e305825904a2171c2fe82110bae0266073822880cf094412c825b0bf20264011801701e2051c15a826d0b7e0ca4011801701e2019c13185c31322075c4f445bf856a008c00b80f100d601a42df85fb0b8a039c4eb81350c1916fe011801701e2019c03580690b7e26c42e1898d03b627922dfc9fb146608d4518426d8baa08642df826d0c7e26b22dfc5bf00da01ac1dd80fd0bbe06e413185e516aa174a2efc06b07ea28522e9c5d300ce01ac2f181a70c0629320a3c25904a20264036806b028e17542e985df037217945aa85e3034e2bfa2efc5bf0046005c078806b0b8603f44e6414784b617e412c82510046005c0788147037201b403589b30bbe11dc205861109ed26ce011801701e2051c194c5c313650c9e193832915c126ce0338069130a075c4ec49af934226bc11a89b48c23137c26d86109363019c03589c10292279a31fc06700d207640ea89b28c0726fc0eb8a4e828f01ac4d88603028e05244ed46039362019c035898d028a26e22efc63f0bc9173619584608b87177c30185c301da1732301c0e901ce180a2efc5bf0ba603ac2ef44eb89d62ae25e5c38b076a0e5a2fcc6190bf217ac09a8642945f03b411443ad89d603f41da83ac945b10040dc89d58656119a2fcc5f90bd526b6033806b00d226b451681d7145d17e62fc80670046005c035806904b209442e880f10c12039c4c289d503b2275a2fcc1e50bf110a621484d4944f0dc425949b180ce01ac03489b1144e052c4eb41e580d6019c0f24bc784322f1a31fc1350c7d2f262008416978f04d41344bc5843208a204cc023013204325e1c38d072d2f0624984bc833b06740cf84d4977f018c0f585428a3701340cb851a977b01941a985a69777065c0d54bb982ea09c40a14bb786da0bea5dac48111492ece1c683d2976308141574baf9336046c4c14bad818a03044cc4bab83aa06ea5d4c313061e2872579c03b15e52e9e03581fd0151033e06580cf13092e960eb819b03752e8e0cc81d903752bce19d81db00f62bcc1054ba182e603640864b8d86ca2e325cfc17504e207f41504b9d84e22aca5cdc463173309fc0db8274972f088413a4b9587fe131a5c9c3ff082d03e6069814281eb03e400c80f4972311fc2824b8f83fa0a9a5c6c2c705ed0bae1c5839a85c30b8400e82ea9717010c16082e29713086c13d4b87843608ba11dc211050a08ea5c2c40908e12db6030806516d92e0e26c84f4970308140ef4b7f81da05425bec3b309e918d603080650c692dee0e2847296f3137427a463d838a09d231ac63516da18f25bbc21304d92dd6032806316dd2dce0c082b696e30d841c280a896df10042334b6d871a0f5a2c8c04d0b22163c56b853f001606ca5b5c2bf062e0bd22c6c04300fd0a3e131828e8b130bcc2c6805a851b)) (q (ReplayFast.packedGroup 6 0x2c7e58f892a86830cac1a04bf581d609b25f9c27f0b692fc6277851297df081425b4bed88fe27625f5c32b0ba92e3e13d8b8f04ed2fa623e8b4097cf0664290857703750cee19d84b697bb0f445ee83d697cb0f641e84be385ae2aba5f0c38d070514d621085348b9300842e444d989b2137c26d87fc866b0cd41b3836914852f760998bdc97bf101423e846297bb0f645184bdb80d201ac13c4a3194622f525ecc1ff0a252f5e13a858909a92f56148851497a711444724b9b880a12145cd8ac68a5b0f6c2964bd1890212ca5e7c1d509692efe1ed850292eb0e3c4ba454188fe15025ddc133174b088414c8276972b088414c827496d309fc0664b41840a12d2598c27b04ee07f40e54b2b850a0aba593c22104f921c616e82db10e12c4e16e839a95ef0e045b34ab5834e24b2544c26d0fed2a1e22b877294c701bc0a94a5783fe09d2522cb990a09290e27685109483135c27b4a3f834e2c3a51ec405090a118251dc4010b7d28de0998b7e946313345534a238532284627885148aeb15d41cd4a0d81da0baa502c0ed13f70b7417541478716051a4dac9b50f59151e2a3851493e311ec56a49ed84f609d40ba813c93d3138c1ed850693cb029415349db804218b230dc0210c35276627282850a09271e09a8b76938303b458349bf89de10da4bdc20f12f526ee0b980d9027926d6142874a935313141cb498193ce13da4bfc3ff007925ee099827692eb0f6c1e84969871a0e6a4adc211164d226623f84851131227e16d8aae8313062444f4959863a0bd249ec0ed04d924ee261822892631c3c07688d0925f1204563492d81da08aa300c0210c01176e01085da925713b428a492988ae0cb248bc18104fe0ada2bac4c5045102be0b08574807302bc01c490989c22cc2308c2d90bbd0a3e0f9828e80f700ec03d460382c6180a2dec03517750eb61c583ac801f02ec00745af86a216ba077c34901dd16e60bb813c8b6f05f459545b5843609d22d6c177152916262358ab48ac71084177455b86de07fc0544467880a119a2a4c36b16d5151e26682748a7303ac5e5452d89c6140a28ec2930c15146e08b89b6894f2b6c02c44a581860202196c36903fe11b425442ef8b121472162c6510c9e0ef432a42578312227423e88a28313120423f889682931dbc43c80ed0de904be46582dd116904b60cb81f7036103be15d83390659032e13d82a8816710bc30640a1894a029c253407d838a078a03cc4db09ed00f610884c6806710843084021807a00cc01082ff00a201e41858305143a0c2428d8a2480f3014417f8927060628c4490403d87e60bfc0108033146201444df83050612286a019c03d125a00ca01cc03900f1011e2b481b0807b0bfc518803307e600840508257006600f405981ed025e24ec05d812f1276043c12c8159008e16e4077818a807b02840108033007a0d2c1ab83e712fd00f6050802104ae00cc097893b055a0aac0a48909016607b405d8159021e04b404e8091008e007c00a803d060225940658189028a01f449581d302862ee41308959033609c60dd857b177d032e0ac80470ab603bc2a5806300c216b44ac892b013f08c45cf403d825e24ec15680b303da02ec0ac810f0196011c4b88969057200f404f80ef0a7a24f44ad8189003e05145dc892e813f0aac04f809d04e2092c150414980420284059825703da00cc097893b01760564087812d008e017c0a5818901df155c17785a68167245c4a740a181420fcc01940a1804200cc184830505fe28c41f383a9150d00ce17f802100660c241858305014228c454240a1804200cc1d483e905fe008418583050a362a22019c021074600841778033025a038c02880a1026216dc49f8955004202cc118823512d605644aa804712c607b405d808f0aba0ea4494809f013a02440c58189055605141538b69126102ce2db81590196011c0598aed0176258a050c2ff0042028452b40b392aa07b44b140a180420fc41d48980806700840968111127e2e544b9830107ee25f2010c0b305fe02840488053004200540a480ef006629cc18989db14e100ce0778149025a02cc4ba82c5022600cc17f80530a3626d457b852d0a52279429c89c70626272229cc197004200540ed81ad08220b9228dc0a101222912162c0b70066014c17f805114420c4c0908a1f00ae14cc2c28975135201440298a1103da02840488387095e082c0ed8a0c81df0fd4077407783b6065c0f685b500ee0aac29c85630ad62eec0d882250462097a03bc1db00ed05260598053025a03bc1fb814909fa04bc16281131456173a168c20505650b1602980511382287a0a4c14906260c4453f414995020c3c54640ef80a60b1451f812d00a601441628a05019628ec07180b313b2027400f8af703da14ac2b98549086a290407782d1137605245dc8143147a09845d242d1825a02cc162805300a2281406580e313b228ec57b852b0a9210d4299858503da02dc048801500fa074c158820881df014c0288a050196038c4ec8a3b15ee14ac296854700660bfc0778a3114860b5c1688a370b7a146a162c0b305fe014c02889e912f60b140ac8a1f061e28c450c42c5816604b408e80b5058927a64f4815900a2014c0ae83e9144527a6059812d023a02d401989e91626156a4f4c0b3025a047405a818912f7027400f8053025a) (ReplayFast.packedGroup 6 0x7ec15cc99b175e048c0b6898683f731a402481fb130e05b40b5817102de260c4c2899d1322307c5d0848c83f7262c052810f18d2045c4c184fd18d6265405a8155009205e44c881fb02e62614030853f0b1e2ba41e582ff06420ae41794c6b863e0f2a574c41d08422ba44ca448d83f614040308155014a15142c583a9091a265420e8ae898d30d6c633899d02f62eba633c359069e0d544ca8999132e0c6c54f4c1f931e12c41fc8998974302dc4c74b9d95a626125c4c99b16d6264a5c0c36d05f92d961a482bb065d2d3e2dc818a9633265c2c889948b73043c08b81d5820a260a0ddc1eb03aa16e458c81ba8b3f0d342cf4b3d85fe02ac4cc8bad0636261c47e899b0246017258dc17d16792c2e22e81d095b30c24185899907da266a0a1c261028504060958127020104c65d6810386960d241a78995132e267c2178590820304040818130885b0c745a6412982522c2a027c9cb009e263c05f803500b614ac571898b03da065c0fc81b1133e08c41b78369133a265c5de816702c610b44c14a0b975a23f44e5803513e90ae615c899293eb02e402d49cb861223f2105c1d50415269e54f8994802301342a285b30aa2004419849a380c62b624becb9f1309255e1f6899c90bb10841ac858f0ad60bcc416c011006507e605f81f90612158a0cac1ed009a16cc2a18acb032a066c2d281d3131a122c5ce8ab308ba09bc59845d38002002c2e9482993062ebc58d480982f21ff608587c5825623f4185899a8f8705543e18b4f130d1f0e0ab842d97422612214c42d08511ee63dc897306122a123dcc301060a25f23dbc7c5105a0a043fe46998ff2217414088288d171a2c3e1828b10111a2e14282830f6d19c63e2828505061ee22d0c1d90d161a620ecc6710d05035e06b8c1e8243046c09081231395075e0eb81d903aa269a0ebc9a303ae282a19fc84d0dde03b43b3433d867e27d419e8998867f0cfc19c899686f302e42d08378928b04bc47340f7808a03da1bcc33906f119ce13d817504e919c633886728ca3134423580ca8c9f193c1dc83b50de5193e32783b10ca1208e3f688230502213a2e6c4050b9904c65b28130837301d40dc8b80920706140a64901871a2c4a033c2b500cd23fe480894511fe0754481494583ae07644a2406780d601a4123827900cd250e035806917112406480894303b6255a632c409005607145bd8b5506d20cca631c06b00da2d52139c27309a9318610b80e50451317e3c582dd0efd31760f681b298b722043bb8c5981da1be262bc66f034e1b0262ac70101d61b5a629c40b08e528c60b8816b1461309e61b8a90984b0c3c5374b0d86de0d9c1464b0182ee3092430c04910c1293e10a822890c3012c0278922841302dc0f58199006a07541048a4f035516e65868adc882b11fc2314403838a09e413a80df0b7106b62058c2680f7076c00880070ad214dc294807b035a100c16a841489231244146480b80d607fc58047c590c2202c14587c48ac70d642b14a17814212a41b78514941f07fc0e842fb86be0bea48fc91f0246045c50b491f98a6247a48ec91d0246283a629c11912c524764a58119123931460878106989f06740e44c4d86ce04e2625c19d15652c36586820893fb056c4fe49cf812602941c3491182f6042a088c9cf022224422c8c365058e0bf2006c59105e6003400885b298930d6c247437986920de2623c36706652b3605f834d1599148e15d803f0a452c560248b14833f07340e4819f08e1273e08e8117139d31162498472941f045c5074c43816e016a620c40b16f530fe1928470987b11b419b4c3b834e2e4a61ccbf7186f06dc0f1428f80fe07a2056c161051d01ee058807a80ef02b403b49b9809a26e2193c065064d2bb60258aec83df056c0f74b3983e22ce23f7c30f006e01623f3c56d0a62015c00281b28dbf011455580f28cfb19f43f787e70dbe0ed4617492b89da1444100892a8cfb19f45ff8c36894713bc2518512986f09744004c3588f612ca171c04505c52c060628b00986711142544c318a2607fc5ec827901be04f2617c38d072f03a41cb4c2d83220ada615cc2b10991d46141875082230474088891e8ce30a0c3384c1f983e219a615c3b1107928f61958a3c985307541574c27892211ca612c17d04ed308e46a89cd11c9281e0b980d90209246650389e31232045c4e94a07927e249c08e8a06927f0444089893e859b0b341994c0b8126302a610c2010959306e60d873e8477139411d4c1f90620a044024c1d85060ac2538c96114da0c145384c19871e0e2c45f40d781ae306260dc8f9037220c260cc80d05161f22345c2810d15286e403828b0f7d035e14282830f79035606a80d709a902be0cd80ae89730dd425c4a1994360ed450c4c1791a20ed43654c1587660edc43e4a1b8d6a0ee44404a1987621aa2490ca1b12420c2450c4c13834e1c6a608c09501260a9a607c2bf05f1301e16e8c0695532aa452a4c0d8e7e219c5d888fa9817025c1f248bd888a22f2604c2851761301e16d8874980b0b7416d886a979311f45e44bd985362f6413a4c03880a118a600c32507a10d0e037834297932f2425a81d517ed09c60f5827097ff137427b487385ba0b6c439497b84fe25ea5fec0eb135326a411449e793ce141a5fdc1a7044e130c20b4bf983fe2ada5fbc40108c5))) (q (q (ReplayFast.packedGroup 6 0x2b40e882610c0626741b58361132a26642108b1711f902b64cb899f068e01840b6804d0a8a154429f852f0b1e150c2d2845d170a02b41e6899d06d60d844ca899908420af424582f306ea0cba056c3470056006419882bd057626544c982e505fe0c5c47e80b500b900461a380c900520db41b78369132a26744cb83cd0c060af40b940079316013406c898500c2036c0b680c9005209fc0b0800701de05f45738011068e0db41b783690a8a26544ce89970aa20f3430182bd04c605ec1984011800e03bc06c898502c209fc4c5806101ba036c0b68029001202b420e8433132a04ec4c68175015e1174236899d132e0d5c1e68010827705840b6802b0336098c4d1852706a215a44cb8aeb066e11740df40af82ea11ac1ef84d4815b008c00f80090152001c07780d9130a262c06e80db005606bc17b80ad132e0ae454e40ad8056001c17b80ef01b226140b0898b01b60374011801f001202a40d7817d0b0e2b9c13f80c9005202bc0ba84ad131a13fc2858263015a135409d823704660ff41e740af809a002422e83df09aa11ac05743df8a160f9217bc00701de03644c2806102da05844c5804d0056036c06e8023003e002405481af0a8a15440be8ae704fe0324014899d05ee265c1e6860304c626340ba845d06330cc415e81fa85ef261419b82b9809a117423680af815e26320d7c1af133a0d5c0fdcb81132906be5c08995069626640d78351132d06be1c281fa82fb001c07780d9130a05844c5804d00c2037406d816d011e05f41a58349132a265c219859082fb00ac06d80dd000e14c406c898502c201840b6898b009a03bc0478023003e00241a380a9035e26742c1856d04fe00a45d68987131e0ab410684af02fa26541a8899703f61074293898d08da05d20fdc4a9095611a428584d4835f0d341ab899502fb10cc59e860c81df007c0118009015602e405483631331001e06c898502c209fc4c580db02da007c01180290012267c00380ab017202a44cc835f06c20d744ca899d132e108428083cd01de16a42cd8c490b5e05ee22e8175131903be05c899906c226741ae8997079a021c2b083de800f267c0be80d9130a01840b68161131601340d785450aa2150c2d2802b000e26740bd8421132a164417c842d132e0c644cc83cd01de264a0bdc50102da312422e817a800f06bc0158b59132a262c210804d01b22614030816d02c214fc297858f03f6244408787c5000e23f20fdc98b084203644c2806102da05845e641af86b20d5458c417d933e262c02680d90056007c0118009083a05f4277817b035e0d3c1ac8999132a0df45a641af88ba10744cf898502c201840b685430b4a123c280899d161a00241f2417b81b226140b0827f1316013406d816d005205ea0bec41d133e03644c2816104fe262c02680dd01b605b401484d5081605ee0ba898d0336098c0bd81bf08be265c4d1802b068e0cda0bdc06102da2bac29e835906aa2654552899682eb09dc0e8417386620984585416d931605ae0f6898e82ab2c6c4ce40cf8a22132423840b5821e002457c8bae80b3059c0b1815d130626144c380d90012049c083400991fa002405a8999019e26540528313061e2e22004c0b5133202e4004834d133a146c47e400991fa05ac4c380b5133202e44c5805900c20004004898502e605d44c18991022e129c21a405982d6261c05a8999017201644c581550a7607dc0f6899118de0174298855d055e062a0b5c0b5133202e402c898b02aa05ac0b788fd130a264403081f70a7502e605c88fc80b323f420e80cf132a0554052817b02da0bdc5c682bf132e264c032805882f7262c0fb81af132231bc56d848c82db10740678995014a05b40bd8b3b132505ee01b8c6c82db033c4ca8155062e264c01b8b1500ca307a02cc0371629001e02c800705e5033e4c580cf130605e44c881f7016a26640b68987017a23f4184834b05de10844cf80b51332033c4c1816d130e02f41a58173130a01840aa898b009a05e44c881f702f6267447e83090b3e12bc0478561014a028c20e84ab09fe0f7c1e68997162a04e401b8992819f02d44cc834b131605540fd8987017a0ea44ce817d02ee26444c280cf03ee08d40308aed022e23f20fdc17107522672059c3570166265205ac8fd131601340aa81fb132205bc0bc817502fa31bc4c38983130a267405a80610572155c4ca80b316a6263c4c981ed006e2b22059c35b06a6267c05989968aaf07ec4c8817d133a05e4163c3a913050ae618e83a9132907ee0fd898e81670b1c05941fb83f62b944c1816d130e02d40aa82ad031607ec572898302da261c05a8173130a01840bd899d131607dc02681550aae15742d387e706ae1074634899483f72b944c1816d130e02d40b9898500c205ec4ce898b03ee0dc40268155021e07ec15c84fd18d626541ab85a70afa263c007c4b3001d2b9657282b9022e31ce1fc898695cb262c11a81f718e62b944c380b516c22622639c54f15ae262c11a8c71825a262256dcadb00b931be0b78179130e045c4c14c6d8572262c0268155159201844c2817302ea31b20cec19d03a1146e4c5815502f605f40b889830a362642636c8291321146e28d898698d30d4c60fc591132d2e7605b88fc95d32dac4ca4ae582da05ac4c18ae5130912360b7817902ea261c5ce898283f7) (ReplayFast.packedGroup 6 0x8c025898e8047008c00bc007004a005c013806d132e0d444ca842f063a026a025c117010e022c0038009131615bc4f580210462264402e85b70a620aac019c55d169d008e4c388fd131e262c0088117010e022c0468007001215bc4f58231132216dc1558b71169e2cfc2ae841d0fcd0046100898b13d62642003c02b00222654003834706a20ccc4cb4007815e26740088995000e260c1d1899b010a00444ca800713060e8c4cd80af133a00cc4c58011132a036c4c8802303fa08044c7898d133e018c0cd85348047008c05c80d9133d008e0038983004603f40088995009605b429f852f015a262c0b685b3032e2622056c2f100ba23f2011c0db132200444ca800713060e8c4cd80af133a007c01180cb015a267a06dc0071306262c025816d046a032c4cf80b90a7e15ac63840cb8196262c008899502da10842b380d9802226544c5842108f602bc4ce802b003e008c004806300ca18d44c6899706ce0cdc0548c0b08de26fa065c98b015e267400889950056002405380cb00c601944c6899703fe0cdc4cf83e508de10844df86348197262c0038983009605b429f856b0196267c0ff8acf1319032e008899502da10840da403382b200ca05cc02b00c601944c6899706d230f2057c011132a001c16340ad95360fb41f780c6810b02e41f6899880670fbc4c34011931623f4057841d002208c40038983005608d40198991010a059c0ac815f01f626744c3898506d60ad45cf898d0a4e2b8c29580ac8067263c47e80cb015e10740b6802b173a00cc1b682f505fe174c29d403382da2e7406580af083a268c4c680071306004411a89910462267c019819501b20184155897c8067267c01584b1006503665ce8195041a002c51985808197032c0818998819700ac1a38958816b26445d3898c815f00ac17e835f133202e4003898300960d1c1b5899d02ce05b41b2899700ca169c2958011005603f41d082f913360c5c4c987ef11f900460038983005600441b5899d0742266c057831f05f102be008836b133a001c4c1834702ce0d7c4cc80b902da0d944cb80650096150c56b841d036a262a008c02b05ea262c47e80110a9a14c42a78ad705fe05b44c7808f988600140d8401185fe001c4c18011010a022c0af898501be03844c5808f063a2662047c98f02da00ac17e841d086606d44cf85710962168c1bd4011800e260c06480ff11fa0c7c5d740078056023c4cf80b503f6001c047899f131e08044c88b9d002223f4057810f0f8a049c02e89870a620ab42ae818a815f001c047899f131602bc0ff898d159e08c4004810a815f001c047899f1316013406c8985040226440ff898d04c6066c4c78b9d0022029c030816d005615a42b58aeb0a7e06fc1a8845d015d02d6003808f133e262c0ff898d131e2e741008991014e03644c280dd01b61074219813b1329023e047898e815f0cdc4cb408f811e262a056c05d05fe0bd2047c02b011e0d3c1ac8999085a2652047cb9d11fa004402680d9130a01840b6853f000e029c0158009011e2654210885d0ace08c43fe408f85fa0bd420e82ff0a75004600380a7012a03644c280dd01b605b4015801f004602140b18161133a264454d899f11fa262c047899515b2158a003c0dd01b600ac0088007132a023e55082fc806710b44cc400d932e10742c840078066267c011801f0012004405480ab000e26444c580d9130a05b42108359011e261c0ab800c811f02ac5d689cb0ac623f2019c023003e002400880a90156001c4c8898b009a03644c2806101ba036c0b6802b011e02d422e8033132e02b406581af09aa11ac328898d0462066c56785690ad62bac2cb853f037e04dc05740cb811e004405684ab095e002406c80db01ba001c4c880b50066265c011801f015202ac4c2816d019208fc15482a704c20aac4c7820d0afe154c3018154815b002406c80db01ba001c4c880b50066265c20e8433015a2652019c46908da00cc26a40b5811e0044003899101ba036c2148c20815b008c00f8009002202a405580071322262c06c898502da0d440068157130e2eb44e582ef11f900360308567001a08c4404408f8046007c0048011015202ac00389911316013406c898500c2037406d816d019200ac014850d0a1e13544ce8163015a265c1a98bbd079a023c2a185450afa2b9c56b85510c06098405781d1131a268c567841d046212a415084af055608344c740af88ba102c18c40ad88d20cda019c50d047e032a008c98b015e00444c6819b068e001c4c8804d01b22614030816d01920024019899506d60d941b6899d132e267c0b183cd08be150c0568555166e2b5c5678251178a1e4a019c0ef1332262c0578011131a066c1a3804d01b22614030816d019200cc4cf836f06d226744cb8163011e16cc573841f0846180c13283a48067066c1a380d9130a05b401984210ae2268c2c98163016a267415e8367132d03be0578011131a0d1c04b80071322262c06c898502da008c1af855906c226544cf899d0842058c4d140af974223f2008c0071322004411e87c280230d1c4c5804d01b22614030816d011e150c29f854515ce2b5c2c785510022267c057836506ba26544cc8421105a02d62d588fc815f03644c2806102da0d1c4c5804d011e2b9c2a285510022267c29f858f000e26440648029132e)) (q (ReplayFast.packedGroup 6 0x26240cb800501560254000800d0a562b8c0d88231001615cc4c781bb131a06cc06c898300062e7c4dc815f1309002e06c89831312065c006852b15c606c40008005015623f40248117009e261c2d382b5001500364c488fd006a03644c180050156025c02b8baf022e261c5d6806d01722ba44c9400b80c60184005898d130a027c0d8400381b2260c00280ab11fa018c0308089131a261404f80028003263c00280ab11fa012406c898313220594006853f0ad6152c2d3852b0002025c0088993131608d44db8567011e003c20e805501722cec4ca401191fa00dc008400d801a2622008c005015623f4003800900da015c5d680ae801b01944cb800101b2260c4c88165000a02ac47e8011130e2eb44c58235025a012c0068ae3132614ac1908a0b134d004647e80d91306059400280ab000e002408b82ad15ba00cc29840018002262a007c0d91306001405588fd0092001c0048bad130e263c56981ef02862612000c0d9130626440b28005015623f44db823101b2260c4c88165000a02ac04b88fd175e045c4c38bad131e00344c98b6b132a0c24065800100162d7c621400d806e01b41878b150a56002c57181b0800b00944ca800d000a0dac02c899c800b003447e80051306059c0ac899d130e003c1f78bae801f00944ca898f13160034002898302ca2644004815f130a01a40298167133a2a6c4cf800f133212c45d3898d03da2e7402e85330b0a082c4c44005801e26640088025132a014c4c7898b03da23f40038009021a041c118810f00ba14ac5718acf036206d44c68005083a01ac2c88b3b0152265c4c981ff0166267a02ec00f133200944ca88fd131e2e74036805d13260bfc5a3400d801e26640088025132a263c4c581ed11fa2e740428993006e0c3c58a85d300ca0032042c011004a26544c7898b03da23f45ce8049057e021429f8065132e021c20e85d305fe2a7a043c025132a01944cb8365167502160128995010a0bd4042800f133200440128995131e262c5ce836d06ca267c4cb84b100ca0be420e809b032a2642042c8fd131e262c00789990a5e01b44c98025132a0bfc18b808680db00dc18789f4801f003c0428025132a03740368997133e00944ca835f0012014c04280b501b62e9c4c6845f131600444c781ed0a4e15c42c5848b095e0e1a05ac06d132e0194012899506be0044029898f131607b45ce800901be268c04d80b481bf00944ca808501bb107417d409b8022263c4c581ed11fa2e740248007001216cc2b38005046208d4564809b1305036e4c8816902b626741f88986810b009418e899480db009400bc0db13290046008801713310046042899d131e262c0f68b9d11fa0364008804b132200944ca8053069e0d244cf899700da2a6a00bc025132a005c4cf8355132e036e18e8a9e802f02144ce898f131607b45ce88fd01b200440258991004a26540298017153502164c7898b03da2e7447e80d90022012c4c88025132a014c004834d06b60d4c4cc899f132e0804578401181b2260c012899500a6263c47e800918ce267c042899d069a0d4c4cc899715e20044639408598ce267c01289950a92264c04289990636022e2178bb6810b23f401b808b004a26544c7898b06920c3c4fa89970a5602142c840d9800e002406c4025800e002401280d9820e0404086404f8462001c004810f01f60752012c0251332013c007899e809f23f44c7898b130600944cc81ed173a158c18583a912ae266a012c2ed131e262c0f688fd173a00240fc804f06120d2c4cf82ef083a00944c6806b03fe02a4028898301b2032c03285bb1252265a065c0490b4e14fc58a852b0ad6001459a805c804b262c47e898f03da0d2c5ce830905de10740fc899f05da013c003819b01962644100802501b2260c5ae806900da26144cb816302ae0af44ce89870a1e04a4610808708ba15dc2cc81bf026e0cc206cc0070012057c09e8984804b262c0cd8063069623f4184898f03da2e7402480070012169c29f852b0ad601740d8810f01fa0092065c98b0336018c1a588fd0612263c0f68b9d0092001c00480cb0b4e14fc295856b00ba06c408782350049032e47e8309131e262c0f68b9d000e00240b28983019606c4571852b18a20172065c165130608c43e140b9861227d2059c371061e0cf41bc82bb13ea11f42958595065d02be2dc8986815b1594299409b821e0412027c9951312013c47e408783da2e7400380090a5e15ac02e808f021e2ebc1188104810b07b45ce8049083a174c2d3834f085e267a025c98302ca20a2013c409083500960838982801f262c4c78027130e2e7425d847b06e2002402681ed11fa26240cb80251336048c5b08add046214ac299857315c616140d98085001e10744c88b3f037626744c6804b065a265a012c1ed004e261c00383ed133a0094043898313d616c44c8806300c22634046cbb91309021e00380090256041a042c47b0402003c4c8402787f2266c5ce84bb06c60214013898d0a56021c4c5402791fa0d8c0038009075e0234013805c811b0c441858993132a10bc59d4087800e00245718527159e10741188b25130608d44c88201056a12a422e8b38810b03141b1800900d607fc4058b1d00a6260c4ca83f90746266a025c15d1779009e0878107175d00961ab8995063a02ca011c98711fa) (q (ReplayFast.packedGroup 6 0x177c222889683ab06ac0fd81d510f107ee40c881514762042004c00903df21d42e08868801306ac004887710fa21e419581ef10f613bc56a847b03f314440f8c3d9151d07be2ea887e83b317cc4434009835607640ea82dd0be6002445041d5912222141c681d50705076640c8a3b1029075e54c847083a30024445416589960b340b28b5a838f0ecc44d41ab838e11140e381ab101e21a443581b5871a21b443783ff04aa1dac10984e7098d06ae0e381ab102206d412d8832836b21dc12e86f30d3a04d40c28103029a1f3407382450ed906ae0e381d1035606d412d82dd0bbe20dc1268c270fa106ae16e81aa83a3071c40a81d11109075609a86f483a3074412d883483a3097437a86a1026a03a448141c788b606fe205849b011a2a644df41bb875e27320dac2dd04aa177c39384190ee106be076839a8357177c40b41a18816126c23c419d81860e1a0cac4d1044216dc239418b8086009a0bdc881180e224a078cc591101027624d8c40812310346234051893617ea010c3b31021005600a825b00a200840488015048e111c0c540918652014601080510c8e111c32483ff0c7216fc317405188a600864ed801504b213e42e4401f860a292200ac021002a007c02883c50bd1007e0ca8021002a0ebc1e289e1004200541e2801f075e171c3198ac30c71008600f80210c52005427e80210c5a0ebc561401f8042007c028ca2b002b008400a80510c522ffc00f4051802a11642238bff0c91007e22284470c59005603c8195003e01442e784570c9600540ce85f6802b024400a828e80a3116400fc07913b6095430081950b9205ec04e809100a2007c00a80f0833b05ec0288205123e0b42091c28118522a42078c1930bb603c40738123123106561258194833711f400541958336065412e83290c71066e0ca8329032a09742f48253127a181a0cac25d17fe18520c5c0790c1d05f64ae8a4d12c505ee30d817b08b2188a0bdc61b00f2111c310417588e211dc0ff8c4e81c307f4070417388fa04e4259416d80ea00020b5c38f0bf9059e26a816586ce0b320b1c38f1089058628983e481ef03dc20d415787662b0a0aac00706d22dea0a2c0a50665050e1c284bc8277066c0f881bc822b04540af815902ca28a208ac11502ae0584501411593fa27e2035c06b0ab5040608a81010dd104e619c84608137026c1da83b30d01026e33b83bb0fd501ee04d807a826f00a421b4131849a1b72096c135020504ae203841a82530b3c0134127826a2c1208cc1191219048e0c28121121d045636c810182021bc414586da801f003c35880ed0ccd0436073814c821703040c94107820e315407480e70f15041e35a865501da19ba081c2811685040614182810dc503fe0a28c1c81f71a2c34c40ef85062c0a070c4cd09a6067206fc4d108e1037619c8b6481b70a6c61840b181622bca06cc115127d02260448a18819703042c6400d801a1ee41858307060625c2006c00d01960c441868976819729fc189896e801b003454040b58406120c25a40b3850202ca005c0b50ee62ffc3d5800b07b21e4c1c780cb0f46097433683b90755032e5ff84450f5502d65ff84590f5502ce10c84ea801702d400580b30f5a0ebc06540b381661ea406d80b50f5a12cc24084450f45002e06e866d016a02cc36a800b0f561e1c07a80e901be111406c40df877e11643b9400b81ba19b405a800b0f59037605a80dd04b21d8a06ec7930f5a27a412589b481b7036c06e818f0ec602d43d687870f260f6c4f48bb304fe26d41418133019a1d4a06ec0db06e202cc3d48b670ee60dd43be40db8f0e19b42e386d481b31eb43d487a3014212044fb40cb97061eaa05cc38b072d02d605c83af0f0e1b543c980b5185e19b205ac3af079202d205cc0b907f6032c3d580b30f520dc4194874b09e230d428840cb816624ac5218363186502e60c080b90cda063c3b180cb163e1eaa065c5c10f0d02e63c38793071a1b5407480b9066a2c243d540b98daa1e1c074818114c6043c07a86d50f0e03a41fb8793071a1df419e839a816702cc22a80b596f21eaa059c4550f560edc54340af87fe1092006c00d1519027e076814c8137026c479848511ed026e23f848111e101ee47a88fb08fa23e201dc197009a076c01d805f0ad201ec29b85290a3e2c8463081aa811f01d40f0408d89360a32044c3b707760ecc34e4087808a0b9a02cc05903ae2692042c1c7034102060c28ac080df0ffc2df406d95721c72034c87310fe0b644564063822e0464485405d89de0f84250851080b301bc0eb8a0903b6284a014c2c905e9006e00d802901e5015e04a82ca80ab1dac16e876c80a70304040404f89de1452025cb2f0a2901261ae8332806f071463289ec806711dc1b48138804b22d445d8ab90fbd008e2498512802f125c24a4011830a0ac2007c00f0dfe039c3c0400f81d203ac369400d8f720c3c4bc400b87762e0a004c3b3028d001e0e28476800b034c09e400383b21684142828b0d0900064c5816b000a00040988001000a031c0018997000e005a001c0d913060d541a98002800f03644c1800506960d641ab8999175a000e4cf8023133900064c5800101b2260c00280ab012a23f400380091312065c006852b0ae62b8c0d882310016263c0dd898d00060ad44c385b100c20232001c8fd0012) (ReplayFast.packedGroup 6 0xc422d414d8e6a0534147c85b0fee0a14477423790c60a14400414d91da2ec442d41018d82231c46c8c2f0e1103ee1af88ec81630de436540318062095412983ca8063094412a825300622e1c11e80fb020100c6128825504a600c2043c6c90d9611fc367403180620a8c11e80fb010e0a6c00e8b4d047a021c04483548063021c11680e306d208dc1a3837b069202c44e78b49053a2e3c0998089057e2984537897314aa28744e289eb029a00c2058c37b010e038c189830d001a07b4215842f08622a9414784d500820e2405882c506ce1b0435a8b130d5d02c65428a55138a0b240588a8286930da400e807d06922d2414e8b4d053602245308aa9143a08d438e4367877e23543f5808310990d1e1a3836d0df2004441e429d98220e8c1c34237846e0a7427d4355854603ec1aa429b872e0a6c1b3439794ee25941858a7885370c44181896682030b8414d823c81f704041cb83ab01f50a6e151829b057f0f2c0448a7885370dec15f829b03690afe15f82d907860ca427d87de876713d440f86af108602cc3ef43ab81d2000a1d2c7c90d2e0c6c39243a3814e27921d0c5df0be623c21ccc095012e12aa1bec8d108fe235207dc0fb072e0e841cc437b86f60df446343a181ae0ef41cbc82314360a0c14287b487072ffc03d88f510be27643fd4147919e051c45b437d85ae0b6c459437b85b20b6c457429f95860a7a1bcc0fd10050db611b883d0fae0a14454436b903e22c4040884286ab0d544b54369940e2cb413b436792d60c1453d436580ea04d44d0436185fa0c8a1afc8ef08fe23aa1aec8d10d961c3c61788e2865b0cb445b4359917223b4479806f11a10cd616e88d0865b233c478806f11d50c8636486c10d5e28ec35a4313866a0c82186c32d061a0c441898a6c861b2584186895c865b0cb44b1435594fa0c3c53c42c5858a0efc1e18700853b0a9414e434f944a2ea4493431d863a1cea031c9ab00c626f218dc0fd00b1095e490831b124a248a07fc25701fd0d2e4a88303129d0d260068a9f085e0a321a3c2370d510cd619a89530622297a19ac313061a253a065c0cb03d102b605685bc86632ffc354432f85c20032196cc2514e90c864aa8a61061e299a18fc31f12a90bbe60a82ee803b00ac00e80f2863f29841828a64863b1cbc2fc8734860327a434f42f792ba0c044af425784ae0bda18dc30f060a287a18cc8d907b623ba01dc1970076317218bcb57176e290a18acb3312221452184c6c50d5e0bc41ba82d706290c1e228800885ef226445340b98df2220405c86a885e71c04410816b117d0bbe45083b1119d021e0228087005603ca0c4c70d0d9202e446740ff8312228a077c0ef01fe2c1a176c4d909ed0bae0c08b6683eb2dd456a8b6f03ea2f9a174c4cd141e01dc28942e7871e256a0b1c38b02c50a5e13d86730009048e0918b9282ef0a5c0bb40e18012225203bc26f01c100ce0198472806300c403b40db8146036a172c0650a450b2e1ba8a92826f132c09b42c9950a29bc2588a8a85870b0c163c04505d10afe16d82d90d590af616182e2853b0ef41e186b6836b2e0c27a84bf09be1a0c3f681b50dc5013e14e8b01009d0ae6148804e85530f6437242a78d8619e41428690853f19c43db41fb843a07ea000c0f500010a6e1e183bd0d650a3e06a80f2851708845cd4265870a0dfc5ae415789e20a7c0ab403980720782131c0e90bdd09064f488888283034c0a04083830a020a11fca2f110108f611b80091152206c3eb86f9024e222a11bc2a500120ca43ec41c7838e0a320bbc22102ee09da011c9bb048100862498021004508ce195838f026a0f5a010c0210121046e02c811b11fd083650b8512841709fc02741ff97fe224a0c9c097014a064a0ecc91d03b228e408d89fe83b32474499415787c6145209bc4cf09a604da004c00904b6002412c815703b107ee00d822e80d70fac28b4015802a01aa00bc015002d07c600a85e283df00545d340a9802a02a20a4c01506f900be00a802e81e31ddc078817b05d500260a48833001207bc0f8825d0d3907c612a876d0de6039c0c28011045225ec0a641ef91020764194824b0f990766440808909f506ae2e386ea8293055c0d5814883a311143514149829209740e882dd07160e541cd864f01da03a433141ab84aa055a0a4c2550ede052413687cf049e06aa0eac47d187107463b585390d35055e0048157071617040ea817b0bbe226c1cd81d118b507562e0817b0be622820e8c21b09de017424d840b026d071e54f8436836b0f041cb41ab8a721a820cfc27f168505961ec85fc82af224c0d584fa804307f40cf81651895002601084550011024623a8091188900860f78021110a074443b40218012055c01081b510fa2204195807910f612641ec83d1097e13da0dac2dd1476228460a89cc835b0cac56a4021804200240da888100f221ec24c84910b8a06b41ec832504fe06dc1e884c504cd06d6004844102ae0b744e685df038d055e010800910f2224c1c6815711220cac1c18a9707b2126444784db080a2c44233415791260e340ab888f093212441ec8c0083570ecc4494021902a206c409881105ba00844e64009801206ac435880f10d211140da41ab835607540f88877180a07620f8c1d5001207ec1958ad508f607c452141fb83aa06ac004887d10e2))))) (q (q (q (ReplayFast.packedGroup 6 0x109c25980b5006a0ecc01f81970c760b541b98ae08093090c001802103d208bc12a8049043e13340f181b700fa094c5ff82510142083c0848059018e012c060808512320ab404d8121126a08d448d4059899a083c1f3851504fe012e13382be80930084117821f03d2090c129825517fe114c013844d019616340498105005b0f2c044811112321aa418486b4804300845c3821b0486000c129825517fe0944024801d005a012c24984bd07d21442025c04b06b101260108b870436090c001825304aa2ffc12884c9003a00b40258359092612f402484708097031c025827f04ee034c09e8b010a2e11ec03683551682177c39682dd0e5d012e5d880b1056100b6013845305c500861288bff048609541298003005a008409180e300b602b45a2822d009604940fd801d0722035c26a80a3074a23fc02c80b3022e0302051c1c91566162405180a702c2146202dc70f105e1b2c02d8864824709541218003005a0084025825117fe094c117821f010304240888081018d044660b835c810302040598181055a0442059cbb1057e1984059871c82230214060404b804e114c025822d0579012e20480270486012a06bc081018f035c42d408185620b4438f82810e3900b6266822f01c6094c12a8bff04a200b42f585d10c3218940408642815b1c9438f86610da20204398405b8102238a016c0ad099a08bc12180030992094c128847308e200b428b801d00b502b6266822f168a09445ff824304aa094c00181410a1a049424980ad0302127c24e850b02fe02a406380fb0292116a07dc02708a61b7a06bc85f108601bc426402d956607f4150802d0289030634482810d0102c616486608107020c42140ad815a1c9438f871d0da204b439840ad815a22e41688842815b020c168870f11c602c41b2882e81071bbc3e4880d10ae01d404140a588b607a45948b49012e0d82050c19301820fac0f88514810b04444ee893702262802041c135135d012e0018251045e134c266817505820ccc62680a50095016e2858c4708e101161ff8426806312045a0402589de126c20585fb17e20f8c21b82a1088e2a7c0fe81a08043124c0108510800700942268251008a00c4012825501ae094c001844108ae08f41e1829e808b0944018802504a60954022805b0106115c11e82bf010a309c37087f10fd60efc6174085984e1a02041c083008a095402d808500221b82042c083008a00c402d802504aa110404280110da21c24091870a810b0044373408384a6095402d8031008a009434486810d82198422081230d89016e012844105d90116022825104aa1bbc018880d10ce1f240938856808b094415283290f9500d65e1839d05ba22c2018c025089a009422b825504a2094c5c380e3011206d4018829d180e0a6a018c6c110b61c241478010805f2cc40178004803f24e450a830f003d00be05181cb0ce50096012825504a200bc5ff803110ca23ec401807b13b100c61288255005e2ffc0188025006a0db4128803104aa00bc5ff80d7008900d65ff80d7006a0c32018c03104a609540178bff00b61b3c388818511f2009403d88f5080a0b4439f81e3036e118a036c6c50e72020c385405b805e09445ff8255004a01ec018821b00b609fc11b828504ea1fec0db8c0280b700bc1288255008b009401ac92f070500c6128802f17fe0954431802510be101443387c909ca11fc10d850504fe09d40db8414804b10f4012402f84a20954129802f006a00c4365886511f620bc60e81850e1d00d6128802f04aa00c406b80351062219c402821917621cfc0f181b704cd00d61288255005e00c40128453087a009c129803501ae01140f48b8b170a0e642c6404597621ce41a486d0806b035c497885e8063009421e82ec805f00940138b87008a102410d808518c6114c1298aab003a00ba012c25104aa0d1c0128bff00f601b406b803111e62b1c47d4031868e09440128bff04aa01ec03682a301ae028401880fb14a2074c17f8225029a29a452d896d040e00d4056805a829b0954128822510c6216c5fb8a69041225b207dcbff029901b61a38251004a2ffc12a807b00da078c0db80fb11ee2fdc47640fb84a209541a3802500da078c0db8bff00f603ec47c8bf711dd03ee1288255068e009403681e3036e086c5ff807b01f60d7c1b48bff15722fdc400436997ee23c21afc8eb17da1fda07dcbff10c62e6c42f406d97fe01ec03688f310ca200c48a88fa80db03ec5ff806d11f223d439f8be910cd01b65ff807b00d90d2655c86810e3a020e0c282d080db2ffc1a48083168201b2041c86317921c92012c025068e094412a835f01060d9c1b4836d9062219c613880486d3035c49788651006309c417436790be1fec613882a86bf0954012834704a2020c0a6c0d7029a30321aac7351682216a0a6c0d7029a0d24497873d10ca200c091882e804b01f4012434990be23cc3fd8c090e71020e1a382ec804b0d1c129825504a22e1c071808305da235401288ee8107038c1768083029a009601288f300de22e2012c34913f600921a4c85f00de210a1a3c44700610c4e36088c70b8e1c22186cbff1062219c4028c1b15210b260c286d081f72ffc07d87f711de276442d42c580ea077a15fc6e70d120044406429d8106235214dcc23073a020e38087eb109a020c35a403184aa) (ReplayFast.packedGroup 6 0xa1459582b1040e0532086c0fd13a5035e09187ae80670384086803308a210f406b88a9114202cc43a8a3d111500ce228815f089a2ffc454816701e6009c01981610e5100ce204803282cf10f406c4161848e2d0441e415f88a22ffc40d86f90297084c11f410d81c21f6422882a50fad03860ff845501c220d408687cf17fe0924449410d81c220d4128876f04221bd4517887881c3043407087cf050a03cc31382af0562081c0018ab9029a1dba086c0030ede0384086881501de1bd2086c10d04fe0384079892f0296223a0a6c21113b226c45878ab106b605744eb414b97fe052a086cbff1126092441a824f0d421bd40668133048a0614086876e8297111444940978522025a0a4c5e505b20ff404a408989da02220a3c29904422f5c54a8ba4828b069c10281e10456052c16841418b5a09ca09dc2f10772040208fc19b0f5d0346068871c8237047c337811b0276198c22c814082771074332866b0276050603c866e827719ac22886110cd1047e279811e825f1c5439780fb0ae900be01786c8825b1aec45f83bf1115049e001877680470884011410587ee041425e40d181a21fda092c0030e9900060838000824717043c4412182662da208fcbff0cdd046e222866a82330dbc054401583de00540b0411592621eba059c115023604844658119105602cc09188b511ba047c13688f10ff62eec5f0412391ea02cc090870b11960464415811f145e23c403d820f0982291408b41219196239c00187a7016604bc2ba411f825215d208cc00302321e9a08ecc371695046e465845711361c2c00187a701da237445a82d712d1046610980b3045100160db800507ad045e49d8462822b000c3d340cb89c611fc5df408b97fe041a02bc08b08a2041408a83fb00ae0b84006825d04b6032a02bc2ab04ba064c02b844509550456045845102270cbc004411188920022082cbff0209042637080ed0fd50416226845708aa110408282e1001a115c0454105912621d4440806f11350406118810f01fa13f401581010b3a04944bc8a4b023a27ca015c2ff181e0be417d802b02120d3a080c4fd144103ee058871481ef310445040f381e62ffc45240f3860e03cc12088a681e70c1c45380f30faa0a1407b40f9881200cc01340f784b620ea079c87f00061dd412785390d4d03665da889a81af13dc15284db113903563a8875681a707b45be40d1834e000c3a740cf9232048406780d9023e246a067c1210232243a065c68d035620ca064cb57176e1442063c223081d030662b866081731c3407688ce8167232c076870a81631cbc07686d0815b0b6c3bd40ab844218f2044c2210112029e11082990c7902060c68080805313c424d8447005102961ff82e68147115c00440a193660e7c484409b84de065204bc1c50806151a04ac5c315ea11ec61f40898532182c52b820c810b035407b4083852614740ab8c2d003d02060c8801680670714019406d87c602a202dc1db1391008e011827680b32364475804f8dca22ca025cacf15de04ea017c6bb06561aba014c40b038d007e24f849d0151007614a84a2803706dc002c32516a9000e121801f088a094c025821b00b20a5c00d801f000613bc00e839109aa102c01781c1080e2c8c4a1841d17fe017402782c3000a02a40558447066e0f2c044802900922a0452a8a1d146a2a0c537835102be01844eb8a6080b32e1c025c01f088a007c121800300b6094c1168bff009606fc223804900b1016e5ff801f0486094c001804b00b613bc117801d05860c5402e806d088e0c4c024823d01120bd450e8a81031217e41d482f280db007c12984470795016e277840b00a2059c046404b887a007a024c37b02f5010619a88b8806b1b14016c06f0d69008639788af00ea1c0200fc01f005a090c001825304aa0084226845700120f2c0f48b490069008612a8bff005a038c129805b00421abc35a89fb0d8100865ff825504a600b402d835904a20074163845b004208b4121804b008201fc5a4809705fa0c8c18983af009201b40db829680db0cb41d08bf708fa251202dcbff04aa007c016825308a607a41e58089169200d405c404b83d2007e1218003003e113422b8009005a0084129825517fe0b841e5808906f62d14554831c806b007436f82f90019007e121802d024a2ffc0108255045a038c1298251168a07ec00f845306b200bc18980ad006a073c08d8048803f00745a280e30dbe0be4017804b0282007a025c6cb0cc21a5c35782cb0d51007e056801f107a228440d8b510fad007e056805b003e0e94025820509720daa00fc1cd15a20254053805701060e1c1028257003e29c408b82f6805b090c001802d089a115c004802104a609545ff837b00b30b841e5808913de25cc190811d0226291c2ce8a1c80971b8418d86d0805b00b4117821d170e0084121800305d2078a024c147080217cc4a281730dfa22bc13183b2806b1a2433086810d2e2d44364402d845e087c2668b870042090c001825304aa2ffc12883150102114c0168057041a05bc1504021804207a4121800300922d245e08bff04a600840f1804901f6095412181e91652024c068857900fa03e40e182510542045405580970082000c07980c9003a0ccc163807d01c6016c06380a505fa0ebc1f3886106ce040428a80cf07fe177c26b847b082e)) (q (ReplayFast.packedGroup 6 0x2543eb80db0e522e9414c84f1172a029c45080d9036e2204076811681b311ec23e85190166101c0a0407f9036036c394806b01e622a403f847b08fe03dc06c407f9036036c394807f00fa228203fc06b00fe20f440d80f101c222a406d80950fae0884079862b17ee2b540db827504fe05d428485050562081c1a984c1030609c40d1822681e30254112841102e1036e04a87d7044a01ac03f883d01e6074c0a281710532055c2788146812b084411f407f84a21ddc37c888101da09b412387d680d72204226800301e1019e5ff88c704ba11145ff88c708b209343f180090d66230c5ff813b118d0086520800309da00843bf806700d61e7c5f184530eed01ae010800309da1dfc27780b300de019a010ca4100d6008401382cf08a613b460c8067035e1bf45f186f880d713b427780b300ce13c403587f700de1f7a035c06709da306427780b309ae0844035806f145e1c22035c97f116500862788bff00d613b460c84ef0166000c26b8095095e00843cf87970016047c0d6877e80432ffc059802100fe00f43fb407f97fe02cc4bf8bff00fd02565ff84ed00d6025447b88ed008217ca04ac4ed17fe01ac033845700120124557406b889a13b427780b300d623dc20284ed089a000c06b84ef01663064278895b100501ae276806709e2000c035867d00160844517870c80d713b460c84ef016613c426b809500d6101401e409588fa000c3cb85cd0efd01fe33e806b8fe22fac3ef406797fe13b4001878b00ce13c43f58211089a234460c84ef0166132420d82cf115e114c44084e9012a233a033c00309da13c427784d7148202cc60c878b0fd625fc4634019803226b2010c3ff080a23aa00cc18f05222f6c0c8801917aa144c06d81188033096c5ff8191005a28c400184cd154e04f400c807f020e00040f48bff1796008200fc191056a019c0c6801f00d5044e41381a70ea901b65ab8112803b017400e829105722f6c616806c807300e4115409f93b226c41ad828504220abc1588b0f156202ec0ae81c6811304cc04f4079811201e42228848817f02fc1a681c080f302240e1807901132ffc42640798246213c001875b00f210740e68163011230ec391416380061d6c403821302c618fa091c2a5109a073c09140d389c212041ff8b9301a6109a0e7c079109612042e1883e839b1bb40e6884d0f7e000c3ad825d01321a3a0e6c3290f7d01e622a884d088201e442441c388a2211a091c459106502f605e81ca808f070c023405f80be048a0e5c05f15bd072602f8acc838f017c4eb401380be004a0e1c05f0a3d070602f8542837f017c29241b580be14820c4c05f159505d6157883c802b0f8400a4005826a00145bb40ad98a602ca02ac05505b202b20b0c11104b621420a8c4510d71044608880a31156184445e4111913e028e0a88bff0146062447140a382922ffc051844b0222222a0a8cbff0292054444581b502c205d40e081bf1049070622988d9013a02cc458806f117d05d60a481b502a2238444581e3036e05d20dfc705138222fa0bacbdf02e906d60a4816102a206d45ff888a836b114c0da88d9088e01e446b41b597fe1cc40d38b9302e905860a880030f2e1374001815109ee1e5a0a8c459060d05260a8814911c905460a8888d088e01e446f415f971a2e120a8c14911ca054427d41499182052422888da82a3054446d83b717a5054646081498006052422c815100061e620a8c88d05b62834383414991821c1c3cc80ed13022392043c45902c100d6387870d08fe1c42017c2cf12d100b601686810caa000c08d893d0d6900b601682470d2d00b601686c10006046c32a86af140a1ad2016c151006a1b04257802d0d921aec357802f15aa11ec043847d016603a615485fa818310545cc8b90806b00b4364802f0baa03a2016c14901661abc01a802d0d8100d635780c10d9600d40af80f908a61984165814c829306d406086cb0d5e111c0a4814c81831104059803502be1abc06080f90d8218440df40c1889a1984001811b18761b0201ac0c1006906fe22b86a88183000c08d81c115fe030408e8283037e1b3a01ac6af038200d436041c18d5e102401382cf089a1b2c04a84530d5106d621e86c082a3113436540e9887a02ca032c1df06761192030c77f0dae01d438a405f97fe000c030805f01d201942f0860516fe18c2074c15100c2017c2ec81b50bfd0196001806100be01940e0814f01d206142e541c196da1772032c25d00c906d65bf861c82a3096c03240e980c2017c5bf815101d2046a0d5c29117e10196320838f00c201941eb419b97fe01220cac3c309e905c6019877681b3036445440b7816e07b455180d2828f051c289411982e204620c9c40b085e075a015c10f01fa0bc41dc802b14422c8c4f9418988b203ca0bfc31f06960c441858a5c82fb000c06b417b81d615d20bac447016505ce001878482df29ac0be416783d606645d541618006097a0afcbff0d1104161fa8104829b057c0a680f282bf0cc412d868d02be0c1c355844515721a8a0afc15f0cb2000c08d83070066069c5c981d082bf0c1c33a868d00061aac0af86870506047408d415f82be1a94055827f0601057e19884510662096c00486ab09c6002435580e10d1a05340798bed0cea11fc2828bf704fe0a0c0db8b970d0d053622a83308247) (q (ReplayFast.packedGroup 6 0x1ea0b4cbff067d058e5ff860882c32ffc309415797fe179a0aacbff0be905465ff864c829b2ffc406414b97fe22ba0a4cbff0fbd051e5ff872c82832ffc3bf413d97fe22da09dcbff108504de5ff88b882632ffc37e412d97fe1c3a093cbff0da1048e5ff870c82432ffc3b3411f97fe1d5208ecbff0e9d04665ff878a82232ffc467410f97fe1f22086cbff0fd5042e5ff872e820f2ffc39e410197fe1c9207fcbff0e7d03de5ff886681e72ffc47d40f197fe22ea073cbff1061038e5ff880481c32ffc46a40df97fe207a06ecbff0e3d036e5ff882e81b32ffc3de40c997fe2082063cbff0c2d03165ff87b281872ffc38e40bf97fe200a05ecbff0ddd02b65ff86e681572ffc38840a997fe1c52051cbff0dad021e5ff86e080ef2ffc380406397fe18da02ec4f1053228440bb85c5044209dc22685ad018e04f2011c29909e2008a02dcbff1002200c23f880480532ffc3d9802901ad001e26a8155059a001a02cc3dd0179015e0da857680930b5c004403b87620022009c7090076231c076805700260e3c0074013801e004c47783db0092138c1e885030a0e0c9423d827f157604cc06f8276809f27a400740498026003c4758319009d004e384801300061e7c4638a0d08ae0122009c0030f3e018c42d800f00ba209c463838d01da22cc32288ed145e2834136820f042e085416f82d30fee004c51182990c1615441ec847b152e016402d80dd0c7a2fbc39a406d864e2f92031c70904b2000c016879f048e039c544405d80061e7c4e088c680b72d8c4634057960e209a01dc0030f3d00ae5ff88d0801b13f4043825d00ae00ac22c800908aa1114126805d001a00ec1b18063033a016a031c7370e3604ec32f403b948601741f4800c80571144257825d00ae003c001806308f62adc5218afb07c21164222824d00ba02ac004800d018603140b7817f00b600ac08d865b0cba029432b402b8146033c0ec80e300761844015871680c7289c006805d88b202fa02dc16f00b601744a381db1209017602e81db12160c0c483405d92920c0c4a5405b80ba0c44182805b14b10176554830b14a6076c4e1400d801a0c8c004405780ae07a200ac3e3002900ee01d83b900c5015e0f281e309fa017412e845908aa11440548077018601b402b40a9939e0f8c02b4077815a01dc1f08a4306c60fea03bc0a903de2fe202ec43f0886017421c82e1033a110c004805d09da0034217819308562adc09b807709a902fe2228316815b096c08540ab89da11642228009070e03240064087849a097404340a38e6604ec38c405780ae290a043c25b010e1144170409f81a22e4c3fb4037844200da04ac4930a2101fe1ad81ca805311fc00540258052009201ec47b090202b2007cbff00fe1c1401e800f015502261ba8008801f092c007407f84ba003a01ec003001e2ffc3cb824f0e8e03645ff800308aa1e5c007824b17fe115403f808902921fc401e841d013d00f603f8089029211345ff88d90fe200f40594089888211345ff800f04ba236427f80a301661844458407f812a000c3ae8bff01b6215a007c00f17fe00b40a8800f0d622ffc01686530006046c506845900230b6c004400f801e028c1528011001e02fa008c0030f2e003c051809510ae1c140738185183a209404c87f100220484481400f80fe000c044810f01e2000c007807f05fe038409689a9117d03c603f870501c313740ca407f80fe0ee4222870305e2040409840db888a0254429861f08aa1144126885502c221443e08a3f023d01fe2e3810f000603d403f80e709fa025403c81850772278c126859d021a1f8203fc00300fe1b4a06cc0950eba1e5422884450f1e1e4455c811081ab02ec0c440d3807a027a05fc459001102561238094815702ac45f4095812a2ffc12d88bf04b61c14055c93d0fe10256001825b01132ffc3cb407f8b8e1e02035c457001100ce36680eb11a50026001806b04b6036c004807f00d600cc41b887b012a09fc14282830fa2205c127814d0dee061404480cc812b00cc41b806b012a1f44127814d00221bda04ac07f006621ec04a8bf50299025612e806a801301ac0198451088a002444e407f8066036c3b8404585060472019c07f008a041c20e80d901e603fc04a81b7180602ac01980450fa62ae441c409583c60252055c24d00d500ce083803300061de2019c10700661f6437d8211015500ce083823100061de40198107008a228c04a806b08aa07540794045812a01f4022810700061de440e821300061de437d80ab945e220a022c04500fe0364079848109c202540018757157214143a1827f01560352022c0d901e203cc24084e1012a074c5c98bd10a0a140c0d18169008a12d402681f7023e02fc02f8ad70361025604a80e1020e048c0698c3b0e55034e07081270be2048c08c806b007a115407980f7090212d449780b5040e034c1448ad7038100f627083ff007a08ec1d389b0824f038461d81238232000c08387790e2601ac22a803101e50466035825b0231047e24084e10a0a12cc2818169008a12d40fb81c882331c8404a80e1000630ec3ab4107860e01aa07bc3ff090213842128357136503c604a80e081b7111403540d988aa01aa04ac45100d501fe12d806b97fe049c03586f880bf2ae402f4005871e0012035c14b00d603cc40d807f0012) (ReplayFast.packedGroup 6 0xc2048021010a014c28a827f1762049c08580dd127a288c06140538316003c1ec83e907a20c945c2847b1682051c093810b01620cf4506401b801e000c00580d70242012c1c780a900c20f6410281df00360f42002c003001e0014051812100960e3c0b24005801e001403b8027059e2734229803a800b0014007404396c60f5409a8076806310f4018401f80060482000c2590001007601d8abe800303d412d801700ba007c000827f048e0adc0c080528003007400f825b0002017400b802d01ea091c04c82290456038c26080d1089a016c282401d803e096c00e80f5003217b40484001848e017400b825b01ea00041b8801f0086030c0a4822b0bae04a4068404382d6007e00e825b0006007c48b804280a709b407e81528003005c12d802d003a017406c80530302091c00180f50002007c13680fd818601d40a440d9848e000c07a83fb075e0adc13f8043013226a4086405d84b6000c05180f5048e058a00bc24704b60174001800b002e03d41368229012202fc07184c3041e1304060811080bb000c00580f5048e0064048401d84b6000c00e800b04b6091c0b5805c813f2c4c0ae405d87b203d41f582b7160e09fc06c89ad13ce038a00ec25b048e00740c7844d002603d4562805c803b091c12d802d0006007404f8141023a05d400783e30032244408f80fd0146018409f8233026a02e40c589a082eb000c12d809f00c2091c08e80c509ca00741ec850302ea00a204fc25b048e05ac04f417584b6000c0c58000813f0f6407a80870292030c03a809f160e006406c409f81ea038c4f3827f16e6054a00ec25b048e05d40c780f504da027c58380b3003a03620c7c24704b60f640168003023a0eb408c41758006096c12383d9031e09fc0ba818f04fe096c00983d901ea279c56280fe831f0fac15b4175818a2af408e416b81ea09b2048c0910451058e136808681eb096c07a414f80222ab2081c0c501da02aa07ac00304b2022a078c0d701120502067c13708fe03c2066c0030ec1007e08c800b00c2050402581210152028c2e3811b02a6063c066801f16ce0122066c371094a175c0248393078e26f2021c04b02420334005804300c2050406780d706e203141a2892f02c602ca067c3710152028c22683810026050406785d68087053c0258121001601840a08119003e0124081818f00a6000200fc043031e007a021c001011603d4021805313bd053e0c0814f089a004c0b583fb001e0ebc08c8175139905ae0a7844d0026002c030814106e20e040678344829f002c0a0804b0242033406281810152028c06b892f0166053c2eb8163828204640ba80490876004a0a7c3710112040e1fd8b67075e003c08c808b178503362f6811d001e028c0418291178e047a025c00b0152012c06b8bb1001602a402580d7040a01840ef81b704fe020c0628283050a047c5cb811c8107008428a404b801601840518015018a012c0a782b1026609fc1418285019a047a025c00b089a004c0308141014606040c2811b15ee033c08c834506e2007e1fd81bb001d002e00f8121009e028c065811f03a6002c041845d001e014409a80b3020604742788a110a2209fc23d826904d6012c26184c1084d020e05180cb023e0f640b5800e8017028c0a0800b001e032c119811e803f003c0a080cb023e028c09a811917c2002c0b1804f01060474065811f003e067c15b41ab888e02ca004c3bf001106761dc800883370bc400440e9802a0832033c0671191032e0cd80130282032c05c804f002a035c00780e9016611f40d640e98282032c05c800f0656066c00989f1009e032c05c814101d2003a0cdc1890282013c00a80d7019602e40cac47d0b9a003a065c04f013a03e4059801302ea177a027c0cb01ae020408f80cb01ae031400b81210506013a065c195001e031406580b903261204059828d064a25d2065c0c50196003a0cac47b0327003c29680c483230a2c0c441798312004a066c0cd023905c624d81aa82bb114c0094031806202ca0a1c003014504f600180c48247011405641058c220022067c2d9001101ae16d806a8123084c10880d880bb09b40614015801a00540488003028204c40a589c1127a037c02e8148812b2e4c0594091802a0084006800f01720cac0b8809117ca1442048c00d001e02e4195844d13e2004a00ac4930042025404881430029024e0a081a7028d0206226801303c606dc0e280810702066c2f980b8810302e400984bd08f62fda00bc017020a0ada00bc0cf002e024c0f184bd040211ec2268013036e2fdc05c8bc1038a2bf200bc0cf097a11ec226845705c2066c128801303ca078c0db8bf70172020400b817904b200b404580f513a2244a067c1e506fe0e140f181fd03e2099412883f304b200b407a80ce822301f405c40bb840a12e400440b980060444091800b017226a41778453027a2814009407f89c60abc15885070a72141405d820302ba01fa0c6c44d17f6004a0c4c43d0165004e5ff8012807b2ffc01e409f97fe027a089cbff022501865ff8060806b2ffc01a402d97fe00b2068cbff01a100065ff8000825f2ffc09740fb97fe03ea084cbff021104565ff811481672ffc059417f97fe30aa058cbff016102e65ff80b882ef2ffc498417597fe317a020cbff008105c65ff8c1882df2ffc1be407b97fe)))) (q (q (ReplayFast.packedGroup 6 0xec23f803480772704073403581da08ac01a8283050e031c5178a0d18c2293c08b84c3007e118415d82e5037e2b9c2bd8ba309822dfc3018502806b14142608a2e805f008c00a8037000600bc0558157024e00d40518bef00fe14e427182d105120a1c02c8502805f000c01180b9002a00dc00d80cf028e05040768086804b0e2c20084e3098e083c06040238172038400a816f004600dc03c8b410215006e00a80b90036038403c816f004600dc085820509c6000c08c8bef0a06021c1b8808907b2022c17582b280470324001802180f201dc07781188037005405c801b08fe008401180c7015a000c08f8a2f005e24b45068c61098a08540218117007e0b4c0da84b70aee059a011c015003602e42a080230172005400d847f13b2008414482870006064c00a8037004a04cc1c5803b17de0ddc1b982d1008603b407581570395010e1cd8229098604e201dc155024e02c45bf822b07363184527811700e62e8c1698056804b09fc00a8037004a02c4061805b164d009613f820500ca06dc593827d010a083c5174023871601440018169013d008600a801b004202f44e0801e804302e41418540803702e407b80ab0036039c0dc80ff1382011a00dc0f7006e03fc1028075058a06dc00d80e3127a2ec45f980c4803708845d8827f0b6a09f451b80c4803300c400940178006047a00ac019000600540108119002e042c020801b0191005e01080030232113400980170831008600b838b072a115c01d401980320534001812100f2270405e4019802a000c09080170082113408084190025005e00c801700f1006e00a804501c1006600b80190006042c0c681188033000c00a80410016005c07080c901de01da00bc44d00d6004a003caff005e08aa002c005002a000c00380d7022a2c1a002c0050172005c0098019001e0cac56a847b0041006600181410032001a00bc0070006005c0a0801980c62c1a00bc0b9032a0622002c0050006002c002801703a6005400d4017802e00160008005000e000c00a8121004a004c054845301e22a4a002c007000600140098aff0126069c0294005802a0012003c00f0006001c01180a2800f010c01180070092049c098804f0172018400c80b31876004c05e8453017501860b8849b017a2ec413f8bf0809f0e3c19586e517ba17541ec80bd0166082c5d840438046005409640238092008c0278003000e010c054812102820e3c001801501ae081402582c507b206dc1e88a97064a02e45aa81a1002602cc2ef83391525010e0278007002a010c0a480c3021e02fc0b0838f040a023c0d282c503322ec41598c6104fe07cc0c1818700da020a021c04f0422010c114404f8032012600780df0006047c064802f071e013c024839a809f001c00180c9015a047c06e892d08a6044a003c007009e037c05c801501b6003c19585d5016613bc21e801315aa11ec1548510809f0064027405d84da043a027c00f004602e402e804e8087005400181150086042202ec32b004211ec56a85cd02f1008601081f8809f005409b80430291001e0e980150006001c06580970035001e06f8003023e003c01080c9071a00bc0038b1300250106040803780fa00dc05c800300b900de02080370172004c02781d50165013e02080b9000600dc00984010196013c07080610aea111c008404f8442138c0604041806e004c0018041019500de01b80478006013a01bc0370172023402381910155011e2268037017202340488095044208c40768a2f125a28346308a4f0986130401f82cf018204ac07b8151016601ec2ea8427016a0aec0234095825a03cc506828b059e04ac0594091811a00dc05c819101c1023601b80b9044a113402ec05d011900de112844d006e017407c80b9011b00ac03c80e117da043202ec00b010a03b41368229017e01740884085810a04b2043c22b179e045a042c0ab010e017c05e406f804e004a031c14b01da04c2030c10301c10176261820f0982084406080e280b706dc08b405180f205fc028402582820094059806f023100960a080a9055609840078025145a02e2028c0490729010e001800f0086028c0a081210016012c054838f07b208141e985fd152e0b14099811f017206dc13c809b04f5010e00780510086004a028c21100a2016c517813080b7014458781a7003628ec05c40518422003c001807700f2018c0a58145161e08a400d80fb0352039405c8c2708020cac4ea81f5036e0b541a181e68087010c1368005017201440a5832b0baa0622028c21101da0e3409884e9016610ec04480490681010e01080030056045400180d7025a04dc5068b0705ba012406d8013000a10ec114826d041e02fc5ec829901d1006e00d80050026010c020c177005601042ba4043808604c40a58147138201f406f404380a6010c028809480a7049c502810a80a3068c0d4845d008602cc2ef806f016a0b5403b8063001e31840da8577037a271c03e80c880870234028809d064a0f64007804316c6032200dc003000a004c09d800f02d2240403c4005801e0014029838f0035014e00184090042021405e81690276053407c818b02da040200dc01b000a00840078053000e03e4017c0ad01da0322003c4090452083c0038027005e0322029c01b000a000c2048021010a062c0298137025a05dc0b6810680a7) (ReplayFast.packedGroup 5 0x1c00981250cfe1fd40cd819d14b229cc53281a7016d003600d800f090a120420e847b004200540064029802a11ec20e8481090a003c00d802900420036003800d0fe90086023802102be1ffa014c0130076006c0078485090200a400381250ffe1fd403e8c12805313fc240800f003600f400380290f760a0c4b38421129900ee4a084211291003e001800f007612040038034801f0a140078abc8093004c003879c8077121c2408489009e00ec1428049009a012c11d403b808600ec24080150022014c004805080a70e740758051804a001c01c404f947e00ee240804f0026001c01d404b8562012c157404f842212040038013004a0a1427586be8097056406a404984220a142708238801f0f6c007400d80321fa2000c001019900160068004808f1124002404580020a9a021c00100f101060008758807f0004420403d80020a8a01dc00110b100e60008694806f00043b0403580021d92018c0010ebd00be0008768805b0004349402b80021d02014c0010f8d009e27e8004804b09740024023887e0012010c44f0009007e00d801f000a0034001878d0fda11440338445119a0294007401f800a138c00d845108aa1164222801f0fd21f943f1819b090202ba00fc0050036000c2288455088a008400f88c50002034c03c401f8002001400d800308aa111400f8021800201e43a2878915721e1200fc05f00f10076000807901a61f9408287da8037093400240198022177a00bc0110739005622c800480271144002400b888a0012003c455000b000400a800702fa002c00a800702ee2c1c06d8005006d002e00a8007005605f40bb801b002a001c083812d156a00aa003c0070026040400580bd00f2005c5068ab5059e01ba009c00b044a001c0b48017002a2c1c0a68037014e0172003c00b000a004c00c8041000d006600980050032002c00e892d01550076009800b0032005c496822b02ae049c07582d103ba08145d8815b036e07841438039007a01c40e5837317dd004e00280190016089400f80210026069c07d80ff025e2afc00e8413014206aa010c01700160064002801f044a009c1678575025e00c4081401f800a002c020801f024602aa00fc00b000a010400b801901da28bc4e08575098a037c1678b1300dd0066002801f001601dc00a80e1006e042c0a28018803f002c11280c900420014070400b8286007c001804b07b2002c0548005018a26c408e82d1030a092c0164017800a02e40118017000604840b48025160e0532012c16901ee009400dc15d0039005e00a801b004600bc01a8017000600a200bc13d002e0a0c28483d90006012a01ac0b90262)) (q (ReplayFast.packedGroup 4 0x3602180070002002c0128539005900260758009002d001e009801b000e003c00687f50fd20ffc2df87dc801b000400c800f000e004c006853911890036007800707fe003402185bf007d00360008007002a003c0348027004a001400688d300660e72006c00d13b1006600780070041003e00f800f003213fc00a801300360094011400f803200040148043002a004c00d841d003a003a014c02717fa000200cc0150032004c033801b000200140148bf50ff1006600c801e804f001c00a801f0012008401380190053004c01280050d85009e00a801f0012004c00d802509fe008e00c8045125d0086009801b004a000433f800500521b32007cab90fc5000600a80010016003c0128013023600243c1802b0bbd003e000801502e60094004811a8003001c00580130036008c000800f0e92012455c879a801f002c00d802309fe00ac013800f004100ae00a8054804f004c0008027002a0b84537897314c2295410281ed032e16f42af8ae30bbe06ca011c015004a004c08d80050f421e34004814e800300140178015000200d4005803717a202240204001802a006c0158005005e139400980310072008c0004039801a066c05740298d7e034c01c40218f621e940068ac6801f04941428034801b005400680290036003c2408027004a) (q (ReplayFast.packedGroup 1 0x34c3f24009800a006c0128001000e002435e8bf50fe500260128001000e0044004817b0cf50026004800d01a60002004c0250002001c47480090d8d) (ReplayFast.packedGroup 0 0x540018013001600240028007119a230c00680010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18856 : (runProg 6 (evenMask 217) (s18856,get4 s18856 0) p18856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h84 h92 h94 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s18856 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5504,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1175 71),(R Z7191 u88 88),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2512 57),Z4266⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z5670 u106 106),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1554,Z7799,Z1554,Z1554⟩,Z2830,Z4811⟩,⟨⟨Z522,(R Z6719 u68 68),Z522,Z522⟩,Z1819,Z3231,(R (R Z5019 u78 78) u106 106)⟩,⟨⟨Z758,(R Z6878 u68 68),Z758,Z758⟩,(R u112 Z2073 112),Z3547,(R (R Z5374 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5549 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1274 121),Z7274,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2632,Z4450⟩,⟨⟨(R u71 Z329 71),Z5703,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1600,Z2868,Z4843⟩,⟨⟨Z561,(R Z6756 u68 68),Z561,Z561⟩,(R u116 Z1858 116),Z3321,Z5235⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z6901,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,(R u43 Z2196 43),Z3691,Z5407⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5605 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1393 u83 83),Z7454,(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u116 (R u84 Z2699 84) 116),(R Z4643 u109 109)⟩,⟨⟨(R u71 Z362 71),(R (R Z5767 u106 106) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1692 65),(R u57 Z2941 57),Z4892⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z6793 u68 68) u82 82) u83 83),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3386,Z5314⟩,⟨⟨Z1051,(R Z6971 u88 88),Z1051,Z1051⟩,Z2258,Z3984,(R Z5435 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5646,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1447,(R Z7608 u83 83),Z1447,Z1447⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4782⟩,⟨⟨(R u65 Z431 65),(R Z5833 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1759 u102 102) u106 106),(R u57 Z3029 57),(R Z4964 u78 78)⟩,⟨⟨(R u7 Z719 7),(R (R Z6834 u68 68) u88 88),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2012 71),Z3489,Z5347⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7075,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u112 Z2435 112),(R (R Z4091 u78 78) u109 109),(R (R Z5465 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5515,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1203 u20 20),(R Z7203 u82 82),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2538 121),Z4308⟩,⟨⟨(R u7 Z308 7),(R Z5684 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1563,Z7812,Z1563,Z1563⟩,Z2843,Z4824⟩,⟨⟨(R Z543 u107 107),(R Z6726 u68 68),(R Z543 u107 107),(R Z543 u107 107)⟩,Z1825,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5045 u78 78)⟩,⟨⟨(R Z780 u48 48),(R Z6887 u82 82),(R Z780 u48 48),(R Z780 u48 48)⟩,Z2083,Z3611,(R Z5379 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5576,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7298,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u116 Z2640 116),Z4494⟩,⟨⟨(R u71 Z333 71),Z5707,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1605,Z2874,Z4847⟩,⟨⟨Z579,(R Z6761 u68 68),Z579,Z579⟩,Z1876,Z3327,Z5256⟩,⟨⟨Z884,Z6910,Z884,Z884⟩,(R u43 Z2207 43),Z3822,Z5412⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5612 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 Z1427 92),Z7469,(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R u116 Z2703 116),Z4702⟩,⟨⟨Z387,(R Z5778 u106 106),Z387,Z387⟩,(R u65 Z1700 65),(R u121 Z2955 121),Z4899⟩,⟨⟨Z657,(R (R Z6799 u68 68) u82 82),Z657,Z657⟩,(R u7 Z1981 7),Z3422,Z5321⟩,⟨⟨Z1070,Z7018,Z1070,Z1070⟩,(R u112 Z2287 112),Z4002,Z5441⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5653 u102 102) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7704 u88 88),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2757,Z4793⟩,⟨⟨Z453,Z5856,Z453,Z453⟩,(R (R Z1763 u102 102) u106 106),(R u57 Z3033 57),(R Z4978 u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z6851 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2019 71),Z3500,Z5351⟩,⟨⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R Z7119 u88 88),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,(R u112 (R u110 Z2482 110) 112),(R Z4114 u78 78),(R Z5470 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5522 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1239 57),(R Z7220 u83 83),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2560,Z4352⟩,⟨⟨(R u71 Z319 71),Z5694,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1583,Z2852,Z4832⟩,⟨⟨Z547,(R (R Z6737 u68 68) u88 88),Z547,Z547⟩,Z1833,(R (R Z3258 u125 125) u128 128),(R Z5056 u78 78)⟩,⟨⟨(R u112 Z804 112),Z6892,(R u112 Z804 112),(R u112 Z804 112)⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z3649,(R Z5392 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5586,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,(R Z7320 u83 83),Z1341,Z1341⟩,(R u116 Z2647 116),(R (R Z4559 u106 106) u109 109)⟩,⟨⟨(R u7 Z337 7),(R (R Z5730 u102 102) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2888,(R (R Z4860 u106 106) u109 109)⟩,⟨⟨(R Z594 u68 68),(R Z6775 u68 68),(R Z594 u68 68),(R Z594 u68 68)⟩,Z1897,Z3355,(R Z5290 u109 109)⟩,⟨⟨(R Z938 u20 20),Z6920,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u43 Z2244 43),Z3854,Z5416⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5626 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z7538 u82 82),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R u116 (R u84 Z2707 84) 116),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨(R u65 Z415 65),(R Z5786 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1714,(R u121 Z2962 121),(R Z4935 u78 78)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z6811 u68 68) u83 83),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u7 Z1990 7),Z3441,Z5328⟩,⟨⟨Z1075,Z7045,Z1075,Z1075⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4044,Z5449⟩⟩,⟨⟨⟨Z263,(R Z5659 u102 102),Z263,Z263⟩,⟨Z1487,(R Z7713 u88 88),Z1487,Z1487⟩,(R (R Z2766 u118 118) u125 125),Z4799⟩,⟨⟨(R Z487 u78 78),Z5864,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u43 Z1773 43),(R u121 Z3057 121),(R Z4990 u78 78)⟩,⟨⟨(R u71 Z740 71),(R Z6858 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2030,Z3506,Z5358⟩,⟨⟨(R u7 Z1141 7),Z7153,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u112 Z2489 112),Z4205,(R Z5486 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),Z7265,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4416⟩,⟨⟨(R u71 Z324 71),Z5699,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1592,Z2856,Z4837⟩,⟨⟨Z553,(R Z6744 u68 68),Z553,Z553⟩,(R u116 Z1847 116),(R Z3263 u125 125),Z5216⟩,⟨⟨(R u1 Z817 1),Z6896,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2160 u58 58) u170 170),Z3665,(R Z5396 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7407 u82 82),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u116 Z2694 116),(R Z4582 u106 106)⟩,⟨⟨(R u7 Z341 7),(R Z5750 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1663 1),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z4877 u109 109)⟩,⟨⟨Z621,(R Z6785 u68 68),Z621,Z621⟩,Z1925,Z3375,Z5305⟩,⟨⟨Z1032,Z6934,Z1032,Z1032⟩,(R u43 Z2251 43),Z3923,Z5426⟩⟩,⟨⟨⟨Z163,Z5640,Z163,Z163⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z7548 u82 82),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R u116 (R u84 Z2712 84) 116),Z4772⟩,⟨⟨(R u65 Z424 65),(R Z5826 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1724,(R u57 Z3019 57),(R Z4952 u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z6821 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1996 7),Z3470,(R Z5341 u102 102)⟩,⟨⟨Z1082,(R Z7057 u88 88),Z1082,Z1082⟩,Z2401,(R Z4071 u78 78),Z5453⟩⟩,⟨⟨⟨Z269,(R Z5666 u106 106),Z269,Z269⟩,⟨(R (R Z1497 u94 94) u125 125),Z7772,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2771 u125 125),Z4807⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5871,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R Z1815 u107 107),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5000 u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z6865 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2053,Z3522,Z5362⟩,⟨⟨(R u7 Z1148 7),Z7173,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u112 Z2498 112),Z4248,Z5498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1191,Z7193,Z1191,Z1191⟩,(R u57 Z2515 57),(R Z4276 u106 106)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5671 u106 106),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1557,Z7804,Z1557,Z1557⟩,Z2832,Z4812⟩,⟨⟨Z525,(R (R Z6720 u68 68) u88 88),Z525,Z525⟩,Z1820,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5031 u78 78) u109 109)⟩,⟨⟨Z761,Z6884,Z761,Z761⟩,(R u112 Z2074 112),Z3548,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5550 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1277 121),Z7275,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2633,Z4462⟩,⟨⟨(R u71 Z330 71),Z5704,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1601,Z2869,Z4844⟩,⟨⟨Z564,(R Z6757 u68 68),Z564,Z564⟩,(R Z1866 u68 68),Z3323,(R Z5237 u106 106)⟩,⟨⟨Z873,(R Z6903 u82 82),Z873,Z873⟩,(R u43 Z2198 43),Z3696,Z5408⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5606 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z7461,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u116 Z2700 116),(R Z4644 u109 109)⟩,⟨⟨(R u71 Z364 71),(R Z5774 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1694 65),(R u57 Z2946 57),Z4893⟩,⟨⟨(R Z651 u109 109),(R (R Z6794 u68 68) u82 82),(R Z651 u109 109),(R Z651 u109 109)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3388,Z5315⟩,⟨⟨Z1053,Z7009,Z1053,Z1053⟩,Z2262,Z3988,Z5437⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5648,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1461,(R Z7613 u83 83),Z1461,Z1461⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4787⟩,⟨⟨Z440,(R Z5835 u109 109),Z440,Z440⟩,(R (R Z1760 u102 102) u106 106),(R u57 (R u43 Z3030 43) 57),(R Z4965 u78 78)⟩,⟨⟨(R u7 Z720 7),(R (R Z6835 u68 68) u88 88),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2013 71),Z3491,Z5348⟩,⟨⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),Z7078,(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,(R u112 Z2437 112),(R Z4100 u78 78),(R Z5467 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5516,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1205 u20 20),(R (R Z7204 u82 82) u88 88),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2544 121),Z4316⟩,⟨⟨(R u7 Z315 7),(R Z5685 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1566,Z7814,Z1566,Z1566⟩,Z2848,Z4825⟩,⟨⟨(R Z544 u107 107),(R Z6727 u68 68),(R Z544 u107 107),(R Z544 u107 107)⟩,Z1827,Z3254,(R Z5049 u78 78)⟩,⟨⟨(R Z783 u48 48),(R Z6888 u83 83),(R Z783 u48 48),(R Z783 u48 48)⟩,(R u57 (R u43 Z2086 43) 57),Z3613,(R Z5380 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7300,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u116 Z2642 116),Z4505⟩,⟨⟨Z334,(R (R (R Z5709 u102 102) u106 106) u109 109),Z334,Z334⟩,Z1606,Z2876,Z4848⟩,⟨⟨(R u92 Z582 92),(R Z6771 u68 68),(R u92 Z582 92),(R u92 Z582 92)⟩,Z1879,Z3351,Z5257⟩,⟨⟨(R Z885 u20 20),Z6913,(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R u43 Z2210 43) u171 171),Z3823,Z5413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5614 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z7470,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R u116 Z2704 116),Z4722⟩,⟨⟨(R u1 Z389 1),(R Z5781 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1701 65),(R u121 Z2956 121),Z4901⟩,⟨⟨Z663,(R (R Z6802 u68 68) u82 82),Z663,Z663⟩,(R u7 Z1984 7),Z3425,Z5323⟩,⟨⟨Z1072,Z7038,Z1072,Z1072⟩,(R (R Z2292 u106 106) u107 107),(R Z4011 u106 106),Z5442⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5655 u102 102) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7705 u88 88),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2758,Z4794⟩,⟨⟨Z456,Z5858,Z456,Z456⟩,(R (R Z1764 u102 102) u106 106),(R u57 (R u43 Z3034 43) 57),(R Z4979 u78 78)⟩,⟨⟨(R u71 Z733 71),(R Z6852 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2021 71),Z3501,(R Z5352 u102 102)⟩,⟨⟨(R u7 Z1132 7),Z7145,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u112 (R u110 Z2484 110) 112),(R Z4116 u78 78),(R Z5471 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5524 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1242 57),(R Z7227 u88 88),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2570,Z4361⟩,⟨⟨(R u71 Z320 71),Z5696,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1586,Z2853,Z4833⟩,⟨⟨Z548,(R Z6740 u68 68),Z548,Z548⟩,Z1836,(R (R Z3259 u125 125) u128 128),Z5196⟩,⟨⟨(R Z805 u78 78),Z6893,(R Z805 u78 78),(R Z805 u78 78)⟩,Z2151,Z3651,(R Z5393 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5588 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1352,Z7334,Z1352,Z1352⟩,Z2651,(R Z4570 u106 106)⟩,⟨⟨(R u7 Z338 7),(R Z5741 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4862 u106 106)⟩,⟨⟨Z599,(R (R Z6779 u68 68) u82 82),Z599,Z599⟩,(R (R Z1919 u102 102) u109 109),Z3357,Z5298⟩,⟨⟨(R Z940 u20 20),(R Z6921 u88 88),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u43 Z2245 43),Z3866,Z5417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5627 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z7539 u82 82),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R u116 (R u84 Z2708 84) 116),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R u65 Z418 65),(R Z5787 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1717,(R u121 Z2963 121),(R (R Z4944 u78 78) u109 109)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z6813 u68 68) u83 83),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u7 Z1992 7),Z3443,Z5336⟩,⟨⟨Z1076,Z7049,Z1076,Z1076⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4060 u78 78),Z5450⟩⟩,⟨⟨⟨Z265,(R Z5660 u102 102),Z265,Z265⟩,⟨Z1490,(R Z7714 u88 88),Z1490,Z1490⟩,(R (R Z2767 u118 118) u125 125),Z4800⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5866,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1788,Z3071,(R (R Z4992 u78 78) u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z6859 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2033,Z3517,Z5359⟩,⟨⟨(R u7 Z1143 7),Z7154,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u112 (R u110 Z2491 110) 112),(R Z4216 u106 106),Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5530,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1268 121),Z7267,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z4422⟩,⟨⟨(R u71 Z326 71),Z5700,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1594,Z2862,(R Z4838 u102 102)⟩,⟨⟨Z555,(R Z6749 u68 68),Z555,Z555⟩,Z1849,Z3317,Z5219⟩,⟨⟨(R u1 Z823 1),Z6897,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3666,Z5403⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7416 u83 83),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u116 Z2695 116),(R Z4583 u106 106)⟩,⟨⟨(R u7 Z342 7),(R Z5752 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u1 Z1666 1),(R u116 Z2910 116),(R Z4881 u109 109)⟩,⟨⟨Z625,(R Z6786 u68 68),Z625,Z625⟩,Z1928,Z3382,Z5308⟩,⟨⟨Z1044,Z6939,Z1044,Z1044⟩,(R u43 Z2252 43),Z3927,Z5428⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5641,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z7604 u83 83),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u116 Z2713 116),Z4778⟩,⟨⟨(R u65 Z427 65),(R Z5827 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1726,(R u57 Z3020 57),(R Z4953 u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z6824 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1997 7),Z3471,(R Z5342 u106 106)⟩,⟨⟨Z1088,Z7070,Z1088,Z1088⟩,(R u43 Z2413 43),(R Z4074 u78 78),(R (R Z5454 u102 102) u106 106)⟩⟩,⟨⟨⟨Z270,(R Z5667 u106 106),Z270,Z270⟩,⟨(R (R Z1498 u94 94) u125 125),Z7778,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2825,Z4808⟩,⟨⟨Z499,Z5872,Z499,Z499⟩,(R Z1816 u107 107),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5001 u78 78)⟩,⟨⟨(R u71 Z749 71),(R Z6866 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2055 u48 48),Z3524,(R (R Z5363 u102 102) u106 106)⟩,⟨⟨(R u7 Z1149 7),Z7176,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R u112 Z2505 112) u128 128),Z4256,Z5501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5508,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1197,Z7195,Z1197,Z1197⟩,(R u57 Z2518 57),(R Z4283 u109 109)⟩,⟨⟨(R u7 Z304 7),(R Z5681 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1560,Z7808,Z1560,Z1560⟩,Z2836,Z4813⟩,⟨⟨Z540,(R Z6723 u68 68),Z540,Z540⟩,Z1822,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5034 u78 78) u109 109)⟩,⟨⟨Z770,Z6885,Z770,Z770⟩,(R u112 Z2076 112),Z3550,(R Z5377 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5564 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1288,Z7283,Z1288,Z1288⟩,(R (R Z2634 u52 52) u179 179),Z4464⟩,⟨⟨(R u71 Z331 71),Z5705,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1602,Z2872,Z4845⟩,⟨⟨(R u92 Z575 92),(R Z6759 u68 68),(R u92 Z575 92),(R u92 Z575 92)⟩,Z1871,Z3325,Z5245⟩,⟨⟨Z881,Z6905,Z881,Z881⟩,(R u43 Z2200 43),Z3754,Z5409⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5609 u106 106) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1424 92),Z7463,(R u92 Z1424 92),(R u92 Z1424 92)⟩,(R u116 (R u84 Z2701 84) 116),Z4685⟩,⟨⟨(R u71 Z369 71),(R Z5776 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1695 65),(R u57 Z2947 57),Z4896⟩,⟨⟨Z653,(R (R (R Z6795 u68 68) u82 82) u88 88),Z653,Z653⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3390,(R Z5317 u106 106)⟩,⟨⟨Z1058,Z7012,Z1058,Z1058⟩,(R u112 Z2285 112),Z3992,Z5438⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5650,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1464,(R Z7614 u83 83),Z1464,Z1464⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4788 u102 102)⟩,⟨⟨Z446,(R Z5837 u109 109),Z446,Z446⟩,(R Z1761 u102 102),(R u57 Z3031 57),(R Z4966 u78 78)⟩,⟨⟨(R u7 Z722 7),(R Z6848 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2016 71),Z3495,Z5349⟩,⟨⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z7083 u82 82),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R (R Z2453 u107 107) u109 109),(R Z4108 u78 78),(R Z5468 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5519,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1207 u20 20),(R Z7208 u82 82),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u121 Z2550 121),(R Z4340 u109 109)⟩,⟨⟨(R u7 Z316 7),(R Z5686 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1574,Z7823,Z1574,Z1574⟩,Z2850,Z4826⟩,⟨⟨(R Z545 u107 107),(R Z6731 u68 68),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1829,Z3255,(R Z5052 u78 78)⟩,⟨⟨(R u112 Z794 112),Z6889,(R u112 Z794 112),(R u112 Z794 112)⟩,(R u57 Z2089 57),Z3642,(R Z5381 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5580,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 Z1317 92),(R Z7308 u82 82),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u116 Z2644 116),Z4506⟩,⟨⟨(R u7 Z335 7),(R (R Z5714 u102 102) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1614,Z2877,(R (R Z4849 u102 102) u106 106)⟩,⟨⟨(R u92 Z588 92),(R Z6772 u68 68),(R u92 Z588 92),(R u92 Z588 92)⟩,Z1893,Z3352,(R Z5266 u102 102)⟩,⟨⟨(R Z887 u20 20),(R Z6918 u82 82),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R u43 Z2212 43) u171 171),Z3824,Z5414⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5615 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z7503 u82 82),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R u116 (R u84 Z2705 84) 116),Z4729⟩,⟨⟨(R u1 Z392 1),(R Z5782 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1703 65),(R u121 Z2957 121),Z4902⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z6809 u68 68) u83 83),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u7 Z1986 7),Z3427,Z5324⟩,⟨⟨Z1073,Z7041,Z1073,Z1073⟩,Z2310,(R Z4012 u106 106),(R Z5444 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5657 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7707 u88 88),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2761,Z4795⟩,⟨⟨Z459,Z5860,Z459,Z459⟩,Z1765,(R u121 Z3045 121),(R (R Z4981 u78 78) u106 106)⟩,⟨⟨(R u71 Z736 71),(R Z6855 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2022 71),Z3503,(R Z5353 u106 106)⟩,⟨⟨(R u7 Z1135 7),Z7147,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u112 Z2485 112),Z4192,(R Z5472 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5526,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1244 57),Z7234,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4362⟩,⟨⟨(R u71 Z321 71),Z5697,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1588,Z2854,Z4835⟩,⟨⟨Z550,(R Z6741 u68 68),Z550,Z550⟩,(R (R Z1839 u52 52) u164 164),(R (R Z3260 u125 125) u128 128),Z5206⟩,⟨⟨Z811,Z6894,Z811,Z811⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3661,(R Z5394 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5592,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,Z7373,Z1358,Z1358⟩,Z2656,(R Z4571 u106 106)⟩,⟨⟨(R u7 Z339 7),(R Z5745 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1638 92),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4866 u106 106)⟩,⟨⟨Z609,(R (R Z6780 u68 68) u83 83),Z609,Z609⟩,(R (R Z1921 u102 102) u109 109),Z3372,Z5301⟩,⟨⟨(R Z942 u20 20),Z6923,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u43 Z2246 43),Z3868,(R Z5421 u106 106)⟩⟩,⟨⟨⟨Z156,(R Z5629 u109 109),Z156,Z156⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z7542 u82 82),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u116 (R u84 Z2710 84) 116),(R Z4749 u78 78)⟩,⟨⟨(R u65 Z421 65),(R Z5788 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1718,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4948 u78 78)⟩,⟨⟨Z705,(R (R Z6814 u68 68) u83 83),Z705,Z705⟩,(R u7 Z1993 7),Z3446,Z5338⟩,⟨⟨Z1077,(R Z7054 u82 82),Z1077,Z1077⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4064 u78 78),Z5451⟩⟩,⟨⟨⟨Z267,(R Z5661 u102 102),Z267,Z267⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7723 u88 88),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2769 u118 118) u125 125),Z4801⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z5868,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,(R Z1813 u107 107),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z4996 u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z6863 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2042,Z3519,Z5360⟩,⟨⟨(R u7 Z1145 7),Z7158,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u112 (R u110 Z2493 110) 112),Z4245,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1270 121),Z7268,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2613,(R Z4431 u106 106)⟩,⟨⟨(R u71 Z327 71),Z5701,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1595,Z2865,(R Z4839 u106 106)⟩,⟨⟨Z557,(R (R Z6750 u68 68) u82 82),Z557,Z557⟩,(R u116 Z1850 116),Z3318,Z5220⟩,⟨⟨(R u65 Z854 65),Z6898,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3670,Z5405⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1373 92),Z7427,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4631 u109 109)⟩,⟨⟨(R u7 Z343 7),(R (R Z5763 u106 106) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1672 1),(R (R (R Z2928 u88 88) u118 118) u128 128),Z4889⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z6788 u68 68),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z1931,Z3384,Z5310⟩,⟨⟨Z1046,Z6942,Z1046,Z1046⟩,Z2256,(R Z3931 u102 102),Z5429⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5642,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z7605 u83 83),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,Z2719,Z4779⟩,⟨⟨(R u65 Z428 65),(R Z5830 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1729,(R u57 (R u43 Z3021 43) 57),(R (R Z4958 u78 78) u109 109)⟩,⟨⟨(R u7 Z714 7),(R (R Z6831 u68 68) u88 88),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2007 71),Z3472,(R Z5344 u109 109)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7071 u88 88),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u43 Z2418 43),(R (R Z4083 u78 78) u106 106),(R Z5461 u102 102)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5668 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1499 u125 125),Z7787,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2826,Z4809⟩,⟨⟨(R u43 Z503 43),(R Z6713 u68 68),(R u43 Z503 43),(R u43 Z503 43)⟩,(R Z1817 u107 107),(R u116 (R u92 Z3117 92) 116),(R (R Z5010 u78 78) u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z6874 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u112 Z2061 112),Z3545,(R Z5369 u102 102)⟩,⟨⟨(R u71 Z1169 71),Z7179,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2507,Z4260,Z5502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5511 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1202,Z7198,Z1202,Z1202⟩,(R u121 Z2535 121),Z4306⟩,⟨⟨(R u7 Z306 7),(R Z5683 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1562,Z7809,Z1562,Z1562⟩,Z2842,Z4814⟩,⟨⟨(R Z541 u107 107),(R Z6724 u68 68),(R Z541 u107 107),(R Z541 u107 107)⟩,Z1823,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5035 u78 78) u109 109)⟩,⟨⟨Z772,Z6886,Z772,Z772⟩,(R Z2079 u102 102),Z3610,(R Z5378 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7295,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2635 u52 52) u179 179),Z4491⟩,⟨⟨(R u71 Z332 71),Z5706,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1604,Z2873,Z4846⟩,⟨⟨(R u92 Z578 92),(R Z6760 u68 68),(R u92 Z578 92),(R u92 Z578 92)⟩,Z1873,Z3326,Z5253⟩,⟨⟨Z882,(R Z6906 u88 88),Z882,Z882⟩,(R u43 Z2202 43),Z3756,Z5410⟩⟩,⟨⟨⟨Z88,(R Z5611 u106 106),Z88,Z88⟩,⟨(R u92 (R u84 Z1425 84) 92),Z7464,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u116 (R u84 Z2702 84) 116),Z4686⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z5777 u106 106),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,(R u65 Z1698 65),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4897⟩,⟨⟨Z654,(R (R Z6798 u68 68) u82 82),Z654,Z654⟩,Z1977,Z3413,(R Z5319 u109 109)⟩,⟨⟨Z1067,Z7017,Z1067,Z1067⟩,(R u112 Z2286 112),Z3996,Z5440⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5652,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7623 u83 83),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4791 u109 109)⟩,⟨⟨Z452,Z5855,Z452,Z452⟩,(R Z1762 u106 106),(R u57 (R u43 Z3032 43) 57),(R Z4977 u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z6849 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2018 71),Z3498,Z5350⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z7107 u88 88),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R u112 (R u110 Z2481 110) 112),(R Z4113 u78 78),(R Z5469 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5521 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,(R Z7211 u82 82),Z1235,Z1235⟩,Z2556,Z4350⟩,⟨⟨(R u7 Z317 7),Z5693,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1579,Z2851,(R Z4828 u106 106)⟩,⟨⟨Z546,(R Z6733 u68 68),Z546,Z546⟩,Z1831,Z3257,(R Z5054 u78 78)⟩,⟨⟨(R u112 Z803 112),(R Z6890 u88 88),(R u112 Z803 112),(R u112 Z803 112)⟩,(R u57 (R u43 Z2095 43) 57),Z3645,(R Z5391 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5584,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z7309 u82 82) u88 88),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R u116 Z2645 116),(R Z4546 u102 102)⟩,⟨⟨(R u7 Z336 7),(R (R Z5715 u102 102) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2878,(R Z4857 u102 102)⟩,⟨⟨(R u92 Z591 92),(R Z6774 u68 68),(R u92 Z591 92),(R u92 Z591 92)⟩,Z1894,Z3353,(R Z5275 u106 106)⟩,⟨⟨Z935,(R Z6919 u83 83),Z935,Z935⟩,Z2242,Z3825,Z5415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5616 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 Z1430 92),(R (R Z7513 u82 82) u88 88),(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R u116 Z2706 116),(R Z4739 u78 78)⟩,⟨⟨(R u1 Z398 1),(R Z5784 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1712,(R u121 Z2961 121),Z4903⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z6810 u68 68) u83 83),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u7 Z1987 7),Z3428,Z5325⟩,⟨⟨Z1074,(R Z7042 u88 88),Z1074,Z1074⟩,Z2313,Z4042,Z5448⟩⟩,⟨⟨⟨Z247,(R Z5658 u102 102),Z247,Z247⟩,⟨Z1484,(R Z7708 u88 88),Z1484,Z1484⟩,Z2764,Z4797⟩,⟨⟨Z462,Z5862,Z462,Z462⟩,(R u43 Z1770 43),(R u121 Z3055 121),(R Z4989 u78 78)⟩,⟨⟨(R u71 Z739 71),(R Z6856 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2023 71),Z3505,Z5357⟩,⟨⟨(R u7 Z1137 7),Z7148,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u112 Z2487 112),Z4196,(R Z5484 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5527,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1245 57),(R Z7244 u88 88),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4413⟩,⟨⟨(R u71 Z322 71),Z5698,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1591,Z2855,Z4836⟩,⟨⟨Z551,(R Z6743 u68 68),Z551,Z551⟩,Z1846,(R (R Z3261 u125 125) u128 128),(R Z5211 u102 102)⟩,⟨⟨(R u1 Z814 1),Z6895,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3663,(R Z5395 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1359,(R Z7404 u82 82),Z1359,Z1359⟩,(R Z2665 u83 83),(R Z4581 u106 106)⟩,⟨⟨(R u7 Z340 7),(R Z5748 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4867 u106 106)⟩,⟨⟨Z615,(R (R Z6782 u68 68) u88 88),Z615,Z615⟩,(R Z1923 u109 109),Z3373,Z5304⟩,⟨⟨Z1023,Z6925,Z1023,Z1023⟩,(R u43 Z2250 43),Z3895,Z5425⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5630 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 Z1436 92),(R Z7547 u82 82),(R u92 Z1436 92),(R u92 Z1436 92)⟩,(R u116 (R u84 Z2711 84) 116),Z4769⟩,⟨⟨(R u65 Z422 65),(R Z5823 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1723,Z3018,(R Z4950 u78 78)⟩,⟨⟨(R u7 Z707 7),(R (R Z6818 u68 68) u88 88),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1995 7),Z3469,Z5340⟩,⟨⟨Z1079,Z7056,Z1079,Z1079⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4068 u78 78),Z5452⟩⟩,⟨⟨⟨Z268,(R (R Z5664 u106 106) u109 109),Z268,Z268⟩,⟨(R (R Z1496 u94 94) u125 125),Z7769,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2770 u118 118) u125 125),(R Z4803 u106 106)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5869,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1814,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z4997 u78 78)⟩,⟨⟨(R u71 Z746 71),(R Z6864 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2046,Z3521,Z5361⟩,⟨⟨(R u7 Z1146 7),Z7169,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u112 (R u110 Z2495 110) 112),Z4246,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5540 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1271 121),Z7273,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2629,(R Z4437 u109 109)⟩,⟨⟨(R u71 Z328 71),Z5702,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1598,Z2866,(R Z4841 u109 109)⟩,⟨⟨Z559,(R (R Z6753 u68 68) u88 88),Z559,Z559⟩,(R u116 Z1852 116),Z3319,Z5233⟩,⟨⟨(R u65 Z856 65),Z6900,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u43 Z2194 43),Z3689,Z5406⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5598 u102 102) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1386,(R Z7437 u88 88),Z1386,Z1386⟩,(R u116 Z2697 116),(R Z4636 u109 109)⟩,⟨⟨(R u7 Z344 7),(R (R Z5766 u106 106) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1689 65),(R u57 Z2940 57),Z4891⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z6789 u68 68),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z1937,Z3385,Z5312⟩,⟨⟨Z1049,(R Z6950 u82 82),Z1049,Z1049⟩,Z2257,(R Z3976 u78 78),(R Z5433 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5645,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1443 92),(R Z7607 u83 83),(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2735,Z4781⟩,⟨⟨(R u65 Z430 65),(R Z5831 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1730,(R u57 Z3022 57),(R Z4962 u78 78)⟩,⟨⟨(R u7 Z716 7),(R (R Z6832 u68 68) u88 88),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2010 71),Z3488,Z5346⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z7074,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R Z2425 u48 48),(R (R Z4084 u78 78) u106 106),(R Z5462 u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z5669 u106 106),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1553,Z7798,Z1553,Z1553⟩,Z2827,Z4810⟩,⟨⟨Z514,(R (R Z6717 u68 68) u82 82),Z514,Z514⟩,Z1818,Z3211,(R (R (R Z5013 u78 78) u106 106) u109 109)⟩,⟨⟨Z754,(R Z6875 u68 68),Z754,Z754⟩,(R u112 Z2064 112),Z3546,(R Z5371 u102 102)⟩,⟨⟨(R u71 Z1171 71),(R Z7188 u82 82),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2509 57),Z4263,Z5503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18856 ok18856)
