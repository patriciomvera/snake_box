import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35682 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 7231889378995314442276) (lf 90117)) (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 7822320306140008218676) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 9372026965513663807564) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 13490069641) (lf 85771235328007) (lf 13490069641) (lf 13490069641)) (node (lf 129205167055019) (lf 1144008873822109724) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259970569) (lf 8855301946572114755638) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735759) (lf 1071961172771455038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1543675923) (lf 1008905279020367879) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 9150593952646429409308) (lf 12148170899) (lf 12148170899)) (node (lf 16174882961) (lf 8412634134196832010298) (lf 16174882961) (lf 16174882961)) (node (lf 16712122552) (lf 7010429357724455305228) (lf 16712122552) (lf 16712122552))) (node (node (lf 15944730714125) (lf 1080992562489983082) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550758555) (lf 1008922876307046484) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244826) (lf 9371981922920320254016) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391773) (lf 7305658333195195957270) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3342687) (lf 8781541983078813581350) (lf 1204359)) (node (lf 11611185285) (lf 125357748158536) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 8043735278220454035508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 8855473099850629562452) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 14228185172) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 7822239228152575868956) (lf 3288719403) (lf 3288719403)) (node (lf 129207314784459) (lf 9150503894947532996662) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913457) (lf 6051225685288554807304) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801122323) (lf 1080963975456096310) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622757) (lf 954862088592457780) (lf 12416622757) (lf 12416622757)) (node (lf 1794259) (lf 9150611983537613340730) (lf 1794259) (lf 1794259)) (node (lf 140204243271870) (lf 7010483400919983849484) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 720662262378037388) (lf 139648446742556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244535) (lf 1080989266438127716) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 8265096218100487585864) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 8191246163922941165590) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 8781532989073698357310) (lf 2483134469)) (node (lf 12282355879) (lf 123159932829786) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311429) (lf 8855446060660679245876) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 8634103170363527299168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 17046757502) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 7822284264148849655836) (lf 16040452267) (lf 16040452267)) (node (lf 112713499443340) (lf 9150593966940080570422) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 1116998270033264704) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 1116992774689718326) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005383) (lf 9150485886046581620800) (lf 14967005383) (lf 14967005383)) (node (lf 3178761) (lf 7305604288900155785236) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 7822239241346715402292) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101313184) (lf 8634085142770878251080) (lf 15101313184) (lf 15101313184)) (node (lf 3522871) (lf 855785094605422618) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 101166882275492) (lf 128658296356966) (lf 101166882275492) (lf 101166882275492)) (node (lf 13893181639) (lf 7379535399074901999670) (lf 13893181639) (lf 13893181639)) (node (lf 69826438324327) (lf 9372063007504822370404) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 123156846174304) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 8265060165114212745244) (lf 16174686381) (lf 16174686381)) (node (lf 16040714439) (lf 8043645209526441345082) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 855758702970912776) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 1080976070084001868) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 981894681473007688) (lf 12953526453) (lf 12953526453)) (node (lf 8120967241) (lf 8634058116775067467840) (lf 8120967241) (lf 8120967241)) (node (lf 3326223) (lf 882806691967041556) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454621) (lf 123157516910646) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575609) (lf 8486340042399976734772) (lf 12953575609) (lf 12953575609)) (node (lf 57731139264549) (lf 9372026963314640552008) (lf 57731139264549) (lf 57731139264549)) (node (lf 3195205) (lf 828759099197227040) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 828755801064947750) (lf 155659)) (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8486403092794760036404) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 9371927890719907987540) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 1409159) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 7527082315773431414812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490512009) (lf 7822320307239519846454) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994799) (lf 5903588682303826657288) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659219) (lf 1053941278180196404) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 9150611967044938924060) (lf 12550824099) (lf 12550824099)) (node (lf 1080977173958426768) (lf 8486457139288823463994) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2089087) (lf 8191020978444014092300) (lf 2089087) (lf 2089087))) (node (node (lf 1279038238836817932) (lf 98966515908636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581243) (lf 1080980470345105492) (lf 1581243) (lf 1581243)) (node (lf 1826911) (lf 9372026958916594040896) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 7305676347593705472022) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3391845) (lf 891806191687614506) (lf 1335435)) (node (lf 15369281669) (lf 139651399532616) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853827) (lf 8634031088580233429044) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 9150666041026793046100) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 15033524320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 8486322014807327686684) (lf 3154468903) (lf 3154468903)) (node (lf 8634004080183119200394) (lf 8412670160794827784246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194289) (lf 6272613635771236352008) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182836931262867980292) (lf 1008908580441292858) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828761849185206420) (lf 1053941280394788916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 9371981919621785370682) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 12886310976) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1117019162968784998) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862815) (lf 8855392028460266979400) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 6272613645666841002010) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 1071961172301643838) (lf 9463472261)) (node (lf 127005875364007) (lf 139652607492186) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 8855464075059188760628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962027) (lf 8855473106447699329120) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302667) (lf 819740897712504843) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 8633941003393546321948) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 8855464076158700388406) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7231889363602151653384) (lf 1728691) (lf 1728691))) (node (node (lf 1252017190627065862) (lf 954873081494143048) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 135802505322663) (lf 1080966176693944378) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966907031) (lf 8855355995265201438784) (lf 14966907031) (lf 14966907031)) (node (lf 3293449) (lf 6272613642368306118676) (lf 3293449) (lf 3293449))) (node (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 8486322028001467220020) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 8486529204579442917448) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 7453376403172240179226) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (node (lf 101166882259080) (lf 131957099724906) (lf 101166882259080) (lf 101166882259080)) (node (lf 15503777987) (lf 8264979114614571089974) (lf 15503777987) (lf 15503777987)) (node (lf 110621361578709332567834670) (lf 9150666050922397696102) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3288604689) (lf 131952938975243) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 8265096193911231774748) (lf 16174817457) (lf 16174817457)) (node (lf 16174932173) (lf 8855301948771138011194) (lf 16174932173) (lf 16174932173)) (node (lf 16712130743) (lf 891787499989942280) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 1080980466318344203) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 1053952275511066696) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8486511185782886891584) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 8191237155624174780436) (lf 3326229) (lf 3326229))) (node (node (lf 1008911880453079196) (lf 131953610063926) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691389089) (lf 7379562419573154644020) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604255219359170596) (lf 8855392030659290234956) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3211591) (lf 855785095008075808) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 882806693175001126) (lf 548883)) (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 9371846808334429126708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 8855446078252865290324) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 12080734260) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 8486313007608072929308) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033081294923) (lf 8633977046484216512566) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773452463) (lf 828743704423596040) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 1116991671687872519) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 9371981903129110954012) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 9150566947541339553850) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 6125012663782550487052) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805813403) (lf 116558702215196) (lf 10805813403) (lf 10805813403)) (node (lf 1581237) (lf 1117012565899018330) (lf 1581237) (lf 1581237)) (node (lf 69825364451407) (lf 8265060189303468556360) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 792716004769005590) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3539301) (lf 891817192172601406) (lf 1597603)) (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 8412697181293080428596) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 8855446081551400173658) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 15435874315) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 9371765730346996776988) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 720650714149552136) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 1080966174479351866) (lf 117110136283283) (lf 117110136283283)) (node (lf 65425170161703) (lf 900819992575541302) (lf 65425170161703) (lf 65425170161703)) (node (lf 5704818709) (lf 7527172407557188288576) (lf 5704818709) (lf 5704818709)) (node (lf 3252619) (lf 101164465848332) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 15033794656) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 1144042959756312682) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612319) (lf 8412697192288196706376) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375413) (lf 7305631313796454940698) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 909834883848290372) (lf 10000375941)) (node (lf 11208532105) (lf 131956428636256) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 9150620987438333214772) (lf 1630279) (lf 1630279)) (node (lf 130857656139946) (lf 9372063005305799114848) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433735) (lf 98967590363188) (lf 1433735) (lf 1433735)) (node (lf 1369155862660497424) (lf 8043681221830785957916) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1695947) (lf 9150620988537844842550) (lf 1695947) (lf 1695947)) (node (lf 958549) (lf 7231916385199915925512) (lf 958549) (lf 958549))) (node (node (lf 12282224791) (lf 1053952273296474184) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 1026926279700283456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122059885166742) (lf 8412670166292385923136) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244301) (lf 7453205263087864905748) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732817) (lf 131953475846196) (lf 35736342732817) (lf 35736342732817)) (node (lf 9371810785588483047582) (lf 9371765743541136310324) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789603) (lf 9371972920119112007752) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 7453223284083444187168) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 10994520702000933650442) (lf 819749700650844188) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 4899528773) (lf 9150422830154240180278) (lf 4899528773) (lf 4899528773)) (node (lf 110621361574202983892762670) (lf 9372063010803357253738) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187981) (lf 864790093561856052) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 9150539909450900865052) (lf 1466419) (lf 1466419)) (node (lf 15101173961) (lf 8043681238323460374586) (lf 15101173961) (lf 15101173961)) (node (lf 2023655) (lf 5534689831825006821388) (lf 2023655) (lf 2023655))) (node (node (lf 6862900449933387776138) (lf 1080983766665396314) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629418) (lf 954875282731991116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 9371954901322555981888) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 6051252714582900473878) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 8265006135112823734324) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369781444) (lf 9371954907919625748556) (lf 15369781444) (lf 15369781444)) (node (lf 3342663) (lf 7453340377673756033056) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 101166210678822) (lf 1138821)) (node (lf 12148056227) (lf 112163608428616) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 8486421107193269551156) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 8855464092651374805076) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887580933094851559428) (lf 12483387450) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879686285) (lf 6863008536317934354460) (lf 11879686285) (lf 11879686285)) (node (lf 99740291233317385855918090) (lf 7822338321638029361206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9372026984762365821102) (lf 6051207670890045292552) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161240211) (lf 837769595577647158) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 9372062967922403770396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1745107) (lf 8855446063959214129210) (lf 1745107) (lf 1745107)) (node (lf 140204310388927) (lf 7305604284502109274124) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223348365) (lf 126454307012636) (lf 88521223348365) (lf 88521223348365)) (node (lf 1482909) (lf 1117015864433901664) (lf 1482909) (lf 1482909)) (node (lf 12913288357932668928030) (lf 8855355999663247949896) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260711) (lf 7305766419586253045782) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 108864000032838) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 128657088397396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377215173) (lf 9371927873127721943092) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 8855491117547673960538) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647199) (lf 16107233392) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 8855274910680699322396) (lf 12819243183) (lf 12819243183)) (node (lf 13758980293) (lf 8412724203990356328502) (lf 13758980293) (lf 13758980293)) (node (lf 811059) (lf 7305649318299359805448) (lf 811059) (lf 811059))) (node (node (lf 810733704834072708) (lf 900825487919087680) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091763) (lf 1026920782142144566) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295908500) (lf 8412616123096857378880) (lf 14295908500) (lf 14295908500)) (node (lf 3449251) (lf 6125012668180596998164) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 16644407416) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 6863008549512073887796) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 9150566955237920948296) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7305649328194964455450) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 999907975907491910) (lf 13221666949)) (node (lf 11879620745) (lf 128658162139236) (lf 11879620745) (lf 11879620745)) (node (lf 12027736546106405347334) (lf 9150666023434607001652) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 8855491123045232099428) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 109962706092039) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 8855337961075482624028) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 9372026953419035902006) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 855785093397463048) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 1144024265575612488) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 1116998272247857216) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568218308758) (lf 9150539929242110165056) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211535) (lf 828755799856988180) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516225552) (lf 105565330604086) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926223028272) (lf 7822257255745224917044) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 9371981927318366765128) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 7231889376796291186720) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989884648439812) (lf 3383707) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 129204361732267) (lf 1008900885000749084) (lf 129204361732267) (lf 129204361732267)) (node (lf 4899528713) (lf 7822284278442500816950) (lf 4899528713) (lf 4899528713)) (node (lf 132507192090799) (lf 855771897982861344) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 900818886352863243) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 8412724189696705167388) (lf 3557187603) (lf 3557187603)) (node (lf 15101173905) (lf 8633977048683239768122) (lf 15101173905) (lf 15101173905)) (node (lf 8121147497) (lf 6124985642184786214924) (lf 8121147497) (lf 8121147497))) (node (node (lf 8043618172539877081226) (lf 1053968765702455398) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325099) (lf 1053954474534322252) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066907) (lf 9150611986836148224064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 6493992586751244533782) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 8855301945472603127860) (lf 5033730115) (lf 5033730115)) (node (lf 15369535652) (lf 8855473095452583051340) (lf 15369535652) (lf 15369535652)) (node (lf 3375437) (lf 891800694129475616) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 7231916400593078714404) (lf 155653)) (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 8043681235024925491252) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 9372062994310682837068) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 900799099506311300) (lf 11543830539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167022243) (lf 6715425576528734748700) (lf 129205167022243) (lf 129205167022243)) (node (lf 7047028745) (lf 9150449851752004452406) (lf 7047028745) (lf 7047028745)) (node (lf 140203907735727) (lf 5460866824533992112136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812111379) (lf 1008905279020367883) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 9371954881531346681884) (lf 12550856883) (lf 12550856883)) (node (lf 16175079569) (lf 8855355991966666555450) (lf 16175079569) (lf 16175079569)) (node (lf 16712122552) (lf 7231790286609372577804) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143888187405) (lf 1080992562758418538) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1026937274816561236) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489179290) (lf 9150639008433912496192) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490077) (lf 6494019608349008805910) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3408225) (lf 101166479114282) (lf 1335431)) (node (lf 15369347237) (lf 126457259802696) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 8265096207105371308084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 9150621005030519259220) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552966797) (lf 14228217940) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8043600157037493141532) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 9371864823832450269238) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713640) (lf 7305604282303086018568) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 29139004465157) (lf 900822189115768890) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416622741) (lf 1008905284121002036) (lf 12416622741) (lf 12416622741)) (node (lf 1728707) (lf 9371972912422530613306) (lf 1728707) (lf 1728707)) (node (lf 140204243140798) (lf 7305631306099873546252) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302559) (lf 12081004596) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 1117018063457157220) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114603743) (lf 8412670170690432434248) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 891795196571336726) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 891817186803892286) (lf 4630618117)) (node (lf 15503581351) (lf 126458467762266) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182341) (lf 9150593965840568942644) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 8855464099248444571744) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 17046790270) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 8043645193033766928412) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 9371954895824997842998) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 747672311913824264) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519248516) (lf 918844284475113544) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642841239) (lf 1144014372453990454) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005335) (lf 9371846814931498893376) (lf 14967005335) (lf 14967005335)) (node (lf 3211529) (lf 7453178241490100633620) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 112162266251316) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 8043600170231632674868) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 8855446071655795523656) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 101165405372442) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 131956831289446) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007486189767) (lf 7527109351664846848054) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438324303) (lf 8855491124144743727206) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 125355869429860) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 8486421093999130017820) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845519) (lf 8265006138411358617658) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 7305793433487435923464) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407194837147) (lf 1117004867103031372) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 1008916279237279816) (lf 16711622837) (lf 16711622837)) (node (lf 189122443116616) (lf 8855419045659984740416) (lf 189122443116616) (lf 189122443116616)) (node (lf 3178773) (lf 909828289731313684) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454609) (lf 125356540198966) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575601) (lf 8855274923874838855732) (lf 12953575601) (lf 12953575601)) (node (lf 55531981545509) (lf 9372062992111659581512) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227973) (lf 7231916398394055458848) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 7305676356389798494246) (lf 286731)) (node (lf 8338730055520019054755) (lf 119859653066816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8633977045384704884788) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 8412724220483030745172) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 1409035) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 7822230220953321111580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490495625) (lf 8265042165009354391606) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485263) (lf 7305541231908302716936) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403094675) (lf 1080962874132037639) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 9371972895929856196636) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069697327248) (lf 8855392020763685584954) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 69826438225983) (lf 666609717644263436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305586188) (lf 102265050841116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1532085) (lf 1117009267364134996) (lf 1532085) (lf 1532085)) (node (lf 53332690034767) (lf 9372062987713613070400) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 7453250300183650320406) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3424613) (lf 8781541985277836836906) (lf 1597579)) (node (lf 125905692565637) (lf 116561923440716) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 8855392017465150701620) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 9372026969911710318676) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046286980976582794) (lf 15301927012) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 8633895967397272535068) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478226456714) (lf 8486457137089800208438) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175186096) (lf 7231844327605877866504) (lf 16175186096) (lf 16175186096))) (node (node (lf 10182981046450943836164) (lf 1035930178205564986) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 1080962878159061044) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 9150639005135377612858) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 13423181896) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 1144040760733057126) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 9150539933640156676168) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 6493974574551758274586) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 7453376426261984362564) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 125359358771296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 9150611980239078457396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411765419) (lf 9371981940512506298464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433739) (lf 837755301926486044) (lf 1433739) (lf 1433739)) (node (lf 62126769446959) (lf 8855301932278463594524) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 9150611981338590085174) (lf 6375989319) (lf 6375989319)) (node (lf 135255098540210) (lf 7305676339897124077576) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1252030384766599174) (lf 1008916276754251848) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 135802505322647) (lf 1116994973712973882) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 9150503900445091135552) (lf 16577716375) (lf 16577716375)) (node (lf 3326217) (lf 828750302298767380) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751548590) (lf 8633895980591412068404) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15504023779) (lf 8634103157169387765832) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 6272631663363885400096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 8412553067204515938358) (lf 15503843527) (lf 15503843527)) (node (lf 110620845065368920025317422) (lf 9372026979807314968678) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 131952939196528) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 8412670146501176623132) (lf 16174686353) (lf 16174686353)) (node (lf 15101190345) (lf 9150449853951027707962) (lf 15101190345) (lf 15101190345)) (node (lf 17114783975) (lf 8781541966586139164680) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194820755) (lf 1080980468130512980) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576115739) (lf 1080973873275338824) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 8634085138372831739968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 882786897804951572) (lf 3162391) (lf 3162391))) (node (node (lf 8265006124671624773776) (lf 136351656640566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953526449) (lf 7527136372163099492404) (lf 12953526449) (lf 12953526449)) (node (lf 13134604253569890156580) (lf 9150539935839179931724) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227975) (lf 891813892027105312) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 891813892429758502) (lf 548899)) (node (lf 1315079680977813508) (lf 131954281152576) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 9150593983432754987092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 12214919222) (lf 1663115) (lf 1663115)) (node (lf 11611234469) (lf 8855247889082935050268) (lf 11611234469) (lf 11611234469)) (node (lf 58829979623499) (lf 8855337975369133785142) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762366017742) (lf 7010429355525432049672) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013723795) (lf 1116991671687872523) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703204) (lf 8855491083462813499420) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107603027) (lf 8412724206189379584058) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884026638398) (lf 6272586616372495335436) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86322065875085) (lf 119857237147676) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581229) (lf 1026943871886327904) (lf 1581229) (lf 1581229)) (node (lf 69825364451359) (lf 8412634141893413404744) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 855785094336987158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 909831590682116158) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 123159530176596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 8486484157588052852788) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642341) (lf 9150612001129799385178) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253963) (lf 15436177510) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 7084387479601361141788) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 9371900852629469298742) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 1116994971498381370) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578662) (lf 918834391085056054) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308434414017740820) (lf 7822320312737077985344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260675) (lf 7305766414088694906892) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 15302230116) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 1117024660526923888) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587343) (lf 8486484168583169130568) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 7453205266386399789082) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 999906876395864132) (lf 11074117765)) (node (lf 12416589991) (lf 136354475212896) (lf 12416589991) (lf 12416589991)) (node (lf 12027628456416746422278) (lf 9371981916323250487348) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857655943338) (lf 8855473108646722584676) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695879) (lf 100067101990966) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333678096) (lf 8265042150715703230492) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1695943) (lf 9371981917422762115126) (lf 1695943) (lf 1695943)) (node (lf 958517) (lf 7305703361494888349704) (lf 958517) (lf 958517))) (node (node (lf 819742003734659206) (lf 1080973871060746312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 1035933478955040832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254830104726) (lf 8486457142587358347328) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260685) (lf 8781370836397368541204) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371806279240076607646) (lf 7084387492795500675124) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772475619) (lf 8634112164368642523208) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 3506557) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994736874783047434250) (lf 864785696924631068) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729259987013) (lf 9371783759039157452854) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090855) (lf 9372063014101892137072) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715081) (lf 864790093830291508) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 9371900838335818137628) (lf 3691421747) (lf 3691421747)) (node (lf 16174915785) (lf 8265042167208377647162) (lf 16174915785) (lf 16174915785)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 1117012563684425818) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629402) (lf 1008918478260535372) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 8486529200181396406336) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 6493974572352735019030) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 112162668904506) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 8412580087702768582708) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369781412) (lf 8486529206778466173004) (lf 15369781412) (lf 15369781412)) (node (lf 3162443) (lf 7305793446681575456800) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1071957877524906022) (lf 1204357)) (node (lf 15369281699) (lf 116561655005256) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 8855355988668131672116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 9150611997831264501844) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 12886007872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185293) (lf 7084369465202851627036) (lf 11611185293) (lf 11611185293)) (node (lf 99740291233317385788735498) (lf 8265060179407863906358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762097385646) (lf 7305586267904576503816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7748434236364146507923) (lf 900819990092513334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 819754099771097140) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698586323) (lf 9150593969139103825978) (lf 14698586323) (lf 14698586323)) (node (lf 140204310257855) (lf 7453178237092054122508) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805813397) (lf 128653330300956) (lf 10805813397) (lf 10805813397)) (node (lf 1417373) (lf 1144037462198173792) (lf 1417373) (lf 1417373)) (node (lf 12913288357382577569822) (lf 9150503904843137646664) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309863) (lf 7305793441184017317910) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 1071965575314260038) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 131955623329876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 8412724202890844700724) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960349040712) (lf 9150639022727563657306) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 647215) (lf 16107266160) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 9150422815860589019164) (lf 16040468655) (lf 16040468655)) (node (lf 13758980237) (lf 8486511180285328752694) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 7453223270889304653832) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 1026926277485690944) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 1035927981396901942) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112082825364) (lf 8486403099391829803072) (lf 117112082825364) (lf 117112082825364)) (node (lf 3482023) (lf 6272586620770541846548) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 17047060606) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 7084369478396991160372) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338081) (lf 9371927884122838220872) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 828753601236353050) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 1071965570348154950) (lf 13221798021)) (node (lf 12416491657) (lf 131956697071716) (lf 12416491657) (lf 12416491657)) (node (lf 12027736546106338197510) (lf 9372026952319524274228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856929895) (lf 9150639028225121796196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 116559776407636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686383) (lf 9150485866255372320796) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 9372062982216054931510) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 891813890416492552) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 1080976068271767559) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 1144019870012129344) (lf 12953526455) (lf 12953526455)) (node (lf 6510256201) (lf 9371900858127027437632) (lf 6510256201) (lf 6510256201)) (node (lf 3244303) (lf 828759098391920660) (lf 3244303) (lf 3244303))) (node (node (lf 123705863954589) (lf 109963377180726) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926223028256) (lf 8043618184630142189620) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 8855491107652069310536) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 7305676353091263610912) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989885118226438) (lf 3408255) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129204227498147) (lf 1026915283510263836) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735783) (lf 891800695001890848) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1319057) (lf 900818890849321012) (lf 1319057) (lf 1319057)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 16174915729) (lf 8855337977568157040698) (lf 16174915729) (lf 16174915729)) (node (lf 1693419988264583272) (lf 6272559594774731063308) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286173) (lf 1080990363466727526) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 1080976072298594380) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 9371972915721065496640) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 7010501420816051503126) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 9150449850652492824628) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 9150621000632472748108) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 828753601907441700) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3211609) (lf 7231979450987862016036) (lf 286725)) (node (lf 15235080355) (lf 139650460008506) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 8265042163909842763828) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 8486484175180238897236) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 106507) (lf 10470088732) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 7084360458003596869660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 9371810780636921724982) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485287) (lf 5534653800828964536328) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5570207763) (lf 1026919680415924276) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 8486529180390187106332) (lf 12282388643) (lf 12282388643)) (node (lf 1080987069697327304) (lf 9150503897146556252218) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 2039992) (lf 7305577262904345001996) (lf 2039992) (lf 2039992))) (node (node (lf 1279039888305635348) (lf 1117021359777448042) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816351084699) (lf 1035944474071318612) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410617757850) (lf 9371999937318829768768) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522845) (lf 7010528442413815775254) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3514795) (lf 855777394668585002) (lf 1597575)) (node (lf 12148056197) (lf 131954818023496) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115941660810297348) (lf 8412670159695316156468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 9371981933915436531796) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 14630871130) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 8264961085922410414108) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 8043735279319965663286) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792662138928) (lf 693629116385280008) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46732801187861) (lf 900822189384204346) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1026919682630516788) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 8855473085556978401338) (lf 1728659) (lf 1728659)) (node (lf 140203706269886) (lf 7453205258689818394636) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846491) (lf 12215222326) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 1144039661221429348) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321375) (lf 8486457146985404858440) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 8781541974282720559126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 8781541996272953114686) (lf 4630683653)) (node (lf 15503646887) (lf 131956025983066) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 9371954894725486215220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630361895557480490) (lf 9150612004428334268512) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433745) (lf 810733704162213916) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 8486529194683838267446) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 6494019600652427411464) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 954873077803057159) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 900822191598796858) (lf 100617327796375) (lf 100617327796375)) (node (lf 14161600663) (lf 7822338327135587500096) (lf 14161600663) (lf 14161600663)) (node (lf 3227913) (lf 8781343814799604269076) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833775) (lf 8264961099116549947444) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 9150593976835685220424) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 7305793443383040573466) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 136354877866086) (lf 101166211170440) (lf 101166211170440)) (node (lf 15503794375) (lf 7822257256844736544822) (lf 15503794375) (lf 15503794375)) (node (lf 69826438291535) (lf 9150639029324633423974) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 126455381057638) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 8633995046589074866204) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893214409) (lf 8412580091001303466042) (lf 13893214409) (lf 13893214409)) (node (lf 16712130791) (lf 7453367386077380771848) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 1008922873824018516) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 1026930677746794568) (lf 16711688377) (lf 16711688377)) (node (lf 189124053729352) (lf 9150566950839874437184) (lf 189124053729352) (lf 189124053729352)) (node (lf 3195157) (lf 101165002719252) (lf 3195157) (lf 3195157))) (node (node (lf 864779649745649808) (lf 126456051843126) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575585) (lf 9150422829054728552500) (lf 12953575585) (lf 12953575585)) (node (lf 57731139018789) (lf 8486457149184428113996) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 7305703374689027883040) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 828759099599880230) (lf 548875)) (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8855337974269622157364) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8486511196778003169364) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 1409163) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8264952078723155656732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514207752328) (lf 8412616117599299239990) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203773485231) (lf 7453115184498247565320) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013707411) (lf 1080962874132037643) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 8855473069064303984668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080987069697294480) (lf 9150539925943575281722) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1720444884563640414) (lf 8781316788803793485836) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223397525) (lf 105563585773596) (lf 88521223397525) (lf 88521223397525)) (node (lf 1532077) (lf 1144030865128407124) (lf 1532077) (lf 1532077)) (node (lf 69825498701915) (lf 7822338331533634011208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 7231916392896497319958) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3457381) (lf 891809490222497840) (lf 1335443)) (node (lf 125906229436549) (lf 126457528238156) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 9150539922645040398388) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 9372062998708729348180) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 253969) (lf 15301959780) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 8855256896282189807644) (lf 7449468971) (lf 7449468971)) (node (lf 8634058123378647646346) (lf 8634031089679745056822) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958547) (lf 7305631303900850290696) (lf 958547) (lf 958547))) (node (node (lf 10182981059645083369476) (lf 1080966172666970119) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307680295) (lf 1116991675178090548) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933445) (lf 9372026955618059157562) (lf 5704933445) (lf 5704933445)) (node (lf 3195139) (lf 7305676342096147333132) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 13691617356) (lf 2080595991) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 1080992564973011050) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587355) (lf 9371900862525073948744) (lf 17114587355) (lf 17114587355)) (node (lf 3260721) (lf 828750302701420570) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 891820485338775620) (lf 11074084997)) (node (lf 11879637157) (lf 126458870415456) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172895966150788) (lf 9371972909123995729972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129207851638955) (lf 9150639026026098540640) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695883) (lf 1116978478555529244) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 9150449837458353291292) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731143) (lf 9371972910223507357750) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 7453250292487068925960) (lf 991349) (lf 991349))) (node (node (lf 1252030385236402182) (lf 1026930675532202056) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 7010591510958326464662) (lf 900825490133680192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 8043735284817523802176) (lf 16577519767) (lf 16577519767)) (node (lf 3178765) (lf 7010483405318030360596) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (node (lf 9371810785588751548574) (lf 8855256909476329340980) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15772459235) (lf 8855464086054305038408) (lf 15772459235) (lf 15772459235)) (node (lf 3244351) (lf 6493992592248802672672) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 139654083887216) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 8486340043499488362550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110621361578709332567638062) (lf 9372063008604333998182) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715085) (lf 136350985707640) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 8486457122796149047324) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174932169) (lf 9371810782835944980538) (lf 16174932169) (lf 16174932169)) (node (lf 2089207) (lf 909801898499457032) (lf 2089207) (lf 2089207))) (node (node (lf 120409073901723) (lf 1035947770391609434) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 1117002670294368328) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 8855446067257749012544) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 891794097059708948) (lf 3211543) (lf 3211543))) (node (node (lf 1008911880453079184) (lf 139650191573046) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953526433) (lf 7822284277342989189172) (lf 12953526433) (lf 12953526433)) (node (lf 13134604255219358924836) (lf 9371900864724097204300) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3260743) (lf 101165808025632) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 909828290939273254) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 136352327729216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336097181763) (lf 8265060178308352278580) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941351) (lf 9371954912317672259668) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 12214951990) (lf 1155085) (lf 1155085)) (node (lf 11611234445) (lf 9150395794262824747036) (lf 11611234445) (lf 11611234445)) (node (lf 99739700883462732043010058) (lf 9150485880549023481910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762366017710) (lf 7305577260705321746440) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161207443) (lf 837769590141796359) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703188) (lf 9150638988642703196188) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586627) (lf 8486511182484352008250) (lf 6107586627) (lf 6107586627)) (node (lf 14093884494345342271550) (lf 828747003226963980) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10537361557) (lf 123155772080156) (lf 10537361557) (lf 10537361557)) (node (lf 1581213) (lf 1035951071141085280) (lf 1581213) (lf 1581213)) (node (lf 12913153249393756454942) (lf 8486421118188385828936) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 891813891356016662) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3457383) (lf 104465953521726) (lf 1089541)) (node (lf 10847144907794593103878) (lf 125358553464916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 8855419039062914973748) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 8855473103149164445786) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385031) (lf 15704580202) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 7379535384781250838556) (lf 11879702699) (lf 11879702699)) (node (lf 182524098199620) (lf 8486484158687564480566) (lf 182524098199620) (lf 182524098199620)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899))) (node (node (lf 117110136348821) (lf 1144016569262653498) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578646) (lf 954863188104085558) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112149942421) (lf 8043681241621995257920) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 891789699013197836) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 15436447846) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117047) (lf 1144046258291196016) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587295) (lf 8634058121173113978952) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 6272631660065350516762) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 1071964470836527172) (lf 13221601413)) (node (lf 12416508041) (lf 139653010145376) (lf 12416508041) (lf 12416508041)) (node (lf 98531217785703672605851654) (lf 9150639001836842729524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 9150621013826612281444) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433759) (lf 102266125246522) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 8412616103305648078876) (lf 11879702701) (lf 11879702701)) (node (lf 1827023) (lf 9150639002936354357302) (lf 1827023) (lf 1827023)) (node (lf 2023543) (lf 7453277314084833198088) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1117002667811340360) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1053947877464555584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254024700054) (lf 8634031095177303195712) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293453) (lf 828752501322055700) (lf 3293453) (lf 3293453))) (node (node (lf 10625612834976808796176) (lf 139650057355316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 7379535397975390371892) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 8855473093253559795784) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 7305658338692754096160) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736881380318601226) (lf 900814493943660572) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735787) (lf 666609718516678668) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456905) (lf 900818886352863239) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8265123215508996046876) (lf 3959857203) (lf 3959857203)) (node (lf 13758963857) (lf 8412616119798322495546) (lf 13758963857) (lf 13758963857)) (node (lf 2023607) (lf 5903624713299868942348) (lf 2023607) (lf 2023607))) (node (node (lf 8043618172539944263818) (lf 1035951068926492768) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414162721943142426) (lf 1026932876770050124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 8634103152771341254720) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 8486367063997741006900) (lf 1597507) (lf 1597507)) (node (lf 125909249589412) (lf 8855464088253328293964) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195211) (lf 7453367399271520305184) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 7453376409769309945894) (lf 1335429)) (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 9150503893848021368884) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 9371972926716181774420) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887797105876965343236) (lf 13422878792) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 792728653582860428) (lf 7379517370382741323804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410282221763) (lf 8486421108292781178934) (lf 120410282221763) (lf 120410282221763)) (node (lf 9372022478413690945710) (lf 675614717875765256) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1220629) (lf 954863185889493046) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 900818893063913524) (lf 12148170917) (lf 12148170917)) (node (lf 14295916739) (lf 9371954898024021098554) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 6272613637970259607564) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805813389) (lf 131951865233436) (lf 10805813389) (lf 10805813389)) (node (lf 864793395117523100) (lf 1035953270164340836) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15101321435) (lf 9371864833728054919240) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 882787997316579350) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 130854232637544) (lf 4630585349)) (node (lf 12282290339) (lf 136353669906516) (lf 12282290339) (lf 12282290339)) (node (lf 125907571875973) (lf 8486511179185817124916) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860044872) (lf 9372063002007264231514) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 81605370723245044590002182) (lf 16644104312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 9371783744745506291740) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 8634085132875273601078) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651122103079349665842) (lf 6272640657369000624136) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 954862087519248530) (lf 1053947875249963072) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 1053942379906416694) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112082825364) (lf 8633977051981774651456) (lf 117112082825364) (lf 117112082825364)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 102266661453876) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 7379517383576880857140) (lf 105015911309471) (lf 105015911309471)) (node (lf 193520556818464) (lf 8412724213885960978504) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408183) (lf 7305658335394219212826) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 136354743648356) (lf 12416589961) (lf 12416589961)) (node (lf 13490512067) (lf 9372062981116543303732) (lf 13490512067) (lf 13490512067)) (node (lf 69826572574827) (lf 9150666049822886068324) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 123156845821959) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 9371846795140289593372) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714443) (lf 7379562422871689527354) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 101164197412872) (lf 8523800679) (lf 8523800679))) (node (node (lf 85231410240267290920763402) (lf 1080976069815566412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 918844286689706056) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967253) (lf 8412697187890150195264) (lf 8120967253) (lf 8120967253)) (node (lf 3260687) (lf 7010555462912068419604) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454623) (lf 112162400469046) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047604256) (lf 8264979113515059462196) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8634112179769926238370) (lf 9150639012831959007304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 7453250305681208459296) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 9731907717) (lf 9731907717)) (node (lf 129205167038635) (lf 1080958479038808092) (lf 129205167038635) (lf 129205167038635)) (node (lf 7047028805) (lf 8412580088802280210486) (lf 7047028805) (lf 7047028805)) (node (lf 132507192058063) (lf 101166210785318) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1450129) (lf 918833289358835764) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 8634085118581622439964) (lf 12282405043) (lf 12282405043)) (node (lf 16175079625) (lf 9150485882748046737466) (lf 16175079625) (lf 16175079625)) (node (lf 2040054) (lf 6493920523659648335884) (lf 2040054) (lf 2040054))) (node (node (lf 18143888236565) (lf 1080990363735162982) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550824107) (lf 1117004869317623884) (lf 12550824107) (lf 12550824107)) (node (lf 120410684874907) (lf 8855473088855513284672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7231862349700968775702) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 6644392003) (lf 9371810779537410097204) (lf 6644392003) (lf 6644392003)) (node (lf 65428391796839) (lf 9371981929517390020684) (lf 65428391796839) (lf 65428391796839)) (node (lf 3490125) (lf 7305658340891777351716) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548869) (lf 3227993) (lf 7453367401470543560740) (lf 548869)) (node (lf 12013887651) (lf 109964048269376) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8412616116499787612212) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 9150566961834990714964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 10470121500) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 7379508363183486566428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 7527172402059630149686) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411994831) (lf 5682227753418909384712) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 1035926879670681652) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 8855464061865049227292) (lf 12282388627) (lf 12282388627)) (node (lf 1008919579920498832) (lf 8265096210403906191418) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3113076) (lf 7453151215494289850380) (lf 3113076) (lf 3113076))) (node (node (lf 1279039888305635340) (lf 11544002588) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855786745484361882) (lf 1053958872580833364) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 9150666030031676768320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 7231889371298733047830) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3375461) (lf 882798992432857130) (lf 1204363)) (node (lf 15369412773) (lf 136352864600136) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342723) (lf 8486457135990288580660) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 9150639019429028773972) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7526974222789667537028) (lf 15033491552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 8412535038512355262492) (lf 7449485359) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 8265096208204882935862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723713584) (lf 6051252706886319079432) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801122309) (lf 954865384912748602) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148056213) (lf 1035926881885274164) (lf 12148056213) (lf 12148056213)) (node (lf 14698569923) (lf 9150620990736868098106) (lf 14698569923) (lf 14698569923)) (node (lf 1148553160883421374) (lf 6272640659568023879692) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846487) (lf 12483657786) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 1080990365949755494) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862863) (lf 8634031099575349706824) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 6051252716781923729434) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 909831585313407038) (lf 4630814725)) (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (node (lf 7822338331541218279556) (lf 8486529193584326639668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411962059) (lf 9371972933313251541088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 819740897712504839) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 8486367050803601473564) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 8634103147273783115830) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7010528434717234380808) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 954873081225707592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 954865387127341114) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716423) (lf 8486421113790339317824) (lf 16577716423) (lf 16577716423)) (node (lf 3260681) (lf 6125039689778361270292) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 119858847760436) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 8412535051706494795828) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 9371954905720602493000) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 882790196339834906) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 101166882275464) (lf 139653412798566) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893165251) (lf 8043618185729653817398) (lf 13893165251) (lf 13893165251)) (node (lf 69826438291503) (lf 9371999958209550696550) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473609) (lf 131952938975239) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 8855355975473992138780) (lf 12953460881) (lf 12953460881)) (node (lf 15101190349) (lf 8486367067296275890234) (lf 15101190349) (lf 15101190349)) (node (lf 2040055) (lf 882780300735184904) (lf 2040055) (lf 2040055))) (node (node (lf 120407060603027) (lf 1035944471856726100) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120780468) (lf 1035937877001551944) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 189124053827656) (lf 8412724209487914467392) (lf 189124053827656) (lf 189124053827656)) (node (lf 3227925) (lf 1071957876316946452) (lf 3227925) (lf 3227925))) (node (node (lf 1008894837821505680) (lf 128655075131446) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691389105) (lf 9371783757939645825076) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604255219359170628) (lf 8634031101774372962380) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3162439) (lf 7453277327278972731424) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 855785095410728998) (lf 286739)) (node (lf 55528894275619) (lf 125357211287616) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 9150485879449511854132) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 8634085149367948017748) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 12080701492) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8412526031313100505116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 8486403093894271664182) (lf 1663051) (lf 1663051)) (node (lf 140203773452495) (lf 630578721601978376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161191059) (lf 1080962875944468532) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9150620974244193681436) (lf 1482805) (lf 1482805)) (node (lf 1080987069563076752) (lf 9371900854828492554298) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1720444884563640382) (lf 7305586270103599759372) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223397517) (lf 109961632350236) (lf 88521223397517) (lf 88521223397517)) (node (lf 1532061) (lf 1080983768879988826) (lf 1532061) (lf 1532061)) (node (lf 53332690034719) (lf 8043699260418551283784) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 7453277321781414592534) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3506533) (lf 882809992917844030) (lf 1597587)) (node (lf 8412526040113556504708) (lf 131955086458956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 9371900851529957670964) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 8486511200076538052698) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385041) (lf 15436144742) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 9150404801462079504412) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 8855392018564662329398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958515) (lf 7453205256490795139080) (lf 958515) (lf 958515))) (node (node (lf 117108525670547) (lf 1080966172666970123) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 1144013272942362676) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933397) (lf 9372062984415078187066) (lf 5704933397) (lf 5704933397)) (node (lf 3227907) (lf 855785093665898508) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 14228488276) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117051) (lf 1117021361992040554) (lf 140200686117051) (lf 140200686117051)) (node (lf 14967070879) (lf 8265123239698251857992) (lf 14967070879) (lf 14967070879)) (node (lf 3309873) (lf 7010483408616565243930) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 8781541999571487998020) (lf 13221568645)) (node (lf 12416508069) (lf 128657893703776) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172896167501956) (lf 8855473082258443518004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130857656139978) (lf 9372026976508780085344) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 1302663) (lf 1302663)) (node (lf 1369129474381430800) (lf 9371810766343270563868) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449862223) (lf 8855473083357955145782) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 765686710423339016) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 1035937874518523976) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 954868685662224448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104774) (lf 8265096213702441074752) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749213) (lf 128654940913716) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371810785588751483038) (lf 9150404814656219037748) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789635) (lf 9150611991234194735176) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 7305649331493499338784) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 139654620758136) (lf 58827831861283) (lf 58827831861283)) (node (lf 1646665) (lf 8855274924974350483510) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332299202606) (lf 9150666053121420951658) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 837768496066019380) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 8855392004271011168284) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16175079631) (lf 7822320309438543102010) (lf 16175079631) (lf 16175079631)) (node (lf 17114783927) (lf 1071931485487693832) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073868947) (lf 1080983766396960858) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 1144024268058640456) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 9150593972437638709312) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 7305604289999667413014) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453062800) (lf 105565599039546) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12953460897) (lf 8043645206227906461748) (lf 12953460897) (lf 12953460897)) (node (lf 125909316706469) (lf 8486511192379956658252) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 7305766425083811184672) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 999900283486847014) (lf 1106053)) (node (lf 11611185315) (lf 139650862661696) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 8412634130898297126964) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 8486529211176512684116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42333143932933) (lf 12483354682) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 9371756723147742019612) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 9371846809433940754486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 666607518621007880) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 837769590141796363) (lf 12013756563) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 9372026939125384740892) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107586579) (lf 8634085135074296856634) (lf 6107586579) (lf 6107586579)) (node (lf 140204310388959) (lf 7010456379322219577356) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10537361549) (lf 125354795368476) (lf 10537361549) (lf 10537361549)) (node (lf 1482925) (lf 1053965469650600032) (lf 1482925) (lf 1482925)) (node (lf 12913288357932669026334) (lf 8633995070778330677320) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3227943) (lf 909828289865531414) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3309929) (lf 1071961177267748926) (lf 872488965)) (node (lf 10847144912192639614982) (lf 126458065109076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 9150566944242804670516) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 9150621008329054142554) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 15704612970) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 8264979100320919928860) (lf 11879702695) (lf 11879702695)) (node (lf 1495237412451287052) (lf 9150566945342316298294) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 7010501413119470108680) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 900825487650652224) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 1008906383632629814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295908548) (lf 8265042170506912530496) (lf 14295908548) (lf 14295908548)) (node (lf 3416479) (lf 7010438369321756573716) (lf 3416479) (lf 3416479))) (node (node (lf 6375858207) (lf 16107536496) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 1144050656337707128) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918371161129118) (lf 8855419050058031251528) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 7231862351899992031258) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 909835983359918150) (lf 11074183301)) (node (lf 12416589989) (lf 126459138850916) (lf 12416589989) (lf 12416589989)) (node (lf 12027736542807803314182) (lf 9371999930721760002100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071985919098699946) (lf 9371981942711529554020) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695903) (lf 105564660129856) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 8486403079600620503068) (lf 132503030849709) (lf 132503030849709)) (node (lf 1958095) (lf 9371999931821271629878) (lf 1958095) (lf 1958095)) (node (lf 8523817079) (lf 792708308187611144) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029725442067) (lf 1117002668079775816) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 1080969475228827712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830006422) (lf 8855392024062220468288) (lf 135254830006422) (lf 135254830006422)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884652048) (lf 102266795671606) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 7527109350565335220276) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 9150620998433449492552) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 828755800662294560) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 918828892453175324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028807) (lf 7527136373262611120182) (lf 7047028807) (lf 7047028807)) (node (lf 132507192090831) (lf 720660610626617370) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187977) (lf 900818890580885556) (lf 1187977) (lf 1187977)) (node (lf 3557187619) (lf 8855419025868775440412) (lf 3557187619) (lf 3557187619)) (node (lf 16175079629) (lf 8486403096093294919738) (lf 16175079629) (lf 16175079629)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 1117015861950873696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325107) (lf 1035940076024807500) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066955) (lf 8855464081656258527296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 6272631657866327261206) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 8633941016587685855284) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 9150611993433217990732) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342667) (lf 882793494874718240) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 891803992664358950) (lf 1597573)) (node (lf 125906229436579) (lf 123158724870216) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 9371864822732938641460) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 8634112170965712289876) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887797112474035109892) (lf 13422911560) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1433647) (lf 7527091322972686172188) (lf 1433647) (lf 1433647)) (node (lf 129206375243971) (lf 8855355989767643299894) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 5903651732698609958920) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 1035927979182309430) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170901) (lf 918833291573428276) (lf 12148170901) (lf 12148170901)) (node (lf 14295916691) (lf 8486529196882861523002) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271902) (lf 828750301761896460) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10537312397) (lf 136349911810076) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 1053967668673855588) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 8043735289215570313288) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7453376400973216923670) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 882809987549134910) (lf 1409392645)) (node (lf 15503515811) (lf 139652204838996) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 8634085131775761973300) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 8486529217773582450784) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 16644137080) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 7379562406379015110684) (lf 12819226795) (lf 12819226795)) (node (lf 13758931085) (lf 8855446061760190873654) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 828753600028393480) (lf 2023651) (lf 2023651))) (node (node (lf 954862087049461892) (lf 1116998269764829248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 1080963977670688822) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295793812) (lf 8855337980866691924032) (lf 14295793812) (lf 14295793812)) (node (lf 3383707) (lf 7010456383720266088468) (lf 3383707) (lf 3383707))) (node (node (lf 14966595743) (lf 105565196386356) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866551) (lf 7527091336166825705524) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321377) (lf 8486511190180933402696) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 7305676349792728727578) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 139653278580836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127007083520195) (lf 7084387493895012302902) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826572574823) (lf 9372026978707803340900) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 123156845821963) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 7822338307344378200092) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 7822284280641524072506) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7305766411889671651336) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 1080976068271767563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 954873083708735560) (lf 16711622839) (lf 16711622839)) (node (lf 8120868937) (lf 8486484164185122619456) (lf 8120868937) (lf 8120868937)) (node (lf 3293455) (lf 855785094202769428) (lf 3293455) (lf 3293455))) (node (node (lf 123705863938193) (lf 116560447045686) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926222913568) (lf 8412553066105004310580) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 9150666034429723279432) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 765699904562872352) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490004101) (lf 3539327) (lf 13490004101) (lf 13490004101)) (node (lf 102816082649251) (lf 1116987276057837596) (lf 102816082649251) (lf 102816082649251)) (node (lf 4899512329) (lf 8486367065097252634678) (lf 4899512329) (lf 4899512329)) (node (lf 132507192058031) (lf 104465953628222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 981883684142137396) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8855446047466539712540) (lf 12148170915) (lf 12148170915)) (node (lf 15101141137) (lf 9371846811632964010042) (lf 15101141137) (lf 15101141137)) (node (lf 16712122552) (lf 828743704692031500) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550824091) (lf 1144026467081896012) (lf 12550824091) (lf 12550824091)) (node (lf 122060489244874) (lf 9150620994035402981440) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293467) (lf 828753600967917590) (lf 3293467) (lf 3293467))) (node (node (lf 15235063971) (lf 128655343566906) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 7527172400960118521908) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 9150666036628746534988) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 6494019616045590200356) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p35682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36a255c093095501de03080bd0eae21943a08077000a440a172c2e501b51d6e05e87570eb6219442b87410fd601d40038452895f024c25751b980da0adc06d51b7865e1e6a8dac32f226d46ce01b809ca363457c3d151a381ce13148d151af81ce132c30191a28ec31d8405e51ad8e16166a8d5c70b075946a605e875710ca1d0403b51a780c205228d2c6410935468e23d873180c21cc28d0c36f10a1467e3ab80bca207440c11a519b80c2466a8ced15f0f5501ee030807aa33700ec039519981ca0a8c3cd519780c244ba8cac061007a120403a511587ae0b4a3cdc0612282207c3cd8233001e001488a514180c21d243b99140a26b44d411c519380c205323e7c8450f9d46463b7877aa31f207c3d2518d838e0d3a3f1c8570fc51fc63e987f08eb31d6405e512386da02f4891815ca31745840ea5189a2be1d428c3c107028d09c61b68270a30b0ae41e75183811209c286ec6cd21b946061d183d8a2ff06d40d990ef06e645f643d87c590da1f128bdc06101ca069c0ea81470ede1e2a3aac7a5103e1d5251cc85d0fb1266e51c8125133545e637d886b8e0e216c436886aa2bb1b4c8ae50dd8dae1bea407c86d101d1f0e86e87c290bb217c42e475f8ebe02f2856c2f506291e7e3cf90ad059d45de17a83138da60c4a8bac1c307a545ce314906ca2e30bec1d4837290ef21e443b90ee8ecb1d944338742a2df1b3417a83730f8621e442c86faa2db135c06d516b89c616da39ac0eb0e6945a603581c7067e054a8aec2f522b9448605e91210f41459e432879ea2cb0f54169516390ae1e5a8b0c78b22bf215c3a250fb80ca43ea89bc063226d457618990d106e5456e43c87c2a2b31b4c18990ed0df5455e3d087a905a1455602590a8a1f700e4039474f90ce1d3a839d0fb05a1214635e870720e621428a9d0e90e21454636690f2a29f418c413510b8d7a442c4135145a14217a289cc8670f4144d689c87968f2701948a2474d834a05fc05e809b0eae21943a64735811a0124052472b8f261e6c39587350e821fbc89a514d8eb602f2398c0bd0eae1d6c39587310e821fac89ad13500ed452e42b87eaa2931e6c40f87eea28f1ebc168514583ee08d28a1c3fb08b545060398003028d44fe167874f0f53219c3d4513d812644ee26880daa26f44dc05e476f90ae1dba89cc8570eb544de3ae90a5028d1ebe39a87aea26b001c22a513390ca1daa88dc063223544c6031803b01ca44be039884d817a21343a0477d908a1df2896c485089142be85782cea22344443c9512b835a051a894c2c306a5449e43287928ef3219c3bc47e790ca1f9a892c0bd22471de4890c8670eb1447e3c381d6a23b02f4426878682eb023c0ba511b820e446605e875b0e621dbc0a451178212054a3b8c771108a1e6288ac14700e6444e3b5911190ca1d02887c789221b219c3b2510b90f22142880c0912201426e049909aa2131cd43cd51078b8e439e32190e71075441643d883d90da20f2881c79b017a1cd43af5101857e0a220bcc08f02f143fe0fb823282f304440bc50fd859e43ee05e87a7109b21943ab473b8e76213287cc6dd21ef43a43875065811e05e21e6c6d720c90f2e1e680d50795436e33d87208f8310cc29b473d8e7a1f02868d0d10f85203610182050d951cfe86d873f0f86203487ac3730d7615c2879d0e921dd43c60ac8184a1df1b5c388507b90b61cde39b886b20f5430686087c2a1db216c3d9c86d0f65435638385bd21aa21aa875c6e90df943a643b90e78e7e21a64348706a1cb427401950e38a2615c2870c6df0e21437e09a8538a1bb1cfc86dc7d507b543661ed833521af1f543ddc8790f7521be4378706a1ab21b441147b583a60f6a39cc7b507b61ce43ec50d390ee434643c87b0a19f0c5484fc707213e1ed2866c1d321970f6c864c7d7218f1cdc435870690a7214c35e47ff90be1ffa862c6e30e41430e43c880ca18321e442c50bf8e721efc19a50bd90be1ed285dc02d005e1772394c20905820a1a28bc2bf0509143e2898517084200543ef88650e51141628280c70a1d42e636f83a5066542de00d802f088d42d60fd8293050942ce2a4854102354236203908c9bff024c26c8407095d37e608481389a07340c6facdf50c4e18cc6fd4df59bfe18a46fc4d039bee37d43168df29a03340468286331a0542c616890af8f2642b643287a6a15701bc378846ca15301a40798082a14f1fb4852c8450ee1428e06680d3006517b636785ed21431c1c415909f90be21ba84ec1fd03fe1b2a2a8c6f10aa201bc26c846ca137136c25750998dce1bf284bc0f30376079284ac4e301b5424e35f86c50aa51c0e3728702902f219440b41ef821204ea0f4c1ef018607a2848cb59071a33aa847c6e30e01423604984d9094d155e2ab86c10aa1422e11385f8a113154c2a886f1210d41f6049840120f9421e269806f090a0ffc2365085837e16fc841c4d50b6d420603484d3091211b283fc06901ee122c041507d89721344253422d8e0e0f64435886d0fad087e116821f006541ee3668706a0f3124c83bc56f20eb1c1c406907390f221a2838c2c1051141be1008284a0db1b3437d85e910b620a64368828a0d7124c2ba50698c2e4172833c4eb09fe036a832c6fb0e1e2164831c87910ed418628e851f0065417e17d83a106e1417610082bd0495) (ReplayFast.packedGroup 6 0x4a2628c8536a4871a0438f4237a48608da943c06b038e036a942c5bf03d94a0e37685a30e454a0603a927fa312026a93ec1c902a549ee345871ea4f30f9c1e452778b9a17c293ac1c705720f9c19f83c8a4e719d43295211855207dc0448065229a1d7c8b1918f2421474e03591d2a4e312c404d526f8e9e0262936c0df006e01ca935c2ad229949a606c8506a4cf15a40b041eb8b7e07aa932c1cb0791498e1b681af02b9498615c81cb2399497e0e59094a4bb075c3c68014a4b71a6c34c92598ba619523e0c5190f81495e1fb8452a4ab19dc06d525380b6111a8f3c1c700d6479a928c32b2379493e0eb809b249b1d3c3c4524ba34e112a8c5c03702fe462a91ec4e324794926195823886970d2c1a186caa48f0a8c30086a10cd542561639094a48b173432a5243a2921162920c7670ea148fe8b081d6a47b1c7490f523b8eee057a91cc2f506e148de3a09235a26647fa919c3130f661f5c1ec52318292429400a522fa33201e2916c4d30a0d48ae1b99229a2b621a2913c3ff088d48960188448a447120c03d4129a2ba04a2858c2a30c021a848588234a4431e743f88456a23f209488f521f858e1a6a90ec5310255486e1e9838907a148660a4919102bd480e90183c8a42f427c18952158caa17342ed822ea42707dc8939167242308cc13b832b06d20f22907c1bd07d207941c7839907960d9c906c6e30df9482e8cc807aa4134274117520787fe11b2902c71d079d480e163871ea4031bb438f51ff835a041c0a451fd8b8a41b28fdc2c723f3138406d51578542455c13951f7a14a05228fac71d058e0f428f9d0c30add47c6899912aa3df0da41ea83c8a3db457c03951db81e212fc05451d18e8244cc42451c1866646ce86387bca36346c403951af8ede05223cfc08903ea1e7a8d6c7db07b5469e20284030d95469603991132255468e1e483cb058e467e37685a30e3d46663a09133029145fe3dd87b08f23084c3c887a2a2df12d43fe8854a2871e64852814686ab1bd41ab434d869a1b0c1aa5135847244c68a48454a15f0194857479f85421e7a881c0652205445603291348e9b1b6c8b7451581c21d32287c5150a1d21e604591a290eb0a8c8d74873835a45fa395c0670e5521c60d391308aa315442a9479780ca1e5a138c08904e121b6152911490cf022c8d248658116470242fc4cf2359215e263914290a7069c8ed484f80de4742424c1a7234d211e0d39198908b02148d9407380c201ca03cc06100f101d603080748bd71b3c2f5415d810e0572119c06504650276042809c813f021404f4273811209ca0afc08702bd0586043816088af019c22b445580ce115204cc0850131125e045849688a7019c229445b80ce116a22cc06708b108de03282368477019411d423980ca08e20a4c0630291052e031814a829b018c0a6414780c6051a24ac08b0929126604584988137021404d43178da60c5a18ac6d306290c6636983188a671b442994277811209da24dc08b09351bee36686fa8bcf1b3c2f345e98d9e17a2421c85f10a51efe42f87be9057217c415478190da1e02397c8570e5d201e42b88068f23215c3c8476790ae1d9a412c865233d1fce43288428fbb21943f947db8fba1f6a3e5c7dd0f951ee63ee87b88f0b1f743c24815904a2052400c82510011ff641287fc8f0720943c14841909e210241ac84f10691fee42787fa905b213c416483b90f220ea419c87910651f4e3e9884890731f4c41c48218fa62082405c7d310151f963e987e4903f207c4234837903e20da40ec8451039202642288088f1b21143c6472d90ce1cb23f0c8670fc11e3e433878e8e0f21d4383485590e61c1a399c8710e0d1af642a86bc802b1ccc00a472f8e5e0052396c72d0029462e0728061231546f603291bca257041c031912aa37f06948df50ad8da642b28f5c6e70e011ca604887288a2f024428b50b5812242d2253c093094d02a604680a8a0d301b483444a9812612a2256c0930959092e036824a851b0244146428581220a12143c091050d0a260488288a0df0244837428b81220a2a236c06f08d9054e0358152810701a404140a7811a029a052c08d014902ae04680aa82e7023c0b94171811e05c20bbc08f02ed47a637286fca0bb01b482e51e7858e45b23cfc79f04e547963708850a317462c03951e38376445e0359116a37f021c081817d02b9461e2ec80328e8b1d1442b87ab059d43ee07390faa2830e4c0f24f5180d606ec0a94f259e4a05fc0be8f069e4b3c940c08f508f530a9407491e28f431ea43d047a5835e0194197918684eb022413a476b835e039c030836d054a461c3b588650e8201840449141103e1e948df8276a3c70f5c16747cd8ede1f328f0c5b723bf14842c251dd8cea1c9287fc0fb0a111f4640f87d08f2f0abc0d7836d21fe0eb43cb88570f993e5e80a832f1f2d1fde3e987f68eef21943bb50afa15e43fa8edc101028d4766017844ca3af023c0e291cca3ab042c01951d38376036a890c4650aa941fe8908276a0e30244838475d809e41fa11ac065046902f63ae80bca3a303f48e7c4d301b5473607e91cb89aa036a559ca99074a2aca8e4c2db01b5471e1eb81d4a38b022489b51c38fce1d028e0c3fb234946fe0028072a26b44d405e51bd855243fa8ddc0fd0ead1fd63f487eb90ce1fd23abc091056a)) (q (ReplayFast.packedGroup 6 0x257406d85a312df03ec2e0495d92ba439c4b7540f89f24d5406d522ba5060e7c2d186b50d9a0b940aa922aa81b1374323840f09514f362d1919f25064bec9c793cd23c60d0c28c854f0a6e421c30686caa1cf1ac424990e6a7ff4ffc3e448139082204aa05c83b0f6150264e58997280f049451a5405910a2284092888ea807279431489e2a803216c41485e6a7ff20542b853fd8cf64fee375871ea7f31464380c6f50d950d7e1af8700a7ef10749fac5c70bcd4fce37783b50e454fc6290857f263a15629f7c41b0c6e179a9f6c51b0b7e160494c9310a7d706f49a453e9894213029f3c5cb0be14c5e2f985f100b64c5a9f2c6f50a9d4c3e85e882b261e0c52227c5c7089e190a9f1c58d0add4f86215843d0065476600d91d8a7bf0e941ed52598126024492c53dd8da63d229edcebf202211d48095313a0124054320901a90634c4c41853d988ca1882888d11100e94f5e37085c910a1436e37590daa7ab0e7c39053d38b8a1b3c42853d18d8a15629e7c093011e160a8c5c1a523154f3628c85a327971bb42a953c98c6645e29ddc09301224914046802b00324eea9e3c41f0bcd4f162c49150a78719cc35553c1844e17ca9dfcf4b1e7a05fc77f53bd872622329ddc4c109e2112a9dcc2f3062944863789120a76f132433793b5903e1d7a9d9c6cd0e0d4ec636683a907994c6e98d8706923f1b6c36c891e9e93427c8bb4f1d8126023c2cf85829e2702447898f1d02fe06047a44f1d9e2602340488efb02fa3c729d7c4930add4eb6049808f2759228e4438891024a228a9d6c51b0b094e9e064802702a53ea6399873b0d453cee399882d0bcd3c4e0468091011e3c4c7d481831e754af626292bca717172c36550bf866a4e9c37d4f4d85f64e8a790c093012249ca78bcf1727163d340c08f209f5f42fc43e4f179e2e3eba9d5c1592753144c83ad0750ae14e363dc938ca74f1cf443153a58d9a4e8e0ac922aa74310fc117539f85ea433a9cec093011e477a9cdc03700ea462442253998db60bec18a917f06694e5e2c483a322a14e5636d82fb074243629c9c3a121954e46863884aa71f168c2e0538d90c61bea78bcf3f03063c5a9c5c17d02fe3c022b6c56d0b8621429c4c05501514e1e36990c6a1f3198487c538590d2456c1b85383840e08243655319a6324e061cd80a68feb13141fd845b0fea126a9bfc0fd0a154df626483fb0c0e116a9bdc60708b14de617284aea6ef022c2638824a6eb0abc0db914ca6e7038c0748e88a6e303bc14880a8a6df070c1c18170a6db1b74387536b81f24da60de80daa6cf03e49b2c1bf01b50a3e15a828f26c707ec1425361809a020a9afc6370c6637529aec62d0c6218a46e6487790ee21629adc45d00654d560359354a1bf146486f53598b8e17aa9abc6a50e762182956d2ad08a54d560378556a6a7138438f53519f463e943008f80a69f4ab422c4f2785420a8c793475581321d548c1534d8c2e092a9a5c1ad020e0572938c0df006e07ac2df850702f649c290ec04524394d2604882bf01b54d1e3288dfea68b11fc9a1c5310ac51d9623f85310eca01d29a0c101020e3bca3b2c76502554cfe3968742a67b1f5c1ed511980c6446299dc10103024ce60d691af0ef6057299bc05b00654cd60fa9182a667175437986ca8f430a8416787a123054cc615081f504e54cbe26685ff08a94c7626c931ca65b070c1c182bf07914cae1c18516a65303bc0545327a17a1f62992c5c50bd10d961b28704a6471ba437f4143821605c209ec143003604f2990c4350be14c7e28d8536a63b101c236531b8f0a0622227c5e7105620fa222c445003e113a98cc0f101514c5e2008446a62b0bcc989c7b906254c4628d8538a61f1ae42f3530d887e14f2985c6f50ab14c2637a8350a60f0ba435553058a3214ea981c4390a7d4c0617983a506694bfe39988410c894bf636285f30be2016c2018446a5f7146429c52f985fa0ca297bc43f0bed4bd63e390bd21594bce2e6864ea5e312842bf52ef8b9e17c2976c4130a6d4bae21c85f0a5d3174401952e78b1a15ca972c6b10bcd4b8e20985e6a5c317442e78032a5bf146c2bf42e58a42160216bc2d705c94b7634180daa5b728e41ed41df83be076c06d52d9858e1a5a96bc27d0ca14b563c28706a5a717342f952d18da621a417a915b06e94b3e17a8374a59b217441f52cb83a6061a964c4d50a06036a2bac5130ae945d615f838322e94b1e3768726a58b01943f7914b221245340058234a587022c2648824a583015405352bf86da0eb20f5c0fb03d54af61fd847b255d4aee0df80fb2395215e0318857214e051a95cc18301310eae15283d707554ade01e80e7090201d295ac5d30c9d4ace15283d70ebe1f441d552b1807a11d4957c455255b470c03a52ab8092029a954c2bb0d52135c34b52a78b564a96290857ea54707040888170a5431bb4390524d813249340eb529f8d96427401985cf045d4a760d9832f028d4a6e290859d0afd4a6608581b9031a05c294bc17102ea04642bf515783ea455a94ac38f014949469288152a30f176c8c346138c1a184c36552938dde1c7a204c40b08121b2a891c0890556448a83fc08905560db483f529188f6180c03c9111a22208d2947c32f0f4a1dc41195033865e04048a191bc9f2f3e5c819528da34e111a945c4d308d9) (q (ReplayFast.packedGroup 6 0x6b40a4876d0e9e027a429c06900de3a2c75680e110a5446e2378025002e12fc22350fd80d201bc756817d110943b608e92fb11413ec601f818102553db63b3877a9d1f033c0108e8e9e4f01a4037806b1d36033c01081b3035a3b7c7518e8f83220dec0b8485380d201bc0358e9b034e04040368ec101a2033c02f8e8f03ae1e2c3c4876f0ef2214c94e832b1dbe0f841e4836906f646fc7514e8f80de01a40c18e8b019e030403780690042005c0bd817d1d1e0292777c4b301353bb601f80e11f613ba6362853c9dcf01bc03686f10c413b4e19788469d8748fc0394eb983e608ca752c06f00d61b1435f85589d3b0e3c0b94041808216249aa4e998df643b418a4e8d81ce0a8c498c82522321d04001807290ef0fb42e0437988fe120c8264041808211e41bc47938042005c1cb8e988c4707dc88143eb85521e4a1bcc04100de5114020848308fe3a5c31188770b7e01bc0358ff91f46413407281a707d624c4821943906f2167c83e9056926301ac0378fa3034e0394036944b203d0de6036806f203e034406783e1079247d41bc905b20521324320921087d701ac0378fa3034e0394036901f01a2030401080170656211c816893106460fac752493180de01ac7d1806d203e1aa482d82b10f3521de037848320b11e9643b90dc80833a5c9aa806f00da01a40208edb1d7e11dc2d18705118222f436b90dd0abe216445090631eda1c3430388ae80833a5c3119355287e11bc06980c100de01b403480410a1224c423b8ec11d1a3a2c3d286a90c3e3bac30088ae9d1f3a8c744c38d02e11e96034806f064616fc7568021002e1aac7428e890f4a3a8c0ca81388f4b0384034806f00d63a6c0d3806d1d820344067817f03ae1e2c3c4876f0ef21e949a58edf06d24812742c06d289924c649880691d1a3a3a498c06d00d23b0c03780691da63ba423780c101a6142404285bf00d601a402f8e9d1d62069c07089310d523bbc15884cd0c0e3ae2498c0691dae222403485bf1d620384067838d12623a142ce907c9da701bc0348ebd9dd211c47734eb9a2325154008845a9d1b030400b931880830104037806911063b8c23e8ee8910701a423884771dcd010631183230082008400b8023285e4e8409c4041a87e188c74b9355096212e425f8041064613dc06880c10042005c74688831d4b0bbc74cc39b0271220e037806911053a360368069283d3a16036806b00d211dc74e8ec31d623bb475282a3034e022c262911a808316fc1c48e8500823a261928021002e514a742c06f00d20fac441ced708ee3b4a020c3d5072601a49b980d100de01ac02f8023050a220c7428e8900823ae474c8ea71d76069c74684c522390106020913f01393a360d381d89d1301b403482a305423af2742c06926e601bc036806b00be3a2c7448e8d1d0a3c9c0d384c521f925de36d938d27712596a1f909912ee157c4b254578d6a0c5274bd43f114d3a563d993b88c473a5c034806f0c463a5274bc4791d2d47468e8919a9d2f01a423b8e96a8ab1fb48a590a5229a00240a45453872a04e29d0c39b274151462e585f2a89f1b1435f8554a89b01a41314515810e1452a25c2af236d512684f93b89edb1bc4a1a462389063db230fc6230d7e187aa23c0cf018207b2a22c48308f240e2920c00d08b53ec60c192409e333c647d881811e453c660c1817d1e314c3628c930ca8871b5c38654418942193aa1fd0990ac222f2a1ec1f3282550663759418a8770e8c877449587f61252a0dc0cf0042506c0b9543981a2033c1f083d09d3f1ecc1894e879d0e3a240c08e9e9d0f060c0be8e86a483026c920812aa55f004c00292ae8847108c3f08742a86f17142f346ff8e821f9c229435d8dd20d7437f523385e648ca958c3f7256146768ce82d0a863034c067806f00d650c42db543580de01aca19c5190aa950c62908554a85f008400b9428a287450c11d542d819e0304a15c1ed072a079aa14c13b284f0e6409f5425874a43841ec94238fb621faa10c2f3074a1b7c388887b10fe1ecc3ed831307b20834a0fc2c904c550760d0941b871e4192a0cc06f00da19ec31154178c96193430d43ab83520eaaa0ad1130299504e15191028e571cac11a50d9835a06bc86c5411851a0e34143540f87ee11c422953b583e64e961588234a74701240758082a457428c23651ab89c211b28c7c5d30cad439e34385d30c35398e25e877f8802129a3aac1030302057a2bcc6ef0e4109c62bc906482bb0db4138815d0006003c3aa42718efe1df48c7875304e2001404c4e398ad605824c1c1b7056646aa3aac2a10ea92606291840f0d9525f62bd908c92f70aa411d49718366051a4b5c1ad020e05f490c495da76a19aa498c1950285248636d86d52506467c2d182c712ba4f34490893118de342c1e389610abe33ea490c6d50db64a0c8cf85a3279a0efc65782c712420f0c4b0855f192525869aa906692bb4a0c8cf82c70b461b644ae896b12fa25ec731868b12e225845864971a5061b644b5922b1c6a0e7c35a93a492d74a0c8cf895d24560e7c35a86cd0d0a38e44b593a3162525ae941919f058e1a3c34289811306168c4b0c1df0b81257636d89e9233e135c36a93cd0d9a48ac8cf865912ba25c44b590e712c213c42af895292bb4a0c2d1919f058e48ac1e3940f2506467c16386cd0cb2) (ReplayFast.packedGroup 6 0x1b4409292aea2bb0e8c8ae48f7804623da957d09f06314aae11185f8a53b156c2ae8dcea52b088c2f9529388ca187a4a3c023128d4a3e31a93f6a4e3074c0c2524d85821aaa91fc201057a0a32908c6e30e4547d68569090a3db45f438751b18d9e45a28c8c6bb062945a62e392fea27f1b5c36d8bd0a247156c2ae8c0ea23b15744e9415d854a057288dc0e1249943f60d79122a0ff06bc83f4ee389ba3b8a73dc6291cf543ee0329374a1db03940eb4857836a215a84ac2ab257d41be157928e8e531b1c3944f6f811a3dba7d8c1031f610de623c83789c7306c471c505b899a4dea82cc62926bd415e15c936aa09f041c99c504b807e4ae2436c0e910d9219e264886690cb1314432485f836e217a1e6c6cd07993b2e0e28eca90a7071442950338dda4f32816c627264940ae162934ca0530e948705021839647d280fc0f1263107ae0df81ea908b037c4224271838a09c280ec2bd20dd402e200853c9ffb181c3954ff9810e02249674ff389c60b0406d4fef8b924bfa0b4c1691e4d3fae1da85788eb71d6c000800d25591ca61c3838d0e513f9636386209fb7039c3954fd58d920d4a7e7c3f708ad3f2607880aa9f8b1374160864b0d2d1cae957872a9f7f138c0e5871d0b6d25ee0fb897a9f7b1bb429085ad0a9d3ee62d682e49a3f18cc3168d1e9f4b107c9ac4fa3824a27042af89d29f4326444c7855f133d3e7e31a862f0c7239527cdc5cb0c353e66513862d14453e566038da3024a2b527c4c6f50a920d4a6fdce23083e37ea7c0c6270c6a18cc6eb4f759b9e4d746e44271823209c27b7c06901d6425279ac77102993cce07592aa9e5b012c0f74f2b9726107c5c04f278a361602791c1c502853c3e36591a71dd7175c0194ee38c964de276fc5a103bd3b6e1e7929307913b2e26d857b0b6d3b0e08891689d83176424f864e9d5b042419d81529d471bc430d469583f2092a349c69301b21a5274dcf5b1d2209647aa4e97a322058273dc6d90b8a39ea747c2f310a139eea0086fa92f3181c9d24965831e029a441c11d260921c608e92fa90a715ec0b94415834e25e2020c32b2659008e01184790082008c08e8853082a4bec4b2485380de01ac2ab8e970b3a220c438941b023a01a4743885292f303a488c4885a5f6111a438c0c1002e12fc98c43f1834e0eb60808148859f06d40a4405f871205c2011c3ad00de511401183ad008201bc1f8805f090640b202fc871004601041d6805f00de030400b82cf2631017e442810101ce047423780d3019e0304037806d00be39ec7478483203e415c15190fb0e821d0c899874f253a410c1f4927112f24162747c025002e3a2e25c907d1d0b4c442234e7b89063cd24bcc1b526ed2216037806b09063e8a438c3ad00de0de220ac5bf26a90fc6037811d08de009400b83f106f2111c22485390d8a095c2f943f187e2033c06081e507360fc406880c105de13dca1642cf897e0de2011c3ad008201bc0118feb059e3f9420a829900de030400b80a912f23fe220ac06f00d63dd4080806d1faa00e4237805f004a005c791808501be22144388751013612c412b8fcf233607cc3a1872d221a10540958ff30a56111a438c06f1e46037c438488580de3c8c06f806b1eea01b47ea803902f63c644428fef0366512a442c021019e05c41b4806f26de3f6c036806f1faa07dc15480df2362460a167c041075a008c037806b1eea04040368fd521f61d04899929d0e921ebc15180e7059e0f6c3ed888492f3120425f8ff2910b01bc73d870690a7068444243e1834e0394761402388de034c06880cf018201bc036806b0042008c42981a7034a06a40d58f951ede3e647d0941b07c20dec2bd83cf02e23e7c38e859f07363e9428682850ca63e24320941926a225e2438c03923d9214e438846f01a60304745850709620eb402080e5007201bc03580730e821d0c899874f10a63a3c787487181a603042378e8b0a1a141c1d6804101ca00e403780d100d6005c01184bf097601cc3a08743226621c414d9295050a3a147cd8e8f82022122742c03900de01b4035805f0902407c7d1905720520404747487181ca01bc06880c100be005c0118e8505c21aa494a828510e23a6c75192c32096120482b4ea3a09e120482d4e9b85620aa4815487180de01b40358f81203a402c7fe902101160ab426488709d170eb402080e500723a2c8f6878a9d1716e41d6804101ca033c037806d00d600840eb817b03063a2c7958f191e1e05c41bd83811e6640cc7964e8b82f6030400b80a7097e12ec060817b002e02940be80e50072033c037806d00d6017c010829505360e340b88fc91f723efc7e28fbd1ede0fe48cd81011d161d0a1d6c06900de01041d68eda9d1f0fe474548538306214a745c08903ee1cb2429c0e101350eb6034806f08de43b4295855b0a623b8c42983ad00d201bc03580cf004243f44538ea30aae16740b943ad80d201bc0358e9b020201b476080d301a2033c0108f2702921db43b991390fa244247458ea302e23a3c1b483811dbe3b2c157832f075a07dc13b823b0e12198431f85fb0d3a3baa745c06900de01ac74d810102921db43a78025002e111c2588ead097e3a2a756c03f0302027a429c46f21da14ac012801700de01a42988ee3088e12c42ad806b1d3604040bd911b1d1600fc42981911d46)))) (q (q (ReplayFast.packedGroup 6 0x156c6a053f19ae2156c6a14c55987e0e34a5e8c5521322e6262ac1250da2315261fc097297a13cc368848f29824fc46218c3f0e6621047d291e918794fc689191e90a421b9c98e854ea71743ac29086e705ca05b40a993f106fe4e2aa60cc450ab6304269bc55d0abe34daa5ec38d012e13cca59c55d0abe2d8aa2bc52127ca1bd49c5931ca893172c37994c0a7ef1bd49c5435f812e13dc1af4b5581aa07921afc35f012e0e3425bc38f14f2156c2798a7486bf025c1c6835f096e4fdca248b55024a2ec459e944d03a613dc5cb5449a8922d561c48b54a89313dc09290eb0da2315472653f78aba13dc52744b7871a025c1af86d1091e12dc62bd3f710de1ccc85e8841024a315c9dc8b431f4a47a459d53f7a1d6315e2798b6d0ab613dc5cc4c558e0e1e14a599270979713dc5e544b7812e0d7c09286d1096e302e43790bd10ba1ffc5fbc319062a1aec35a85330bca1bea25bc09709ee12da5e5c1250da21574a248cb8896f1574525435f8da20d7c62b90c710f612dc5e5838917ee515ca649470896f12dc8758c54896f157c2798c0a86bf123c1af84b7299a1b4424794d1220e21bc41593f7071247a45fd53f789e60e24a5e93f6a99b123ca6684b7896e1b4488384f729ab1b4438387db0cb21aac16483df045a074ca6a53f798a6304431593f6896f0f543688c4d178e0e9427b84b6a3930bac8e454d5978a0e94622509f8de211942a7435f891e427ca6694d106bd534ea5e8bfc86bf1b44883838918a22fec379835ea9a31b44437882b071213cc5f494cf8c6e4fdaa66c38917e5427e247909f0da2441c38386590fb61aac27b82c907be074c4e454ad981e156c6214c51a95a19848758c50a95b43ac62e509f8da2123c626873310823e9462386f3213e0d7c625509f8dee13dc625855d18753ef63708f2b8d9e2e7e3149178812f025ca538fbc96f3311c62585c90e661b8c4208a778e3e196432146e58db252b204bc38d012e2e1c99a8097071a123ca538a7716422e34369848f0e6621047d294a7091e2e0c5c58b85220e1b9432c94cd0c3529de5908b8d0d9a1ccc4208fa50e0e1cf45c18b85220e196430f8a77260e2d3a53bc231048a2cd417990b8812f4cd41c68097091e29da5bbc65928e129ee179831294ef0e3c53b8b7714f5025e99a838d012e2ca4a5381250da22de45cf841f213e21549dc8801167a14cc28893e4812f4cd404b4b758e6621047d24097812e0e3479586d10e6621042478b7516ee2e945d18fa523d22e725bbc6d1182d2dd63998841294e123c5ba8b7f16fa441c7d2865916ee5004a66c40f295d3cae2478f2a9c8f15747234f2ba99a1b44863885b10aa200438387b9024a3caca6786d110aa200438387b9062a157c35d853309fa107c5b254cf96ea437418c83150bca52ea795cf2b0aba2dca795c6d110aa200438387b9024a157418a8f2b297553363688ba5182e2dfa04bc097266b5114a574fa58b9219843214c17883e45ba3c8c7fd096912de5f990cd1875025e1c6848f299a0da45928c17083e1b4442a886f220e1ff441582ad096e3e9404b81f50f224cd260bcb25091e529c3688093183e305c88386590c3e1aac26880fd095246e4206816d0b01533636891691649532e98a8706a49b493414354b585e652d2a64c22d298f196416486aaa98b074ca61c3a5219520f642d883d0c86196490054c1848a1882a5fc20d0bf152f63308bf4a89b0e94a2654bb8d7614caa5cc6f30ab20d1c30f4c17982e3064a5bc661220d52d610683129ea751142544f459e8a3d4c0bf8f0ca967055417254b18a5205bc2c054af89a212a2a56c6290df552ae1df94a98dde1c8a8c8d1910a654cce1819332a8af515c62b54a7880e13642544e09994a0e9470454a582aa15caa51cc2117da2f046118c2d185e52862c683a522a1527e32c91069297008c4a5549d8b8e4512a4dc0952595526637686caa92f42b418a82f318d552560e98a4aa927056456a54918126418429b8539080204bc019548f8c6618dc606548d89a212ba805c093006604e4805548b949652262b08a20a90f1acc38851d5812614dc29c840123a9521631986351bb9520e1ad834ca9031b343678c4aa5334a642e0547f804625624aac02312a924de0118936a8fb070c1e7547b823a42b2a3cc4f501b551ae012946aa8ef148c01954758de251ce2a786c51d4551c636f83a50e1d51be36d86faa8db091430f546b81a612baa34c6f10a9d48e6092939ea3db47b491c50d1a1a248e29cfc6d3273d519e1d190dd2183430491c54658dd61892a22c40f2889493615a924ca6a34d4443e54638aba157c6e054618aba157c6e1545f8d8a1afc2a7545d873e43daa2dc43527cd51660e0811102e5515e1d28bcaa8ab05142ab544d8e724ee2a22c4010be11a9631986a4a87f216c37d5439a18e21bc42d90bd28ae1beaa17d2d5031550b62e286271e75507e41e884b0d45506e0e990d4a8031b9430d53cd824a26829d2c51327c54e86019830b1ed314943654d858a4a053c9854d61824a263269ece4d0b1a38ea564cac91ad635d46c28d551ac234f4092858d083a3da29bdc4651f794dd686483dca6d70e7c9b5537381a200ca9b5c2f527094d7e0929448a6a3217486e534d8d9a1b44616534b8cbe4db299cc1b901b54c66863885b21b94b3e0928994a57f) (ReplayFast.packedGroup 6 0x16249c5460990c220d430454e98b96537253bc58914ed539e32c871ea9cb1fec25a54e385e6391aa70c23f0c41537e32c94dd88ca3a8a9ecc6f327b1536e2e593d8a9b3144c83554d7803a00c422354d5809e098a3c8c4930f21534e11485f8a9a315742af8a1ea99f158470654cd8db61b6465554c19c2a15846d654bda88616345184cc19982156c64a54b985e61b6c19954b7a3c64222699cd331a9d52b636c8c52a247448c6078c430ab630b2891d4ad2246158460054ad980a157c6114d338ac234caa52cca70abe322aa51ca53144e156c51e549f817e0334286489d80462272a46c6d70db61b6466954758ac22702a35c6210c36090c34c54698c723022185c1cd21950c26184830b0065443ea4684c0825704ac88781d6a8af21a4861906aa803047472353f1880212a29f1c65d28854e96874870ca71743a4a214c5189263142999c65f0c5a1a8a974c631263149c6128861ea423188426e82c50d3145ce0929270a193172c2fa500ba1920f7a72cce590c6618e46e54e599cb218dc6ed4cd78dae1b6c66b4e9fa0da216c35c8e9e90631ad441849478b1a454a04bc097128e402a882c11d262143e636992d49e1f1bc478750cf8ba217c2805d46b071e13442578031005e007c206900a9c8f1b4c8674e1d8d9e2ec2703c5d70d95365e017801f02710c5e85e882b062e21042f54c578a3614dc988840100b21122618c5d1043617ca5c3c43f0a6d2bae36b86d91bf908762e8821d0be52b2637886ca928f025ca588169119b146c29b931100b204e2420c413023a14f2374c6f31e1d12b608e8538881f074c9ef437b8a36016c02b853c812f12b404b838d170d0dde1d2822c812f025c8b98389128e1b4c1c68c3106f60e3c25680971bfe123c26884af081e2b241bb93fd280219648838e1d1aa2382c57581d310810dde26884af081a103c37486d3091e233432c8c570dc60ddc9084c57a20e38746a88e1719520e9487c48cd89a2315c24788cd1719251e256837b012e30943678dff091e1344257840f128e527ca004947895a0dec618809709a2309436786f7091e309c6cb894718ad365e367848f296e30ba374c3030dd21b2a41ed0bd14f50dee1c4837a89571b4c8bc437b812e45cc41e84ad012e0e349fe84ab1b2e19641bd4d9789a2315a41ec09722e6025c56484ad107a025c2478d970b8e381c6a68d5b1ab2353c2c68c511aa6441432c8e46a20b190c88294429c8f025c6ff94749c0f171c3698dff091e391c7038e2d1c26163462892ff220e21544348e2304d6196440a906325ce4f8c81481550a2232c4a5c923386060e1a723cdff091e391c3699169220d485e1d29232a2d31964a3a4e478da62e7c51b4d97895a28d25cfc6d9173d20f604b8ac9095a30b404b848f1b2e4ff4613883d22e6309241ec5c9107a1b926cbc0971b2e485ca2284e9095d365e2568c23012e3084617858d185a1b5c9a6848f184a454c8b494a310aa0e7c1358303102a52941c34c519f4a441459e437786ee1b2a256c097095a37fc62884af081a1bb42a74c57a8d6024c39283c1078613ec06d44ab89563146376924297971b448634bb1a1424fd25cbc81f0fdd2ca620f841d1b2d12de3dc8b28895b12b404b838d159212dc90b4b3d8cc21b743864b298d6a0c4a256c09722e60e242564ac989a213dc25544ad82f612b404b838d1bfe2ca45d884d1095e12ac017801f081a10040a084f709e62b240928b9703a651349f28b3c895b2f2c618838d095a1b442478c56981703b40524bcb812e12b40928c31181645cc5e54c0b8da2302a5e5c6d1091e134427b8bcb095e391c206886910763e94999855d1c7d30c604b9216895b025c256921707121b446ff848f10d2430c8b98c31220e196426884f709e612bc2078c51280252b2628cc5129aa534a256c6d1012e12b490b886f1056533c2ae84f309ee3012966c6c30d8e186a90bc4d1095512b63688097091e12b443490c3186245cea22948c986330c462693a509ee30ea256c4ad0802103c2068dff091e17c43688869107631347d29469188d3a9617986d3242d20de41b87ee86f7123c5c18b8b170a171c37292cd0c85025e1bd80969ad720cc42c437b8dda3ee41bd872296f3171436c9172928f19648838b7886ff1b645e4435f8aba30f204bc37f06be024c1c68097296213cc4a3849d185212e42f886c50d8e1afc114929e985317e42f9844125d10dfe04b84f706fd2106a03944d21d632a21bfc35f071a123c5c6837f108247a45c388cd8da62e0ca5b8b84908330a461286cf220e19848f48c2686ff123c1c6835f171a21043698b83170e2e2c5c091070ac219845af837f170921066148c25184630b49a691070cc2309c2b08c0106ff148484f435f812e13dc1af837f012e52c4279938a86ff35ac04b835f071e13cc1bf8ea51082157c2ae8ad290831b44a58849d0126123c58a88cd0e0e1ccc3dc88411f4a2c3c2e594510be208342208a7b00662abc18494569d4b2c0c2ad8adc9ad7025c1bf84f7012e0e3c2798a870ab62a321bfc09709ee0dfa62ac6f306a530fe10685f286ff025c27983890da2123ca5e8c5527e20dfc6b58d6f0e6621047d291e91ad10dfe04b835f071213cca5e8c3f18aa530409286d12962127404985210dce0b941bf86cb0ba23a9401984410bf2532610692aea983)) (q (ReplayFast.packedGroup 6 0x1b1c2fc838f05d20b6c12682572b0a077c2f885cf27ce534c4a5813f02123c3a4a5c1df0be24bf4a6993e70bf208342e782c905d2252c17580a90d7e489c94585bf0a9d489e0d095c31e1f4a2ca274edf8ef21d0a0efd0b72bc6576c7879227210e4bf40ef85bf27c9077e0ef95db071e570478784ef0d56489c34e805501aa42dc76f81a0abb73c3c0ef84ef0d560e3cae090b725fa1d741ca836704ce09a40fc82c50bde0c3434e95d98c2a1b2a90bc5890b813b7e832859d2bb1077e76f8f0f216e0e3c17595db2712578c0ef4edf802e009422341df85b60ba490b81db079e3b7c2f986c70d7e4a3400c81de9dbf08a41268257088e00ac1ff8edf2b01576e175938905b63c3c85b95e70452111c01580252bc6485c0efc4ef03bd485e2e091d70341275e1d189d69e1f0e3cae08f0f244e485cae4558d84821a7290bcf0f071e0bac9c49216a44f51442e5824512b208a4913521785d64bf490b82292b125632ab4c1cb079d485e17582e9216e4bf42f986c70d7e4a3402c8507242e55a2787d0b725fa0e3caf583952bda0834114821b0e72111c186802b1e1e576a8bfd1231a66371c644950922fe51562c49454abb757ac1c795ed0bde4c5caed95c8abdb51442f985cd2b9157ae16482e92bce08344a555e98afe161495381c501b5579e17482db28a217cc36386bf0ba24a34125804f06ce099290bd5890afe134428349598de618824a5d1231a66371c90b8c888e7323dc49b802312b2246c4a583a52a120bcc2dd8738998303dc1334c8999123302af2c6c70d7e5612ab5c1b920c955a606b956b2ad1578e02c813eab5f56bc6c555e18182034c28354f38dea53ca0c8c59d2aea06442e055758b3a0b92818c3cb2aea40c476c8479144d577e28c8f0ea5d31b345a692e916a556ee3398650a2bb1ad438850d1874643448ae917704d605543d886510b02418c389c6590b121c4aadcd5ab2b7256dc0fd95ba9ed31bc47b455dda03a5552aedd5ab25a556f604995bcabb34bf499a857eabaf0e8c1b955d5a3b61c02ae9c3a117a15746366900aaabf059caaf55cf856a0a22380c5210e01573615a82bb0ca15706ae092d2ab970ad414254f9818653e2ae4d58f2b261aaaae3c05b0be157160fd828aab8707040888152ab83173498b95aaab7f070c83255bd880200caaced59d19e6157c683559d8aba5672addc0d9050956e62e686510caa19dcadbd445094d52963208272881b10342534c89a94a158464447398e720c4aabdc71121c255ea9a6c6d3269956d6163869cab67137c23655b18dbe4c02ad7cd2f0742336aad6c3a307b556ae2e692f30caa07ecaca55a985fa1c02ad3c52902ce569c4308584ab4f15fc2c084a902ce428aad2c107082945fe53d917f2601058e0b1858099133224645855d1929563eac786aaab471bcc8ed86ca990755d46414f9799b639c47018e3d09263e5aad0c3a318c1567e1ff9560ab3b1584677559b86a604543655599818a030c1e755978dea3da2acac6550cf20a12ac5cb630aba2d7aab0c2ff060200ca8edc3052b152e6603680d12ac1015602a91da97172db45cc855b1715564e06280c70d395646aab94a2ab1f135c283558d8dea111c1ff854eab170c1c019558989aa141aac3ca1b0aba287a746c0651d1933ae162824a990733ac1d48c82ab0b0d3c1a981c7079d55f637a8525060e1b2aa60d061006604bc29c4dc7aafa371ca6043559f7e16dc0e48354ab07343c8bb8c2eab034f94abfc6f50d920d3a660ccc1196134de2ae8c649a6734cc6a08d590ab635ba699cd371a6555f66f18e2d0ab639426e3c55f0aba371aabdc6dd19a155cea3895730e1d55e61d08a048eb7019c3ad557799be0ea463c5575874a55ce1d18c70aae30544985556f9aca16346b7556d821a043c365556b818e035c0f65569a0ca0682868d17707464342ab3c2f505e631a2ab2c5cd2529558e0898554a0ff07dc83f556180d6033c1e7834caabf14a42c045598b4a05442ac54ad8df64374a565351a6a2510aaaed1670f0d556e29384a8aab31b3c98c5557935e157c4d555558de21872aa9c55524fa153aaa8c6d70db63362aa7c6290c66313aaa6c0c501860f42aa5cc590c6a303aaa4c5c70c85551e133936104c155163158e68aa871624814554188ca1232a9fc3a507b154f62d193fcaa770ebc941553990fa1c42a9bd4230e1d54ce20f9532aa6b0f043418720aa6710746c7553189f2139c06d552f8a3254b2409c81320d554b61799401a80214e2a95c643102615caa94c4690c3520c641885e8aa4f1bc43658eeb8baa3baaa70c5d729c15496216853ca9cf1624a7355238432089401955218de609142ea845f0c41547e17986df108554762358624aa371b6c9e4c6cf2791546633d93fd24c21aaaa76d4ed0f61545e20f841d1b2147ce8f98826aa2b21c472355138b8617aaa88c58922a5543e3598570aa1b1194a36550b882617aa663c3a5198d542681490d314f5541e36790c6aa0b1b4c8a986b51c8d4c9e993831488c316cc2308556a8f31394a3c55039026190a8fcc06f23f1540624984b4a9ff0d8c847549d8d9e5272a7ec5530aaa137c2db54fb80a204faa7cc0d70a0d53de16092a0a9eb1bac39054f38a461b2aa78c6cd263153be88687e8a9db430c2b854eba7c217c29c5c65d28e1218626d84a8906b) (q (ReplayFast.packedGroup 6 0x1734b24564daada04e2b25c10702bd5926ae691ccac8f4e0c142564589b61dfa1f0c03707c1590e2028448ac834e0c28b563f98ae1612b1ec3fb098a11529f8c4d127e158c600d9630ac770bec1b94b49965642b45a45639838a05c2b1bc05b006610c4b0c56358ef21e22b19c5ef2c311e860fa87a08f3f3bf477b879f1df558c60178448ac5f00c4017830d234d58b615082d2a1070724841562b809637e272ace3f1c2e157472a56298c024ed43ce88390c75589e96284552c4b0034881c0132205588e50b8a5503a62682335cb970cd55886314860aac3f12842c24e9f8b3e1602418ce9f0d6220c274fce9f0df5587628c84390a6d586e0e4944eac33016c11756178486036ab0ac1310a71584e2c4857eac2317542348620ac1f09ac329560d89b6129ab05c6c90d86154ab04c9b10aba26ba40cc59502be1de440c53b18cbe18b49d856078ba61872b02d0610a6d580e26886770c9d58061d983f2abff2b141c98a78ab270ba4a2886ab0be617e426b85cd0d3a564c1628263009e122c041514f8a4a1552816d34b229e40b2a0fd41f0c8557f602d95bcabf716b49524fdb85463f6a7d7c6df1f5e438289dc1b9011e03ec89d401587f2011c00a51a980c246a276fc039020605f4072815f1dbe01d2afcc1b5075957de265940e825b1db4886812cabeb03dc03481cb239557ce04882bd01b557c626283fb08a54a0608181a502bd0a2623f84b32501082614482850412193a876c5bb035643b2af7c11110a51d9601c8764abdb06d40a355eb81e2134425d80a7003e129aaf3c5cd0ca1578633a86aaa84357843eb4e958cea1942460c0e700e9226e3a380749127174c96b488f9d2a21ea00bc01711361bb437a93550b122304449888f00da01a4a1050d3a1a642b2af2c3a128a557863e29452abb704949dc545385ea0dca373c7c506e5005e3738021002e514c97d46e7914e1b9c2ae88a08dcf1b9c45e55c9824a391aae0c6d92b7341ec37d558f8d9a532a773d44f1dcd4cfe99f8074aa130bec1d08332a9230b8c355548188724f9a84ac1af2129028e05184c09edf072c7b7504b81c2412a9dbc6d329013a3e3698e8ea567022c9db50d9834a4362909c1a9256542be154921284db09b485751318c0e44c44bc547f8f321d1c03980050469518e27b867309514f061119450a6e7012c04153678dd61a443905351aa32436a993c5f118624f82974c12521594b7602c8446a5b703ec8b6529fa5b61bea915c68125b9489e15d9366a2ff0ee41db80da9c1f4c9cad6494b8b964f0239cc59d28c6369c2b08e0e81a7035406b869881a30e641cd80d309ee034c4a58c31071e0e54ac8843f124617e42f8820d0d8a1b1c35f853d025e4344019806b019e03441e783510e7143460468093098140c604780930b093e5e0a7944e98a3053c2aa95b30aa50d461a8824f06ad25fe8ed959692e71b249844963858a1aaa4aac6c10d86046a4a5c44129a5034e1cd80d281d703ac05449238b9e10c42f8415d81c6057248dc3a322a523ee2fc85f30b9e111a0efc63117c1034e61881df01a6234c47d93e728a2172c218820d12361aac32c8503072a4bec08e819b0b82162449194c100da01bc4ac9226924723b444883190f62418ca2188c2923723eca28820d03be4f9c21885cb11a6034c618839512365304036806f12b21ce248dc0bf2b1d23ee0ef88d301a630c447d86ab09de246c2f886c50b9e173429e869d025e032c9b9491b91f6034c27786ab03be234c618843112361a7406580d12981246e47d80d309de1aac0ef838f18621734aca891b0a3656da48dc1df0862234c47d80d309de1aac1ca838f18621734aca85f32b6e252c106892291f7077c46980d3071e30c4ae486ab0b9a5654af0949091a7110ca6940d381a651442e5824d0d52555244fc8a90ac2227a069c38f21a2573c46980d31167174410d823d060a082a069c38f05d20b6c469891b03be034c221843121a251fc08e812f0a6a428c9158f53033606542e085850b1222cc019806b0dea1552459c8c3116625fc4b1897318a22612459c8b71166198459e935110f618c43d98925215a23ea48dc5f90be2093412b95e481a7234c1c790d12b9e0bac0ef8507088610c416d82e9019a034c06b91db079e246c0698431088603348ed90a30dea053c984825306ad24de36386bf06a1246e2e8821b047a082a469c1df11a617c447bc6c50a6d234e8bf825904ae4a7c11481df071e093410d820d05d20f2c86882c9086217bca3f812f0a6a066c0ca90a324560c342e08f530d9616242c2854b11a625547cb803320622502469c9bb11a600cc47b89370046542448d48d3a5d25094469547fa5f6077a94fd17f043608a417581df253e17c436285cf0a7a04bc8518506a53f45fc10682e90e72086c11482eb03be10c4a6080cd0a0d45fe16d82eb05d2077c2fc85f308861744125836701060992868c2e903be0e3c2e685f10be610c4221820d043656e428d894b124723dc49b802328fe4344491494ba75a53020efc38f25fa57040ef94d327ce17e42f886c70d7e173c4a5917f2bb61aac277869d2b6a032c068824106ae053c94f55db871e57040ef93e712965722ac2c35306a209041e7517f872a4a2c106917f0d56564c277869d058a489e1b39546a2ff371c64486df22fd252e0ef85f10d7e) (ReplayFast.packedGroup 6 0x391a472c1d321e1236e28c8ac891a312142f848c5a8a2092c13148bf88264c1245bc6cd045922361228266827f22fc09f888d116e2314487862d2da1231645b888d117e0e5c475862d1296239245bd6cd111b22341cc888d027e0e6c468488da73a223446288db027e5b3c45f80270032024409c8905116e18a4add8906918b236c09f96cf004e0064b59888d027222da446c397111922de47f88c511fa242424988b691b722fc27b84f3113d22de049808d011e3c947a18fb303063c6a09fc13f061e5b3c046808f116e068408e838f273e226245bc02700325b1209fc30f0032009c09f88b72d9e023404781a1114622fc36688ad218e2154723886f10b6200417a90bd17ee249c1c688da916f22fcb67830f0032009c09f96b3011a023c0d088a30d9a22dc4438f431e265acc06680cb011a023c32088551e8a391c43788010d760bd417990bd06320834a2885f90d3a104c29989272d7624727a1c093011a023c7928f42ada710fc86856d1920e172c94a88d0ad9f032405f93bd03ca0e6c44656cd917622fc31988acad971b5c87b544988ca512296ad2d521e1508ea119028ad9316249f948bfa13222fab63c4132511540e24995030add5b1609c92faad870ed494151078d9e441a874c6d321d15b061b18702a31f024c048918e9f830ea47e04e0f85ea383a805c1d32015527ea4f843521a13d06369822c9e333c647a056bf819603249de83c89fcb1b0c7f256bd9dee179478156bb8122023c1df9232ad73024c0488654ad6f05fc0eb56b5848a1884363834ead0f1bac2e99686ac7300c4017830c9dd310fc77492f69c0f1bac7034585805e149c2c296390afd5ace048809324895ac62d69200aa6f0e8ca9b95ac85f30be408f8314a8430e8ca1095acad5f107c9fa56ad85221cd28c4c6d9139921168c48844ad5718a453156a9aa9e311c3168c48ad4f06f498456a58202052a9c6c6db271a29eab51c7e710055a863358458a38701e48e195f0ad3f12ec07884d10a115a760f085c0a217442c2f3569b8462098ab4cd1c300f15a5e24692c181e212fc96056958496097ab49c1b307595a462e28f3aad1f049456d568da456467a94fc6db253d490e2d992429c8b386c94e8e44ad07157cb4156859b7a4a746d156838ac2382aa95ca250c662882a37c5a112c14f5652b93ab8c5a296a9c8c55d149929462ae8a509c47386c71486271c454e1634186aaa6d718b43198e54a6a318b43198e16a51f38643148e20a1831574577508f85b609041334a4f8cfe4b6a520c6f306ad22a6249952a8d4b1b7c1d490f686c3174c32843398ba61a143284237a41a08dc37586a5149e174c34289b106c20e5c390871f06ce0ce419e86cb0a8218921b0ca4f0d0a5a0c525935114a208dc9068a530ba6194413589b1112627e431986eb06b60d8439089c9073e4304a3746a5ad06292c9a88a51241a294c319823711520d6c35248a9ad06292c9a88a51241a294c31982370dd629041ac89b11392171c1c6839b13f20bd44548a33259e391a454d6730a32155423288a8a0731b3c8bc4a41ad1a0d9a47bc3a1045908de8478237149e23dc4e4903913c20e2c4fc85d30dd60bf43658685256a5a0c52586cf0e3e16242bb8a4107324fe44ca93ab146540e647b89c9046e293c34285d30ca209acb418a4b26a2294431986cf0dd640e45068721073e0ebc4fc82fb270940e636d826b0df6216c3e2905f071627e247bc237149e1a142e9865104d65a0c525935114a218cc37588f713c251bc179885b13621f1413e89f927aa0dc247bc237149e1a142e9865104d65a0c52586cf136209f44fc936b048a1a142e99691069922a650f86cf2142179c209967e8d4b1b3cb424237ad06292c9a88a510c661b3cb42968d139226c4b418a4b0b8e4d4452886330d9e1bac2fd88a906565a3c2f4820d041e09149c886a506a60d3c1e288f7143e098480c82df250e130c2318237207123de31993f508264a3c51988f727f11a962e382450c6617a410686c70c3a196435282c904c15a4637586250a921c9ab47d68314961b3c850568d872e26c2b40c5851e4615fa847d08f14a559feb3f855f2d015a2e2e9968988ca1a1475156878d0a186a912c01d24494d4645388a926a15a16435946ead07172cb41546fa8de2782b41d29513615a0629b8a3292ff25fc019522789c6489ab3fc55f0a3228cab3ec6ed0b6a1c8ab3dc36704c159e637586850c3959de290840c8e8b1d148cd4b058c662c12b3ac58d288504ae08081a7025503ae02480eaace7146497d853700b237e28f9c5130b8e107c2f3849323e559ae97d80590a6d59461d482fb06e1593e271964eab77174cadd4f15acd6594478a56718216043c2c0566f8ce64ad2b36c09105824b6ab35c1831e293c460c1817d1e2159a68168a6eaccf0abc11c5149a2923f3a89ac603055e44d2b32cd8119ce0ea463f4ffd899a3ff2211c03d07f212cc211966381be01d2b30c6930d2e138c391565f85820a32b2ec35b2cb70914130550f8b1a418c861950f0e1959668bf8722acaf106c2f35423a8464f7ab2ac63317613d3e1ad83f29e833d047824f399e723be27a3c927024a23ba7a0cf4f02fe3d0279ccf3902fe3d1a78acf1f02fa3c52b29c47107ee07dc2669130aca306047d6564f858e1a6204cc03701313d263668f48ac93))))) (q (q (q (ReplayFast.packedGroup 6 0x504c75c8efb03ee3c2c3ae80f326c2020c77b96bd003e00d48d585fb07d608563ca878f0429504e3ae8f0b1df23c34781958708fa3f64a0955879e161a8480354139dee5af4b1451fb88de120423683ff1e053ae627080f300d202449f582c11e02036c8e982af03723bc4779832f22561dcc8848eb925e9450e09f86030c023c148fd8f0c9c9b0db40b0423b8366018c1978e4d229a44dc8b1800f04753936004800b22851ce604481f72825198e8f48f848ab73c3426684cf09923c147848f0706c211946ff92fb0b3a16b48f48dc70cc61ce46ee8e4d0ab6389aa68d4d12af303dc74154d183ea083430b8f051e1617ec06e80c7007611ec03a92bd0e821d0c783916701fa1e3c77e9331042a18fcb5e8401097212a2a51c3e7204147be0a98ef0a3070a843a291ef23054fc624180e71f954efe23780dd01ee4ed603d8e82a4f349e477f53379dfe093c77b48858c7e0a32109c2b101ee221478284d304264cdc12dc6011e15084e03487950f3244e43c790a5029a05241978003020e4d0477f8f0104b6070c9a48ef704263bea99bd3b525eb3f6477b51318022004c0a487710469221689882b10c0e1334907937d1f1a116c7838f0307ea12e40278884a41f1fb43f790a5221205248ddc00f046944c6237848909163c1478183f7099a3e3489887ed001e47da8dbc36902f605c28d2c089055645328c9c2a305523bf48dd8efaa2cb469c99b51118c063c2a854c01b215143ce1528f00a00f3bf4802c25d1dfd20de1a08efe8c7717fc78196bd08e64cbc41b863aa00717fc32087f4a0030cf477f46238112188a7ffcefb265a3bca7fac607099a452c8b18455002625e27f8cf031fcf12e49f84fe380d203dc41cd25f0cd304fc785463d8af637fa1e8c39f0d42180409f82a3248e19a426787091e12072c31e800503ee3bec15f95f51d063f7c03a82390e920cac3d7916507a118f63508601054639d411a879d107243cc31e4fdfa24e3f2e3a0807a80ef18047e580769fbb136403793491df607dc8584fd984b63bfa7e8cef11f9b15247844fcb8002002c8884fb7a36e3bc27dac3c91dfd3ece1278efe9f5711dc7854fa78e3a486a1e4c1a31f4e3bd47a881111de606c40d78f091e020fa490780c52a9a0f242d1838f03d13e9e0d295c31de53e464bc8f049f1f04fc3508efd0572213a7c6c60707ee133422d421383ea084c8c192f528a53e2e92180da9f0f0bac07b82689f0b528c7bed58729a23dee2b08a329d9b1584b3f476b8ed6426427e8ecc8ed71dac30b82c509c24c7423680310816092c32a83c70d393b363b58617058a13847bd83c70d3a3df436285211d9a19527bec76b03963abc7bdc76b0396071c7bd86ed1efa3e0e28c85529efb3aec7be4d6b8dca35ac76a4f7d88ba185c840806d018603243b584e11ef645fc1b38617058a1aa47624f7b89c2185c162902b040a1dac0e181cb0d3a19542798f7985ca42327bbcf15277d26564c889950aba267a7adcf5b1a463dcc73d95ae9ee7599469483a119a5348e6668d7b0742348a7adcc8318da39ec635cc6b18fa0ea46724c6b874a0e8c6354c6dacca0e941d18c6c8a8f15042a3880c9e8b3b9450bc9d72af2285a762c69504d11dae30b876b263a3b143e0908d210e4c7a4ebc9d713d93d0e64195ae9dcb320c69bcee507463dc41d28d369dcb55dc2ae8ed798f60ea46714ed58b8a5882768cd5b1ae215746c54ecf976e2e6c2ae8b8c9d770e5c75d41d581ca0752762c6170ed64c7476285af1d9b13cc8464ec58ed6138430b82c5263a426406186a909fa13cc846967702c63abc8158695003a029c7624ec99ab22b340928bfa9d8f0494a714ec5853a3aeeb0489b89d6f500c4f54eb59ee628fa759c54d0d953ac68ed93089d5f0544754c6f50aa5261e4d78987024a268a753cf151e953a861eb8f151eb5246e1b682768ed7068c30b82c509c21a7cb3e869d0c7e491432a86c50d8e1afc205820508da092c237909906560544984835104a60d641ad8255210e154c2c481bf038a0e1c48d8ea10ed63f4475d803d1d511dae023876b1d9a3b547598eae8ed73a9c7ee8f451fe23ecc3b58fe69d4f039403a874122ce44cc8c98f8f26623e2a750d0071dca3ac47fa491b9d42246c7538eb11fb23d0c7f14eb18076039403a874122ce44cc8c98f8d26623e1a753d003200240147be876b1f6d246e01e891b1d4e3aa47e68fa71e8a3aae07391a49d53039403a87410e9244cc3d791931ef221b47bd4ea79ffe3f2c7bb8fb501d2469248dc03d12363a9c07280750e821d2489987af23263e0c4368f849d4f3b1c7ef491b83ea246c7a28ec51e863eaa48dc0e522ae01ec48d87410bca44cc0a68f909d433aa47508ea71d8e3b5c7598eb09d4f3b447598eaa9d433ad47538ea11d6e0f5c1b689ee9d8f179448d4ec58116018c083912b214a0052759c0e922ad246e9db8a5d13f6283c52f86d712353aa67678eb31d923aa47638ec50bca0f5c50755a187ee4cba9cdc0df273552ee02c814080ef0ac403b53cd8976529a9b9c6732c0d275e4eb89d89ee74f344ea4f7187460e946344f459ee63dc47a1c0e722ad3c9607b93729e3714c42388a1a9e2717946d14927874a568248eccb31a1e0e846ad490fab9a242633c86aa920b03d4027808291ff4c5c22248fd84364b4a475c1252976) (ReplayFast.packedGroup 6 0x3c12169c02f02260454879874702223bcc0d78087016e1cc477c8065255202f40138021000a130c06d93eb1e121eb43cc802d01f6473477a8efd07ae0b4c34f93bf1e0a131478394a50bf60fac77d864b2821529634b869b0c8e1c5c36553eb89963c149dfc613277e46aa954c021004e001406e916ca1e7044477987311df2008401380051e1a43cc06e80db09a613542688f051e123c1c2b592a8a6f318fca088efaa5534df4ad7885ea1e73c340888ef3035e1cc477c8065010e02dc879902b017a453440e914b25523c143039103a206116a954c1111de600bc0108027000a1524784885f0ad215ac783928b28f24232879c6f10bf63c340888ef3035e1cc477c8115022602dc01686cb0ba6504477d86232057044c08884cf099a3c248598f048e6320dc39850038bfe3c2a398c115022600b412587311e0a3ed630886190d951cc608a8113005a092c95e8f0d0bf6044477987311d723a0c26680ff005a134426a8f071e123c2c1fd856b08f6115480187e91df61de43f58e39110b126c1b488848e630084013800501b655e40138021000a036c06e8115022600b412581111de602dc95e8f0d099a17ec0438f0b08f63ed439840b7805a0a7c95493791e1a4fac12580b71de2044c08a92bc816f02dc07f8149004e0a7c010800521e64de4786802d25524fac125868701b63c2c8158f05015e42943a380f71d0611ec03d53eba552491c77e82a52c0d40ae87992a927d63c1c81593791e1940ae016902b0c8e55f29bcd37925514fae95493eb2c0e0c1c87982b305563c3477d86492b2d518e010802701ee473a9f5c48f21e64aa414f802d049640ac95a50f3a55243cc7869379854e504a879c4d725520a7c0108027005a001406d90f3051a3bec1508efd26f2534499b537985d61a5a879c027053e008400280db255200bc00d802d0612149495e824b0d2e1a7417583bf21e63bf295ec60f2bb14aa60108ef923270ac4786800509ae464a933c7190c921b2a910c71f0d7e193a837c4dd0c8e4de2802c1b707920cfc7804fe3857645b279ac0e500e911de15694a4829b03dc26a814d1e0a1e3c77a8069000a3c2c09f847701b6401477e80e91e6a3f8c16282c11e023be477d81a907ae180c1f5879922c61e343d581d92c5a16e434f850c9e6b3c2c7828f0d0bfe01a407b8005027e036c79a95f304a2090c14e8b669e6b3c2c7828f0d0bfe187c511414d829a007c48dc0f70105053626f8069000a56cc0a68ef91e1604fc07b961684270cbc79a9666829b1e3c77a84df0a923bc40d395b30bf601a400280f704263c347f18f0b1e0204fc19780db029a0b043b98efb042b44244bd42138f1e3bd477881a70425001610a8efd000a401474142159e160014741878f1dea4af477c81a3054603a410a846f0912122c7828f030c060fdcb13922124cd085606192bd1df20a8c78580051d061d7404193612d7a007c01a8ef703e608542fd860321023c1210ac21504690aa68528848800b3c2c95e8ef90552039477a81bb037206f47788ef31e020cbc9f5906f0ee6429400291090e8e58842fd966689031aa428642a992364af477c81a305523c14301847b2c4e0abc7809665222601ea154c2a91e0e022c48d92bd1df259fc784848300f61d048af913321f6599478042a9a57a3be448d81a3090211bc2428f03007a3f2c786946305520a8c77d8efd0c9611949545463a57a3be403281a3225e021c77981c1038657d27e5c2b100ed120620392bd1df259fc06b80d5263a42ac2fd8fcb1e0600f424080750e82449c1f58efb28c637fc9bc852102da4e0c14654638ba6192c30e4fcba63a12e4a5392fb0ba623fa48dc0d7018602c4b148f0d2cfe3c2426584c71e0a3c1c203891b08de120498e8f03097253e4a318508923758a478680b12cfe3c242658f0512363f2ab3fd2bd1df2068c0e481cb1de2512c7805629816202ec95e8ef90346133c78481c9039657d67db8f00a4cf02ec95e8ef90c06132c11c8f090392072c778832f1e013b8e14684af06d2499a48dd13322ce02c495e8ef903463b8c780891b1e120724a258ef09dc706f40e381c31dea3bc49a08848923702c405d92bd1df2068c06b8589098e3c1c2038fb703823bcc9bc8ee30c7e3bec0fb891aa57b4af4a09558781d2039c77a878f1d054af677f82551d0658a43a487af2cfe3c0495e8ef103761ea477a52bd9dfe0954b3f95f51e12561c89992bd1dea06e49a082ceacff561c89996658346071c0e18ef126820522ac3c7412c52561a8a1c2a7228558a6785941301ce488ab10c079090211ec78190871e094fae0dd81b927d63bc2b03d0011e0157d60e581bf257a3bd2ad7c81d0fd9561e75c8e82a827491c77e52bda48e4af29f5d12b1de54af677e87459d063c041eb82a501ca3ecc3a28ef6a48f094c77f51438d420b4a7eec06f027e036c9a4829f05860ae477d8ef91dfa07dc8a1823501ce1e743e992470c823f7478352ad8bfe11ecb4c8458a29303f477e513588f602ec057829f07f644d42fd86951dee00ec9565135815e4af401d93368c773c0c1fb863a8f1f1e3c75cc2551dfd1e3ea098ef91e1604fc07980690eba3c0c23e84d70f1e3c141fb8eb91df64fac1608f012576474c7848ef109960cbc89a4eb99df23c2c3c78f050c061d74781847d22920faa3c7c4891df2)) (q (ReplayFast.packedGroup 6 0x497c7ee8f0c85a700bc269846d08de019477880b701fe052488c90a50002226a0b0c0b720ba3bec04491a88297006c169814b12363a0a0a5c1611dfa561c0a590a50e8e0cb69118f0a85a711bc0a590a50e8e122474181611dfa561c03d425b890a3c2c8ca8f028297019477880ff029505860328ef101fe058415d82b705720ad47868ef91e023bec785860112e208ce3b8897a82c3009c002884e822b491c77c40bd865e08ca032c0b701fe00bc0888113022a3bcc04380bd05a6096c78682bb058e0b041628efd1e023bec77c958706da01940b08f050a923c248378f071c72131c8924161817a096c78682c51df20b0477d81f7016e0584888823482c302f412d8f0d058a3be403281111de60b1c78082c11df60db40fb82bb1dfa561c16980d9010e02dc07f802f0f2a458c89c8779229a09dc0b084c50c7e0cb212dc0bd04b63bf415a82b71df63be424d87950a9a17ec1f5454d89361e5405e825b1dfa0adc77c82b51df607dc7c880bd04b63bf415b8ef902223bcc15c8f01056a3bec1b68113070e196485992c71e123c2c38586011a51126e0888ef3017a096c77e82b91e020ad477d836d056e3be40fb82d301b202dc07f802f22721de413b81610c7e1904196c569095e3c1a12dc49b1e0a096c77c832d1d0601840888ef3017a561c16980d9010e02dc0178243205611b48a6846f0a97457c03d449b84b63be41968e8300c2044477980bd05863c0415e8efb2b0e0b4c0628087016e03fc00284cd0ebe43f43d7817b09360f541eb81e51de9126eac391431e150cb60888ef3017a096c77c82c31e020af477d836d1e021e3c77a83d72b0e1e841288ef684b7561c16981111de6021c1968f09099e126c741825b2b0e50f497a449b85a60cc424cc4831e150cc67e58f0a865b40ac032958705a602f40888ef3010e02dc3af87af22120cb478083311d061e3c77a886d0d423c2a198c2d300ca04447798087016e45342a48f0508f23fd2196c2bf1df607dc4bc87ac85a702f406281111de602dc0108027015a06c40d281af1e123bd4780925f0f1e0b0c7868e831df2152478284791ff902f60138021000a0cb406d84e106623c3481581111de6069424d84991e0e0cc478680270042001419680db01ba1cc477c8065010e02dc07f802f005a02f43af877d103e0b4c31186711df618fc771449b86623c34398825b1df10b4e0888ef3034a1cc477c83311e1a1c2412d87311df201940888ef3010e02dc0138021000a0cb406d80dd017a1df424d8f0509323c1c1698f01022a044c07f802f222a188c1958efb07a60da40b08569095e1934759449b86623c340138021000a0cb406d80dd0e623be40888ef3010e02dc30384cd01f63bd40d292c5220512661988f0d004e0084002832d01b603743988ef902223bcc05b84c909323c14303849a8933152c38483311e1a13240138021000a0cb406d80dd0e623be403281111de6021c08980b721663c240d884988a970cc478684c9004e0084002832d01b603741698f010e623be403281111de6021c08980b701fe152c782814f21660f4c78483690362449471c454b86623c343988ef90c0e152a198c00505a63c04198814f2435152e0138021000a0cb406d80dd0e623be40888ef3016e131424dc49b034a138607d8ef489373eacb134331804e0084002832d01b603741698f010e623be403281111de6021c08a8113016e00bc38487190e3a1b2c78481b106623c1c26384998ad602f440e859a8663191ca52432d86620cb477d84c3018e0b4c78087311df2044477980b7004e134c8f384d51e0a3c3478486070362188a198c7310222045495484d509a2161c77984d11e0e1354784856b09a63c3430f8ef909a63c143038a42865b0b4c780832d1dfe0cfc1e4432d89a204447798087016e130c3988ef900ca02f43be87610fee0cb4786914d229603fc0168f0706620a341b48e391e12137c782860707f63eac22a43319e0e130c04380b700ca1d843fb914d22be18fc97983310ad613547844331898600bc00d849b09320fec1fc84b11e0a3c0c224846f090e4ed2196c4c301fe00b427084e309ba3c147848f070ad638e41fd888485a71cc477c806502223bcc04380b701fe00b40d790f325520b4c3be832d0986138427184dd0ec23c147848f070fee15ac71c83fb06da4de424d432d85a61df487992a902223bcc3988ef9022a044c016832d0bf6184c782854b06623bea2a5c1af016e03fc01781f706da188c1f58161098a1e542b48f07227212bc31f8276866350443248ac8865b009c010800501b60b4c3be90f32552044477981af0e623be408a811301fe00bc01693bf0a9a0cb478393eb2822426c77d85691c990cb601790f30a9a4aa40888ef3035e1cc477c8113022a009c010800501b64efc16987cf0efa03fc0168e750a96504434e8efb0e121c5c1b690950d960584198832d0ad9152e032863f0a961b2c324907e8a9b43cc95481111de6021c05b81af0e623be4032802f022604540138021000a036c9df87610fee0b4c3be80ff005a3c24a688f070ad638e41b68efb2822192431f86cb09360fec2a68f04a9a33bcc9f594a58b0212ba9f5c0650c7e192c83fd07f1df54efe9df8f090996131c7828f0720df41bc75953bf8a923c149df84c51e0d4efea5284fb281a152c36547ad8a92) (q (ReplayFast.packedGroup 6 0x3bd474180b1017202ec032806d00463be477e8eff02963c04a51832b0f35052e05880b900da02dea258ef880cb19a4002814d05764732011c065016202e4006800500da01bc77c8f05108e3b4c262802306563c04783807b20421c743a383d5016e0f4c3c693411de60da40ec85b90295053677a8e831dfa053477c87451dea3a0c0a68ef90986001403280db0e3a05847df81651d963c1c2628f050c2e151c125921f262214040b7d0eb1f090596002871d00ca4d04779814b06d240041e94161828a130c0029531259248f430b86151e0a131478396770aa905360328005108e3b4c1958fa71e01052e05c8fbf0ad23a5c42440b7872a214a032c2c5058e3be47698f00801b00140138021005e0194778814b1e0a0cb477981170232003426184cd099613147868f091e0e15ec25784a70c8e1b2c38b90851d963bd4a9884f1058a0aec1638ef91dfa3c040a68ed31d0500361968ef300ca3bc405b80ff0042009c002800d1e1208540b08f0d02de138c06d80fb23ae3bd420a8efc82c3052c78281651df2181c0068f09042a05840328ef1016e0084013849b034e4aec77a421582ca3be40a58f0500ca3bc405b8233042a093c786860704763c0415f8efb07d61e743f8937d1f1a3c1c83e8f02842b03640b28ef9001a3c240a58f0500ca3bc407f80ad2b0e3bf416982bb056a051c7868efb0ee6181c10a424f82ca3be40328ef1016e03fc16382c11e023bec0d9832f238908ce0b28ef9001a3c241968ef300ca3bc405b80ff0af63c1c0458233049e3c341638f01036646d2127c233065a3bcc0068f090af63c1c2b481651df2052c78280651de202dc303823b0fea3c0432082bf1df508ce06c800d1e12019477880ff015a561c77e82d305760ad40a38f0d1df61db43f5832d1de6052c78285690af62194783416582ca0adc77e958700ca3bc41618f0103660af477d80890c2105960068f0902c201947788021004e001495d84d51dea036c0d380f71d060034784832d1de6052c78280651de202dc07f91190eb6022c23a8f071e0615ec83e41618042009c00280dd239500360b28ef9001a561ca09400d865a3bcc2c48161001a0cac01681651df20b0c1258119022e4af41198efb01121862119d3fb22e900360b28ef902c20b0c0328ef1036a052c782832d1de6046408b80b701fe00b4af687750fe208cc89b80890116003477d8f0708b60e0c2fd923f049619341a486ca8467052c78292a9049d05860b28ef902963c140108027000a058411980dd2b0e3bf47f182b7049f3c34801825a84673c04119814b1e0a03fc0328ef102c257b43ba87f10ede059477c81b5065a3bcc08b8063016e00b489b91a5001a3bec22d82bd0bf64c24125423382c2052c78280ff00ca3bc4af687750fe2059477c81b5016e094c1198efd08a6561c006913682c3059477c80651de206d40a58f05016e0cac9238efd1dfe561c12a824f04663a0c77b803b00ea1d2c0b091a90fe217ec920423384aa3c2c23d8e8282cb059477a85871dfa052c782866f1e1a181c0328ef1016e3bfc11980e504b908ce0da849a82cb161c77e814b1e0a19bc786860704660194778800502ca153412d832b065e49e4780423380ca3bc407f82b505723bec780832f046657b20b2c66f1e1a161c77e832d1de6019477880ff06d2059438c82b91e020cbc4c187cd2bd91c662c38efd01f2052c782866f1e1a181c0328ef1000a153412d832f1e023bfc1f381e48cdf161c77e82bb0cde05be1968ef3005e00b4044808b1df605bc783466f8b0e3bf415d92a90c33019477881b50c2302dc07f911884bb0974741459b8c0e126a2c3d5870a9b019477881b502963c1405b84dfa222126a0b7c4dd0c960a340b784ae89374b14b12845a865b01940aa89550296453a12dc14b1e0a019477880ff0042009c00280dd01b613542688f0910ae3c1a0a5c0651de2018c05b814b04b617ec24d832d1df2185c7868f0b0a9a3bcc04381ad0b0e1d7c3d7881f09be3c049238efd0d42450c1d2866e89bf019477880630936096c1968ef90a9a3bcc0d680b7010e3c2c30b8f0d0486186430885fb02960cac017801b0042009c01680051f1e4e8426f458784b60cb477c82430042009c00280dd239d137e1e987090e3e19bc26f87d301b603743b0454d822e04647da432d8a9a3a0c12d85fb02960cac0328ef1065e161c7808eff015a069c0d68ef51de60fa49968efb07d6449c3a0832c8b0f009c0328ef102960cbc78080b704b617ec24d8587000a166c4278efc8b370194778854d1d06096c2fd80b701fe561c8fb947e8b0f0ae415f8efd1df6561c311454d829601947788587000a096c24d80651de21e3c77a81a728c617ec15c8243057e3bf477c8efb2b0e1ce224dc49b1d06052c0328ef10a9a161e780832f0adb3ae477c454d89363a0c261825b0042009c00280f701b64d24163855a8937126c058832c893702e40328ef101fe4662169c0651de2008401380050935096e0328ef101fe00bc269846d09123a0c16980b901620524889825a85a700bc269846d09123a0c2428f03007a01942378ef101fe0b4c78481b5245d0b4e269814b00ca3bc40108027000a0b4c77e849ba4c203f478091b9065e3be2169c02f09a611b42448e831e1601947788021004e0014ac382d3034e06cc77a8f0101f6) (ReplayFast.packedGroup 6 0x85478093490ab507ce0f98f09022a07b477c82a32b0e096c7418025042a3c040038f0500de20e20f9c11503da3be4151958704b63a0c01282151e02001c782806f000a133c2638f0d1e0e0b1c89e4025800e3c14037825b1d0604540f68ef9001a00140a9832b0a8a152478484cf098e3c347838f0b0cd2101c89e848305823bec8de91270e82230495b80351e06476c3749086800f009405c8006804b096c74181152b0e07b477c82a3222209b47854007804a01ac0f984c5000e3c1a0f9c11503da3be4151958709bd001e12d8e83000a44f423c811503da3be4151825b1d06561c7fe8f0d1e160b043018efb07d61e7489387f10e82115c00388c0804b04540f68ef90546096c74195871de23bfc01285fb03e63c34785813f08f609b42658f09004616fc0fb8f0124be0fa4a2341f7865e599c3cc9127214a1d044b88003118107ce08a81ed1df20a8cac381f2804b04540f68ef90546561c0128f0d03e713342cd40259de204540f68ef90546096c7419587000a3c2c301847b11623f6c43c88751e0e3c2401180251df63f7c1f54025acda3f143258025129e13cc43041ed83da0af477d82c51e1a0454ac3825b1d063c2c3508fb31dee455c0f9863f0c821eac783915f1fce4adc78141ed80da001489e8f0703ee07b478241f780da001426981f683db01b400281ed1e1213540fbc66901b507b60368f0b022a096c7418005027e036c26b8f0d0bfe0a9c43c81ed1dfd07ce15082d083db40140da8ef0822b045477e41618972142208acf0b022a058409f80050c02180c7868f05057647e20b0c25b1d060584035806d00de07dc77c8f0508f63bfc12b8ef703e600ec03a87410fce449c11a80bb08b1058612e8f0d027e096c741800504ee3be40b0875701b63bec0f683eb224e1d0403d825b09063a0a13bc277027e096c741800d000a46e42358f05048a093477b82b102a607da13bc27702290ac612d8e8308f600ec261934e84ef0974786813f04b63a0c00282b102c21d5c06d8efb03da0fac893874104ee3c14266826c84ef096c74191fb04b64ed20b0c2b1027e096c741800501b2130c0b0826d109e3c12136c47b0e55058612d8e83001a00140fb81610fde4424924815284bb04fc002806484b7401c7ec825b1e1a3bdc2b68f0b2b0e07cc858425b9e1604fc03480f7000a096c26980db2b0e0b243c78ef5001a0b1416082c71df23bec78083d71fb23bdc3cf87a104da0cac19791ee849f093c0b8425b81ee3c2c09f878f1dea01a40028f0504b6097478684d701b60b1416082c71df23bec78083eb22c61eac3d4425d9e0a3c2c3508fd90eba18ea12dc0f71e1604fc03480050c0617fc77c8f0d058a45b2127c369075508e601d80dd00e9080e1018345049508ceac3854a842b3bc40d98fb6842717342fb41f79de204fcac38efd000a01c40f6884f1e0a11ec05880ad015e07dc78491cd00da3be43019131241e11520fbcef1027e561c77e800500e207b44278f0508f602c40fb816108b201b43018ef883ef11ec3f687f1214a1d2c167800300f107b674195871dfa0aec15b82b51e1a3be477d860107d61e743f881ed1e0a11ec82d41edab0e3bf415b8ef905763c3430082b51df60fac3cc881d0f9e0ae478081f7001a00140a9854906563c24385898310be1e5c1b4856903d907de77895871dfa0adc77c82b91e020aec7868601015a084a0b0c00501ba04fcac38efd1fc63c3442780db1e0a13440b083fb1e0d07b68328ef282c311ec997414b9e1604fc2428f031d060184037800d000a3be48c9814b1e0e058478680651dfa4adc3a0912703da3c040fb8ef52cda3bec8de832b065e3d4477841f7ab0e01840d481651f9a3eda0f6c0051e1604fc03780651dfa561c26982c725b6036c77a850102ca3c24232923c82cb06ac9bb416182963c1c0378ef923263a0c2428f031e1604fc23784d3000a13240b080db109e037407d826706623bd40d481a7034a3c047788ec31de505867858ef90c021324741803d000a03147ee8f0102c23bec15a8efd04ce561c95b83310e8206cc8938ef104720cac1e4416187d6449c3a08078829701bc77c91931d061214781803d1e1611bc002814b1e1a18040b080c502ca3bf415a82b905b23bec78083eb0f32449c40e87411e6a01d477a80ad01624a140f68f090b721c2c2cc41659e163a0cac392b70d4246720b0c4851e0600f4785813f08de134c037800501b6213ca3c80dd01f63bf4a5380751dea1a8431f87410e921fcc3d783d110da3c020a5c40700de464c785813f090a3c0c74184d3001a0014032814b1dfa548c95b874122ce449c0b080db28f2140425394a7281a18fc3258efb03ee0fac8de82770bf60cac1b4869b0a421bb4a4c909d061905867418f0b090a3c0c002813f00de019477e92b70e82449c8af9587058e0b047808efb011246f41978ef10a923c2487d8e8301621214781803d08de01d43a09127017202ec785813f001a001426784c71e1a3c1c0a58fb31df2053416382c11e023bec9288fb6829b0014785813f00de133c78680651dfa131c78380b1090a3c0c01e846f00ea1d1c3c6874101724b6ca3c8ef5294e16ec31f864b03b23bec1ea83d7215e3c020a5c40700de019424284d304c6017416286170066036ca3c820504061404b3b94990d35019607e8fe28047)))) (q (q (ReplayFast.packedGroup 6 0x43b48b08f3484ef040c3b2426d821e51da12ec5f124ee173c887425b8a52149c10f424faac21b2a11dc675254108e66418cda800b00147cf82390c6e18c472942399f3e39742ef8f9f2a8908d6018828505160b047604233894249ca10ac633079907e61c1827083ef4b842fa41f38cea1c820f6d66f2b764234a0b41d985b64e120ead32718624b849f094d2836719cc44940f98cf24952060c0c10db238bc11b80f8818303e4060919e829b1754a9440c1818203e20a5d03520460db47e140f98dae2922060c6f901f219ec06081478cb204563668fa881f31b6436d896d196a38bc81992831c0a0b1c06e855f1b65037694183c70b462582060c9211c6102f62da957081774e4451b40b78126136c9b2405f872a017a059d2f32c86193a052c519170d01ee219853e80ef041c90c404184fa195201dc4a10ca90096260802381e20292009c6d12751003636386bf069d002e16393688013275c50b83a5075227ba003c2bb0d520bba002cf7520b23e046ef40038d261a6c26e86548003001477c924700120cac0028ef904b63a0c00080bb000e037477e82a70542000c7868efb1e0a3c2c82e91350bf6185478392b1282e3fc2004c0051df2004c778825b1d06000400380dd001a01dc77e82a1054a000c77d8f011e0a3c2c100847b00f601043a091f11de5001600080070182464a001c001054a3c041508efb054e3c341518ef9200241a2000c00701f6000412d80091e0e3bd40128f0500263bc474180051df2000c3a09133224e052c98e85fb23762122004c0131de2096c26484c70045000e77a80051df2004c778825b1d06001c00080251e0a0374039800b00063c0c84385fb055251fa002d33704b63a0c03b8efd0076001c06e80c5000a466c3a0874922ce1ebc0598efb0f52002478040b38e921ebc03b8efd007600040128f05000e03748348f0d1e161a84168407781fa001a01dc001065600ec77c80b900263bc400380dd04b61e6c741403b865602e40098ef1000e037412d8e831f663bdca0a919a804b004c778800704b6133426580fb00473c340118f08800302dc000400983ea460a000c00900023be403b80251dfa004c778800701ba096c7418061225e00d4001803d007644dc7818ef70656045203bc00d0112021c77d8ef3040201069b7839b2655000600480131de2001c06e825b1d06018473a804107aa00043a0874701661e3477a81a703aa2094043931a8003001c06e825b1d0601cc05b800100ed02ce1f48efe808300240098ef1000e01040598076816f001c0098ef10167069c270407780ee3bf40098ef104b63a34741404180263bc400380dd04b63a0c044808701663bec77980410f3501de00480131de2001c06e825b1d0603e477a81a70f363bfc19583e7004a02240438ffe804b004c778800701f23bd40d380dd04b63a0c03089308013004c778800701ba096c7418f01036602dca09800701ba096c741806100263bc478081b3001245348b1876f004a3be419780bd001e25c2012c02500263bc478081b304b63a0c030800701ba0024412874100163c0c03b803500763bdc08ac1f9000e031406080bf04b63a0c006824b0bf600ccade83ff1e0e3c1443c8f0a80ef004c7788f010366096c7418061000e0374004912e8017096c741803d00ed002678080131de2000400580091dee01dc3a09127017a3ecc77c4077800e037412d80731d05002600384e104b63a0c00480131de2001c06e91d0804b3c040039149004a021c77980090656004c77881b3000e096c741800d000a03ec77a83d7028e45ec3b9817b0fa2093a012c32b00263bc40d9800701ba096c7418061104a45343c3876f00263bc40d9800701ba096c7418061001a001407d80fd1dea3bf489583d724263bcc8db81d48027001c07e825b1d063bf400993f11e15004e12d8e830932096c7418efd04661e2c40b80131e0a15247848efd004a3be4151825b1d06001c06e80c500c203ec77a81ab0b7605940ec8f071dfe0f541eb8f01067e553438485990b2e133c0a685691e1a4c743428dfe80273bf40128ef9054601dc3a087e7224e3eac88882350026115a03bc00d000a054c12d8e831dfa009477c800701ba030405f800d0dea01dc784854308f208e403a8ef7007a07dc84e91651e0501de1518007099601dc0d584e080ef001c06e84de804b0034002883702a5001e01280071e0a01bc08a81ed1df20a8c12d8e832b0e018400284d300ee3c2c09f80db05823bec04481f3229a188c8af85fb256e421c78141f380ee001c782806f09a60014785813f01b60b1c0f940779e1601dc783808b1e1a001c78284d3004a04540f68ef90546096c741958700c2001435086011fba3c040f992b3258644541d287a7228507ce78081b3036e3f4203bcf0d004a001c782811503da3be4151825b1d06561c0f98f0104764c742378f0b042a01dc2a481b71e1108ee2fd81ed000e3c1408a8f0d03e63c040128ef90546096c741958704763bc42a48f09036e3c2c241807683ef0034002815306763bfa0f9c0071e0a134c012825b1d0600147ee8f0a804b001c782806f022a07b477c82a304b63a0cac380050986009410a8f0126923bec0f981f71e1a421c781803d00e61d0478591270c020faa0fbc005000e3c1403781f3098604540f68ef90546561c12d8e83004a) (q (ReplayFast.packedGroup 6 0xe6c1cb8c6b262204744ea8021a73e281200bc02121320e341cb80170b56148450184e113a51fee369886f217a51ec98845ab8a42160484c839307360e5c9a6886f217a16ac75990908b570e341cb839b213216242d5899f269a506a2d5d34d10de42f47098c431a364ba45804187a17a3aca00bc393002e16ac0c3855d141116ae00b8393071a27bc882801707260e5c9cf89be830f0e4c50680178d9a148401085810b5e16ac2c4838d073631ac818839722a2431ca7883a310f6510c00b865905ae061c68c865d0c66345cab28d12830f14848188397071a0e6c63580210b02005c2d594f10b5e16243669099218e21eca21865905ae1ccc3fd915123be123c2b0855d074614840c389f50f8214dcb0e8413096a34020c3c3a313e100861c6839b0a4240c40aa92a31d5a16242d585af1e4605c40108e2d0d9a061c863887b288619644bd8ec129e21554988959d05ae1194562855d1a3218b468a4ac59a1618b4684497b9c5a1b341c9838d073631ac75685891e46431c43d8397158a338c4bd855d26222fb2562cac50aba4c445604ce387260e3484c839b25463ab47918e2d030e05542c4857b19c61b34863887b288614842aa93110cb234cc2ae846519be3934b0792d099c7338c17a95c92622353a702d43b22fa25920c3c39b071a3ab4791909918d6061c68e93111c09061e1c6839b1d5a3c8c84c839318d6061c9888ed0830f38b41c6839b18d63ab47918397030e31142ae9311185d061e1c6839b18d638b49ee820d02aa4b4413582f51d5a3c8c98881871c5f2c0c579c55d15e5061e36688550f060e6cae48e2f030e574404a82c9053938b61cd838d1d5a3c8c0aa9099072631ac1cb8eb91632394462e8d8b03a61b4c42a8783262206147164eb9871a0e6c7568f230b12055484c8393072e3ae2760c3a310d2454c8ad86b52bad3ae6988934d218e21bc434885510f642f48ad87831d72346c8488abb17ca45cc6864eb99d660e8c8ae95d69d673b248568bfa9d5b0e6c1c692a31d2f14842a94e8d9632317469792391c593a0e3639554881f48a48b84239881e31c411c9452881f103c8b895e51b15103e6979091081e2aea73ac3a12c7539a6a47954a9ccb0e8c1d08ab08aa314842a84e5d8d8e0c1ca7542d785ae1aaa726cd530cc2355271cc1d32a6d38c67da83569c5f38540e98af2899338542648ca69c0b343c2ae8d2e9a47262c09289f4996b342c55c812517c515462a8857e89930e8417d84c9205131ae29085ad1f721bb4951855296ab0bcc1d295b1284a0f6c85c831507e203a415191470ee50aae15782ab2011154629082e5254615425a5d0d32875275e0be95ac9307421ca27497b97ba2fc4a1d8c4492f331ac6914017802e50c24b8c3970736204eb38881292db55d42ce929892d719d4b5849658746514a3b8d63b06e247fc3b883ea92c316cc9a9481d834a2072005c0fb001516160d28ede851700f4145449d893a16124aac6d91da9215e0df9284908f00b442b41af908e436a0aec1af02b912562628494890303f4240414d8de20532003c0fd000d253e38e964e9263174cb3c41ff83fe58ca01bc0372cc523063789610913705f494048858dda490a43cc5192cd505e60e0817890eb04048d7486d8a4257a2432d0ef2af5217e183959a86ab138c1aa48578036569a424c6d32a3d211ea0c951890830edca7b45598dea156241ccec504cd20de242922c8eab1d547b68fb081db03b44b2481f80ae439240ec0e12d6d204e09c813d00b24c7a0b0c4d102c1201e07190729007070c9a4447388e656823fbc6c11fa91fd6099812f1dd51fbe1ff912c87574ff41d590da8fa71b3439990c7105a216c37d86b10d6a179c4208e468fa318a46e947cf879640d23e6c67b1fd51ab635690c68f5b056483a47aba6ae1bea3d3c4e30d311e8623294728f3f18cca78479d848a520a3cdc4650de214642a7400b89ae002a3ccd2830016467a3cac095285d1e3e30a85368efb0b14133476582b20e8c1f3476192de14223a4c3270279061609281848e8b38f439cc15916311cc63988e690cc239ba398c65d0cbe3992395ce6d1ce6196c738448189ae120238cc6f10aa91c5e34292b48dd31b3c3688da28cdf044c1864669853a0e34b2f464d89425a04294813b00b201449f4463b8caa193c160869a8c470d6409e46199fce4a6a30ad4b70b8118462aa81092aa5181e141820a8beb40241b6900e8b4f124c40986428b37146497d853700b21124017840507fe153c2aa81c902a63ab49fc4597a1ae0cca2c3c6db2b7115b61d48b4a8ab716b429092f08a9b1b4c2a5d0c722a21f5c2dd83da8a8f00ec362961e89c30bd4a0044c99f5e21ec43f87b30f8a1f6c26490ac89bf1b7c1d282f30da6431c38391531c8e1ef43eb87cb0b1a4c04264d5ad12d6575a261c6350c66378a257c1a703ad0c163638307060a53aa00ecd970bba42ec00e8138893745fcb3e922a89331bac2d3868f0e3d115e21a85f888ab18a436c915887d33aa49f2814f26b50f9e877887b0f8a203c87a43d180de567a0bbc17102ee07142bf43c9803a00b409d43ab858649921a4c0c516a90cc64cc8a37024a2732197c6751fd50cb62b18803100e1f9c3c58453017202c40eb42d3899616ec22996a30ac50af6901872285630e841d48d4285531344253428b88fe) (ReplayFast.packedGroup 6 0x1c42d188970b121bd41cd839702ae146443c92fb251259cc08e8d9708262eec3ae943323b6121484393f70ba62fcc1228e31073e4614131820d02ba281487787a510f6396441487b326b20c645ef415d97ca54146974157871a01c42d1858914060e344fa8397269a0e3400b855f13ee28144f8851309e213f44f98a0120f227fca7895650c6627ea038c39b00020e4c506400180021bd41cd8397071a033c2d281510b823aa4b05855712f607340de85250a460d5c10b8623269a262c12a823d048a285c01990870f2a0172000c0010b4a05442e0960b2d4d000637a839b072e0e341c98a0d0b462e64000887925f6365c09c91db02125612000c393073628341c6801702ea1cec1cb813d1316285c79e80711d220184043838d072e0e6c4c58a17027a16fc7a581d102fe27d450189f70002157c0ab95eb052a0a6c9608f631eb23d547b083f903ea011c99f4071872e0e6c09e838d002e05d450b8f3d072628342d18b990b4203cc07b80db00e20124000817f1e9501c607b875d00e20e5c1cd813d0e760e3404184f10912090416a901f0fee0984106829302ba24ec8f38f151e723c647b08f592ca63d9a0aec13d07ae3eb47eb8fe11d4e057478f43d7827a0f5c75088f11d3524ee09e8f5f1e2e23c669189888fef1bd43fb40f3873603cc8a0473b927623c439d838d072624f467682f105e64fe462f4ced8e764bec08e8e4711e12eeeabe8138927b1cec97d811d273e23c249dc93b19da1cea49dc73b2512170c47886d307260e3484c841325f6174c2e58bbb17e604fc49d8bb112792fce35f943525f621e428c8d0c977704745dd939f19d12eee08e8bbb273e33925ddc6d3023a1ccc383882d0f72179c31991f491e30e5c1c9839b150a005c5f7838d17a6056439d909917f640cc5fe92fb10f22fcc5fc88f119da04e4085957d06ce0f2c7e08bba99db4bec43c839b072e37e44c1928891e30e5c1c9839b0e7623cc47892fb10f214643788ced1a1b3bac0848553289e16942d0860d05ad33b637892fb10f25932670d4510b9610c4ab6881e97e753c431c863317d258745f94ac38b8206ec506473b8726282468b93550b8225bc00b839b072e0e341c98ac3027a138450680c901ae06ec0de87990aae582c84989ef2132338427e84f108ca423439d4ce19a1a05647d18ce10dea53cc1ab8245251533861b38f3c8e9b1a2495a422ba5c208ac2fc473b8da217040e6863b10aa1ccc3c188150e7633843a68acf159a2b2c9998ac68e9b05643a64ce199da4244674933319cd1d360c285750e9a273a561cac31a1e338268bc01707360e5c1c683930b12345c5054d19a132359268bca09131a27bc28981590ae2204485e92e9137d343e91c8bee9a1b2b342af8abe9a13056428994ed215934060ac851327fe58ea1f3c15907cd338e846840d0aa91fde2aa897305861fda562c0cb23b62b1266fc1251a192c0e5dc8a99024a3192580cbe7157a04946874af397a22ac6558812519652ace5478ab284430e341c986330c5a25e49e08c6c842f085c1108032951f39945478ace958b1bd48948eb0958320347da824506192a3e1d48a9a946328c409289c6942f348c4de4a0d92de07942e0497b8a32422429b49718dda168c38f896d8e46002c9c747fb839a485a0adc0e906e60dc40ad81f524b91d362498bea802f005caba859d09c30e6c4b785c103724502264d0f9030908e651e899f024a274a010c96d25f5005e1c9838d073631ac84c8521072e005c37886f5004208e4264874d0ff625c44bd84e12a5a2a624bdc6cd0ac24334a788c6d124e18a4b0e897892e31b342b08537082625c486683a507462ee24b8ca91150e39ecb0e8a8e8ff713241c9838d072e0e6c84c80170dea008411c86cd0daa1fec5e98bbb0752454c988858912e11fee29087fb2a5a317a3a6c38d002e1bd4010874d07260e341cb839b2132005c37a802104721bc435f8521187a14dc94a84131cf630ea3a6c5210ff654b463444c9871a0e5c1cd802118d6132462287fb1a39132600b86f507260e341cd8c6b072e148484c80210472285c26444dfaba62f9a264c6cd09922a5c8668bfc89931324a968c8489931b34866952d156108e663582391632394462e8d8b1a5e336c0e986d3272508e65298c8318d60f2c11c84c9142a433426f44c9952a43345fd423986ce39fa010c0170dea1b5484c8393071a0e6c1cb84c918d600849a6874d04722834772897a941b2b3426fcabb09be2aba4bdc55d0a9a2b0211ccc6b218e21a43eb915b141a3b948a9858905ca055411c94530aba337a3a6d34d0e9a25ec506cee5219925ee54a855d15151d365fd855d17d913261c9838d072e0e6c84c8c6b002e1b5437886f500424d342648c4317e22a3461e8bdd1202240c5e28f712762454c35290cb045a133c15381ab03a241ca264c0170dea0e341cd956709922adcae48d068993005c37a838d2ace0e5c84c839b0de24d3435f84c92b922c0457d9295173e2be2264c0170dea0e4c1cb9099071a0e6c63586f100421afc2b48d4f1c2638346538f7109921624172929502aa382c314874c804300846228b031c2a559cae440219d1a4d3401085ab8aba356a010caf303a6432c2ae891c802f42641c6839b18d60e5c00b85ab1d1a31ac4bd8eb5004125ee6358c450aba30ba2d5c017071a))) (q (ReplayFast.packedGroup 6 0x4b5218ac397073626220aec315072e057443889c4862b0e5c000815d05a3272437b911c842f476c01985db27f105760ae839b072635844388393141205760ae811d0d9a000400b839725f60b440928a33042e0a8a16bc3a304550b4608e92fb07360b442ae899085a300041cd811d25f64b3c57442a3a0164f7438392d1059208343c2826b29360a720aec38d072e0e6c000811d25f6057414dcd2317b105762ae8ab7024a2f720adc4350425049e2c683e682430e8417d86db0d9a1ef43eb885b06660cd41ed83d90df60fc407482a30ee61ebc168862d006b48a43b8400187360e5c1c683930e76000484c8121024e0e8401a811d25f64d340ad815d057a0f5a0aed0c709c1056e08e92fb0471033e0ac840e806b048439d812707420bec1c9838d00020af484c801707360e5c0678035062a1ec43d990630f76456c3eb905f2c763fe43a286df1c1e55cc81495b12302133c15695a4806b317461b8a9502b245c43e487cb0f0621fc01a87fb2051033e090873b024e0e8417d8017071a0e4c00082bd2132033c1cd83970d9a1b6c0c582d705360ff427087c52c76056c0e695ad2a6e05749ca87d90b1205143df855721260ccc27e846511a21804aa78c4682b704fc36d83a105f617042c485a520ce50ec0ae94251f5e0a7c07491ff0ee6056c1d344e18fae21ec1ed87fb28750ff61d08a971e9a30e216bc6db07424a7c37d81cd10b621642e087c520c61624b1d943b152e056461c429b8e760484093818b072e0a6c31c862d0c6630249e08c0685371cec090812703160a6c36d83a105f60e4c1c68001057a0e5c16b8637074e0ff4a1d85890b820734ad693950fae1f6426fc7c50f7e1dc419943fd989a4f0462943a785f621ec43e87c50f7e0ccc185c77106690b5e39d8121024e062c1cb89c085370e6c1cb86290c623034603822184460b842fc86ab043a4b4c0efd2c10cd1062e36d83a105f64e6418a8e990f621ecc3dd915b0fae52e4b1d83db07b20a8c86c810701d205243b8877302b718b48a3412782420e341c98001057a4264067873b072e049c14d815b0316538c5f3418ba5f6146494486150b120e9487787a510f61ecc0c586390c66077cb0e949717bd077e9dc8bd483170e942c490ef10fe1f6c43e87bf10f61ecca1282c90f4a04fc2d2818b16aa13f435592c917aa19fc0ef415b872e0e6c1c6873b0726000415e812102b604f4110429b9a5e2f94a2693b9039a1ec42e090632a85088684c8397071a049c1c98001057a0f2c1b38f5e831734b45f1888f2051056e1d284df123a3b1c55e4127871a1cec1c98001057a4264090839b072e047497d8b01269a0e9436f812721ee0e941cd8397071a19641858589284a1e9416486a10d5632d2093cbe519be2aea090d09900021cec00b839b072e0e341c98121024e047497d8b02824f1cec1cb8001071a0e4c1cd8017213204845dc86d302b617040e690cb002e0e340008393072e0e6c39d90990242319c15e8c73177231c40ad829b0b2616442e081cd2ba20e5c1c68bb90da61c1c1c68c73074e31c41cd8a99122e24543c2818b024e216c86e8221100d0a6e87494430b82073432c93870fae216c1ef90dd05921a843558c6e82b71cec1cb8001071a0e4c1cd8017019e42640908bb918e20af463985890b4a16848a890e9288619640ad812710b5056e1c68c731232437416b822118dd049e1cb838d270e2ee2090c2bd09c20e8c3118589024e04845a58aaf196e056414d896482430e8c09385b9023a4bec090412797862a0c1f38bce824304840928793196205f4702412185ea4d341d18aa31192231c5578aa10dae50ec2898121024e21ec43e887f10861ecc3e2880f0fb60c4c2b795ad23020ff40ad4623874617040e687810c451e4e0928ca502b250823c0c11d25f64d34185c30b0b81188e7078bc315062f3c36692d4857b1bb42d18723271e06f415e44e189c2047497d8af289c34e7c5e843d7823a4bec75a429b8f921f2c40a887f290e15c2067d0990f264d542d18393071a000406791a307360e5c97d940506ce00247af42958b4a3aba149c2c7079d094e2e488a884570f6c51c90dc82ff08ac2f8415d8746383c1ed87d70faa1e0483190ef006b30dc8788a948003000437a873b002e0e6c1cb839321d605749a6813d006a05fc129896f0b824d5450681cd0192035c0a881bd1d5e1e642ab960b06ae1494291897304aa0d4411e82450066421c02e809510aa1c1c3c187b9031642b454b42538b12168c4d08a49147e34244ea417f87360e5c0bf85a31d6905fe1cd839704721bd41c985c1141a05fc0a881bd0db2582c1ab8245066100d61cb839b002e1cec00090eb02ba00d411c86d7272e05fa10bc159146105fe1cd839704721bd41c985c1141a05440de85572c16424c1ab84510462091494a83311ad6502201ac0010e760e8c1cb839b0726005c875815d027a1bd4195817f0b1217049aa84e1141a03240a881bd1d5e582c9848f3f1e6e0d5c292852304aa094c11e80331d263d7401a8eaa82bb1bd428c887925f6047409c81090aa616240ae817f82fe1b4c5a58a47133e0564760417f8746274c4c483e7138d057681989d502af4bec038c11d273d0006875839b072e0e3400088cb126623bc369813f10de53c442e89350df640cc35a8f471c8d00061c9838d0002) (q (ReplayFast.packedGroup 6 0x15ac7e34207857e00041428209040e499a478c7db276523be37688b4917b074c50f48b980d2461a45ac0690b3e3c744b688aa915f5a3c6d548938d0a224a455c59f0e3d229e2ec960c914319d4983489d8d0a4fea444c42d0a6d196e07e91b880df15a40af406d8d9214f2035c22725a501a6034806f00d63b9c4574069a13222f4270889d117218b4036806911562224ab28223116a098c164865a913b13840378069113a123445388ab0872228232dc6d90cb52346106958e8f571ee49d9465b8cb61eaa465c413263d23260568074918f48dc01b48a78aba13f445346098b8a182244bc43924ed223e367942c9047087482442c18c9e19541609646901f1efca844807a092411c32090248ff755b429a881e8fef1bb418a85548fb31a0c95047d5878e59f23e4c6ed2a6a4a84355871f0786473224dc49b22fe4a823e1cb230aba2c823cccff71f8e05f47b547959cb2396ca428e6e8f27023c99c4773a9662e2a39fc4d92ced0f4e38f83d28aef15dc26d840c8e630324395c38b079d1b9e36786d11c351abea79897e8d5b117c966462f8a620b4a315c175023510962988045084914a636585278a52149c01945bd8b9a1d3431d45978082137496b45939c9e39cc2ae8e2a84f7176c13d86508b1f417432843879d3a0e1a2c5d0932aa913260488ff287bb36546f2841d1be50f5e5598a8f157905ae0b585af05c90dce027844c862f267409289d0859b39b473986271cc10b2e01c80e500e5094e7388e3d1cda094c701421d8e621caa0bfc17f043a4f8214ec2711e4614e20efc4dd0efd062631585c52cad0286377859f0e4502562c49078802f2e1c36292f680030e6c1c6815d014242640008abb05ea005ca8a8af0802f42641cd815d072e14ac11c815d0736426400080a1071a4e7c55d40018002057484c8a5302ba005c84c809501420e3468882f52b92062204ad09902ba0e3404a8159140502560508189012a074c26441898312057484c8a3c831302840ab838d213205745014187874206162cb83da812b05740008393012a42646b74095812a005c1c9815d1a3102560ae83932132061c6c38095013b0b8411192d303be1aaa04ad09902ba0e4c6bc909902ba0e4c0c38d87030a356428c839b07ae42440ac893f1282028436980951a824a2417086ab0a02121432c809d1b16543c434409d8dda07647c585b50a9d025604e839302ba42646bf81871b0e0e6c0c283d7212205646ac862b013a0e4c0ae8d7f0b8a1464050909105ea1b4c42a873310de4b443c1882d062e09ac2f3820d082614f4170811d053a02540c44187872605740c290991ab2146404e8d7f01421b4c0c38d790c4e4bb4b48418787260e6c0ae809d030a0f5c84c909102b235646bf80a10da658746a0862f25a23ea413586590cb6579c6c14185a13214ac050815d0002005c1cd8397072642445668159030a514c1cf82cb0dea061a165c39302ba4244050839b159a05642958397030a514c1cf8001002e0e346418ed10dda061e3b990e3030e2042151cbef150a05645e940a1a132005c1cb839b02ba0e3454a8c3717ca056405082a302ba0e5c000839b07262fec54a8c4303a6028441185bc8547203c356857081430e5c1c980010b12057400b8c371886163462e86ed0e460e7c1cd8a9517f6074c050933c83bf0e6c11192ab043a077a050c397071a2f941cd8a9502b21f141b986af218d02760ae8001002e0e5c1c683930de2164c8f480a118862fec61b8be503a6056415185890b16163c2c68c5d0e464ff438f839f0cb21a144e7809d26ea0f7435786e70fad02761cb8c59071a2f940ac839317f6074c4898911059a0b2c9e08759276e312c3a7885525aa441c3c18493259600fc04e42a3872e05748f4838d01422f942c98017186e05641c98bfb0002310c0e9839b05461cfa3c0c1c502e90a8e5f28c3702b22fec62181d3073e0e8c62e967d02ea004c61681e91cee21c496a40a18002057400b91e90b261bc41c986d3054642446b28d6f05ea05640508d59030a0dcc1cf93a90ee71624ab787231b1506163e48783102a06142dd90e28e8b056400985bb25a902861c9815d23d20a8c8488593002e35940ac80011ade02846c5839321221b4c968885510d209ac40a950f25ce196432083611b0502861c9815d23d20a8c8488593002e35940ac82f5127e250436986f110aa21a440a915b06e60e7c86d87230e424d9cb3e8d870b1216cc32c868501b615cc6c1848f0926352c3e080a10982350421f8d790c6a3ea2151c593002e05748f48a47071a280c0ac800114a61b4c151473bace6154a334c3a10f8639d22c9c39b02ba47a44cf43d7a1322b3218ac6ed07fe2584236415d862a0f5c0ae939e87af0c540ae86cd00020e341eb8929114e164c28c952d1c8e21bc3118c6905e242f497d853727f20c642098059041a19a4679961d1a2639ec68a84651f2e577a334c6310c6e3454a288d128c471b34a1c4593862a0e3400083d707362adc0ae85931a0d185621a92768b271b34863886f10b642f43ff831911d62fdc10684130bf2344a1ebc38d07ae16462ae89f489c31b345cf43fd859257421ebc38d072e0e6c2b085190a6e104c97d805913e204e4b0e810913f639ec89089fc874f249c67f4315862a000400b839707260574366838d137a271c4e489bf03a6) (ReplayFast.packedGroup 6 0x45dc2f285a70a6515d643785c70c6615d4734839716d515d628982f50aba210c4908dc2892312442ba45a7873622ba2bac00116d9124624895b912425182248c6e90922467c7c2440d8e6620b4322436b8a62188a185c2fb07421b6c185950884e31ba467a8cfb19fa18cc1b58fa880271ba413880131b6e36e42068db30d0a15d2206c6d92791004e3748271081a004c00296871262174c38b8685268e091413583710e0e1f2c82f8599992618cc64a43719a7e18cc6a040138a261ba41038271081a166437787070f96169c0098dd70ba61c5c3428651091e09ac83b85890e4e0e7c2fe837080271ba430286430e6620b400991230c8b188cadc853125c9004e2ae8dbf0732004c0ac8ad28c8701a49dd8579078a0f1ca9846058cb21a147d48dd48b4f10342cc8513173e377c248919f1b8a169c3a2860515b5169e2d38c0f115e18161cd8b6c8b4f1bbc2d345fd8dde144c17a8c0f0b4f1c7c1cc85890f5a2b6a2ccc5130b321c1c3e585a70bfa34ec342919f1a6517f682f826b0b0e0ce46eb45a7991e1c5c342848f20ee16249fd45998a2617142cc82fb23c9166664a855d057a322a206ccfd081a33dc3428916881b01a44928fbd18c21bbcace8911122d09c66d8840d04e237222b7c245126109c638b848f0a2609c483b440d9b9a373c9ae840d092319647d443d3857e082432b9640840f4834103436fa4e6229c74a4207840e00045ae4207840e1ba41e9836f0b32169c375867b092215bca488b608adf172433d85fd0a26436c1db83b927fa162433d8feb0c8604fca4886050926171c2b7881116620bec36d88428c0b01a4302464380d2436c1db83b927fa1bac2b889510c0b15749648dc08b4f28742cc86e91142169c2e4c39316bd169e28985a71bba375c2e486590bfb52445b645c98b8e124ca8195490b1220fc9f98c9505f61b8442145a78b9218a46e985a70cb252445b345a78b8e144c2d38159072a2b5a2e4c5130b921bb42b845c9883e374c2e286d92216157417d8dc12d8632422ccc6e91b62368c4508dcb0b32372433d85fc8b33144c6e785c90db2166432c85fda9222d922ccc4932a06190c2c4883f27e6210c17d8c8c8923174cb37908d0c350dbe10386e906de36c46cf8db92a6616646da8bb10c5236cca9e84908b3319d42bad19f092315746d7436f87a6081c37484910b320dbc227c9491b562e7c0d78da486df1ba41b7844f0aea255c0d7444f9bba1574a9e8dc086df1ba4289844f0c0a37746eb85c709264bfc883945706de17f442846058aea1f42227c513083e181424985c723e64fd42278589104e20b432c871f218620ec36a94d90c8a0dbc35e4605ad22374a227c493089d166624883d3040e1ba42cc8dab0e0e1f2c5cf8da527fa59bc86d95bb0b12123c1cf826b20ee1aec1b845998922107c10386e90aee123c8b7457780d219d4af08f212442193c93086bf03e512461e982070dd2368c6e78d390a2612446e5849328ae41e42c493fd1b921b642e491a11fdd141617095e0881b4a7420644918cea2534af082c9092223dc646449180d21bbc2bc92610e3d10368cf8dbc87a7081c67a8cfd19e20f4c67c849306d6441a1e9c675122d081e90686e9040e366c6cc8d8d1b260f4c32c867087a718cc7d44207840e0f4c6cf8da71b46124c8838659233e14121e9c2070dd20f4c248840d1b6e376c2ba8dde8ae3124c20f85708aeb171c2498513083e2ec4a2b91b10df24682206c6e9040e0f4c248841f081a36e4b2a8db4881b1ba410383d30922107c2068795092645ba206c41f17623774399882d081915c68f994e7089d12466e58db10a26515c0ac8ad507362d921e9ccf919ea33c467d8cfd0926107c319844f06d7196448b4207a41a1b8c1034013802609c62c4889c840f081c0bc815504e2363c6cd8d8d1b26365448a8fbd0026321c2c48ea884e300144898207000a05e40aa84450e120dac20f8f9d04e20f4a206d3c70d6256e21e9c41f1b6e3754206943684e305e420f815507a61b0413881192b7e1c8a206c82f1002209c86185130aea15c42998491036a57e43ba88210b3216e428243d3911e36cc00985892795081e90682070c0a1a1438b86c50d821034846857701b2035ca328727048a0f4a48bd19f2b391b8eb43908d0e2d181600286050dc5245603489430d8215743388d911223168c4b64605800a181448946578d8210342bb927a8c0b00143748917083e1814b488dd4840f4834103848f0dd2195c6c78d9b1b1a144c2ae90770ce236442c4868b0ec119c62ae919f1b21195e103908d2d0e081c0028913091e1ba460b89168c0b000448c4207a41a081c32b80050dc6195c22286051229195e2e986850cad18163748005122e244c31f87090a26107c81389111f8e4144248892906da0dbc81f871d0cae41542e185d9055a442cad9904d0c0a19c4b1e492999fa15742d18cf2922f01a44a68da31b9e15744b88dbc8dc7366cae08d9486d700146e795c11b91081e103836b0dc643149c1868d00020a121b5c20706d6366c6c6855d250636421b5c20700021c5c48a8717088a1ba400289171226144c20f903f1f8e24641b54671972e19c21b5ccfb1bbe37541b586d90b8a442a48cc88f16cd245e6d18dcf0aba4a0c6de49159b62367c6db8db32a66223a489cdab2b823692488d05320a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33fc56e8d431b8e16649148e748b3305540ac95751b7504861ca89f100260a344ed85990dd204823d6d5110b811ba617d86cd2ab218a41d38a22824334e41cc8c0705f61b3486381211c8d1b7e9e285c08b33004c67f8dd11a861b347de87070e7a1f2c185436180260d842b98de31b9e325467e86cf0b322b6c06789048b330e542b986df000a0d841cc89570b311b7e1b085731b9e32540098de30dd21eb460786cf19fa1b7c482cdb911b321a435dc3a920c6456c87085890d7658ea36fccfd0d9e0ea436f89471b8a4bec944811d2d3a104c98785892a711eb6374857300260f2c67e8c951bc60ea41b390348dd3437c1b046bda84619a42c486bb82aa3c9a2f4c6cd019d16661b385190de24bec43c92892c5e04bc30887f500d22b0407a4573aa5617a224dc013192e1664646436180261ba424d83608987049474c449b898615cc24d83a905f61ba42f483a70009126e24d85730b331664a78449b991a130c6e68573276237241d482fb093517a6a7885738026325c287c32f0b0d130e63084910b0d0d866f18ddf192a33f438387cb2ca209ac35286590cbe19746eb83611bb9126e37483a6881b524c6d843a78dbe431c8a987bd10f6162419983350e1e08c40a2836f8cb2162a197c0131ba2130c6f042b18d0e1a2406d428d851a31d414682b119b90afe34390e709b24ad2146c3a70742249c64b426f8d9e3cea0abc675051a07ca009d0990025011e15f836e8027004c35e8b6c80270f4c1c483d3008e004c1c993f30b5a2d82009c04707a6004c1c9840d16622c745b0851b2a59011e48286cd07a6055c24d898f065e0ed49f98feb21b6162432c83931272056443487330f5a430c8ad882d0d7615cc1ba808b0d6e23645b48b6704de22a431494370a1e011c2f4498f8936241436681570d7a24e40ac8b3110d2456cb1d839f21b63ef45b349398d7a29d41ca83d28d7b0e4c1e9449b8b920f4a206c39107a7289c0ab83d31a7224e427081af1a750f4e0ab8013144226ac1cd898f0d9a40cc50f90c710b61b3486686e5073e436c5114365905e1c7a146c3d306dd055e24d8365144a288424d801302ae1af420686330d9e1ccc41695b90d621acc36d85e708264c7c50e828d0712281a146c28d13b5281e31987d317a91e0eb30872082af055c4c746bd8722126e90680130f06126c3fd8a071432169c35e4a198a32286435e4a0787161e0a3e9c5190fa51e0e3c18a06951f14644de4783a41a1e0a529c7d10a7125b64b6871e8f07126c0ab80130a321fec4c78a270b4e1b3c43788552b7220ac3c186b10bce104c29d931f023a27c450f88e514390b7e0ac906a85ab0b5416f80da949f16cc06d4a49876a5afc49f4a478b521a5c39247958b521c8a0abc38f241a126c00983990f2a12443fd81571cd128e625087168f2b004c28c8399002614e408e879500260e644828a198fa62702482c49b0ff7373ca448dbc8f2b33f49cf8c0e8efb41c4880872681eb099407a82608ee70994482826081eb03d40414491892233f224dd0330025113e15d877c8787221424d4013a41a004c6d183c30dd2113a077c0ef0155004e906879500260e343b9406980d21fea264c06909911e4e03487928a5301a4294452780d2149a3e4c0690f9125b6034896c8d5f01a4357421780d2085a40fc069103d285e0348ce082ff01a40bf4a0580d22b124fbc0691cb91fd603487f4801701a4005480380d2200a4fac069239107de03481f6860b01a4182425b80d2096a05bc069016d09b6034826c93e701a477549bd80d2549a1f4c06907d1093e034824e81f301a407c449b80d2126a4cfc069227926460349164931701a4afe406580d201924bfc0691f1525ee03495a292e301a4970496180d24e824a9c0692cb125460349648929b01a4b1b494980d258124a1c069149d2506034968c927f01a48bf493d80d244ea49dc069245524d6034922683ab01a40ea486d80d221b2499c0692b7924a603495d4924b01a4a60491980d2558248bc0692a61245603491da922701a4a3c491180d2548a184c069061123de0348c28915f01a48ea48a780d24f823abc0690ead22860349348913b01a482b488f80d24b22421c069257520fe034925e905f01a4930482180d2473210fc069043d036e03480da902301a4833403380d200ca3e8c06920c11e5690683c31442289c27b8a19083e54f473d8a22878742641e14761883e286235ec38d16d90f0e7c280690ce2004c94183c30782168c8cf86ed0d7a255ca9846bd80d2004ca5586bd0ec2254c4b647618c66161c3a2c38d16611af6034894d12d919c68cf85a309ae1d822c1c59f1d3e556c2c142338cea1284119944104121afc32bc2bf03e5191694b8582802748347c288ef0025190e03486eb09325962302c6ef116917261c98b4480274834009453387222f52146d6c90f59004e0098f8484e30a34b2f8207857e1c82009c20709ee483400985c9002609c4299840c8bfb1bac1da93f306b615d2299c4910a66169e3198a248aeb5ad42a4879c8a670e4460382f52b920e5456a449199ea18cc67d4271802609c4206c39316d909c600982712d863e12138c3930b0e2cc2009c01300022d7a009c6e9002636c46db8db90c661034601839716c1004e13880130dd2288424887950aea2db438387b910aa200428983971cd2) (ReplayFast.packedGroup 6 0x2f43b586bd0dee0d6c1c982e907660ec43df85190dea04fc26b80db01ee3e1c1338293068e3efc7c147bf827e1a447c2476b8d7a02f41ad82e907260fcc1ca80fb03ce06fc0dd948312e640743b595708f4f18c472b46df9e4e136c33e401d803a593235ed30701791a9e2ed865084130824329467d8a365a02235c67d08d6186a348c3b307620ef230bc15928ad0ef627686de87770eec1de80da8c1f359cb3a8d5c8c1b59ac4574463827e223a173c13705cd0d5628180da868b1b142a0861a80fb185c307871902a20d14380916a809b1bcc05e813f048a230403e835b05d20e441c98261111a013448a83530f1e482203ec0bd06aa1a4403e84630c191a4612282fd06b2169c309c67b27fa3e2430f460da8ea1af2231c07d06aa02f412288c12a7a169c1a581ff0d4d0d2e2af89c083ff21e494484f7089101f605e81ff048a01f430f846b027e555436282950f7d01f605e81ff2a7a0d5436686590d2220d405e835503fe54f434886590df21b34a2e82450de601f4520878f0c26153a03ec245118204fc48a807d2c1507fe1878355017a0914379813f1efa14641a595551d06187c231846b0a920d5c0e589f50a6e1e9c00081fe86970d5405e8f7d0d9a196433d8691106a146412288c10de604fc2a9854f0c1a184c4bd834b00f91efe4fa86aa80fb0cec03e47ad90f211249444463848a187c23595550d8a2304379813f0aa63abc0a789f513e6118c9828133103e58ac13147a78eba098a3c7c6c50a8a25623b8c81f0a79118e02d94d480fb19fc33e8245027e0d340a880db13ea01f44464355817a091409f84652a1a118c7f2867b0cfe1dc436f85a50b5e0d523b8d50d0cfe137c362824508c6119409f95710dbf140406d45a7848a1bcc2d344638cfa118c30f45a785fa0d642d346bd980a18dc61d46a7980218dc612469194be18dc51445e98cb243da2d3c38b069e0d4cacc81c7230a551a069c1cb01b502f605e80d3092318a43198a6286f7157472440bd81a618dc2d384df0d8a09142328fe52a1a04fc2488f970bd21a4405e89bd01b601fc24680fd06f519769f984e31fd5037694183c501b916662498b7481a7034c52d458b8b4625b2069c5330c72288406984910aeb119494185a328be155c1a389588923119437a813f048a548426f950d29c2174c7cb945f00661e9c03f82bb091a0dee02d826285cf04c401941e383c60d6c17383f281a7034c5254247848e2562069c0d314b50a4e1bd920881a718b452b863901a61bdc09f855d0ff628d414984de865f1a841ec42938fea4bea069c0d3071a26ca069c99727aa296c2ba858b0dee18e406985991b9612441978d390dae197471c40d38aea162c35383590de6091417e83532a4204fc069829304ca053c48846a793f61b344e5886f217a42b4334c11d25f6501a149c5e92a420914379807f010224541a78353078a4a1a069c24509be543400680d3052515d652d835b0b1615d41c889fb1396296436690c710964f74106965d14be0b2432e86a68bd3118c347946c8aeb1bcc1da857527e5172611e821904c9162e37b858b0b32172431c87fa8b9315846e645999b7a18e4721458b94b6126c299c62d14ad143e1d190cc89bf09149ec449b848a174c9ec440f8aba3862206c93107d7407419c43e784da2b221d3c523137905a62c6816916c10dc6085813a86df126c1b7850f0b0e00141f38371074e39a21f3cd39180e0e9e1d282f30d9a0e9a1b7c38b04550a762e988da851b0e3c115c035144d04863399306806b1b34115828d053a00d409085c911b217a41c98b6082430484115839314e90d8628c878f25f500d614e828d045604847d08361006a5a1417d83a90db61b341f390c70f7a216c43d833506661b94870870f028a08c41b78da487cf0bec1d486db0d9a157486387bd10b621ec19a83330dca43843878145046236fc1b7c58906dd00d67d0836107ce1b3486382fb07521b6c36687bd10b60cd419986e500690f9e3668939081d0d863668cef10de42f4aed8532853b08ac009839316dd0a361158393166108ae090836100260a342cc87ad10360a741f382fb0456255c69c422b87d608ac45e877084570bec36d8ad3045616ec3d287111f5e18a443d84df10f90fae56a8dbd03a610321f3c6cd19ba2ad48668cf2853b1eb436d8013051a1b34478829d157e0fac2c483e7004234d21f5c5c127da033c69a429d8b720a7436f82fb0b721b6c11581cd0b8216243d28711284a3ebc314887b10fa03a443987c50f7e075cb28833307d61e2a115c2fb0db608aca119537272a061431485890cb20514118858b15ad0a7656a840d039a170427b8589053a0f9c6d8851b2c7d103633486bd081923c666e86e98dd2432a40dc01314511eb6009828d0d9a325c6308a9d18ea1eb48668c8a8f5b1b5c36688f12b5a1ba60e687ac8b3304844ed85991f0a004c14686e905f62414493881b12af1b34a788629074e34ea40dc5b90dbf1b7c17d86db07b608aca119537272a19a40c287d70c52133c43981590f8a1654b28881b07d7458c1f549279a721b7c493493982aa55d4206492785f61b6c11594232a6e4e540c286010b1219640a282310b163722482cad5157e1b7c3b8c2fb0db60f6c1159395030a1f5c31487c50ee11ba63668cdd21961b7e0e686de8b33276c09086cd0026)) (q (ReplayFast.packedGroup 6 0x4fc378851900d214e2493c847117a013427b88f78de2146497d87ad08d21842466cc7d154e433465c48bd8ac218dc52544f9a50613e449f48afa57e1c1c98a8a9c908f0574aab481f871600d23fac3a50dd11f1606282432a8d1dce1c480348e772cc45af95db14e9166e2af8a34868718c43168b6a8683210c1f9420396be18c45c240ddabce491434584a680fb55b409d404d80fa0134366859b01ba1cec1a0820308724c0c955908b068604741df8707164e1ee43168b488d0746b49d945438a860d5a2cdc04d0d9a080c47b80dd840601f409f884706820374287c0bb0c5a230219ec269067a098a1a1c13f0686053c0ea43438dde04fc2fc821b13ee0d421a0c2030a1e01f219fc443086224549fc851910e625c2101c2030a3201343418443027e10c448a93f912e2211c4394203809a211c03e86ef027e1a0c10192830b460c546c2833f04361dc44c8852306864c2a19fcd850b360cfc97e930a867f0cfc1a387728407211c101881e8677149443942038d06211c03e86ef009a04fc3ea88850a961f1461889f501b642dc07b88af06822644101833b04cd0d067c3834104c51a0e02685f10bf204fc2e78771108e1b14439454b878a1a0c2bc407d809a152cb0e807c861f10e4466407d861e152c03e804d117a1fd449248bd844e005c45e4925924a18b4a344925981a18c462748cd827e2332187c54b009a04fc3fa961d2512110c218830f120b30c4492430f8a320c3c43996c491ef10e498185f9023a5322466c5370bf2147428f8770908f1fd402645278a4e15fa2a5c04d0fea2414423862d0a95211e026807d108e233448287f514c618c436689d1044e23da482c04d0fea211c482862d0c721bdc366813f14ce3e64530886920c64f8c2c489b5252a07540a79092920b2414106807d14764afc9ee899d071e2802482c8cd009a211c03e87f514c618c436688f790d220ec5368a69144a3e9422b848f145e4a6c2cc8a44919b01343fa88cd0c5a02ea466c07d1183294451d48478dea04fc2e692d324ee1a4494a8c310ee2262c4c8840306060b0240fc8470c5a18e440f4847908e370c2ae8da8908f18c42b08e488feb172c12288c12afa04fc3cad4510ee330c411480328e93173c2e882e6825f031406c850a80fb01f427e812e8e770c1409f8c310fa2248c3a443058036110c388873a825f013409789230dee034409f8c3111a61f441828749827e172c4bd4711924604fc2f886c50d7e1dc2182c923027e146497d887910e61e5409c42958a320a52097c04d00fa04bc27b8711045213bc281813f0dea0c143a4814f0106036c4b8908f0be20cec946474982a20c12388c04d00fa04bc27b85f925a623ec02787110d56098c277958c8e23013416d82eb0bf201f409784f725fa04fc27790870ab2036a235c50309de4a1a182c6f509ee22ba097c5cb119a1bd4235813f09ee140c97e87f501b611a42ac411b825e14f203ec07d009a587408d804d00fa23dc09f81d5005e006c61884f3060a1bd40a785250d22211c1f494fd03960d44abe89830bf11a462e6957c82371bdc03e804d027e07540a785250dea15542a985890df2046c18286cd218e1f5c43d8691073e0d4424285f88d231c44768962307b5046e09f81d5060a0d6c17495930a021a441f983950e92079c0dd81b912e6046a47bc07d28920132478c13f114e25c42f848d98cee1dfa466c6f30cfe092430e407d80fa013461886f7027e3e1449188d30fa221cc01948bd986204fc1ac82fd044e422c2f983290b9e0b9c96e48afa5fa13a42aa85f107fe1fd2439c6f518a120d64cc81d31499207e6df855d1b49206e2af94ce8ff70ffc2f847f58be2494c2f94795843e1cea04bc861012d1cee09f85f90be6110c4b8459b827e17e421788f689d3173c787446389f613a406d407d809a4f9ca28805b0b9604fc03e93e728a2016c09f842f122a016c2e5813f04361aba03ec07d124614644bd407d8de6111c97e88c1029a11a403e854e889342ecab641358dde0f1c3ca40bd8faa140c4a0404d809a1cec09a80bd09fa13dc28c8295251221e437a83990b3611241ff854f073613dc912961901ea0904231473b826a013405e84fd0a3221e497d928909ee58c42248139080a56a235ec38b13f5013605e813509fa1af402686311441013602686bd1b92157c70b46bd8c6e01343148a228a9727341cb89b4826b02f409a804d0d7a1cec71f86310a951cee09a85610e751f160ec813f0ed71f5444284fb01b51cee009850f01791af605e81350c6e152e009850f8dde1f5409f81d90a0225fa149d0bb2af904d62a58a4b0a96297c09a838f052604d43b5854b0a1e0e2c4e5450f932e074c37a830f0d7a14642c4873a826b0a4c3b5854b0a1e4bec09a89cb13f60e8c2a6450f8526152c36689970a1e27ea149c54b0526283a3b5c54b0b1b292c2ae8a348a9701343148a670a9618a4026858d071a2e522c6c54b0c5201343b580bb0b1a0e2c4e6458d809a16341c789988f7f10a4492458d861e14640bd81d30d7a16242c68ea91486053c466454b8c5201345268629009a299c314804d0d9a1dac4fe83a30a951dae3148293009a284235ec6cd21a90a4e1c480bd05261af41d883b3027e4c1c26b83548d7b0a4c05e813f06b60ba435583f309ae03ec27e81dd01b60b14aa342938722) (q (ReplayFast.packedGroup 6 0x1a542cc8a568d2b18a44da460f840613f430745138a264eba307c14d09d302ec314858c812f080c27e809704060c3c274814d14ce18a452f44e98406025c187814d012e13a4199804d0d9a431c434887b10761c4431486951f4a2cf4330848f0b1251c496f860e8e231b3450883a5106a432a274c14d06660e4404b84e90c5216664e5884714b113a61998a570722206c4e64333809a500a04bc04d0666025c717861b07161b3443790bd147e1574aed8c44812f0ccc1c58203029a1c4427488df01761b3443790bd218e21ec3de8333027e0754017804d012e234c4a08525124a35147268d550b32510cb098d4c924b15744924941874a51c433086012972273a492cbf12bb657fa469c6cd218e21ec46989251782329c6568c990a9a2cf42cc858929623822492c55d166d237e3888333009a053405d86290d9a431c43786950fae21ec85e8b3d0716237c57c8e0b1972576c61d48df8aba16ec65493df1aa12336712855d1c951a5634a8cc71ae91c461c4833286bf0d7c61343df99760f5e2ae8caa86671bdc76786f707be01340a6948d0d9a3b9486387bd10f61c3c1eb86610c021c4419982fb13fd1c4636688d31556433465e4695919a39044ab8d7487af1bdca468ee50d9a431c43d870f0e0e1f2c3de869507ae433465d830b1a291a566b4855d1c990f7e0a68203009a04fc1ea84f3017618a42c69593260e0754106865909ae14941c886cd10de42f47a983df1c5e560c2ae869487bf1b34863887b288616242bf83df2bfe1a5459a958f18451a5695f89c887bf1574a5e42df8a260b7a1d5c2e904d2099c4b18694829b080c0a6804d11b9053638883df040601341c7894107560f7c1cc814c90db00bc291955286031b241809552829b080c02683df071e2504276850109d21be4366813f124a21a43dd896d0c36237c43682310de211940a686210cfe517ca2781c901b521b6a8494b917cd186e661855d1965053623286f1027e05343d0861b0c3e12a4a27824310da420a4b6c6cd10d2418c37c838f0406013437b8ee5120a45424a0c39507bd22be0e581c70aad13a6279820287bf04fc0d783de875719ec1d5929287bf080c27e83df1342250445783df09d2013436686d707160f5e86387d707ae0f6c8a985bb14f1250645783df14e52376378851908ca184497d43df87be1c4627e820287bf13a41c588af04060134366894107be2374863887b0e22588c00490ca91bb2504457804d0d9a002486689e087bf2504457804d12da17ec36690c710d21ef43eb915b07be237446f90cd0616347246fc3a1123a157468e48dd8d9a431c43d87d70db61a7c81483a512ae1c3c9ef84cf054e03a40e788df11ba41ca1efd53f07b20f7c1d081d31a3925b602686cd12da433459b496d9a6e24742ae8cc2928322bc101804d0d9a431c43d892513b200245ad873b21c1249636686f7218e21ec46986db1da23b9487089058e1e11942c4916891a731ec2ae8c78917b19fc30f48af872213a240fcb370aba2cd2388c73b205113a64d187112a5e13a240dc2f30db61dce36687070f720c4c2f0881b10a11cee2c4879a8e2301344d244e989d22c84274804d06862cd2274c9a3009a13a41a18a7089d33b1c101804d0aba13f459b434385e6261c72343118de2536a101c203072e13a41a1877306222d9a274c203073204fc026877304061c44457873b1862089c2f986c50b9e0e44845881f216e13a493e8ac2915f080c39d86f7027e089c61885f30d8a173c7c2881f85ce14e2388c4f704061cec3888f7c8e77080c02683110dee207a188c311040604fc39d892318620b9c4698a528e2310fc98685f902621c42188c6310ee6157c51b42218b3a0d82101c20304420c443b9898f2a5e2492188c31104422702423c2f3108d0c46457809d062122be1888203115e1b34437952d217a1b1461f8a7a908f1b3442348af84422502188c3110c520884101804d0d9a372c64682f3108f4f5c40dc5112a590c461108773144508863b98221124a18dc3188c47013a18c459342218c6218e43b98a630406088437b83110e7640cc068473b8c6218dc3b98a568623080c110813f117a248c18289048443080c18882210c6218dc3b9804d2a5e3312188c7730c6226d2101c77304060c4439d8925108e206c1cd88ae90371dcc4c786cd26bd1cee101839b0622080c110896c86231dcc31c86310622157c710431184061dcc1cd86310c6e157c1108e1684070c441c782030e760d2c600473b84060134366886f217a1cea1eec41907b90c4640d8203163a1dcc188834316cd22be56b862d15b10c4637c804d0dee00d4366831101a20e5415e431196be21bc3ff90bd115e08342fc85f30826170c8c8852f062221424c7c04d191e18b464942038ee6157c101481b9036562a423cda50c5a36a240dc7730c62206a1bdc37b1c411dce3b993c1108e1dcc4b6c04d0dee0e3401a47738ee65144113896c92ff19f4988496d8ee6211ca28820d009a2cc436687070f7229ec58e4773809a211c4b687730df22cc400986cd169a1fd45b7497ba5f6365c3d6496d908e1dcc4a0884700261b345a68b6316de255e434906320520e942dd90ca928301345984773809a211c37b8772908f05744238639136d24e64909550924f16941b04355827e0d52423c927108e4f9c49185cb28a2) (ReplayFast.packedGroup 6 0xc3e21d842905ce294a185c9f3024508fe11f86f305fa09141ac834f2a1a253c3cd423f847e104c15ac4650de214643089304847f007436682030d621b6c79d89e284070074adc4145a54216cc49f4123847e0984132820b056a0204177401d866e18b4091804d13ca0c2c1018145003a0c42185c04d02460cd44a08145866e0134091863313c5048e19b8203024605143168633009a237452b4123828a048c492833682470c2c0918145066e18cc00e8203027e1b341ca8847218e21ec52c8a0f2716297a185c145066e1b3443487bb22b618b43198391141e0c2c35e41458f2205144a58203061e00742878791803a080c3c88311827e0c423c8c2030f86048c19b862d003a04fc36688690e0e418c3ed884714ce0e543c88a108f870e441139451066e18b400e8203027e1b34508884710d21c1c53390630fb61e46a9f86a128e114ce1c7817889cb397c3148e6a866f14cc00e8203009a1e442728203003a14cc3c8804d066e0e6497d88dd023a538cb54479184060c3c299c01d0a662302188c31129d2211c45f416782ce55d2299c04d027e080c19b801d108e0e5449c86cd13d2284c3fa8a6c852f0a5c99444e591ba190a1bdcd770c5235f21a1d6ab14b50cde19b801d136d0cde1cb8122855f558c365412f825e18b4582415d8a42167484f414582ba05143168337139905760ae81450c5a080c0268337068610e495582ae86870cdc0a286330a650cde026820311ba057600e850f02ba4f04b04433593c215744ef415d924a05160a2815d040624ec21c880109c9057600e89d11276057440d84e482bb007452d412382460d0c819837a825f2c343148b068247048c09781450c5a27320a2c01d13a104be091837b02ba080c026812f0c5a051421c82af90022cea0a2c62d0c662e72097c37b02ba0074101804d025e10e44008b3e825f007437c812306f60d0c10186cd0c861f04376851905e604bc72390c7023a1e0c3de9305073e121419a81450aa9048e1bd82030f820dec0ae801d0406048c59586332902272a091c01d02ba0134101837b0df2048c319948116720bcc36690c710de538c3de90bd023a29ec10685190f361194982871909aa122c0a2937f2d360cda091c15d003a0dec101948114fa057400e84e50df204bc1bd82030d9a431c43794e30f7a42f453d811d2622048c1798fc9027e14643cd8465260a1c64421848b028a51645d08337066a3a1c78c820f055e4a42272c01d009a27a21bdc01d04061e4427884e506f60d7c31688d289cb080c3c884f1009a1bdc1bd893b0c5a18cc72a8457041a25b21bdc20309ea13c42728343027e516c375837b12a624fc2da936712251e461a1801d040604fc423815d0f86258c0ae8791009a18b44ef958f041a2e14a28863317051e464b1862d0686080c02686cd0aba263c5528ae115fa2bec179937b1c8e215457a85310f21263e2ae812529c627824b1c343003a080c09f893b108f13ac42388de8c8701346648629199d0d0e10186430f820d0c101864308ae083400e84f128b6057402689630c5a2c9c4b6c6cd0e0e1ee453d83de92c7083446986cd0e0e1ee453d840e9283587410148018d9a2002321c2030686587432148018e0e0bcc3dc94bf0625190e321862d003a0d0c101880112822732400c6430c5a00741a182031282200419894e29003080c00e83431282190c316815d009a20045544941a9d20c4445fc2c50d3120063668855100218b40268b35257e23ac106841321922cea321c04d003a05744608b3f16561b3438387b910aa1ff4a71864315de2b9c5898531096a123c249929b15ed190eaed8b88881f32fc2ae8cae868705742078633164a0d0c0ae840f0c66013428c952d16710d0e0ae840f0c662c940ae840f0c6601341a18b38881f22fc2078642917f00740ae8b2b003a057436688550ffa190c0268b3f29c6047498888bf175a2deca808b8e8c8700740ae894116561b3438387b910aa20041798a7b0c86179453e88eb171125060268b3e8c873864ae48b068b5313ac27f893f0c8616a49b3881092770074460440f8f82080a1bdc37b081e2496319858c91bf4a0c96c919e86f7007437b837a908f13fc23292830b46467c8f385568a2332e42ae8ca8881f007437c82030d9a103c423851111a731042ae8c2a8a2321bc85e94e305e629ec2f088510a2214bc84f8d5715de38442c4941a908f0134406855d197d0dee9b5837b0c52103e2078e42906b1b04362946a901b0134657863319511a6626b8698878314641e04711887217e234ac629012d183e2da92008b3330ec161c55d1849053636d86d91989046e2449270803b057400e409798da3dca00ec097110a080c280801d0406025c2cc811b009a1bdc09f86ed0a320f0c199814d2cd60f041b3920905b60b0c130401d8b32025c101813f003a4bac28084ed03b21b141e0c60f0665007604b8885040614040268203012e166400e814d827e1464199860f07820532307c6ed0d29053628c86ed027e4a2497d842902620b9c3088911101a121c131826513ea49d4307401d8b32025c0a6801c8d2b036c943860f8b6a154a00ec6ed0a324becb35801c86ff4f442f84333acfa24ec95043058db60dfa04bc203012e0ccc2cc811b827e4bac21c83050d8a046c4b84599840613f4b044333812e183c0a683330732)))) (q (q (ReplayFast.packedGroup 6 0x1924048895088cf0ad418f839711b604dc09888ed13e5102e98e8a070816119c31d4a2781b2031c00182ef0402097a50ac419205d27ae51389eb14de0e9450a4a5394a633ac130498593ae26124fbca650cbe29ba4c2ca5313ee0b1412f4807827e024c04883cb130a3d0c40344118d921042288c5870a2129d61138212893f176411ac235093d29ce68e8d710742330a4ebc0c5018e1a6a324c6931172192406589d6934326841344a698bb227f2529c2bb05dd284e52980ba889f113c509869a94b75a14b418e448c3337646f186290c3126c631886371c2d208e00288228833296c20c8e1a8f1f1e3c2c38ccc8f1f161c662934b199117b6367886f293a17b44158b290f1d17ae367886f105614b44d88d03059a22fc20f85eb0b8a29865868d251c6a033c66748bfa51e38a2296c6cf0e0e1f2c437882b0bda282499286b91bf614b445f491d85fe092a296c52d083e24749e98dfb0b0e327248ecaeb1bf61b8465043a39e86157c48e957707460e9463248bf8b0e22fa125c2690496099220cc419083a37da52dc41b083a37aa513ca6b14ca59a452e49b7936a26dc4d9902d1375139615a8693144d0b3627282cc94b325e47a18b79012d292e0f48a4a94a713a48fe858c94a3362c72890cd1631189e3138a6a949f18cc1a14a4b8d9e1b7c73c4a4981aa030c4fb430f8fa20c3a522c6c52d721f42512cfbd14cd1a564bc86951e8518d65128634948303544fd883894771a4c51bc2b51e86289e10e9036944b18e431b8a5a943f0a3c1334a1d811a023c0048f17110d286615a89b89427031c177883894131b3c8a24a0788da46ac98e80d904112806add85d30ce657724ffd48b14b927f6aca864e93f7035406182ee93ef0bbcb4a49f1a03a097a4f3ce2b0aba393a272c4e50c5a18cc72b49df850a000a4edd6b90d5d275e2ec895121461a6a24fc49f0ca926f62c68b790175128e25192a69363189c3198b0f1cda334471b80cf1a4d26664cc8e609343135c9bf47ada512469c3d6499da4b225b24cccb091c6634840678cca928339c466a8d3d1281263ea5395bb2639041e083920a92db174c1d3cf69074e00ca4b2c77f0c7504b6080812d0759258eaab89b892a753c419b463594d618d452e46038d2e0fca300c9530c02180c81d4953a02617fc80d4003800619424a8c6510ca6024c45c494f80b2112a4a0cb151c4e34ac6808e3a927f00bc00f813a8d2f031406a81e686f30de475e44118d8e1042322c2bb0d2d167e4b88583922a4fe2050c1350dde02842cf88ab0c8a13742548583005e05c2050c3bf014124ee0098c10924f25944eb90ac922721bcadc882b25c9234ea4695b8917f31e45508c65194a32cc0ac95d69177083441844ad8a3212b43114895803a40e2347c01d29e1130e17984c2856b0ad434789e6856b007434782b5066a2254a78858b13d90ad6347801d117656e4a7886d913da2794819823713b610e415a48bb8d1e00744f195b90db21b5c4f289ed206608dc4ed82b508263872168c2d11389215e5e58a08908f172c46d48199ac22822400c6df1fd91f1685d94988f1f387c6f381891b4d1126224813a862f0c5c51d47498b16033446f47318d860c0422e89188b6b16d452742b7802636b2125c2b704951b9e97b96d30e923ba236fc997292a283a144c0df051115ce37b85728b930d642e443458de20d1201ac6f70069162e376858a8d7b0ebc524409981be026214ac295124d19f607d88568c33004c6e846138d9a1b9a2eac51d2a4916ce3698b9e8b4f1334956428980860a222bac1b11031005604580148a3f5acc4a8411b872e046a23ad0431dc211d481f41438cfa12a406b81430dbd0f3e8d38059089908fe20e841b145507fe37884650a32554a08dc94b072207fc11f82fd0de60d64122834f06a6071c28f838b048a0f3c8c2867f211e1f1408d82608a3f091430944698d92147c28e8911065107fe1c881fe861f0c3c29b43378abe28fa0ffc1ff047e0cdc27e955683ff0cdc11f86f10a324bec46e861108d207fa213c427086e093a19bc3370aea0e2c37b801d0d9a1ccc347882d0d7a278c9fa8413056a00d42b089e08aeb1bdc11b88dd07a508fe1c886190b4e08fc30c85b311821e442ba80128b67186411f86f305fa0d64122835327f217540a787310b4f16cc2d3473191761e3a30cc23f0c32554410146198dee18642b9823f0e6240cc3c8c55f14751cc637b82370ae5186611f88dd08ca186446085250b464a0c2ab88af02a5186646085a3213d0f460658730847f0f443c8823f0722169a1e8c801047e1e4436695570de2437c28c92fb10f214dc09886110c320e2c1e888c3110e225444c80cf11490f461e889bc900308fc3e1c6f70ae615844d8478f92221e3a3ddc58719711e463c8823f2aad1e4611f8013206608da3c7c51911b6381c19485d505cd08de2b082368b670bf43798359048a0d3c1a981c72a1a0b1c1c8872a847f08fc17e86f306b209141a7950d129e091417e86f306b20d4c3c7846527c908fe1c8838b0b6613c411f46bd803a335cadc423f8d9a1af4863884b0b6608fc00e84650de20c043c8954109d61a8c41a86590c22187c08d825506511e46378846523b213ac41a95528d7b0af42d9468f803a161a2d9c23f066f00742c3833486231194375848d0102142c34784d50f41) (ReplayFast.packedGroup 6 0x2882064c06d024603d41c8838b1f0a13dc115800907961f3c8178419136218c41ee406d80fe0e441c583cb073201b423482b5011e023405f80c91e86233c0f28f1680ff01fc3ae839702461c1407a832704ca092c134905d040a1aa43288a1882d724fc4a7407f81ea01fc27e832701ea05ac0258f87010505ae193839925120f24091824a80ff0e6494483c9127e0c9c07a85f902460e441c58397043a092c03f8f2d06e204ec0b585dd2ada4264136c6d5056a3d143098a5111b6454c5d485890cc20b944a0416b8496009c27684f30912513c48789fd077a05ac253421d8e0a3e12091c0f502460874b6081f7872e2862091c26d03ee048c07a839900b224fc4a584f3089909b6b6080f5072e09b450c821d872e0e2c33995bb043a1aac14782ff065109b60fb812307320c2a10ec6732b76572c35541f791ba048eb6080f502463e140fb826d044e0872136d451043b13dc22241f787220e2c1cb80f52d8228040918f85056a3d0c1e5908b0456422cb6084f71429048e94492fb07220e5c07a838b14020ad4b60831f064e0164098853514f2201c54740f587220e2c1e58705043a28ec10e83910e0a0e5c1c5806b01ea083452c89b681eb03d4035826d043a0e6409181f70b1e016449f84f1089909b610e83910e0a0e2c1e58a3b024603d421d826d064e08644f9426d824603d421d8433043a0e440fb875d072e0e2c2c7813108ea1a9c324421d872203d409181f70eba1c141cb830f043a2a641368219044e0c74378899109e24762136c7051532267210ed259152a01ac2e99259061e03d4091839107160e5c1d183290d921b0c15f82c1084e10041b9826504d227ec32d41f78e0a0e441c583cb072e09b40fb82b50d2608747a18e8111b507de0fb826d072201ac177858f041a27aca468a1285df03d4091826d064e07dc1cc83c9071601ac49f8059089a193409d810f02120c7c1cb839107ce020417743e79492261435f94fc85df121ca2782ee83ef09b41c88123082603d41c583cb08723d6c27292fb07220e2c1cc8397024609b407a843308760c9c098853507ce0f2c20984391eb6292c21d81f7090e155c2aa85890daa454c4dd41f78c92176c0fb43e7ab864e9c88b927d1e4e22e406b896484db252c18783e7056a0e5c54c8123082603d43098ba310de20ac378846529c209b4180886d0652244410695131ed109b602c826d0c210f9e4f88123061e01ac1d185d324b203d41c5839706521b2436182c1084e10041b98265203a268432843a38ba649641cc831f00b20f241f3430f91ba03d2091c70502450bbe1c8871306520f2452941f7889e194480e8a1f04c9048e09181f70d260e441c583cb146d07de0918853072203d4845838b072e0e640fb820d064e01b452c830f0e6a13c42448613218e21ec1d185570b12167443282cd05dd0e8e30983cb2b86425c78b95750bd60bbc0978998861f0e441c58399072e03d4429812303ee0c9c18e83cb09fe290424681e5141a117450e85490a821674315891085df184c863887b0a5a1e3c4cc41f78246163c0918853072203d41c58397073207dc04084f105de0f24796848914a6513c38942ef8a6e4c7c362851d09d60aa431d41f782460e6494483c90495048e1c880f521160e2c1cb8123056a2a647a181f708d2184c1878219044a0c741778251218e21ec2058465074e119c30f430f83ee0e5c0918a9901ea0ca436186c72a8201fc48c845f0d5a484420841f782460e5c54c80f507320c7c19381f706170c2caa0412381ea0bbc03f812304320e8a091c0f510a60bbc03f925902461cc419442efaa8203d2091c5d324b20e5c1cc838b07220c7c1938123061e275c03f808102760bbc389810f257a09824ebd259133b0994134824313f62042187c137061d236e15a8f43218e2ea443d936d0815163e2c7832880db01b429e8219044a2912429d2891d75192632489848e270bbc328901d04c111d62ed864888cf1c4ca2f440b856a2eda1d1c31d13390c2e03f8f2d0276043c89041f7872204dc098830b03ed0bbeae682ee83ef04dc4a440f58e0a0e8c1c581f7072e08ac11380f5056a2db21d1c705071607dc845822a83ef119c1c8838b03ee089c1d1870511b50e8e42981f7063a0894113846707220e2c1cb840b13ae1c141e583a3000a11d24ebd24b14de111223acaa308e9236e34982b50796236a429ca9d03ef1c140fb482390a605da0fbc46707220e2c1e581f7147603d696980f508ce0e5c1c584450b1e0ca424f894e8d4f289c010896481eb119c1cb83910b1e0ca409b8f2501ea092c227905d0d4d07de233839107160f2c0fb82b50d2608747a19041104617dc2e78471251641120fbc1f708ce0e5c1c5839114ea001420589d68b1f0e5c1c583910d8e0bfc4ef80c52b9a294c2c7826093af0f2c1d1903f08e2410a0fbc46707220e2c1e5839700da04dc09889d7056a2a643498f4303ee208a4ebc06d026204dc2338397072203d482e895113ae020c2274aa381ee4d8254ec32725f52a6615a88ec88cf119cb60839712c501b6036832888d311a429e4a958432089418e896c88cf119c97d474d8ba61d349b1865488cf5b042334a79a57a03d2537c44b0d7e08d24f9ca450a7127c618e8225043226724c2c98513be1944ae689f091b73d0c4114467863e0a7423346499172)) (q (ReplayFast.packedGroup 6 0x82e02e809725f20e6400380f50dde152c44287d51f0e036c00c8448800f0e2c10b8007041603d402e8097153a0b9c120822505fa08644ed86c509e601fc9f2834d2c36118a10bc0070416017404b821705cf089410c82fd07221bd44ed8353069e17640a783d11221085e0038219044a085c522805d041a0bf44ed85c30bb2013429c837905cd085e1c58007049a017412082250432083410580f5009a0bf44ed86c50b860e6435586770c8e085c03f831b0ab2140c1bc80da86371b149f294f91f2e208c8f0421781ea001c112805d05fa08644ed85c3041a013427e8a090b1905de07c8650800f082c07a805d05fa025c1c892f9073205dc37a831b026e04c43e0836f042e024405f89510106001a18dc6f507320e2c97c83910792094418d83630482194432984fb09e6267c03f8151289d0d8e2798f25000d05de02e809725f20bf402686cd02ee04dc098851927f222e42e18733105a14dc20983ea82ef017437a82fd012e0e641c592f9041603d41c883c9127e0c6c128817706c61b141b980071e4a3cb4244855486e70aa43294363ab5227f432886772ced094617e839906a646341d14177a73a148437b824104a24c2495181512aea0ef40bb434d80564344279844a800f001c134431ba03a145cae5837b06990946a3e95690b01082e07a805d07161bbc2a58f2103e60f1c231815680bb03d4185805c81eb0c6c17e80f506e60c6c07a8251012e2a741054261805617749fc420b8a3214e4098813705fa0e441c593f90a6e11d420285dd047a082c13042518636025c07a8399009a0bf436683910dde40cc9fc85c306c6083410c822508060f9c14985dd132210241288a09069e1b7c1cf840a880701341bcca0911590d8e07a831b05fa4fe42e18519072240cc04b83790dde0e6402686cd25f204dc09885370826100c1b18783073e42842f386df0817432c5a844038d9a21bc41583eb8bce22b21f3c2fd06c61f44b0a40f586360bf404b839101ea1bcc1228c5502360d3c0e385d30d96151431286850d121caa1d1c2fd069e0e4497c838b230a0e8a07ac31b01ea0f9a1f4d49d141253c42e28e6687cf013409a43df893a177438043dd941a17040a896a6841727ecae79185001a082a1bcc6ef078a09041a74135ab8253c4533410f804e006c087814f10e60fa49848a052ad103d618d8391073203d409a85a3141903d605d907b0db203d2128c25106f2123400943a386a60dee796825e86e7046c2e993f886df10b44c0802486c722e49fc43438d622822194c6cd0b0e21bcadc882b0d621b64a6685e7083e327218dc31b00ba1bac15a86850ba60e2c1f5861c864733243168cc4846b39d411a905e863f1b6436d83de863b0dec319862d1ae50c6e18d8a4f27a90c6eadc85870db2279217fd5e12b9600c4154409786b20bfc18d82b500ba0e2c18e86e3056a0c7c97d8519012d0c7e09f891f2b710c761ac90df18d6017218dc2ff06b20ad402e831d0f82146497d889f012f59ac18d8131012d0c761ac82ff206601720abc6750dda25ac0ab430f8cea055e0ab871e85ff0d6402e82ff06170ad433a8f21110a183c4fa95e085df1bdc31b82ee85ff0d641c8838b00ba0af41ac82fe8603156c15a42ff8b1a2304a8d8334859b19d48cf42bf8d0a467a04bc8b9293101761cb806d06c6017411392d3143101761cb839100da0e2c15f83631e8625e402e82b51402025ca468f2a857f0e5c036836313720e5c02e82b50716280415f89ed144a297a15fc05d07160afc15a8a01291a1b3445b94c721ed0afe1cb839100da0d8c5ac838b00ba0e4415f8d7b072e321436d82b514023cac6c042bf872e0e4402e838b056a280415f8399056a280416642ef89fa08aa166c6cd131a283c4ec8a11019e1b94505885b10b21aec42b42bf99ca090c673426d8d9a255a12aca731ee23b5a11ac26b02aa151a0fbc673024505de7c28c5712fd0176036836303ee01ac02e839100da0d8c1c58177072e2edc11a86cf174505de1cb8176848718a4a7842359e862ea4863887b26962eca0bbc06d06c60174a46817729e2293c5ce862d068505de16695b881eb143c37d405d872e01b41908399072201b41b1805d07162a6407a832302ee095412186f108ca08d424695c31fce1a648ef87a10392135440885b682ef05dc39a82b51e860f2c11a95c3212e3c5c53f417788ca05da11ac4652242155ca278ea309c620d202ec39900b9048e2e994dc80bb0e5c13686870d120e2c2e980f500ba1bc423283011ed2554ca709677050a496a02ec38b0246174c07a806d046a4964378846506023da4a708621122200cc12a84372d2e0172136c5d329ba03d2131d2fb088903d61cb80f500da092e1b189b881eb048c97d839100da0d8c07a836e82ef098c003861e82470c8c03640f58f2218e44a9407fa63a281c0188a6880db03d403f812300da13cc8f580f500fe048c03684f7057e3e12091c2270be61b1c194406da13203d412584fd057e01b48ec875d07220e640f4806d00fe048c07a838b07960e5c50e82ef04320c74488898b1322100c534817704d90bbe48e8328849701b4091875d057e1114a6b822704950afe03f92fa819301ac15a406da13201b407a80c92116048c1cb838b072213f41e58009206a13a44dc406d8e0a01b2064d08b23d60322102ca1b0ec2) (q (ReplayFast.packedGroup 6 0x102417a8237876a0d6c122800d046e137c00942f58726086403e823b08120bd411b80130646007431981ff83fe2302204c39309c226d2191c58713490bd6174867b0d5508ee1c98219047626ca171c04d064508ee17a801d0c6608ec1c982e302422ed2171c629175508ee1c982f50c5218dc204801d009a08ec17181ff8a3244840ff811305390b8e3148633174e1b3443490630df2001c03e93070cb24e942c482e3149a59d45214409809a007410c85730242288a1f5c58716850bd61c983ea85bf001c62d812118a508ee03e821905be08ec49288c08477102403e82df000e086411d88c10c66166216fc07d04320b7c17a8409800e0d2ea78840885eb01f410c823b05bf0074983867309d108ee003823a847f0d2c4e24205847e081203ec2df00fa0d6c1c882f507d34a2414a887925f610a409c80270212281440842f585be0e4410c897a85bf01f4b61807d009a0e441c982df04750b7602694f0847753c44ea407d800e0fa410c807d05ba4bec11d811d2d52391ca7182f50c860e2468f42dd85ba0864a0484119396538c4f142dd87d201f4319831705ba538c4f442dd8c66274203ec21900fa08ec16e4405a066316a16fd4f10c462e340928a8085bb0864202800705ba001c3118393130d0b762dc86cd139e53c4adc886913aa23bc36a86db0182430ca9d82dd15062f0416f8bbe8817502431189ca880b01f415f94f1080a001c204ceb50c451016003807d29e20f9e15f89d4877340cca46422b860a56e203ec8d32066234c1f3800707d2086437b813d0dda54ec1dc84d721fe22d403e822b088a166c7d0823f0f310ee694183b707724ef440843e987d2100e00e84ef260e19e409f850301b60774201883f0b81100e174801d09de4c1c33c813f0a06036c0ee83f30b4a21da1f4c39307d24c1c33d83eba9e226ea1f4c8d307ce1a0494185030d790f9e8cf88d286f71bdc30c86370f4d0cee2ef837a805f00bc19d43df8a3a22221eeca1727cd0f46003967a878322141e043cf800e482206cc0d90b790b8e4099310831320a45d58b6f03122dfa16ecbdb17b22f7c2b88bd6819315dcaf082e305ba0bb44cf83b923ba16c41c480c887931a8c72943a38d0a53d2020c0410b2e129a1cbc41f185d0d0e1a195b88717306420f8c2686f7107c20d82b686f358e44c04219a8a202f209ac9330a4d02f609a8711017a08621b9c54b0faa036a09ac37325120dcc05e813500b90dce05e8f7c826b227c19f40bd826a4b4c3a484fd026a40cc09a867100ba04d405e801911f504d6113813486375acc10985cd08860c6a11ec23d0c0d0dbe2e6865511b2579a151cbeb054653645f743639462264a10cc22704310d662b08a5486a7110c218859e869b4bec43c85191b2e21cc09c43378d9a5b2a18dc4310b050c3e36d84c285ff049431142fd89321a14375871711561dfa17dd4f11562188a173d13f2b710a5e0ac8c348527211493642718a4a1bb4ab1949884d31bc44b042618aba2952125c337145108ee46e88f6844f4b4c00e4225abce4bcc14280d90efd0866ae080ba81ab1bbc06a83c70f05085e33d94dc84171a14af341f38d1a1a2c06d41e980a60a5a035c493283d011e33a86ed047601ac023871e83874e0c13841758db60bec85f40978cea49cc32786bf012d05ae93b801c81af035406b83b9148d050e4209362821f13c415440f5888217da04bc0970cae01aa036c9f714d5001e07a810f00da43ac0038397137104de11e824113bd043e1cb94ff021d01ae33a806b03e504c632a864f0d1a4d8a07ac39701e9046e29287c4821f001c4dc40f5800e092a064c577061e0bfc35f8e94812f41c4880872080fb05d40e181c50e45001e1cb800680d7499438f4007800e01f4035811a80fb001c845800700fa089c04b835925f201643738399027617cc8438f9680fb001c8458007044e025c1ac92f900b20e6403e813b0212260c2f9407d800e089c04b835925f20164064838b00fa0bf41cc8391086204c421c814327f217444b890a3017e235c28383dd0b12229444388990eca230a03ec0072116025c17e80070dde089c1ac92f900b20e6436680f500fa04ec013810906a608c42c588691066170c02680bb1f2e1b64228860a81eb469c02c81310a6a10e436585d112e2428c05f90330a0d03260358006812f0324003405da5a60ad2003c09701ea001c08d8673231e06bc03680258de609149b940078716001c02e82fd012e07a4012810f00520982087c3990f821bd417e810f026e04c4792802302d610b44c084c082d71724019410f8baa0862012c39901ea07a4003805d012e085c279820b0dea0bf41c8810f25f208641128981234e0092087c93f079205ac1ef810f221e014409d4219a5f20a4c48842178a961f54231820b80320d320f4c05d012e082c1cc80f507220bf410b804d03d21b34399882d043107a60f4880084331bd402682fd0a321b2c94485c325c5085e37a84fd0f59082e02e8007042e082c106804d01ea086427e804d0d9a431c2f6885b04a3437452f421987d2163210bc39900ba0bf404b8391042e3df42d183dc842f082c07a820d09fa26f2105c00700ba0bf407a80970dee0e4497c839904161bd412883cf046209042248019009609a410b8f8507ba169441042178d9a13f443480bb0b1a20cc246845112a9) (ReplayFast.packedGroup 6 0x185c61041d185ea09b204ac11f139e04bc026807d043253c45fe81d117da1bdc3668e1d2b72104c20d86b30db20f4c5fa931f0f3602545f741d1939e0134b57855d104e2fc486180a10545047e18881d1025e0134194841f0836105c08f820f809a1f4a08fc07d04321bdc1e9812f009a188c418820f042218fc366829b2b721c1c2d987cb1ff20f0408f83d107d61b8c05d43eba6f602ea1e8c5b90c0a158c060880502b244e439692d1016a09ca1e0c56f15d90a6e026829b0c450c460e8812f05f3013419486230826047429f804d29e23ad217ad6c70651074610c807d025e074417a804d05f20c4436683292b721c1c2098785263e40cc3718397a63e1b645488c3d18664c1408e88e48623013437b832908360f4cadc86d909362f8217cc709065256e4209833b0db20e2c15f81f706210bd602686cd29e2431c194885b083652b424d893a84db53c41cb832883a309b403e812f009a53c419495b90826106c36c81d11106188a0e8c8f317fa2fa41e081d084db01f409789ef009a1b341948707083e1ee45f68819215907465fa90330621061e36d86cd0fe904be03e82b50c7e086437b81d1025e061c31986290c6e37d46a48c9f15ce257c4ad85730ba6073cb448e00830f04bc2c389dc825f01f409781d1000e086413686370ae60b841e883eb103601f415a82190c6e15cc31982e105ea0bcc36d86f705f2430476381d30b2622fc5c48931112608c40c38d0a85eb1b6c3198aff1d8e0bd470843eb8c66086431b85730c8607fc15a43d180fa001c31982190c6e15cc1708c811ada1b6c2ae82f51aad0b863148633056a18fcaa78bcd12162a4c5fc890d0ba6073cb448c5a84db161c0e88219025e0ca420d8573082653c415a826d13da16ccb4589e484db53c40038bd1062208aa0e8c1d1056a0864136813f0c5218dc17083a30cea0764009860f07790e8e6fe81f71b390b8631b862900fa001c15a86f70d9a0b5c1d183c905e626b417083d1046246cc85c43c9983207dc5ff43a38c6e18a415a8d4703ee34c216bc2b5193a07dc643426d825e07442c3807d056a326c63b8a9f1666074c170838d18c60b5caf08ca283a3074431b862900fa0ad4097821903120e8c13683c907d618dc13683c90c520ad4366886f10aa42f43fe8a7b0bca10240fb83fc881315dc24784b487fb1bdc3668e4b16222eac866838d0d290fae03e81f71b0214145a943c98dee0f4c01a838d16dd09b617986370d9a431c43794e30f7a1f5c43d90bd023a29ec2f0820f109214bc13683c9074a54fc85c9471219603a485843c98db618a415a81f70e121bdc3668d531ad22d4c988838d1abe1a544a3426d806a0e345b1826d16990e8e10c807d025e07440c486370c520ad41d183c903ee01f415a8cd318fe32ec55495e103a60ff21e4c2b50c6e0e8c0fb862907721c2437b8cbb0a9a1a541c68b3a87730ad40fb8c7e87471d1401a41898c6e18a409f82b50d3e001c31f823b07460ee41f58189000e0f221f5c629027e001c1e481af06bd0f260fb8c528783001c5fe81af17e90ee634f863f077209b454689011206073a1dcc1f717e90e8e49d8a8711f223d40e78be884770ad45de81f717910746a78807d04320ca420d81d10b0e0ad437b823b13da3c840c4423b87a6325a0e8c329083e53c415a8587166a1414659418983b214041e0412f8312001c09781d1047618cc60d863300fa0ad46a48c9f15ce086431b8573074637a449c82f48747576c3d89063057e048c5bb8e0083a304bc003823b043218cc49c807d064607441d182f50c6640cc66c43a38c6624e403e86cd218e21bc43482f50fae42f48ad8c81155a249c6378337871a2cfa116c3190626047435c950b0a7d0746319807d056a17ec31f8a93179a2fe4486890b080a073e36694c3074a08b40e781d1066e454415384cf12b90c8e31b85730c6624e415a86cd06460be41dc880d1c560bcc1d18931073e08c48e043b987723b1c15f8cd887730afc58b42f98c661b34863886f0f7a1f5c43d90bd0ffe0ee46ab880d15de25a4a9f90292b6251c417c94c3054e133c20a43b9883e4644475852f155a3a3c2f08a7a86470ad45e68bf9057e048c62d8659074a0cda11dc32908264a24097832304750ca6366891286470ad4adc86db057e0bea11dc007056a40e415f913e825f001c10c86f7047618cc32196a9025e24e476388bf05eb0bcc3b9423b86520ee481c41898432062411d827d8c6e18a415a82f509fa56ec01a827d13590bd627e8d94847718dc15a800704321b3411d832309fa56ecb378035127609f424782f4864708ec31b807d043213f437b83d306f50bbe00384fd181108ee31b800700fa0ad410c86cd047613f4add966f278600d413e848f05920bbc17ac86f10aa42f43fe84b50bca29ec59842ef977a0ddc5f4423b84320bbc1c684fd0c6e18a45b3418984760ad41c694f1031249640d783ea831353c41c684fd056a0b34a468189287d08ee15a823b05c24f0c166948d207108ee15a82cd056a280446942378ac21eea03ec21900fa08ec191823704320bd403e83230dee163446e89fe864701f410c82f504761b34191804d06b60ed47f586592cfa1024863884b2b820f22204c2e907e63e1ca154323843208ec17a814d06464f54adc4323829a56e4064c0c900390bd611d807d0432))))) (q (q (q (ReplayFast.packedGroup 6 0x33a46c480cf0752358ca20803b0cb209ac8f640c98182088409380bb02b204bc3148633056a011c2ef831d1a4a032411a84a10f8e25fc85e95db1c41049e0238127025d05660ac812e844302ec09781590c6e177c01a86330182011c2798ab91596062e31987c1062e062a0acc63313d2011c093c6370bbe13cc01a40bb825e18dc2ef80350c5218cc06082b5008e088411586db017613ccaa78bf917c6056449887c70462203a05dc047018204bc31986370c52177c01a822b0db6088415a80bb024e553c5fc8be302b2316c61a83a10f961d9443f8904824f0ad431b85df006a02ec31484f703ee1bdc34a8c5318662f840938c3c817718cc25084f32a9e2fe40ac8c5b256a1f2c32c80ba845708ec5e64221856a2a4c0fb8a9082b32fe45f18235052e39d2097c587045604bc0ac8221071a0bfc3e98b3484430ad453888932b822aa20acc26d025e08ac11682b50fa6188c0928b03194a0564adc92d104425332136c12f0602011a116c6230652047429884130a7e2a82115c12f056a011c367822d17722c6c449822a845b2a0c2ad8bc32b7221a40ac86b5060a456c1ba822184d60ce2097c587025e1f4c17d4211a07207fe36b86db1685032631986290d9e298473540c18726030431b80470bbe03240ff83890f8200d20ffc0c10c6607fc460420f8c5218cc5d341ff83fe1bdcac840c98712011c06086370bbe13c401a40c1800e083c06480c129e2011c2ef95b90db61f045e2856112750326064820f8fa60302064c0c9018107fe279804683a3161c65940c1872603042c3881e83135a2c644412fa27e40e2064d03305cd0306a7893bd0182162c5a18b8d061e2a02060d3bd0b160b9a023c5df000e1bdc06080c903120ad40e886330c6e011c6fa81ff0ae5011e04a80c1025e03240c481d1027e18cc31486370422083c04a820d14f61ecc3eb82b51a8e37bc57187b5008e0e941d1421185ae327a097c0c1025e18cc3148a2f003a04845164189818204bc319827d145d04be0e880c981820ad409786330c5218dc1e48c1a818303240608189012a08344188633041e3a941108aac841f083415a86cd1d4a1c1c3dc831305e207dc37b829d1911062604a820d10621bdc7528eb68183025410680c1019220c431b8b7903120834107883107aa1b3419187330e0e20b43dc822c841f20c43198b79041d062615a8095030e025410684fd1d4a323a064c0c107aa04bc064818905c2523a064c0c107aa0ad409786370c6602541068b790c7e0324aa78a93179a243448581cf080a0c8a064c2b5012a061c17740c1825e030404a80c9042218dc314820d04da088410686cd10de42f453d83b918e909b636694cb18fd084606080c9025e18a43198095041a08441078221803a1b3443792bf217a0c4c53d82f1053a2032108c7ab003a048437b8a7b1d6d083e36694cb199d032609786370c6603245fc8be909fa0622064c12f0c6e007410780c900265a2caa7420f825e083c3148633003a0844aa7948f03fe0072108c1211399083e09786290c66007416f8403003a553c2e98633179a523c366820f07122f8a107d4df0d49061e9e186730ba60934aaa40c18182061c107813f0c6618a41088acf159606bc5634211803a0254106821101924f741c48ab884232c440908b16841f061c0e8c8bb0129061e0608a85152e061c31980c91525061e2c38a82825f0254106834281831b5c04a820d0182007486e906d10b6171c9c389ce818355643198095041a2de436680c129962a6c5548121155903065428a9102422a4a04ac007012902ee43f9470812b030404a8187003a12b204ac095043204bc0c380bb009a188c334899682af00044d940bb800202ec04a821903a2238c59c858702ae2e8431c862d0ae65a2c5ce41d18d9a07445c98b39298a2e920e8c6cd15f22a9c4ab8b0a830f025410c89ca82af19d43e48156825f030497d811d206602ec0978187009a188a0c3d2fb023a025410c8623030e4bec08e85192a5a391c17182f10539061e43c928920660864366822106c21624b22966f09fa1be41bd80b30cb24e92097c219012a3134a78804d025d011e4b586750f92011a097c6cd178e1b6c0c396a918920afc31c8c4d025e301a0c3c2cd030e3132097c3a50bd2048a08fc14d2b71030604a82192812030402684108183086404a840a817701f410c8095141d0286000839c812b001c04a80a1025e01343e989c28143001c0508095025e013419480bb023e304c2ae8c14814304bc04a80a113860134060811f8c46049451540c195ca02ec70e40a1812a04bc050804d065202ec0608623024a37b42d982bf1bc903063668c1f218e216c37282bf183102ee544836b15bd028616e812e812b001c097804d0652104c94480a1025e02541c6804d130e188a050c095025e0134194841f071a2c8204ac0a1012a083c09740a1812a04bc026883103a21c2408f86cd0c460ca420f85e306760a6cadc88690b661acc41d899b014202ec9bd80c10c2e28c2060c6f71329028635986ef0d9a16e405080c1092629dc83c41d1825e0be404ac11f025e013403e8219139e02540e88211009a1bdc3668e1d2b721c1c209841b0d661b643c283d3263e0a8c819839704da271a151cbdb17c209b639d907884231c243668e1d2b72107c19d86b30db22f64545838b26f6) (ReplayFast.packedGroup 6 0x6fc0e48fd31efe039408340f98d3e18fc09f901301fa036c07c829f2036180426696a0851b02cc2458ebf04ca03f441b901300b24054122901f1e5108f6b5185648167099407e883700b253e411e8507133e135c05990190e0a187c300801d14c909961ef828d2026134c944843300b214d421f90ab00020f3c3ae8264851b4a2425f84b91e52097e80a875d04bd0a168ff8fba84bf3afc122c47904770fec26286ff006d088644e8266842b04fc80c42119d7e121c041413d800e04f2104c5491efd078e75f901303ab11ec80c418b8906406207ec0fd198106261c1900882e3083411341398dc21b7466d413788e257dc3f688090acd04ce024901f09e2246a087c57b2c19034e3a9904a818f135406940898db21824372407f811249aa036c5cd252a5acc116835d0b9a5acc00183890dea1a4403687710a460b04b5981d506ba000c03694450ee101b618d8f84806315ac2ba400380fe0f8c11d807f07620ed41ad8389072a04e408780310b9a08b41088393000608849b1818a80630e4c11d86f500fe0ecc1d8803101b601b42e98245031101b61ad807f073e0ed41d883b30476001c1ca8139021e00c406d8705027a01b4a37813680db085411c4031821e0d6c1ca823b00fe0ecc1d883b50712031c37a8705000e245c40880f70062025412f824500d900c685a8031242a59dc1e740318036007c0b8957500620aa43a6410f872608ec1c4807f07660ec4281813280ff078c1ad86f50476082403f81dd021e520c4b985550482136406d410f86b60e541c492a32aea01fc0ee823b04125b0c0f183ef133e0904abf908527ca101c0879546826f00147b2407f86b60e4c11d807f04125b0c0f183f305b204dc0a8899e826f0d6c1c49483126e1e7409b423b800e00a41ad83932d6600641178705072a04e49dd809511d9082637a83930712082436486c7058108261ad839300fe5b0c37a8389069e0914120823b041109f6106825b8d9a1c1c25b95b8849f0d6c11542038db2080a100c007073907f62b68b4080d34cd493b92d300b61004268877f0b9a024c494809309a24cd42e692d324ee1dfc200805b0402093c034927725a6016c2e681fc849f096c12741fd84fa0c240fe427d843614a20fec1fd0cdd01a699a9277040201a42688e970efd0806100933524ee4b4c034821b090a1b04268877f13161604088855684034cd4969821b266a173493b84d10efe23fc28d80690c1a3c9a0f6c6cb213a045c4c540698b9a024c1008069121e223a034c4d124ee1dfc2e6827d11fe4c44142840101264b4c03486d503da4264100851f0826162408e820d0d560c9c1468659051e0c643d890630e1a380c2b08df0851f30742b08c14851b0474106848f0d560c9c32c828d063212d43fc90630e1a31742b08c44851b53943db428584fa4b4c08e820d064e00041308b1c84fb08042e68093121e0ef2100c4d124ee16bc3bf41ed83da477433a84db24ee1aac3bf85b10a3d07b6a2284a910c2137439240978bbe1bdc17a813f003a013431b95bb0de24dcc1008097001207b204bc28d0a36025a136c1fb050a0a3c48495c481b3491406c936284c31b4c957423d818a49a2036c005047601b481e423b89ae1a6a05ec4570179005e00b80bc80fb13cc03e4215a8123ad418b8231042908d680984cb202d08ce02683cc84630c5c75a865f0661062e2e6818b042508861c496c30b9a1a4427382210c7612e4867422da4ee4b4c348842b0ee1074e61885cd03a630c496986912b56262c93b422b8a960ba41da834127e5088624f80330ee211041094211848a172c379885f12b2596c3fd8770841f1734a2041d38606073e2f885f300b61aba0c5d4d713bd03062178441122901fe09084fd071201fc17480c103c60fcc09982410b7e5602018c69b0412129c01885d913bd04ce06d80f909a2082204bc097026610ec29e41898562547209cc00703164bec43c81890271062e1ca83e90699062618381090311008e02980228313091462a418580ae08ba0acc303047904be1588650824f0f1c23140c183ba580204bc7bf1291002601d839b001213cc01d85df0182084401d838f001213dc05d82b50bbe13cc0098233012e41f476640c18c6e0e3c01a400980760e6c00380c10b7202ec01d817b0dee0d9c093838f20664a2497d8295079600243ae8055222e3cbc7c98ed903360f847f44127818213c4aab40c18bbe049c31b85730c660302093c03b0736049c2ef87c10f85049e10882b50dee56e436d8189063d033e1308a3e81930e6c01d40c18f82230205dc3950075011e2c889f88077001c01d838d056a04bc02386370bbe15cc05d968b041d02ee097804700760ad431f80bb01820e343198bb50c5218cc53e88e711d2073a060c12f008e18cc19b803a817704bc023803b0c6603041c68b56808f04bc31b80470bbe02ec2798012817700ec15a8047017619cc0d984f703ee030415a80470ba6510409786290c6e18cc31f955504622d3459886db0192033c5b782f3074a06140e98b62819f2b7456894a115a503265438c1111ea23e40e740bb808e13cc097803b0c5218dc1c68b66807704bc31b85df006a0ad4093803b2d16124201dc1270176056436d812f0c6e177c01a80c10c660ad431f8047044203242e9803b031618a43198d2d125a24bc0e7403b8d9e)) (q (ReplayFast.packedGroup 6 0x42c3c59011229657dc809848902c1017e0218f5701fa058425c90110a62101c26c90ab263a067c74b82e50346143408881c10322017c50641db9d7e037c03941a380864bec27b8662833f15a40218f570a9215ec7bf8fbb035a1d520b0c40709b242ac98e94a7211a1424283873f0ba6263caba859d0d960e140c8855081f303e47e984bb033a00047e440f9880e136407280e11d7e3ca42449081279a5a7c855937280e740542c480431eae3afc01c80fd09a201cc0b085070a1611bc03a87410fce44cc3f995f91efe067c7f38837202608d480c80f908b2068c0e386010eb6403c32582aa833f134407e850b00863d5c80885312bee404ca53908d2622067c7e985bb1465067e31f869f012603f48e9829f0cf2406c267866d0e1608848074161896212ec25c8f29202211fc9cd407380863d5c75f807309e212e429f901108fe14c450d40738b72010c7ab8ebf007201cc3a087472266205c40495f91efe05849a2901082c316e475f804320fa3f9c988816109fa23fc2e6844482c341f42b485890126010c7ab803901fa058480c8485202608d42d38595203606dc8f3900e821f1004742908c80f3010c7ab803f006e01e4258810f013302647dd419b81fa12f400093888333077c11241958c0240620c9c19308de100426c90ab263a010c25c94a70e7e174c0f6945104c5064e0c984b91ef1064e23780fd20fa12e42bd95752b1102663a1874f00863d5c0c08098831b3dfc069c0431eae0fc485280d282830fc47bf413d80860b2c7ab410980863d5c0be81030212487475f810b202104ee07e899f09a2010c7ab877b237e04ec8068757057217d209dc0431eae040c0d2877b02be15a407e899f026e406c07481d720fa40440218f57020602cc90e85bb0ec6405c3f3854920261334a07413785760b1c8068077201d042e200804f09163a2a084c0431eae02cc07290ed04ee405c808854920fa404c2b484790b0902ce0d280431eae040c7bf80b31d7e039443a82770ef640440af856920f902ce0218f7f1eae040c3ae9011243a02c691a876280ef03a48e34069abee53bc90e405981fa024441f901700863d5c00584d71fa6200c07481ab1f7605f42b581d72c6a226a028c04f0535012e23e9018807b00f479a404380ee4a24021806920264b04794825f00d2404c3ae8ebf08f21d7475f840109723f9c049804325823ca402c80370e821d1c8998809009614ac22692d300a2087c0a0404b809616e42b1406980b203f410880b11e5201a4258829280d301a4021828f0a6a421c37880590fde08541ee40b180864b02034c04300d24b04794406982123dfc0858fbb00d211bc24388c71d7d01a60848f7f02163eec0d680ff009616e40a4876f214a1e2c3a3881d1fa645540348ebe80ef04f4021c043033e3ca2021c29503363f4c0218ebf009616e440e878b22be01a60c580368087010c02bc75d2021010e02585b90086037c07180e11d7e40347e981db0b7e455412c901709d6122480c8ffb202604fc2f2813705aa013402e89b28087104c0bd80571efe065402180691d7d010e7dd8043009616e423f8079051200dc25890150e8e13443c6881d1fa616fc8f186f52cee55d4846854e80d34a2415840578096010c0bd80690fda1d4c02b809b202612c42599015211a15a40ca8fbb035a01da034c17b009616e4852878d23fe12bc7dd818d1fa5015e1fb8471008616e4afb8453202e02e42df911b1fa5012e059821d08de01a4808804b055205ec02b84b109763ca402180791d7e0ac47bf80b101361d443b782968163087423782a902f6015c258804b09763ca40349011008601e475f8489202602cc1588f7f01620384a078fd30fda0634852828480f300dc06f927e80af0aa402b819b1fa5015e03490110166087402582a909a2015c03c8f2901c2010c0bd848d05623dfcb3b85570aaa1bb47658fbb23fe49bc3b640799e5205ec2378489211a3afc2b4803705161d0480b877712fa3eec0d2964b0411015e0cf82a880a3042408582a2809701a4808821d08de02cc80a804b02120ac475f901900f204ec028805703263ca203cc069202202cc02582b11d7e00f480a821d08de05ec03c8f29006e037c259927e80f3012c08480b3000e53ea025d01500d2404410e846f203201e4028804b00ae3ca475f81939ff6179421140799efe40540349011043a11bc03c8489202657c43f487ed0e9e42948ff8fbb033205ec0c681931fa63ca402180e11ddd066610e846f0912404caf887ed214a47fc7dd80b306e101e67bf901500d2404410e846f01663afc01e819900f21d0489991ff06e23eea03cc0791d7d06660349011007a0874237817b05123ca40cc81931fa63eec91b8f3480d3087423780b300b2122c2428ebf202607bc7bf8069202a08ecaf88f290fda4b048528193050901a675f9013053a406407e8fe708021344226850b00d222bc07c41ef81660164084942703dd00463f3913308a600440a442b18212012ca1442a9816604f2151c2851efd0876059821c853b12fc25c8f29048b091480a429b81fa020a14bd1ff052b06547dd428f800e52ea146c03b02ad099613293ab14b909963148626820f57c480940b3a512099407e8535106e02cc237848b08524064146907d1fce134428580f9020e3c9c0e09088820f068c75f810f1f76) (q (ReplayFast.packedGroup 6 0x1548084053801e406c019900f202e006c80a80431eae03f4039806300a60a94155900d099209640e28ffb1f76040c0be875d203240442f283f9243a10943f2876880c7405c033901300c60822039d01709c6010c7ab80e101d23ca480686a9203209643ae81331ff617e49d1901126fe179403d85311469014e80b800f2036138c019900f0352006c80a808b00863d5c07e87590ebe1d3c3d780511e520234029817d1f76071406d82bb0f524032029c1a90036405404587590e9e20943c380511e5245343f1911f00ee16e4806848109164064029901080a3010c8258f56801f00cc80781a90036405404580431eae0acc007901100e63ca401f80e100a2013c03cc06100f101460218f5700e63ca40708033201e0acc0d490170036405404580511d7e018423c914d202621d4104405188de003c028901080f3213479a4073801e4044037c05507364b02007c033201e0acc0d4801b202a022c0218f57082614c401e8ebf001e019c809804b0a7e12244a2405f89663bb2007c04b003640540458033201e06a4159803d1d7e010c7ab85310826003c07080e91e52403480c80530fbe1f9c2399013091209647fd85f90a7e3c4a029c01b202a0fe40218f570a62011421284210bca12c40f48ffa801f006c80a808b03520acc01e8ebf07f2010c7ab8531008a45343ac92c30ece1f8c89c8787084212c42598f2900923ccc0bd8077243a4034007937108ee402201ec06108fe0394426803c8067405c00d901500863d5c07e81cb09aa228480480332022011429883f900a63afc030847f01ca00f43a0874322be1f743f0842109663ca4046883f203601fc43381a5034e15a47dd8f7f02f204441dd927c80a7010c7ab8033202214c480b801b202a03f4029901b1ede20fc794808f09663bb40818fba80a7010c7ab80332022011480b81cb01fa13544509009039a006c80a82ad00a620bc047808d1f7606847bb8f29110212cc28a4053a01a4024156801b202a190432c80431eae4044298901908fa1a840299013091214fc3298da680a711cc2ff866a806700cc027c75d1d7d00ce0c580e500863d5c01c90171e6a1d0c3a7803325723ca2019c743221a1d048b3915f01ca010c7ab803900c2072c07e84d5114240241cf801b202a0234960883f018e20bc0bd901b26260a7c806847700fe09d4998800f034a04a200dc043009e3ca4029804900be006c80884bd090e043a00dc06f02f6017c20384d900363eec01990170362010c7ab8103009e3ca490e87630eee057c2b484bb094d01be0278f2900a6012407e806e80bf013c7948053009203f402f806f8976029a02fc033202e404c0218f5700363eec081804f1e5205ec034819b2021014e0199017009e3ca42478ebf00e6039c072900d1fa612ec07c81e9202611e40ce80431eae4b0404a90110a6208f4afb40338066013c25d8f288067136c0218f5700363eec081804f1e5203f4019901100a602ac05480eb02f6007c75f921d04ee129c3b180ad0ad248ea029c0431eae00cc808804509b6006c7dd8103010e013c79480fd00be007c0248053094e218475f8ffb0ad218fc030847f0b0a3f4c05b829f04f240240fa82730f46457c397807507ee03e4809405f809e3ca407e93808067013c0cd8f288037013c794848f0976017c80b801b02f63ccc7e48ebf00e6039c14c900c803701bc2be804f1e52017c80b84bb0036058c0dc8f3325823f4c75f828b2021006e07e804f1e5212ec4cf8033014e3f2400d8e88806701bc0278f2900be405c25d84d10126123c0c7955f1fa606ac03c84a900663afc0728072806718fc14f804901d600cc13c81f104f64024139955d026d01e62dd80431eae0fd420084072022404c2988471065901be0278f2900be405c25d84d100863d5caf58e63211a129c0c7901120260fd47e9853108e20b4a02fc57b032e57aa027c0431eae00fc0278fd301c2060c0b0901709a2017c7dd857b20fa4044298806f1efe04040958eed0b7212c476586ed19c501be2bd85332bdd017e0278fd302c2405c0218f570306040c0d280b30392017c3b3921d021240443c4907d0ef201ba02fc78b0275013e0278ebf00be404c23c80370132013c75f805f202611e401b874710121d0c3f087410fce123c0ed901700863d5c2bd907d202214c41fb940f1f9e159421284cd0c52022202fc48f009e076c80b80fd1d7e017c7dd863d037e024c2df8ecb03e6051433e405f880e037c0218f57030209dc03c81932021013e0218f5701fa013c2038085202214c4244908100be03cc7bf80b91f7602c47d840b99bfe174c04981b9127a02e409782812ad502e620384d921564c74049802d0036046408b855312da18f2042c0430215013e809808500863d5c07e8083009e40449828f1a810b404c0218f5708de042c80890190a6202147bf80b9202e57dc3f487ed221a20247d885651f760134ae140b98cfa1c1429f8a3d009a007405d92771469021680983f700863d5c2988067039a00fc04280fd1cfa04040c89017037e067ca078fcf017218041d6812d246213243b6877505ee40243f0880b03ea109422a8564833f14c43f6880921aa158a0c8d5f9214e57da079c1bb00863d5c07e80830a8a013c29d90110a6203cc4d74161891e076c0218f57007e03f407081ab030616ec92781d70962) (ReplayFast.packedGroup 6 0xf401086a925e5008601e80212d660104aba816d094627d2020c4ef2b6d00f601085cd2c0600f428195b70b9a5accaba816d070205da01ed3c3007a008400390990b9a195414085f10eba0e241b38838807b00842e696b3060653cc380804103a500862e685f10b9a17cc27e85cd008a16740108521007901162e6836f252a09b2021c3bb246500fe0fd924c807b15fc2f884b9262d00e60ad8218806f0bf493b403382a6044c08d40318d1e274a012c02521d6009444880330cf627344e986d9006100ce2a581270af100c601289d3009a56e2012c025241a274a012c009056a272c33a820f0aee41f493b401f8ba600940c385f3139600ec04b89c50abe07dc4e0401b938a272484c911c802b00045c04011800223b2007c1452401003600a8ebf009e005475f9019001a3dfc0378f290906010c7ab8101203204fc00a8ebf006e1d0489981492d2606d48079017105e099a006c011210e134c80c813f07fe010c7ab80151d7e00e40078fd30036405404580fd0376152424191d3202e47ac14f84c7003e403c0db800d00ca40340739196801b403c80b80112156406caaa87270e16174c00682b51bc5007e00884d3203204fc00a800f04423f4a00ac75d002a010c7ab90110a62004424490190e0a11f4003853f1b560074026927700763e5200ac0430a7e3d5c80885310022122400d901501fa020c9d1801f1e524a2c25987031456028c4b14011801e3f4c00d901500863d5c80984c5002200540bd80310eba404429f8531281e1fa480c91eb221a28f490e804d01fe3d42018d0131d7e07540218f570072006c80a91c320250056008800f1fa600542df90170062003c7e981bb003640540218f5701fa0794ae192fb25363eec1c8856b06c500c60078fd3002a16fc07e8011037607949f9804307224c8c7ab945f25f6560437a88a31d6a08e41cf83b108d608cc3108230802b003c7e98011037603f40f34011802a00440218f571efe006c80a9013001e3f4c01895f100661db43f5874f092a15a401e90170ad63eec022817b031e3ca401f809e808b003c7e981b908de42a40b9403da026006c80a83fb098a3dfc008803108b600cc3b687eb092e18fc24a85690e9e1de42fd8015001e3f4c07e81bf008a1324804804b007a014480780491f760e243c04049801e3f4c0218f5706da4cec79480490726302a028c4e30e3a56d2025c00f1fa606fc07e84c92012010c7ab810102f601447dd92630096403c0f08fbe80a305ec0078fd300863d5c047818f126a3ca4806803f01c6026a025c00f1fa606fc07e84c92012010c7ab8101209e498c1b4900f058e4812022d013003640541fd84c51efe0044018819508b500f600781eb1fa500ce00d901520263dfc008803107f6131422d80431eae040407e82cf23fe5a4c80b8fbb201e023c41f81948063010c7ab8101003640541fd84c501fa1fa43f687eb214a125cb5282cf23fe5a4c31f832b202e3eec807808f107e4c4c0fc917507061c6c0e140159efe404c00d901500863d5c75f803903c600c4af8401180863d5c7bf801b202a404c26284b1002a40442598f2900223afc9ed804524ae00c63f687f1214a1d2c46483ac8023010c7ab810100364054262800f1fa6012479980ed02f63eec0d68471243a00443b140158962404c0078fd301fa01bc79480151d7e122c2ab85bf2b11005600d8244801f00cc80880431eae14c400a853f0096003c2dd8589039a17046d040158036405404580332022003c26381ab002a00f475f80431eae14c41fc846f09120b4c8094015815e00cc00a8ebf00623afc027d01100863d5c298847f0a7e286a018c0431eae00cc8088045001e11bc03a8747101216ec9a1401580364054019901107f2003c0218f57002a11bc244862f202500560288f7f001e162400d80431eae00540818fbb0382013c9528178802b01447bf8053201a09647fd80b5015e00cc808800f0356006c80a80431eae03f4018900905560ab40fa900f203600548f384810f1a023c04685b91e22075a018c0511efe014c806829f0066404400780431eae0244018901b0566403c0e3884f202601a40218f5702f6060cb568f288063006c80a800f098e010c7ab8065090207042dc8fbb02fa00c2029c0fd054a0a84153900f2012406c04891e680a302d414f801b202a00cc80883f900863d5c022800f098e06ac045810107e248c43b687eb00a23afc0698f2900aa014c8064055809207c400d901504b23fec0fa900905224dc414384b10c7e125a029c00f0036405415282a1054e403c804901b0b760162028d0a50e8e04f2027c08f01fa0a7c06d84d720360acc1568189201d00ce019875d03163afa019c0331f76023c02881c1009e006c80a800f00863d5c07e80610072039403a87410fce059414f80db09a6041a028c0331f7606347948197258100ce007801b202a010c7ab856b0b0a013a007c01b202a010c7ab9017001e1314809803300a23afc01c8f350e8244cc2a4814080a3405c00d9015001e131480984890eba40442a480431eae14c400d90151efe04049d1805f1e5100ce0c58ebf0eba012c808400f801e062c75f80570096003e007901b0066403c0d490170036405404580431eae03f40298ebf0072039479a80790e860a94155874f201a132402881c51e523eec148817d04ee)))) (q (q (ReplayFast.packedGroup 6 0x48c32c90f7074a103a024c61b0092546c7154049883e0ca431989e6808b01ac02a8041119a22c405d80791976011404386cd1e821c1c43486830e7a418c024407987ae0e942a6855d00f101ae000928911ba104c73d89b480ab02ec02a8001251223742098e7b16a5015602080bb00aa16ac6b8405581760154035879f1aad01ae05d8055056a07dc1218d5280ab01541c7803a80ab014405d8041083e39ec15a855d18f635a44fc825503ee11946b686330f4a51540ba4051801200044d6404f8c660222020c0c9056a5a2c020800709c22c9c027855d1709013ea978b3a808300245b98b951cf6104c20f8040807f0ec4301402f87260ed4016822a802318d402f400d801a1bbc44287d5002206bc4fa803f0d56578402785f10bf200bc363814f00a20d42027c011110a1f544fa86ab0cb2578461890eb00aa00040278303077e52ac0e787290b1216b42e185ef02aa08640478b7c809f00440d7804f00d5023e5d788a9172101ae035800d002206bc02a92fd0fed01ae44280110faa27d4af08055266a57ec03580f1000203ec1278007029e0d4c10095e328390146028837e80ab00442a5876a80230044b69800d02dd00b609f8091011e052c46a4011817e2214283800d800e426401696bb001a13cc02a85cb042d0036a4f80112892003202ac02d21325aec0038011001b04fc10c820d001900b602a802d0bf1015602a802d251102060268623003501560169099000e0834955805505a22cb202ad34d00aa0e3c02c8239255d0166026825a80ab0154023d3dd008d01569ee8a02805b027421e842b010201542e889290059015621e842b122a1bbc453814f0a4a0d5c2a982410b6900b6016805502fe1bbc21e842b122a1744365808100b222cc91f85430ef901560168055087a10ac48a80810136016404f80d5070d027e377827f0f05027602a80810136016437780c50f05015621e842b122a11942e58055074d026e2808332810310f42158915077e0204abe86af116605fc02c910081030f141da839f000e426421c934d087a10d437786c512e217342f7814f0432154c2c485ad0b6a020486388550fae205419e82c907b235646b28d830a26352a04cc0c3018a02fc1de409381761632046c525055d022e00e825a8113001c4e84087800e010a042c8bf26a2388a041c26514c6295c3198a6480b7016c1e7407f912e0ad203dcb3901762d0203cc007184d01de36894ca80eb001c1b3407381b200e2037c001134d01ae442837280d3013437d406790de019685e885d14f605c437d40638d9a12c44378219217a52d2030c2f310a2161c43785e11079017e00089aa80b35acc11640578bb6056202ac5d7048d014ea2880bc809f10e419f404ba79e04d2024c0e905e651c48148ea52172133c0d5943c808b32ec72583a51ad1010e0008b2280834a2400a403f88da0c54977403d883618dc1944031800e0282012c395071231aa010c6390c62298a00fd2f70431006e00f801b1346088c94a82190d7e1bf44e9401ba13212c44e9801b1396008401e401f9396006c84c89d280371bdc01889a30dee0e4c02489d50036007c4e88041138628e401f89cc803f006c024896b13a9006e00d89d1003e009200dc04913aa1bdc1c980450082010c4e1801b0f8251d2012c04913aa009437191892b7101263cf89d129e2007e314801e808b272402186f70061010e319950710b61b9486e83e7139900fe37b803e8083274c02089cd1cf6104c20f9289138901064e98041138a15744e482bf0061010602089c713a618cc4658328808340cc4e489d30c66010432c8685139e171c03540418dd61b3c4df8721073e43344c4839b134500fe367886b0dca274a018c9d30062275401f89cd008219ec4e88659003a0452020d19f003a273c36689c90e6e216c37d86b30ac20b444e0879b0f824dec2c489c320f2271a01fc9d30db2225200fc01f139900f6052823e8043270c3e084f105a1002e005929b288a0082017c5f90be2173c3b8402189ee0084a57402b96060c62006d5c10091002e005800d0b81009eae385f2801b13f461880070016008484c85a50b42168c068809d249a00343558503004e036c41f867f005600bc0b980431e9e0282015d0990b4600ac00686ab0a0616842d2802701b619fc5328139004213dc068809d058a196400385892a8e0d9cac98389041a2cb401e803f1a2234146388d2b092629eca058fa4807f45dc3d8906303fa1c5201ece3d1a5e1ce4129402b80420ad2013c4f72132168c0688021001a1aac0038019004e00ac01e93e72d8a111a006cc31004213dc84c85a301a2027492685a10b4a002c16482db13ea03bc1aa808f11da1b3410c82b504ae096412690c70656408c7e18fed1dba3cc400687d729e21e5c1ec918a801716fc01f8041008a002a024c90727ba24aa022c3e5073e42640e6800111da1a0c46b4041807e0f940de86ab05723b6c1c78a0c807f011401084fd09de25bc0209361007e07741f786ab00924ef44a183aa80934fcc847888d0d3900fe0208223007e13f410090992506034201fc04112de13bc84c8021071e0e341a4803f0f2648cc50c404589de13f44b790990082008419083ed06ce52a4618809d01a249341ce83490f2648ca020d4510bf217cc36286bf0b7e421c2a7403d8196033434e402189ee) (q (ReplayFast.packedGroup 6 0xc60ab805f0c6e0bd2008c011000226a2017c00514bd004601780bb0dee017c04389e3023a25dc318801d0022048452b402f8722006a007c6d3001d00b603580348027173401c932100e649dc10d8198801f003c009402980d600ea013c7b10f66418c3eb832f0e1d00565d286331769004e863870710f60102007c6cf0e0e1ee4863887b0f7a1b742e28e8f28e24ee41d295b121960ddc08286670cca01e2002c02f005a0014009800f0dda001c0358029004e00ec02180151972390c57c8e3f024a18b44bb40278dee009c2ae8084804f009c01d814d0955009e01d82c2800b009c01680050061009e47e85cd0dda5acc01b9245004e51144b040378b9a1bb4b5980270be225841be91a680271bb400985cb005e1a148c7820b25e63e6c2038037050609a401fc22900e100de017840d2782004e0078037004a004a01bd68b005f01ac15a402d871e003c0358049005a00bc03582b50ab601ac017839b056a5acc2e68219026212943b885ad2abd00be1cd8036805b1bdc01682b514b65a2c01786f71caa0214316855d1c8500de37b800f005a01ac15a8049006e01ac15a96b30b9a001c01f86ed24ee4b4c206962f26c6579c06e868b2642481c0468770807f01ac15a86ed0d1a00fc10395e6807f01ac15a839b0dee003c0168049006f00bc20680850aba2e4a017c0490a2100b6035830a805319d47908080804b157c7bd4023804604fc2c5402380d641ec15a82bf0df6247c2c5400f80d6003c1c780050579003e035800f056a4eec2c5400f800e0004007806b056a008c01295b9057e0c12012c007001627443168037164d008e01d8019800e2c92007c095041a01640038001012a0ad42c5802900325acc1174005800200b49de800509ce13e2002c005005a4ef40178395004a00fc00784d70a1a10d40118052807f001401680a509ea3df2017c4fb078500b601693bd0b1500b60358005007e00b410c85cb003a001c106825b005d00b63768005000e086410d8389045200b49de87d10d960c34ab692fa807f009400282190712050c37680070b9a04c406e806d06f100b61c4800504320834016403390d601a2017c20300e900b6003804705a100161ca806b005a001401780991e420f0a017c02d000a5a2c05d814d0dee020cadc402d803a00b401780bb023d00be016802f0cba3fac32286ef076a1e0c019835b007d00be1c4802f00660014049800100fa001c37680888067001427e96c3005a035c00288df00661182016c005005a0ed402885a308ca155c9d385a880a300b41da80bb000e1bac00e8005000214443e0851900b60252016c3930dd61c8432c90db003a17f405d8115174100161c98051000a4ef428183c2800b1b3437b802d017601ec002814d22f1014601680bb291500b61da93f32d8600b404780511e9d023eb6184811fd500b61da96bb06b600b203dc5fd011e1a1400e83930dee161c03d408fa33e17f405d8091075e004c000840d011d024600986eb0bfa02ec3908685011f007411b40898a32016a043d2fb0b35008e011825c809752c402540818d560d94390407580ea010c2b0835f112e302203ac6cd003a21bc42e8069060a1bea020d4712052133c1d282f30fb61ee439e83d907b629ec85c80e903560102022c001169d003600580a5110a587400680bf0a0d003602286ed035e002c00681d92132020417580f700ea20e2040c885066616d406d81c71f05011602284390016001c00693bd010206bc1e1831505da03dc61888c5129a17bc1384045a7ce002c00693bd07864c142fc80f7008a0eaa040c3b70fb101c607a821880d741ec034c069000e146429c811d010101a6000806b009a437403486d900e2299c026825b041a01a435a8e4700d61ac486e945114be09bc2988b8c80e301ac02690dd000e2cba035c06b009a01a4b048921028e467a035c08700e2013486e806b0496013417a406b80e201ac005804d04a1021e27e806a80e301ac005804d00d21ac427e9033002613dc2cd820504dd01ae038806b0f9a01a436c8001136901c6038806b810e000402680690db243745cd856116de2eac28c879b08ca44840358151077a03349d685b6810f013486e80ce80e301a436c854b001a1f540388089002a157c009808712ea0ef2044c7d5001a152c02680690db243742ae8561056e021c4b383bc810f19ec86d93fd08ca4a4c1a283470e3101c6006800700d21b5428c800100b6021c2b080130f8202541c7853900de01c400d40878002003403486d911c2021c0d78e3e810f001c5ca90db012e0efc1ce405ba13a016c0c2853a80830104a1e407980821052035c249117900be1ad802e80c3001c00d4055800226e2028c69710850116192811d041a098400d40418002222a01ac00100a2010401a8b3716c61b6c31b86fb10b620a49f786b7000e011201ac049008200d42b08b30806b00ec05d85df006a15840098573169a2dbc04b83a516ce18a43d240358b1200ec2ef80550ac200d40b48b6e80ab177c2b0801280a30104004800116ba15845b940498012012400a80412a2e0ad42ef8e7b0abe2d8c2b98dbf036600d2024c55d0ac2010415a85df0ae600d45af84e103663692022c6db0d9a01840214041856a0104028806b09c201140fb804929e20104028805500d60ad4270804503ee012436b86cd0c66) (ReplayFast.packedGroup 4 0x2e3400780450712018400d868f001e01141ca80070006017410687ab0021003e347801b001e006c2e6803f2d662cd400b820d0432084c06086af0036013403088b300ae09aca338b46802f01a442d87b30036173401f96b300c245dc18982f10d5e005c037400f8b9a00fc03086d700160cac03283a50f8e21f4a3890290cb21624af392f304d6417c02e820d04364e34007816b1a16012c83e401b80360e3c035801f000a0024366802112f2008c36b86e9141d008e004802e80430e5400d401f8012163200dc0610012001400394090696538c02689e2802f0a0c4594015873618e402f838f0025004653d91770055003e36b8a7b004e4e32004c00900d60322004c00900d602ea004c6cd0066005c00485df0022006c3198015001e2cfa00dc01703fe56e200bc0230059002639b85df10b601a400484fd00690046014806b009e0e64173400f801e2d5a006c011000e006c13e805f00120ad4b59800d0042248c3ca8847021a4bea008c009056a173400f82270d9a4c6402f855f000a0742006c05f0012002c0128009001a4f041118016801b0024006800b000e0024366805f0ac20d6400d89e10dae019a004c0070062055c02f801100760e6c004855f16690026004803d0c6e1b6c37d886310b2418c0028b71083a39ec58f804116fd))) (q (ReplayFast.packedGroup 3 0x184468805c8007001402680030669001603580110035000e00394f10036000c0308005001e013400589e8801f089c1068076800b006c007800300c218e402f8615000a089c106804d135a018c95f8a70800b006c00785cd007e30c431c805f11e2002c00281670029003e34780078036001c035800e8023018413e805c800f006c001855f00be49dc002800b00a60834618842b2d66173401f800700c209a45338a6d0c5a096a003c0030036002c030800500d601741068007002231cc9c6855f003a18b402f8d2902ba004a008c01b00d601741068f4900c1003e02e820d01160182003c01b001600145da4003800a) (q (ReplayFast.packedGroup 1 0x63668033051a000c000806b001900060008005000e002400c400780060014004838f0d9a21bc03590bd10e2525a002d61d0007000400d80030656) (ReplayFast.packedGroup 0 0x84c8055000201ac001807f0019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35682 : (runProg 6 (evenMask 217) (s35682,get4 s35682 0) p35682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h104 h107 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s35682 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7504,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z4823 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5353,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z5751,Z2620,Z2620⟩⟩,⟨⟨(R u84 Z186 84),Z3898,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1064,(R Z4936 u22 22),Z1064,Z1064⟩,⟨Z1834,Z5440,Z1834,Z1834⟩,⟨Z2859,Z6597,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),Z4285,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5040,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2075 104),Z5536,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6892,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z657,Z4710,Z657,Z657⟩,⟨(R u94 Z1481 94),(R Z5270 u22 22),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5646,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3452,Z7220,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,Z7617,(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R (R Z4843 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1734,Z5374,Z1734,Z1734⟩,⟨(R Z2663 u116 116),Z5780,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z289,(R (R Z4010 u12 12) u76 76),Z289,Z289⟩,⟨(R u7 Z1132 7),Z4956,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1905,Z5462,Z1905,Z1905⟩,⟨Z2885,Z6765,Z2885,Z2885⟩⟩,⟨⟨Z450,Z4360,Z450,Z450⟩,⟨(R u94 Z1325 94),(R Z5198 u22 22),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5575,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6937,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4750 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1554,(R Z5300 u22 22),Z1554,Z1554⟩,⟨(R u107 Z2432 107),Z5665,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,Z7275,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,Z7775,(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R (R Z4876 u12 12) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1757,Z5400,Z1757,Z1757⟩,⟨Z2735,Z5839,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4046 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z4981,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5492,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z491,Z4464,Z491,Z491⟩,⟨Z1375,(R Z5220 u22 22),Z1375,Z1375⟩,⟨(R u107 Z2226 107),Z5596,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,Z7061,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4787 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,Z5317,Z1594,Z1594⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5689,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3579,(R Z7353 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4894 u12 12) u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 Z1796 107),Z5419,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2836,Z5862,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),(R Z4228 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),Z5005,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2022 71),Z5513,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z6854 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,Z4544,Z625,Z625⟩,⟨(R u84 Z1431 84),(R Z5250 u22 22),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2259 44),Z5628,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3390,(R Z7129 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z800,(R (R Z4806 u12 12) u76 76),Z800,Z800⟩,⟨(R u94 Z1633 94),Z5335,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2564,Z5706,Z2564,Z2564⟩,⟨Z3633,(R Z7434 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R Z7568 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z4828 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z5767,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z3982 u12 12) u22 22) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,Z4941,Z1073,Z1073⟩,⟨(R u104 Z1851 104),Z5444,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2864,Z6716,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z415 65),Z4300,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5045,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2079 104),Z5546,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3211,Z6898,Z3211,Z3211⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4735 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5274 u22 22),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2401,Z5651,Z2401,Z2401⟩,⟨Z3470,Z7231,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7671 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R (R Z4848 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1740,Z5378,Z1740,Z1740⟩,⟨Z2668,Z5786,Z2668,Z2668⟩⟩,⟨⟨Z296,(R (R Z4024 u12 12) u76 76),Z296,Z296⟩,⟨(R u7 Z1141 7),Z4961,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1920,Z5467,Z1920,Z1920⟩,⟨(R u104 Z2914 104),Z6781,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z461 u12 12),Z4396,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1338 u122 122),(R Z5204 u22 22),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),Z5580,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4771 u12 12) u22 22) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R Z5305 u22 22),Z1566,Z1566⟩,⟨Z2437,Z5669,Z2437,Z2437⟩,⟨Z3546,Z7295,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R Z7796 u116 116),(R u65 Z62 65)⟩,⟨Z961,(R (R Z4882 u12 12) u76 76),Z961,Z961⟩,⟨Z1761,Z5405,Z1761,Z1761⟩,⟨Z2758,Z5844,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z324 71),Z4063,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z4987,Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z5496,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6821,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4476,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1385,(R Z5232 u22 22),Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z5605,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3357,Z7070,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4792 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,Z5322,Z1600,Z1600⟩,⟨(R u57 Z2518 57),Z5693,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,Z7377,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4898 u12 12) u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z1805 107),Z5424,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2847,Z5866,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z342 7),(R Z4243 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),Z5014,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2059 104),Z5518,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z3048 121),(R Z6867 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z635,Z4579,Z635,Z635⟩,⟨Z1447,(R Z5254 u22 22),Z1447,Z1447⟩,⟨Z2295,Z5633,Z2295,Z2295⟩,⟨Z3420,Z7149,Z3420,Z3420⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4810 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1638,Z5340,Z1638,Z1638⟩,⟨(R Z2582 u54 54),Z5714,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3644,(R Z7444 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7589 u28 28),(R u1 Z16 1)⟩,⟨Z884,(R (R Z4833 u12 12) u76 76),Z884,Z884⟩,⟨Z1706,Z5362,Z1706,Z1706⟩,⟨Z2655,Z5771,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3988 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z4947,Z1105,Z1105⟩,⟨Z1873,Z5450,Z1873,Z1873⟩,⟨Z2869,(R Z6738 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z424 65),Z4305,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,Z5050,Z1296,Z1296⟩,⟨Z2083,Z5564,Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),Z6919,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4741 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5290 u22 22),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2415,Z5656,Z2415,Z2415⟩,⟨Z3491,(R Z7246 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R Z7734 u28 28),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4860 u12 12) u76 76),Z917,Z917⟩,⟨Z1746,Z5391,Z1746,Z1746⟩,⟨Z2674,Z5820,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4031 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z4965,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z6791 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z476,Z4412,Z476,Z476⟩,⟨Z1359,(R Z5210 u22 22),Z1359,Z1359⟩,⟨(R u44 Z2151 44),Z5587,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3322,(R (R Z6999 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4777 u12 12) u22 22) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R Z5309 u22 22),Z1584,Z1584⟩,⟨Z2443,Z5681,Z2443,Z2443⟩,⟨Z3563,Z7300,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R Z7806 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R (R Z4886 u12 12) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,Z5410,Z1765,Z1765⟩,⟨(R (R Z2767 u118 118) u125 125),Z5852,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4192 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4994,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5501,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6831,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4500,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1390,(R Z5241 u22 22),Z1390,Z1390⟩,⟨(R (R u107 Z2237 107) u108 108),Z5611,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩,⟨⟨Z772,(R (R Z4796 u12 12) u76 76),Z772,Z772⟩,⟨Z1604,Z5326,Z1604,Z1604⟩,⟨(R u121 Z2542 121),Z5697,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7405,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R Z1044 u22 22),(R Z4922 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z1820 44),Z5429,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2851,Z5871,Z2851,Z2851⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4262,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1235,Z5019,Z1235,Z1235⟩,⟨(R u104 Z2067 104),Z5524,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6884,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z646,Z4640,Z646,Z646⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5258 u22 22),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5637,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z7188,Z3427,Z3427⟩⟩,⟨⟨Z811,(R (R Z4814 u12 12) u76 76),Z811,Z811⟩,⟨Z1649,Z5345,Z1649,Z1649⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5737,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3651,Z7455,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R (R Z7595 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R (R Z4838 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,Z5368,Z1723,Z1723⟩,⟨Z2659,Z5776,Z2659,Z2659⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3996 u12 12) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u94 Z1116 94),Z4952,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1895,Z5454,Z1895,Z1895⟩,⟨Z2875,Z6750,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z431 65),Z4316,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5056,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5569,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3255,Z6925,Z3255,Z3255⟩⟩,⟨⟨Z689,(R (R Z4746 u12 12) u76 76),Z689,Z689⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5296 u22 22),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2426 u43 43),Z5660,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3503,Z7258,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R (R Z7752 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R (R Z4864 u12 12) u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1752,Z5396,Z1752,Z1752⟩,⟨Z2683,Z5832,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4038 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z4976,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1951 104),Z5488,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2946 57),Z6799,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4424,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1368,(R Z5216 u22 22),Z1368,Z1368⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5592,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3333,Z7055,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4782 u12 12) u22 22) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,Z5313,Z1589,Z1589⟩,⟨Z2454,Z5685,Z2454,Z2454⟩,⟨Z3570,Z7313,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7830 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R (R Z4890 u12 12) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1790 u43 43),Z5415,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2825,Z5857,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4205 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z4999,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),Z5507,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6839 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z4510,Z609,Z609⟩,⟨(R u84 Z1422 84),(R Z5245 u22 22),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2241 107),Z5615,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3384,(R Z7108 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4800 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5330,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z5701,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,Z7426,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3881,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1053,(R Z4930 u22 22),Z1053,Z1053⟩,⟨(R u44 Z1827 44),Z5433,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2855,Z6313,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),Z4267,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),Z5036,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2071 104),Z5528,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u44 Z3079 44),Z6888,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z651,Z4694,Z651,Z651⟩,⟨(R u94 Z1475 94),(R Z5264 u22 22),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2334,Z5641,Z2334,Z2334⟩,⟨Z3443,Z7204,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4819 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z5349,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5744,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3671,(R Z7472 u116 116),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7514,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z4824 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5355,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z5752,Z2623,Z2623⟩⟩,⟨⟨(R Z189 u76 76),(R Z3907 u22 22),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1067,Z4937,Z1067,Z1067⟩,⟨(R u44 Z1838 44),Z5441,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2860,Z6713,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z392 1),Z4287,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5041,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2076 104),Z5539,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6893,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z663,Z4712,Z663,Z663⟩,⟨Z1487,(R Z5271 u22 22),Z1487,Z1487⟩,⟨(R (R Z2345 u110 110) u125 125),Z5648,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3456,Z7227,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R (R Z7650 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R (R Z4844 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1735,Z5375,Z1735,Z1735⟩,⟨(R Z2664 u116 116),Z5781,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z293,(R (R Z4012 u12 12) u76 76),Z293,Z293⟩,⟨(R u7 Z1135 7),Z4958,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z5463,Z1911,Z1911⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6772,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z457,Z4374,Z457,Z457⟩,⟨(R u94 Z1326 94),(R Z5201 u22 22),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5576,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6939,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z705,(R (R (R Z4768 u12 12) u22 22) u76 76),Z705,Z705⟩,⟨Z1557,(R Z5301 u22 22),Z1557,Z1557⟩,⟨(R u107 Z2433 107),Z5666,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3521,(R Z7276 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R Z7780 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),(R (R Z4878 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1758,Z5401,Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),Z5840,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4048 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z4983,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5493,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6816 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4472,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1379,(R Z5221 u22 22),Z1379,Z1379⟩,⟨(R u107 Z2228 107),Z5597,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4788 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,Z5319,Z1595,Z1595⟩,⟨Z2507,Z5690,Z2507,Z2507⟩,⟨Z3589,(R (R Z7360 u28 28) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4895 u12 12) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1797,Z5420,Z1797,Z1797⟩,⟨Z2839,Z5863,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),(R Z4232 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5007,Z1223,Z1223⟩,⟨(R u71 Z2023 71),Z5514,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),Z6856,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z629,Z4548,Z629,Z629⟩,⟨(R u84 Z1435 84),(R Z5251 u22 22),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 (R (R Z2264 u12 12) u43 43) 44),Z5629,(R u44 (R (R Z2264 u12 12) u43 43) 44),(R u44 (R (R Z2264 u12 12) u43 43) 44)⟩,⟨Z3412,(R Z7131 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z804,(R (R Z4807 u12 12) u76 76),Z804,Z804⟩,⟨(R u94 Z1634 94),Z5337,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2570,Z5707,Z2570,Z2570⟩,⟨Z3635,Z7436,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,Z7571,(R u1 Z13 1)⟩,⟨Z859,(R (R Z4830 u12 12) u76 76),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5359,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,Z5768,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z3983 u12 12) u22 22) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,Z4942,Z1074,Z1074⟩,⟨(R u104 Z1857 104),Z5447,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2865,Z6724,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z418 65),Z4301,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5046,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2080 104),Z5548,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3231,(R Z6899 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4737 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5275 u22 22),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2403,Z5652,Z2403,Z2403⟩,⟨Z3471,Z7232,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,Z7672,(R u65 Z30 65)⟩,⟨Z909,(R (R Z4849 u12 12) u76 76),Z909,Z909⟩,⟨Z1741,Z5379,Z1741,Z1741⟩,⟨Z2669,Z5787,Z2669,Z2669⟩⟩,⟨⟨Z297,(R (R Z4026 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1143 7),Z4962,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1921,Z5468,Z1921,Z1921⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6785,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4404,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,(R Z5205 u22 22),Z1341,Z1341⟩,⟨Z2136,Z5582,Z2136,Z2136⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4772 u12 12) u22 22) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z5306 u22 22),Z1574,Z1574⟩,⟨(R u107 Z2438 107),Z5670,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3547,Z7296,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,Z7797,(R u65 Z63 65)⟩,⟨Z969,(R (R Z4883 u12 12) u76 76),Z969,Z969⟩,⟨Z1762,Z5406,Z1762,Z1762⟩,⟨Z2761,Z5846,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z325 71),Z4068,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1191,Z4988,Z1191,Z1191⟩,⟨(R u7 Z1995 7),Z5497,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6822,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4486,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1386,(R Z5233 u22 22),Z1386,Z1386⟩,⟨(R u107 Z2234 107),Z5606,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3359,(R Z7072 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4793 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1601,Z5323,Z1601,Z1601⟩,⟨(R u121 Z2535 121),Z5694,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7399,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z4901 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u107 Z1808 107),Z5425,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2848,Z5867,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),(R Z4244 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),Z5015,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2061 104),Z5519,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z3055 121),Z6868,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z638,Z4580,Z638,Z638⟩,⟨Z1459,(R Z5255 u22 22),Z1459,Z1459⟩,⟨Z2310,Z5634,Z2310,Z2310⟩,⟨Z3422,(R Z7150 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z808,(R (R Z4811 u12 12) u76 76),Z808,Z808⟩,⟨(R u94 Z1643 94),Z5341,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2585 u54 54),Z5715,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3645,(R Z7446 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7590 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4835 u12 12) u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1712,Z5363,Z1712,Z1712⟩,⟨Z2656,Z5772,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3990 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1107 94),Z4949,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1879,Z5451,Z1879,Z1879⟩,⟨Z2872,Z6739,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z427 65),Z4307,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5051,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),Z5566,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6920,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4743 u12 12) u76 76),Z683,Z683⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5292 u22 22),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2417,Z5657,Z2417,Z2417⟩,⟨Z3498,(R Z7248 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R Z7735 u28 28),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R (R Z4861 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1749,Z5392,Z1749,Z1749⟩,⟨Z2677,Z5826,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4032 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z4966,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,Z5472,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6794,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,Z4416,Z484,Z484⟩,⟨(R Z1363 u28 28),(R Z5211 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2161 u46 46),Z5588,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3323,Z7002,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4778 u12 12) u22 22) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,(R Z5310 u22 22),Z1585,Z1585⟩,⟨(R u107 Z2444 107),Z5682,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3564,Z7301,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R Z7815 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R (R Z4887 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1787 u43 43),Z5411,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5854,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4196 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),Z4995,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5502,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6832,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4504,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1391,(R Z5242 u22 22),Z1391,Z1391⟩,⟨(R (R u107 Z2238 107) u108 108),Z5612,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3376,Z7081,Z3376,Z3376⟩⟩,⟨⟨Z774,(R (R Z4797 u12 12) u76 76),Z774,Z774⟩,⟨Z1605,Z5327,Z1605,Z1605⟩,⟨(R u121 Z2544 121),Z5698,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,(R Z7413 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3878,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1046 u22 22),(R Z4924 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1821,Z5430,Z1821,Z1821⟩,⟨Z2852,Z5872,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z365 71),Z4264,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5020,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2068 104),Z5525,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,Z4644,Z647,Z647⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5261 u22 22),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5638,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,Z7191,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4815 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),Z5346,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5738,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3661,Z7461,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R (R Z4839 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,Z5370,Z1724,Z1724⟩,⟨(R Z2660 u116 116),Z5777,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,(R (R Z3998 u12 12) u76 76),Z269,Z269⟩,⟨(R u94 Z1119 94),Z4953,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1897,Z5457,Z1897,Z1897⟩,⟨Z2876,Z6757,Z2876,Z2876⟩⟩,⟨⟨Z436,Z4322,Z436,Z436⟩,⟨Z1317,(R Z5193 u22 22),Z1317,Z1317⟩,⟨(R u121 Z2115 121),Z5570,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3256,Z6926,Z3256,Z3256⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4747 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5297 u22 22),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2427 u43 43),Z5661,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3505,Z7265,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R Z7753 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R (R Z4865 u12 12) u76 76),Z943,Z943⟩,⟨Z1753,Z5397,Z1753,Z1753⟩,⟨(R Z2689 u20 20),Z5833,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4040 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z4977,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1954 104),Z5489,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2947 57),Z6800,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4448,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1370,(R Z5217 u22 22),Z1370,Z1370⟩,⟨(R (R Z2186 u108 108) u122 122),Z5593,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3335,Z7056,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4783 u12 12) u22 22) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,Z5314,Z1590,Z1590⟩,⟨(R u44 Z2461 44),Z5686,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3572,(R Z7322 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7832 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R (R Z4891 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1791 u43 43),Z5416,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2826,Z5858,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),(R Z4216 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1215 84),Z5000,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2018 71),Z5508,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z6841 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,Z4541,Z615,Z615⟩,⟨(R u84 Z1425 84),(R Z5246 u22 22),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2253 44),Z5616,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3385,(R Z7118 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z788,(R (R Z4801 u12 12) u76 76),Z788,Z788⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5332,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z5702,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,Z7427,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3882,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1056,(R Z4931 u22 22),Z1056,Z1056⟩,⟨Z1828,Z5436,Z1828,Z1828⟩,⟨Z2856,Z6321,Z2856,Z2856⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4268,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2072 104),Z5529,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6889,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z652,Z4698,Z652,Z652⟩,⟨(R u94 Z1476 94),(R Z5265 u22 22),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2336,Z5642,Z2336,Z2336⟩,⟨Z3445,Z7206,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4820 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5350,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z5745,Z2613,Z2613⟩,⟨Z3675,(R Z7491 u28 28),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3726,Z7531,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4825 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5356,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,Z5763,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3974 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z4939,Z1070,Z1070⟩,⟨(R u104 Z1845 104),Z5442,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2862,Z6714,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z396 1),Z4292,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),Z5042,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2077 104),Z5540,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z6894,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4716,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1490,(R Z5272 u22 22),Z1490,Z1490⟩,⟨(R (R Z2346 u110 110) u125 125),Z5649,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3458,Z7229,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7658 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R (R Z4846 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1736,Z5376,Z1736,Z1736⟩,⟨Z2665,Z5782,Z2665,Z2665⟩⟩,⟨⟨Z294,(R (R Z4020 u12 12) u76 76),Z294,Z294⟩,⟨(R u7 Z1137 7),Z4959,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z5465,Z1914,Z1914⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6777 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4376,Z459,Z459⟩,⟨Z1328,(R Z5202 u22 22),Z1328,Z1328⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5578,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6940,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4769 u12 12) u22 22) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,(R Z5302 u22 22),Z1560,Z1560⟩,⟨(R u107 Z2434 107),Z5667,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,Z7277,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7781,(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R (R Z4880 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1759,Z5402,Z1759,Z1759⟩,⟨(R (R Z2744 u54 54) u61 61),Z5841,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4060,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z4984,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z5494,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6818,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4473,Z493,Z493⟩,⟨Z1381,(R Z5223 u22 22),Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z5598,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3353,Z7067,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4789 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1597,Z5320,Z1597,Z1597⟩,⟨(R u57 Z2509 57),Z5691,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7370,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4896 u12 12) u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u107 Z1799 107),Z5421,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2842,Z5864,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),(R Z4236 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z5008,Z1224,Z1224⟩,⟨(R u104 Z2057 104),Z5515,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z3046 121),Z6857,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,Z4562,Z631,Z631⟩,⟨(R u84 Z1438 84),(R Z5252 u22 22),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 (R (R Z2266 u12 12) u43 43) 44),Z5630,(R u44 (R (R Z2266 u12 12) u43 43) 44),(R u44 (R (R Z2266 u12 12) u43 43) 44)⟩,⟨Z3413,(R (R Z7135 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4808 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u94 Z1635 94),Z5338,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2576,Z5712,Z2576,Z2576⟩,⟨Z3641,Z7437,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z7578 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R (R Z4831 u12 12) u76 76),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5360,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z5769,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z3984 u12 12) u22 22) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z4945,Z1075,Z1075⟩,⟨(R (R Z1868 u108 108) u116 116),Z5448,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2866,Z6725,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z421 65),Z4303,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,Z5048,Z1282,Z1282⟩,⟨(R u104 Z2081 104),Z5549,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6900,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z679,(R (R Z4738 u12 12) u76 76),Z679,Z679⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5276 u22 22),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2404,Z5653,Z2404,Z2404⟩,⟨Z3472,Z7240,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7716 u116 116),(R u65 Z31 65)⟩,⟨Z910,(R (R Z4854 u12 12) u76 76),Z910,Z910⟩,⟨Z1743,Z5380,Z1743,Z1743⟩,⟨Z2671,Z5788,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4028 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z4963,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1922,Z5469,Z1922,Z1922⟩,⟨(R u57 Z2936 57),Z6786,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4409,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1352,(R Z5206 u22 22),Z1352,Z1352⟩,⟨(R u44 Z2138 44),Z5585,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3319,Z6975,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4773 u12 12) u22 22) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1579,(R Z5307 u22 22),Z1579,Z1579⟩,⟨(R u107 Z2439 107),Z5671,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3548,(R Z7297 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R Z7801 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R (R Z4884 u12 12) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1763,Z5407,Z1763,Z1763⟩,⟨Z2764,Z5848,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z326 71),Z4114,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,Z4989,Z1202,Z1202⟩,⟨(R u7 Z1996 7),Z5498,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6823,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4492,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1388,(R Z5235 u22 22),Z1388,Z1388⟩,⟨(R u107 Z2235 107),Z5609,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3372,Z7073,Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R Z4794 u12 12) u76 76),Z758,Z758⟩,⟨Z1602,Z5324,Z1602,Z1602⟩,⟨(R u121 Z2538 121),Z5695,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3609,Z7400,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R (R Z4902 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1814,Z5426,Z1814,Z1814⟩,⟨Z2849,Z5868,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z362 71),(R Z4248 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,Z5016,Z1228,Z1228⟩,⟨(R u104 Z2062 104),Z5520,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6872 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z641,Z4632,Z641,Z641⟩,⟨Z1461,(R Z5256 u22 22),Z1461,Z1461⟩,⟨Z2313,Z5635,Z2313,Z2313⟩,⟨Z3424,(R Z7156 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4812 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u94 Z1644 94),Z5342,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2586 u54 54),Z5716,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3647,(R (R Z7451 u28 28) u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7591 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4836 u12 12) u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1713,Z5366,Z1713,Z1713⟩,⟨Z2657,Z5773,Z2657,Z2657⟩⟩,⟨⟨Z247,(R (R Z3992 u12 12) u76 76),Z247,Z247⟩,⟨(R u94 Z1110 94),Z4950,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1893,Z5452,Z1893,Z1893⟩,⟨Z2873,Z6741,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z428 65),Z4313,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5052,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),Z5567,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3237 u61 61),(R Z6922 u28 28),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4744 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5293 u22 22),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R Z2423 u43 43),Z5658,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R Z7250 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3789,(R (R Z7739 u28 28) u116 116),Z35⟩,⟨(R Z940 u20 20),(R (R Z4862 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1750,Z5394,Z1750,Z1750⟩,⟨Z2678,Z5829,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4034 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),Z4967,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5483,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z485,Z4420,Z485,Z485⟩,⟨(R Z1364 u28 28),(R Z5212 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2171,Z5590,Z2171,Z2171⟩,⟨Z3326,(R Z7020 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4779 u12 12) u22 22) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1586,(R Z5311 u22 22),Z1586,Z1586⟩,⟨(R u107 Z2446 107),Z5683,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3566,Z7308,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R Z7817 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),(R (R Z4888 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1788,Z5413,Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),Z5855,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4200 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),Z4996,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5504,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3018,Z6833,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨Z1392,(R Z5243 u22 22),Z1392,Z1392⟩,⟨(R (R u107 Z2239 107) u108 108),Z5613,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3378,(R Z7085 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4798 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1606,Z5328,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z5699,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z7416,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1047 u22 22),(R Z4925 u22 22),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1822,Z5431,Z1822,Z1822⟩,⟨Z2853,Z6029,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z366 71),Z4265,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5029,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2069 104),Z5526,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6886,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z649,Z4656,Z649,Z649⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5262 u22 22),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5639,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4816 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5347,Z1659,Z1659⟩,⟨(R (R Z2610 u116 116) u122 122),Z5740,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3663,Z7462,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,Z7612,(R u65 Z22 65)⟩,⟨Z897,(R (R Z4841 u12 12) u76 76),Z897,Z897⟩,⟨Z1726,Z5371,Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z5778,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4002 u12 12) u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1125 u118 118),Z4954,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1902,Z5459,Z1902,Z1902⟩,⟨Z2877,(R Z6762 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z440,Z4332,Z440,Z440⟩,⟨(R u94 Z1319 94),(R Z5196 u22 22),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u121 Z2117 121),Z5571,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,Z6934,Z3257,Z3257⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4748 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1547 94),(R Z5298 u22 22),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2428 107),Z5662,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3506,(R Z7270 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R (R Z7768 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R (R Z4866 u12 12) u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1754,Z5398,Z1754,Z1754⟩,⟨(R Z2691 u20 20),Z5837,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4042 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z4978,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,Z5490,Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u61 61),Z6806,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z489 u76 76),Z4456,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1372,(R Z5218 u22 22),Z1372,Z1372⟩,⟨(R (R Z2187 u110 110) u122 122),Z5594,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3339,(R Z7058 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4785 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,Z5315,Z1591,Z1591⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5687,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3574,Z7325,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,⟨(R u84 Z1013 84),(R (R Z4892 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z1793 107),Z5417,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2827,Z5860,Z2827,Z2827⟩⟩,⟨⟨Z334,(R Z4225 u22 22),Z334,Z334⟩,⟨Z1217,Z5001,Z1217,Z1217⟩,⟨(R u71 Z2019 71),Z5509,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z620,Z4542,Z620,Z620⟩,⟨Z1427,(R Z5247 u22 22),Z1427,Z1427⟩,⟨(R u44 Z2254 44),Z5626,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3386,Z7119,Z3386,Z3386⟩⟩,⟨⟨Z794,(R (R Z4802 u12 12) u76 76),Z794,Z794⟩,⟨(R (R Z1630 u30 30) u64 64),Z5333,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2556,Z5703,Z2556,Z2556⟩,⟨Z3620,Z7428,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3883,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1058,(R Z4934 u22 22),Z1058,Z1058⟩,⟨(R u44 Z1832 44),Z5437,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2857,(R Z6409 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4272,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1265 121),Z5038,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2073 104),Z5530,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z6890,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z653,Z4700,Z653,Z653⟩,⟨(R u94 Z1478 94),(R Z5266 u22 22),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2339,Z5644,Z2339,Z2339⟩,⟨Z3446,Z7207,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4821 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1678 1),Z5351,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2618,Z5746,Z2618,Z2618⟩,⟨Z3677,Z7494,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3727,Z7540,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4826 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5357,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z5766,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3976 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z4940,Z1072,Z1072⟩,⟨Z1848,Z5443,Z1848,Z1848⟩,⟨Z2863,Z6715,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),Z4296,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5044,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2078 104),Z5544,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6895,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4734 u12 12) u22 22) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5273 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z5650,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,Z7230,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R Z7665 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R (R Z4847 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1739,Z5377,Z1739,Z1739⟩,⟨Z2667,Z5784,Z2667,Z2667⟩⟩,⟨⟨Z295,(R (R Z4022 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1139 7),Z4960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1919,Z5466,Z1919,Z1919⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6779,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z460,Z4384,Z460,Z460⟩,⟨(R u94 Z1331 94),(R Z5203 u22 22),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2126 121),Z5579,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3263 u125 125),Z6959,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4770 u12 12) u22 22) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,(R Z5304 u22 22),Z1562,Z1562⟩,⟨Z2435,Z5668,Z2435,Z2435⟩,⟨Z3545,Z7293,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R Z7785 u116 116),(R u1 Z45 1)⟩,⟨Z958,(R (R Z4881 u12 12) u76 76),Z958,Z958⟩,⟨Z1760,Z5403,Z1760,Z1760⟩,⟨Z2757,Z5842,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),Z4061,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z4986,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z5495,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6820,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4474,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,(R Z5225 u22 22),Z1384,Z1384⟩,⟨(R u107 Z2232 107),Z5603,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3355,Z7069,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4791 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,Z5321,Z1598,Z1598⟩,⟨(R u57 Z2512 57),Z5692,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z7375 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4897 u12 12) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u107 Z1802 107),Z5423,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2843,Z5865,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z340 7),(R Z4241 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),Z5009,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2058 104),Z5516,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6861 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z632,Z4572,Z632,Z632⟩,⟨(R Z1443 u76 76),(R Z5253 u22 22),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u44 (R (R Z2267 u12 12) u43 43) 44),Z5632,(R u44 (R (R Z2267 u12 12) u43 43) 44),(R u44 (R (R Z2267 u12 12) u43 43) 44)⟩,⟨Z3415,(R Z7136 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4809 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1637,Z5339,Z1637,Z1637⟩,⟨(R Z2581 u54 54),Z5713,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3642,Z7438,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7588 u28 28),(R u1 Z15 1)⟩,⟨Z873,(R (R Z4832 u12 12) u76 76),Z873,Z873⟩,⟨(R u65 Z1704 65),Z5361,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z5770,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3986 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z4946,Z1103,Z1103⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨Z2868,(R Z6729 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z422 65),Z4304,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5049,Z1288,Z1288⟩,⟨(R u104 Z2082 104),Z5550,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6910,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4739 u12 12) u76 76),Z680,Z680⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5289 u22 22),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2405,Z5655,Z2405,Z2405⟩,⟨Z3489,Z7242,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R Z7733 u28 28),(R u65 Z32 65)⟩,⟨Z915,(R (R Z4856 u12 12) u76 76),Z915,Z915⟩,⟨Z1744,Z5381,Z1744,Z1744⟩,⟨Z2672,Z5818,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4030 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z4964,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,Z5470,Z1923,Z1923⟩,⟨(R u57 Z2937 57),Z6787,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z473,Z4411,Z473,Z473⟩,⟨Z1358,(R Z5207 u22 22),Z1358,Z1358⟩,⟨(R u44 Z2140 44),Z5586,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3321,(R Z6992 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4774 u12 12) u22 22) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1583,(R Z5308 u22 22),Z1583,Z1583⟩,⟨(R u107 Z2440 107),Z5680,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3550,Z7298,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7802,(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R (R Z4885 u12 12) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1764,Z5409,Z1764,Z1764⟩,⟨(R (R Z2766 u118 118) u125 125),Z5851,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4990,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u7 Z1997 7),Z5500,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6827 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4494,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1389,(R Z5237 u22 22),Z1389,Z1389⟩,⟨(R (R u107 Z2236 107) u108 108),Z5610,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨Z761,(R (R Z4795 u12 12) u76 76),Z761,Z761⟩,⟨Z1603,Z5325,Z1603,Z1603⟩,⟨(R u121 Z2541 121),Z5696,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z7404,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R (R Z4903 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1818,Z5428,Z1818,Z1818⟩,⟨Z2850,Z5869,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),Z4260,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,Z5018,Z1232,Z1232⟩,⟨(R u104 Z2064 104),Z5522,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z3057 121),(R Z6883 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z644,Z4638,Z644,Z644⟩,⟨Z1464,(R Z5257 u22 22),Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),Z5636,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z7181,Z3425,Z3425⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4813 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u94 Z1646 94),Z5344,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2596,Z5733,Z2596,Z2596⟩,⟨Z3649,Z7454,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R Z7594 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R (R Z4837 u12 12) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1718,Z5367,Z1718,Z1718⟩,⟨Z2658,Z5774,Z2658,Z2658⟩⟩,⟨⟨Z265,(R (R Z3994 u12 12) u76 76),Z265,Z265⟩,⟨Z1114,Z4951,Z1114,Z1114⟩,⟨Z1894,Z5453,Z1894,Z1894⟩,⟨Z2874,(R Z6746 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z430 65),Z4315,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),Z5055,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2102 57),Z5568,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3254,Z6923,Z3254,Z3254⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4745 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5294 u22 22),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2424 u43 43),Z5659,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3501,(R Z7251 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R Z7740 u28 28),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R Z4863 u12 12) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1751,Z5395,Z1751,Z1751⟩,⟨Z2680,Z5830,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4036 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z4972,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5486,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6797,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨(R Z1365 u28 28),(R Z5215 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5591,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3331,Z7044,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4781 u12 12) u22 22) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,(R Z5312 u22 22),Z1588,Z1588⟩,⟨Z2451,Z5684,Z2451,Z2451⟩,⟨Z3568,Z7312,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7821 u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R (R Z4889 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1789 u43 43),Z5414,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2771 u125 125),Z5856,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4204 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1212,Z4997,Z1212,Z1212⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5505,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3019 57),(R Z6837 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z606,Z4508,Z606,Z606⟩,⟨Z1393,(R Z5244 u22 22),Z1393,Z1393⟩,⟨(R (R u107 Z2240 107) u108 108),Z5614,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4799 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1614,Z5329,Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z5700,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7424 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1049,(R Z4926 u22 22),Z1049,Z1049⟩,⟨(R u44 Z1826 44),Z5432,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2854,Z6233,Z2854,Z2854⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4266,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1244 57),Z5033,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2070 104),Z5527,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨Z650,Z4666,Z650,Z650⟩,⟨(R u94 Z1474 94),(R Z5263 u22 22),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2332,Z5640,Z2332,Z2332⟩,⟨Z3441,Z7203,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4818 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5348,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5741,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3670,(R Z7466 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7616 u116 116),(R u65 Z23 65)⟩,⟨Z899,(R (R Z4842 u12 12) u76 76),Z899,Z899⟩,⟨Z1729,Z5372,Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z5779,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4004 u12 12) u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1129,Z4955,Z1129,Z1129⟩,⟨Z1903,Z5461,Z1903,Z1903⟩,⟨Z2878,Z6764,Z2878,Z2878⟩⟩,⟨⟨Z446,Z4352,Z446,Z446⟩,⟨(R u94 Z1320 94),(R Z5197 u22 22),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u121 Z2119 121),Z5572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6936 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4749 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1553,(R Z5299 u22 22),Z1553,Z1553⟩,⟨Z2430,Z5664,Z2430,Z2430⟩,⟨Z3517,Z7272,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R Z7774 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R (R Z4867 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z5399,Z1755,Z1755⟩,⟨Z2719,Z5838,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4044 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z4979,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z1963 104),Z5491,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2955 121),(R Z6808 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4462,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1373,(R Z5219 u22 22),Z1373,Z1373⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5595,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3341,Z7059,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4786 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1592,Z5316,Z1592,Z1592⟩,⟨(R u104 Z2489 104),Z5688,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3575,Z7336,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u84 Z1017 84),(R (R Z4893 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1794,Z5418,Z1794,Z1794⟩,⟨Z2830,Z5861,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z335 7),(R Z4227 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),Z5002,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),Z5511,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6849,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z621,Z4543,Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z5248 u22 22),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2256 44),Z5627,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3388,(R Z7128 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z799,(R (R Z4803 u12 12) u76 76),Z799,Z799⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5334,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z5705,Z2560,Z2560⟩,⟨Z3632,(R Z7432 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3886,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1060,(R Z4935 u22 22),Z1060,Z1060⟩,⟨(R u44 Z1833 44),Z5438,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2858,(R Z6533 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z387,Z4284,Z387,Z387⟩,⟨(R u121 Z1270 121),Z5039,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2074 104),Z5531,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6891 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨(R u94 Z1479 94),(R Z5267 u22 22),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5645,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3447,(R Z7217 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4822 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5352,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z5750,Z2619,Z2619⟩,⟨Z3710,Z7501,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35682 ok35682)
