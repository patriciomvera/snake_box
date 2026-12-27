import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s23072 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819738698689249304) (lf 155653) (lf 155653)) (node (lf 1908913) (lf 8043681235024925491252) (lf 1908913) (lf 1908913)) (node (lf 14698602707) (lf 7231862342004387381256) (lf 14698602707) (lf 14698602707)) (lf 3375413)) (node (node (lf 774698310208405636) (lf 963882480644571160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 169328347856932) (lf 8265096208204882935862) (lf 169328347856932) (lf 169328347856932)) (node (lf 999920078253801626) (lf 747678906701889556) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506559)) (node (node (lf 954862087049461892) (lf 105561572507676) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705583) (lf 963882483328925760) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365787996326) (lf 909815090625691680) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 837768490630152203)) (node (node (lf 6375858207) (lf 954873083708735560) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874249) (lf 8486484175180238897236) (lf 57729796874249) (lf 57729796874249)) (lf 1117028512710705334) (lf 105561572507659))) (node (node (node (lf 7158066364012550996100) (lf 954857689203769368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 8265105214304626065460) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 855758700689211400) (lf 1761367) (lf 1761367)) (lf 3408193)) (node (node (lf 1140957193) (lf 8486511163792654336024) (lf 1140957193) (lf 1140957193)) (node (lf 1499317) (lf 7379562422871689527354) (lf 1499317) (lf 1499317)) (node (lf 69825364451359) (lf 8191048005539336503318) (lf 69825364451359) (lf 69825364451359)) (lf 963853892201398296)) (node (node (lf 13745439023113) (lf 981902372551442460) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575585) (lf 9150566950839874437184) (lf 12953575585) (lf 12953575585)) (node (lf 2040041) (lf 1044926379994955814) (lf 2040041) (lf 2040041)) (lf 1116991671687872523)) (node (node (lf 53330676293657) (lf 1008922876307046484) (lf 53330676293657) (lf 53330676293657)) (node (lf 14698504387) (lf 9150593986731289870426) (lf 14698504387) (lf 14698504387)) (lf 17248821441) (lf 119860458373131))) (node (node (node (lf 13221601413) (lf 9150395792063801491480) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 918836590779252790) (lf 7449600047) (lf 7449600047)) (node (lf 6510272585) (lf 8560199052099731406856) (lf 6510272585) (lf 6510272585)) (lf 3359067)) (node (node (lf 14027202705) (lf 112162266054684) (lf 14027202705) (lf 14027202705)) (node (lf 16711688345) (lf 954875283671515194) (lf 16711688345) (lf 16711688345)) (node (lf 1004422578034032798) (lf 999881586957139990) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 117656804573212)) (node (node (lf 720660063086346376) (lf 981883686356729908) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13490495683) (lf 954873080621727816) (lf 13490495683) (lf 13490495683)) (node (lf 909361) (lf 8191291221909447508030) (lf 909361) (lf 909361)) (lf 1035927978913873974)) (node (node (lf 11476983971) (lf 136350985601144) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 5682263782215928414216) (lf 6375989323) (lf 6375989323)) (lf 3244301) (lf 116557293273172))) (node (node (node (lf 7379382255801213173892) (lf 837753102030815256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 864791192469504054) (lf 1466419) (lf 1466419)) (node (lf 12691900407449786155080) (lf 792710504929165324) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3391859)) (node (node (lf 46732801122323) (lf 100064014286876) (lf 46732801122323) (lf 46732801122323)) (node (lf 846779546229620890) (lf 981886981804605498) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214564843680) (lf 7674584212968361459744) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 13691617415)) (node (node (lf 15944730714125) (lf 112162669690938) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 1117009269511618644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523817079) (lf 900825487650652224)) (node (node (lf 56628540137507) (lf 7896044232040197341236) (lf 56628540137507) (lf 56628540137507)) (node (lf 123709085556937) (lf 675614715594063880) (lf 123709085556937) (lf 123709085556937)) (lf 3375389) (lf 119855828156506)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954846689523630104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 900818889976905780) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 747672309632122888) (lf 14698569875) (lf 14698569875)) (lf 3522869)) (node (node (lf 1302673) (lf 7896161310237346398232) (lf 1302673) (lf 1302673)) (node (lf 12148170901) (lf 8043744286519220420662) (lf 12148170901) (lf 12148170901)) (node (lf 14832853197) (lf 7674638249566820237332) (lf 14832853197) (lf 14832853197)) (lf 83571943637016)) (node (node (lf 84022336846697872777953286) (lf 1035937872303685660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864796144299327662) (lf 112163071967296) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1908841) (lf 8560226086891635212320) (lf 1908841) (lf 1908841)) (lf 954862086109429812)) (node (node (lf 14966595743) (lf 1035937877001551944) (lf 14966595743) (lf 14966595743)) (node (lf 127557309112516) (lf 1008922873220038740) (lf 127557309112516) (lf 127557309112516)) (lf 17249018089) (lf 1008916276754251848))) (node (node (node (lf 2483101701) (lf 1116987275789402136) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 8265123228703135580212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839052823) (lf 8781505937789120135176) (lf 5839052823) (lf 5839052823)) (lf 3547567)) (node (node (lf 3288473609) (lf 1116976278928293912) (lf 3288473609) (lf 3288473609)) (node (lf 12953510041) (lf 8043645209526441345082) (lf 12953510041) (lf 12953510041)) (node (lf 123710025195735) (lf 8191075027137100775446) (lf 123710025195735) (lf 123710025195735)) (lf 1116976278524854283)) (node (node (lf 1677910025) (lf 117656200593436) (lf 1677910025) (lf 1677910025)) (node (lf 17248559265) (lf 1008911878103760960) (lf 17248559265) (lf 17248559265)) (node (lf 1949898) (lf 936842186350706730) (lf 1949898) (lf 1949898)) (lf 98965375664180)) (node (node (lf 123708011454617) (lf 981902378054402134) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713566560397) (lf 1117012562812010586) (lf 112713566560397) (lf 112713566560397)) (lf 3260675) (lf 136353133158520))) (node (node (node (lf 1105927) (lf 7379517368183718068248) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 8264979114614571089974) (lf 11745452199) (lf 11745452199)) (node (lf 5839069209) (lf 8781695088973470040072) (lf 5839069209) (lf 5839069209)) (lf 3539291)) (node (node (lf 1812127763) (lf 1008905279020367900) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 112162669314106) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510223393) (lf 7010483408616565243930) (lf 6510223393) (lf 6510223393)) (lf 136347495137291)) (node (node (lf 50031738707987) (lf 837769597792239670) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747322053) (lf 963880279876485192) (lf 117111747322053) (lf 117111747322053)) (node (lf 663601) (lf 999906875724578884) (lf 663601) (lf 663601)) (lf 100064014286859)) (node (node (lf 160531180961796) (lf 918834391621746740) (lf 160531180961796) (lf 160531180961796)) (node (lf 14027448523) (lf 6493920521460625080328) (lf 14027448523) (lf 14027448523)) (lf 3293455) (lf 1035945568885194763))) (node (node (node (lf 352267) (lf 8043645190834743672856) (lf 352267) (lf 352267)) (node (lf 3557187603) (lf 8043681236124437119030) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 999876089399001100) (lf 1794139) (lf 1794139)) (lf 3408249)) (node (node (lf 46732801155093) (lf 954865381221548060) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 9150620990736868098106) (lf 12685107373) (lf 12685107373)) (node (lf 1900740) (lf 8560036935707285307424) (lf 1900740) (lf 1900740)) (lf 116559775957003)) (node (node (lf 1279039888305635340) (lf 1116994973712973882) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5436416071) (lf 117661435412566) (lf 5436416071) (lf 5436416071)) (lf 8523800679) (lf 954868683179196480)) (node (node (lf 11745419427) (lf 837768495193604148) (lf 11745419427) (lf 11745419427)) (node (lf 8265082710607389065360) (lf 8559964864919107715080) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3522845) (lf 1117015861950873696)))) (node (node (node (node (lf 1335429) (lf 1116976278524887064) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 112162266660916) (lf 12550774955) (lf 12550774955)) (node (lf 1531270608053633044) (lf 765686708141637640) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522871)) (node (node (lf 1695883) (lf 9150539907251877609496) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 8265123229802647207990) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008927827197329612) (lf 882786895523250196) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 819738704125280280)) (node (node (lf 118209782161559) (lf 136353133035548) (lf 118209782161559) (lf 118209782161559)) (node (lf 860289795624386718) (lf 8486457142587358347328) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8121032777) (lf 1044925280483328036) (lf 8121032777) (lf 8121032777)) (lf 981883680853491723)) (node (node (lf 14966579351) (lf 117661435789398) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 8486484176279750525014) (lf 1663051) (lf 1663051)) (lf 1810621) (lf 1117002667811340360))) (node (node (node (lf 2483200005) (lf 7084360455804573614104) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 8486511179185817124916) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951382) (lf 8191237149027105013768) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375445)) (node (node (lf 9731940489) (lf 116559775957020) (lf 9731940489) (lf 9731940489)) (node (lf 16711606425) (lf 864793391492759610) (lf 16711606425) (lf 16711606425)) (node (lf 123710025162911) (lf 8191102048734865047574) (lf 123710025162911) (lf 123710025162911)) (lf 11542953995)) (node (node (lf 2214797321) (lf 1035951066443415580) (lf 2214797321) (lf 2214797321)) (node (lf 6644392003) (lf 963882483865796680) (lf 6644392003) (lf 6644392003)) (node (lf 1957999) (lf 936845484885590064) (lf 1957999) (lf 1957999)) (lf 900819990092513334)) (node (node (lf 1008911880453079184) (lf 117659287928918) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 121509793800333) (lf 5460866824533992112136) (lf 121509793800333) (lf 121509793800333)) (lf 3383707) (lf 981901276059746388))) (node (node (node (lf 581639) (lf 7084387477402337886232) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 7379562420672666271798) (lf 16040583343) (lf 16040583343)) (node (lf 6510256153) (lf 7010456379322219577356) (lf 6510256153) (lf 6510256153)) (lf 3408225)) (node (node (lf 14161191059) (lf 837769590141796380) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 9150539925943575281722) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025113761) (lf 765696603746287642) (lf 123710025113761) (lf 123710025113761)) (lf 100067101958198)) (node (node (lf 120407194820755) (lf 954863188104085558) (lf 120407194820755) (lf 120407194820755)) (node (lf 14295867589) (lf 981894678385999944) (lf 14295867589) (lf 14295867589)) (node (lf 974899) (lf 999913472794427462) (lf 974899) (lf 974899)) (lf 954865381221548043)) (node (node (lf 12148121765) (lf 8264961099116549947444) (lf 12148121765) (lf 12148121765)) (node (lf 16040714443) (lf 7453151213295266594824) (lf 16040714443) (lf 16040714443)) (lf 3162391) (lf 117656804900950))) (node (node (node (lf 1400971) (lf 918844285347495960) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 900819989488533558) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 7010438369321756573716) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3539321)) (node (node (lf 83418980732527781374738436) (lf 102263037575196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864795044787683500) (lf 7822320312737077985344) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1892455) (lf 8560081971703559094304) (lf 1892455) (lf 1892455)) (lf 123156845821963)) (node (node (lf 2214846487) (lf 954868685662224448) (lf 2214846487) (lf 2214846487)) (node (lf 4899528713) (lf 123158993551456) (lf 4899528713) (lf 4899528713)) (lf 7986798647) (lf 1008911876090232839)) (node (node (lf 1368229) (lf 8043645206227906461748) (lf 1368229) (lf 1368229)) (node (lf 1008921229187940496) (lf 7674539163777948139528) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3195173) (lf 1117019160485757030)))) (node (node (node (node (lf 1204363) (lf 837764098891923480) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 8486457135990288580660) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960574963860) (lf 7674638242969750470664) (lf 120960574963860) (lf 120960574963860)) (lf 3506491)) (node (node (lf 1433759) (lf 963853891597418520) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 1008906380545622070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 8560226080294565445652) (lf 69825498701915) (lf 69825498701915)) (lf 900803497686532120)) (node (node (lf 7896026202252887867526) (lf 1008922871206674460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175926223028256) (lf 8265105220901695832128) (lf 175926223028256) (lf 175926223028256)) (node (lf 136904835915977) (lf 8781505954281794551846) (lf 136904835915977) (lf 136904835915977)) (lf 1035926879402246196)) (node (node (lf 35736342732825) (lf 136353133461624) (lf 35736342732825) (lf 35736342732825)) (node (lf 120410282221763) (lf 9150621006130030886998) (lf 120410282221763) (lf 120410282221763)) (lf 1720444884563509310) (lf 109960491941960))) (node (node (node (lf 11074084997) (lf 7896017195049270280216) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 1035926878798266420) (lf 4228243499) (lf 4228243499)) (node (lf 6510272597) (lf 936823494653034504) (lf 6510272597) (lf 6510272597)) (lf 3539285)) (node (node (lf 10805715081) (lf 11543756828) (lf 10805715081) (lf 10805715081)) (node (lf 2039989) (lf 8265042167208377647162) (lf 2039989) (lf 2039989)) (node (lf 8265145767599913156766) (lf 8560145016600784257046) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 100059182235659)) (node (node (lf 88520954912905) (lf 136347898544156) (lf 88520954912905) (lf 88520954912905)) (node (lf 115462278512835) (lf 8043735289215570313288) (lf 115462278512835) (lf 115462278512835)) (node (lf 16040911023) (lf 936853181466984510) (lf 16040911023) (lf 16040911023)) (lf 954863185621057590)) (node (node (lf 2885984291) (lf 1117015864433901664) (lf 2885984291) (lf 2885984291)) (node (lf 990904631520952460) (lf 7231754255613330292744) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293449) (lf 1035944471588290644))) (node (node (node (lf 9739988966106397196292) (lf 7896044216647034552344) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953460909) (lf 8043645207327418089526) (lf 12953460909) (lf 12953460909)) (node (lf 8120967241) (lf 7674566187574735667212) (lf 8120967241) (lf 8120967241)) (lf 3539297)) (node (node (lf 12013756563) (lf 954863182198259740) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 8486466146488078221370) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564942032) (lf 909811792090808346) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 105564659515403)) (node (node (lf 981886983952621706) (lf 1116992774689718326) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 7822338331541218279556) (lf 1117002667207360584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023603) (lf 1071984262045827142) (lf 2023603) (lf 2023603)) (lf 1035930175722176523)) (node (node (lf 1351813) (lf 7084387492795500675124) (lf 1351813) (lf 1351813)) (node (lf 6510223433) (lf 5682272789415183171592) (lf 6510223433) (lf 6510223433)) (lf 3293463) (lf 1035947767908483083))) (node (node (node (lf 1206973497100812292) (lf 8265042148516679974936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550824099) (lf 1008918478931623990) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 693635711173345300) (lf 122610245066907) (lf 122610245066907)) (lf 3359103)) (node (node (lf 117110136316053) (lf 981890277923356700) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956087) (lf 8486403099391829803072) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 8560145022098342395936) (lf 61029808136231) (lf 61029808136231)) (lf 136350985707640)) (node (node (lf 4228112411) (lf 1035933478955040832) (lf 4228112411) (lf 4228112411)) (node (lf 4899512329) (lf 8486466160781729382484) (lf 4899512329) (lf 4899512329)) (lf 16712130743) (lf 1116998269764829248)) (node (node (lf 1450149) (lf 864790092957876276) (lf 1450149) (lf 1450149)) (node (lf 14430150867) (lf 720650711867850760) (lf 14430150867) (lf 14430150867)) (lf 3309863) (lf 136348502573176))))) (node (node (node (node (node (lf 286725) (lf 837753097467166744) (lf 286725) (lf 286725)) (node (lf 1908873) (lf 8265042163909842763828) (lf 1908873) (lf 1908873)) (node (lf 14430134467) (lf 738665110377365512) (lf 14430134467) (lf 14430134467)) (lf 3391797)) (node (node (lf 918813498284261508) (lf 981896879154085912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 169328347856916) (lf 8486457137089800208438) (lf 169328347856916) (lf 169328347856916)) (node (lf 990912328639266970) (lf 7674593213570546450452) (lf 990912328639266970) (lf 990912328639266970)) (lf 3539327)) (node (node (lf 954862087250813060) (lf 954873077803057180) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115691405487) (lf 981896881838440512) (lf 106115691405487) (lf 106115691405487)) (node (lf 130857454854310) (lf 936836688792567840) (lf 130857454854310) (lf 130857454854310)) (lf 864790088797028363)) (node (node (lf 10805829787) (lf 963880282963492936) (lf 10805829787) (lf 10805829787)) (node (lf 7047028745) (lf 9150566961834990714964) (lf 7047028745) (lf 7047028745)) (lf 2039929) (lf 112163608911944))) (node (node (node (lf 1089541) (lf 963864888458526744) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 8486466143189543338036) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376054855) (lf 7674701293364533772296) (lf 6376054855) (lf 6376054855)) (lf 3440961)) (node (node (lf 2214731789) (lf 9150593950447406153752) (lf 2214731789) (lf 2214731789)) (node (lf 12282405017) (lf 918839889582620730) (lf 12282405017) (lf 12282405017)) (node (lf 69825364418639) (lf 6493974572352735019030) (lf 69825364418639) (lf 69825364418639)) (lf 1008889888475185176)) (node (node (lf 1677910037) (lf 1008923970718318620) (lf 1677910037) (lf 1677910037)) (node (lf 12953559201) (lf 981890280339488832) (lf 12953559201) (lf 12953559201)) (node (lf 1908937) (lf 8560289140584953397286) (lf 1908937) (lf 1908937)) (lf 1116991672963498036)) (node (node (lf 87046200935750735069642768) (lf 1035944474071318612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8043708269824413548682) (lf 1008926171754922074) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 141303889002688) (lf 119860458774618))) (node (node (node (lf 11074183301) (lf 810731504266543128) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 7822257256844736544822) (lf 11879702699) (lf 11879702699)) (node (lf 8120967255) (lf 8191291192222633558024) (lf 8120967255) (lf 8120967255)) (lf 3391835)) (node (node (lf 7674638256168252833928) (lf 954862082686615580) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2039961) (lf 963882482926272570) (lf 2039961) (lf 2039961)) (node (lf 1843297) (lf 1044917583901933590) (lf 1843297) (lf 1843297)) (lf 126452897726492)) (node (node (lf 1269787) (lf 1008905284121002036) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 8265105225299742343240) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449944113) (lf 8560289153779092930622) (lf 7449944113) (lf 7449944113)) (lf 1116992772206690358)) (node (node (lf 12013854883) (lf 6863008549512073887796) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 5903624711100845686792) (lf 6375989319) (lf 6375989319)) (lf 3162383) (lf 116556688949259))) (node (node (node (lf 1138699) (lf 7379562404179991855128) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 918844287360761910) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449786155032) (lf 855760899712466956) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 3424627)) (node (node (lf 29139004497941) (lf 864793387331960860) (lf 29139004497941) (lf 29139004497941)) (node (lf 855786745484361882) (lf 8486511182484352008250) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214430625952) (lf 8560027928508030550048) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 13691617291)) (node (node (lf 18143888187405) (lf 954865387127341114) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 116561923784788) (lf 1646665) (lf 1646665)) (lf 8121147495) (lf 900825487919087680)) (node (node (lf 56628540203047) (lf 8043618184630142189620) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085556881) (lf 7453160220494521352200) (lf 123709085556881) (lf 123709085556881)) (lf 3391773) (lf 119856096591962)))) (node (node (node (node (lf 1106053) (lf 981868287690506264) (lf 1106053) (lf 1106053)) (node (lf 1342097980609806346) (lf 981896881033134132) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8043744303020015894674) (lf 7674593206973476683784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3359031)) (node (node (lf 1433745) (lf 8043735262827291246616) (lf 1433745) (lf 1433745)) (node (lf 12685058197) (lf 8265105215404137693238) (lf 12685058197) (lf 12685058197)) (node (lf 15101305045) (lf 8781442893991406600212) (lf 15101305045) (lf 15101305045)) (lf 94568201642008)) (node (node (lf 84023517438318590189256710) (lf 1117002666804314140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144299327646) (lf 7896161332227578953792) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8121032807) (lf 8781695102167609573408) (lf 8121032807) (lf 8121032807)) (lf 954862082686615563)) (node (node (lf 10671579287) (lf 1117002670294368328) (lf 10671579287) (lf 10671579287)) (node (lf 114362699776136) (lf 9150621005030519259220) (lf 114362699776136) (lf 114362699776136)) (lf 140754200477928) (lf 1035937872303685639))) (node (node (node (lf 1409392645) (lf 94568201568280) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123788) (lf 8486484157588052852788) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232641372183) (lf 882780298453483528) (lf 52232641372183) (lf 52232641372183)) (lf 3227973)) (node (node (lf 3288604689) (lf 105564659515420) (lf 3288604689) (lf 3288604689)) (node (lf 16711688375) (lf 8265006138411358617658) (lf 16711688375) (lf 16711688375)) (node (lf 123710025195727) (lf 8560009908611962896406) (lf 123710025195727) (lf 123710025195727)) (lf 1116976279800709144)) (node (node (lf 18143619751945) (lf 1008926169741606940) (lf 18143619751945) (lf 18143619751945)) (node (lf 9445602264933595480224) (lf 9150620994035402981440) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1949866) (lf 1044928579018211370) (lf 1949866) (lf 1949866)) (lf 837769590141796359)) (node (node (lf 864779649745617040) (lf 1008923975818674262) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 121510062301381) (lf 9150621011627589025888) (lf 121510062301381) (lf 121510062301381)) (lf 3318163) (lf 136353133035531))) (node (node (node (lf 73735) (lf 7822239225953552613400) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 8486340043499488362550) (lf 12819226795) (lf 12819226795)) (node (lf 8120885273) (lf 7010429357724455305228) (lf 8120885273) (lf 8120885273)) (lf 3162463)) (node (node (lf 10134659219) (lf 1035926877187244060) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 7896161328929044070458) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457250336) (lf 720660607472500762) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 9060728860)) (node (node (lf 85231410240267290920763402) (lf 864791195556511798) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758963909) (lf 8265123239698251857992) (lf 13758963909) (lf 13758963909)) (node (lf 7047094321) (lf 1044942872669372484) (lf 7047094321) (lf 7047094321)) (lf 864793387331960843)) (node (node (lf 11611185315) (lf 7822239241346715402292) (lf 11611185315) (lf 11611185315)) (node (lf 14966989007) (lf 7010429355525432049672) (lf 14966989007) (lf 14966989007)) (lf 3178773) (lf 1035945571368353878))) (node (node (node (lf 614411) (lf 8486367048604578218008) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 8265042165009354391606) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 1044912086343794700) (lf 52232909905947) (lf 52232909905947)) (lf 3424633)) (node (node (lf 46731190509573) (lf 981886979388424220) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559221) (lf 1035930177333149754) (lf 12953559221) (lf 12953559221)) (node (lf 1900708) (lf 765699902281170976) (lf 1900708) (lf 1900708)) (lf 117659288002646)) (node (node (lf 1279038238836817932) (lf 102266125140026) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874311) (lf 1035947774753685594) (lf 57729796874311) (lf 57729796874311)) (lf 8523800663) (lf 954868683447631936)) (node (node (lf 12282290339) (lf 7379562419573154644020) (lf 12282290339) (lf 12282290339)) (node (lf 941365585509941392) (lf 5903651732698609958920) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211553) (lf 1117015860944044043)))) (node (node (node (node (lf 1597573) (lf 83571339657240) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 7896161325630509187124) (lf 12550758563) (lf 12550758563)) (node (lf 117112149942421) (lf 7010555456314998652936) (lf 117112149942421) (lf 117112149942421)) (lf 3359035)) (node (node (lf 1302663) (lf 954846692342661144) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 9150566945342316298294) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 936830091722801172) (lf 1826911) (lf 1826911)) (lf 837753102903230488)) (node (node (lf 118209782210711) (lf 13691240476) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 16712016103) (lf 855775193363628070) (lf 16712016103) (lf 16712016103)) (lf 981883684142137396)) (node (node (lf 14966841503) (lf 119860459044954) (lf 14966841503) (lf 14966841503)) (node (lf 1486230763019452426) (lf 981902374967394390) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 17181671612) (lf 1117002668079775816))) (node (node (node (lf 4630814725) (lf 7379508360984463310872) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 9150593965840568942644) (lf 4228259887) (lf 4228259887)) (node (lf 135254360342678) (lf 8560172030501967134728) (lf 135254360342678) (lf 135254360342678)) (lf 3391829)) (node (node (lf 10805715085) (lf 119858310889500) (lf 10805715085) (lf 10805715085)) (node (lf 1581237) (lf 7822320309438543102010) (lf 1581237) (lf 1581237)) (node (lf 122610245099727) (lf 792716002487304214) (lf 122610245099727) (lf 122610245099727)) (lf 98965106622492)) (node (node (lf 88520954929301) (lf 1117015860944044060) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624713411) (lf 1117004871196672072) (lf 13624713411) (lf 13624713411)) (node (lf 8523735143) (lf 999895880608301104) (lf 8523735143) (lf 8523735143)) (lf 900819990360948790)) (node (node (lf 8265006124671624741008) (lf 1008926174841929818) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 990906280989769924) (lf 5534653800828964536328) (lf 990906280989769924) (lf 990906280989769924)) (lf 3178761) (lf 981901276328181844))) (node (node (node (lf 1122439) (lf 7379535382582227583000) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 918839889314185270) (lf 1450033) (lf 1450033)) (node (lf 8120868937) (lf 693631313126834188) (lf 8120868937) (lf 8120868937)) (lf 3440993)) (node (node (lf 10403111059) (lf 864791188308672540) (lf 10403111059) (lf 10403111059)) (node (lf 11584834533905444192282) (lf 954865384040333370) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 141302345490593) (lf 7231979445490303877146) (lf 141302345490593) (lf 141302345490593)) (lf 100067101294603)) (node (node (lf 120409073868947) (lf 963870387358842934) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289221) (lf 9150593976835685220424) (lf 117111747289221) (lf 117111747289221)) (node (lf 679987) (lf 1044949469739221062) (lf 679987) (lf 679987)) (lf 963872583899070522)) (node (node (lf 11611185285) (lf 8486322028001467220020) (lf 11611185285) (lf 11611185285)) (node (lf 16040845519) (lf 7674512142180183867400) (lf 16040845519) (lf 16040845519)) (lf 3211543) (lf 117656200593419))) (node (node (node (lf 1663115) (lf 7822320290746845429784) (lf 1663115) (lf 1663115)) (node (lf 12550856883) (lf 954875283403079734) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224209946) (lf 675621312663830548) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3187075)) (node (node (lf 117108257235091) (lf 900825483422728220) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 7896107289032050409536) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 855771894828744736) (lf 61029942616135) (lf 61029942616135)) (lf 126455380754443)) (node (node (lf 4228128799) (lf 963875884916981824) (lf 4228128799) (lf 4228128799)) (node (lf 5436416069) (lf 1117019165116268646) (lf 5436416069) (lf 5436416069)) (lf 7986667575) (lf 1008911878707740736)) (node (node (lf 1450151) (lf 8265006135112823734324) (lf 1450151) (lf 1450151)) (node (lf 1728595) (lf 8559982879317617229832) (lf 1728595) (lf 1728595)) (lf 3227941) (lf 1117019159478976523)))) (node (node (node (node (lf 1335443) (lf 864785696656195608) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 9150539922645040398388) (lf 103915460059301) (lf 103915460059301)) (node (lf 117112082825364) (lf 8560081958509419560968) (lf 117112082825364) (lf 117112082825364)) (lf 3522875)) (node (node (lf 1695903) (lf 8265123213309972791320) (lf 1695903) (lf 1695903)) (node (lf 12282388631) (lf 9150620988537844842550) (lf 12282388631) (lf 12282388631)) (node (lf 69825498701911) (lf 8781587009179482718228) (lf 69825498701911) (lf 69825498701911)) (lf 112160387686424)) (node (node (lf 7896026205551422750854) (lf 1035944469373550620) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047604256) (lf 9150548936441364922432) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16712016103) (lf 882796791127900198) (lf 16712016103) (lf 16712016103)) (lf 1035926877187244043)) (node (node (lf 53328528777241) (lf 13691617406) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758980291) (lf 1035945570495938646) (lf 13758980291) (lf 13758980291)) (lf 1720444884026638398) (lf 116561923440651))) (node (node (node (lf 13221568645) (lf 8043591147639215128600) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 1116991672091082804) (lf 7449468971) (lf 7449468971)) (node (lf 5839167561) (lf 999873890375745544) (lf 5839167561) (lf 5839167561)) (lf 3178841)) (node (node (lf 14026940553) (lf 819754091852234780) (lf 14026940553) (lf 14026940553)) (node (lf 16711590041) (lf 8486403096093294919738) (lf 16711590041) (lf 16711590041)) (node (lf 1008928926708973726) (lf 882787995034877974) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 102258473926667)) (node (node (lf 10805780629) (lf 900818893063913524) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 131407076245678) (lf 999903577189695550) (lf 131407076245678) (lf 131407076245678)) (lf 954863182198259723)) (node (node (lf 2886000675) (lf 123156846067808) (lf 2886000675) (lf 2886000675)) (node (lf 990906280989720716) (lf 630578719320277000) (lf 990906280989720716) (lf 990906280989720716)) (lf 3326217) (lf 1035944469373550603))) (node (node (node (lf 79791760533807327459983364) (lf 8264979098121896673304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686289) (lf 8265006136212335362102) (lf 11879686289) (lf 11879686289)) (node (lf 6510157849) (lf 8560009903114404757516) (lf 6510157849) (lf 6510157849)) (lf 3457383)) (node (node (lf 14161240211) (lf 963870381587218460) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221098) (lf 9150548933142830039098) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1013431976714698912) (lf 936833390257684506) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 109962706092039)) (node (node (lf 981886983751221386) (lf 100067101884470) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630151028807) (lf 981901280690258004) (lf 56630151028807) (lf 56630151028807)) (node (lf 1728691) (lf 8781695136252470034526) (lf 1728691) (lf 1728691)) (lf 1116994971229945914)) (node (node (lf 12148121765) (lf 7379535397975390371892) (lf 12148121765) (lf 12148121765)) (node (lf 114912858317001) (lf 5903633718300100444168) (lf 114912858317001) (lf 114912858317001)) (lf 3326231) (lf 1117012563415990362))) (node (node (node (lf 1206980094170578948) (lf 9150485864056349065240) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12550824083) (lf 1117004869988712502) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 7010483405318030360596) (lf 122610245001371) (lf 122610245001371)) (lf 3383707)) (node (node (lf 810731505810817156) (lf 1008911876090232860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956079) (lf 9150485886046581620800) (lf 69823350956079) (lf 69823350956079)) (node (lf 108203214782563847118798918) (lf 882793492593016864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 11543830654)) (node (node (lf 6375596059) (lf 1116998272247857216) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 9150548947436481200212) (lf 57729259970569) (lf 57729259970569)) (lf 16577781975) (lf 1116998268757737483)) (node (node (lf 1351817) (lf 918844287226544180) (lf 1351817) (lf 1351817)) (node (lf 14698586323) (lf 7674566185375712411656) (lf 14698586323) (lf 14698586323)) (lf 3162411) (lf 136347898544139))))) (node (node (node (node (node (lf 548869) (lf 864774695634042904) (lf 548869) (lf 548869)) (node (lf 1044931881714614408) (lf 8486403092794760036404) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430134419) (lf 7674584199774221926408) (lf 14430134419) (lf 14430134419)) (lf 3424565)) (node (node (lf 81605370723245044590002182) (lf 1008918476918358040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387137825643986964) (lf 9150539923744552026166) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305051) (lf 7010555462912068419604) (lf 15101305051) (lf 15101305051)) (lf 105562176487435)) (node (node (lf 1237015) (lf 963880277192015900) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 1008918479602712640) (lf 106115691405471) (lf 106115691405471)) (node (lf 135255501365414) (lf 999887084515278880) (lf 135255501365414) (lf 135255501365414)) (lf 900818890580885556)) (node (node (lf 10805829783) (lf 981894681473007688) (lf 10805829783) (lf 10805829783)) (node (lf 128107132035269) (lf 981901275455766612) (lf 128107132035269) (lf 128107132035269)) (lf 206716307161192) (lf 954873081225707592))) (node (node (node (lf 872488965) (lf 981879286968041496) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 9150548929844295155764) (lf 103915460010125) (lf 103915460010125)) (node (lf 7986733143) (lf 8191210127429340741640) (lf 7986733143) (lf 7986733143)) (lf 3506497)) (node (node (lf 3288473613) (lf 1008889887871205400) (lf 3288473613) (lf 3288473613)) (node (lf 16711606453) (lf 7822284280641524072506) (lf 16711606453) (lf 16711606453)) (node (lf 105784551419033653416149022) (lf 7010483406417541988374) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1035911486239457304)) (node (node (lf 18143619768329) (lf 1035945568885194780) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557105825) (lf 8486511185782886891584) (lf 106115557105825) (lf 106115557105825)) (node (lf 16712016073) (lf 8781650069469870669862) (lf 16712016073) (lf 16712016073)) (lf 98965107228724)) (node (node (lf 123705863954585) (lf 1117009267364134996) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082885) (lf 9150621008329054142554) (lf 114912724082885) (lf 114912724082885)) (lf 3162371) (lf 126457528508518))) (node (node (node (lf 13221666949) (lf 6863008534118911098904) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 7896044233139708969014) (lf 12819243183) (lf 12819243183)) (node (lf 6510272537) (lf 8560226073697495678984) (lf 6510272537) (lf 6510272537)) (lf 3440987)) (node (node (lf 1204243) (lf 963869282075574300) (lf 1204243) (lf 1204243)) (node (lf 1116998272919437464) (lf 1008918479200059450) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6510338129) (lf 1071939182068809750) (lf 6510338129) (lf 6510338129)) (lf 126450682527755)) (node (node (lf 50031738724379) (lf 1116991675178090548) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758931139) (lf 8486466154184659615816) (lf 13758931139) (lf 13758931139)) (node (lf 860241) (lf 8781695118660283990078) (lf 860241) (lf 860241)) (lf 1116992771199516683)) (node (node (lf 801734203301724323) (lf 7084369478396991160372) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7449731143) (lf 6051198663690790535176) (lf 7449731143) (lf 7449731143)) (lf 3211535) (lf 981902375571374166))) (node (node (node (lf 106507) (lf 7822284261949826400280) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 7822320307239519846454) (lf 3959857203) (lf 3959857203)) (node (lf 12691900401952093700120) (lf 909804095509413900) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3252619)) (node (node (lf 46731190542357) (lf 900822184887795740) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559227) (lf 9150593969139103825978) (lf 12953559227) (lf 12953559227)) (node (lf 6913024067) (lf 747685503771656224) (lf 6913024067) (lf 6913024067)) (lf 13691617419)) (node (node (lf 10477894764999764770828) (lf 981886984891613242) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535120453701) (lf 1008923977966157910) (lf 44535120453701) (lf 44535120453701)) (lf 8121147479) (lf 112163072041024)) (node (node (lf 10846928735012479320070) (lf 8264979113515059462196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085524113) (lf 7674521149379438624776) (lf 123709085524113) (lf 123709085524113)) (lf 3440925) (lf 1035951068658057312)))) (node (node (node (node (lf 1138821) (lf 1008889885857382424) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 1008918478797406260) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 8191102041038283653128) (lf 1744981) (lf 1744981)) (lf 3408183)) (node (node (lf 1695889) (lf 8265096191712208519192) (lf 1695889) (lf 1695889)) (node (lf 846776247694688404) (lf 8486466144289054965814) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101305037) (lf 855765297758978068) (lf 15101305037) (lf 15101305037)) (lf 94568200732683)) (node (node (lf 84023517546408279848181766) (lf 109959619084316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864796144299262110) (lf 8043735284817523802176) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7047274569) (lf 747687702794911780) (lf 7047274569) (lf 7047274569)) (lf 963869285364187188)) (node (node (lf 12819095707) (lf 109962706534472) (lf 12819095707) (lf 12819095707)) (node (lf 127556839309448) (lf 1035944470984310868) (lf 127556839309448) (lf 127556839309448)) (lf 2105565) (lf 1035937874518523976))) (node (node (node (lf 2483134469) (lf 6715425574329711493144) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 9150566944242804670516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135254830145746) (lf 7453367386077380771848) (lf 135254830145746) (lf 135254830145746)) (lf 3342663)) (node (node (lf 5436088337) (lf 109962706092060) (lf 5436088337) (lf 5436088337)) (node (lf 1499289) (lf 8486367067296275890234) (lf 1499289) (lf 1499289)) (node (lf 123710025195679) (lf 738672806958759958) (lf 123710025195679) (lf 123710025195679)) (lf 83571944439832)) (node (node (lf 2214797333) (lf 1035947767908483100) (lf 2214797333) (lf 2214797333)) (node (lf 5033730115) (lf 1035933475868033088) (lf 5033730115) (lf 5033730115)) (node (lf 15973564586) (lf 855780690921766960) (lf 15973564586) (lf 15973564586)) (lf 837769590141796363)) (node (node (lf 1008894837821472912) (lf 1035945573582946390) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724033677) (lf 1117015861346893920) (lf 114912724033677) (lf 114912724033677)) (lf 3449251) (lf 13691314302))) (node (node (node (lf 188423) (lf 8486322012608304431128) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 9150422830154240180278) (lf 16040452267) (lf 16040452267)) (node (lf 6510256201) (lf 666609715362562060) (lf 6510256201) (lf 6510256201)) (lf 3318163)) (node (node (lf 10403094675) (lf 1116991671687872540) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 8043735281518988918842) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025212113) (lf 738675005982015514) (lf 123710025212113) (lf 123710025212113)) (lf 98967590330420)) (node (node (lf 85232590831888008332066826) (lf 900819992575541302) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295834821) (lf 8486484168583169130568) (lf 14295834821) (lf 14295834821)) (node (lf 974947) (lf 8560226106682844512324) (lf 974947) (lf 974947)) (lf 112162668757003)) (node (node (lf 1351843) (lf 7896026217641687826484) (lf 1351843) (lf 1351843)) (node (lf 16040730831) (lf 7231790284410349322248) (lf 16040730831) (lf 16040730831)) (lf 3195157) (lf 1117010364392734806))) (node (node (node (lf 1155211) (lf 9150449835259330035736) (lf 1155211) (lf 1155211)) (node (lf 12550840499) (lf 8486403093894271664182) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 5903633724897170210836) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 46732801187861) (lf 1008908577555300380) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 1116994970625966138) (lf 12953559213) (lf 12953559213)) (node (lf 1605796) (lf 792721500045443104) (lf 1605796) (lf 1605796)) (lf 117659287601163)) (node (node (lf 1279039888305586188) (lf 900825490133680192) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120453641) (lf 1117012568046501978) (lf 44535120453641) (lf 44535120453641)) (lf 8523800631) (lf 963875882433953856)) (node (node (lf 15503646887) (lf 918839889179967540) (lf 15503646887) (lf 15503646887)) (node (lf 1008921229322190992) (lf 7231817306008113594376) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244321) (lf 123154363039840)))) (node (node (node (node (lf 1204359) (lf 810742501127651352) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 8043735278220454035508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330671253) (lf 7231916385199915925512) (lf 121510330671253) (lf 121510330671253)) (lf 3391803)) (node (node (lf 1433735) (lf 8265105198911463276568) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 981884782781349942) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 999880487445512212) (lf 53332690034775) (lf 53332690034775)) (lf 864774700399067160)) (node (node (lf 6715326495144419672198) (lf 963886874261880860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356162593) (lf 954868682575216704) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638257865) (lf 8191210143922015158310) (lf 15638257865) (lf 15638257865)) (lf 1008905279020367879)) (node (node (lf 1318945) (lf 123158993928288) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 9150593984532266614870) (lf 120410416455883) (lf 120410416455883)) (lf 1720444884563640414) (lf 109960223506504))) (node (node (node (lf 9463472261) (lf 918833290231054360) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 1008905281033994292) (lf 7449485359) (lf 7449485359)) (node (lf 135254830145686) (lf 8781532959386884407304) (lf 135254830145686) (lf 135254830145686)) (lf 3424597)) (node (node (lf 11879456909) (lf 123156845821980) (lf 11879456909) (lf 11879456909)) (node (lf 12953493657) (lf 7896107285733515526202) (lf 12953493657) (lf 12953493657)) (node (lf 122610245099679) (lf 855766397270605846) (lf 122610245099679) (lf 122610245099679)) (lf 98959536390155)) (node (node (lf 10268893333) (lf 123153758814236) (lf 10268893333) (lf 10268893333)) (node (lf 14161584323) (lf 112163608838216) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 1044931877553094704) (lf 69826438291535) (lf 69826438291535)) (lf 112162400952374)) (node (node (lf 1008911880453030032) (lf 1117012565899018330) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 936861435992506508) (lf 5682227753418909384712) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211529) (lf 1008922873824018516))) (node (node (node (lf 1237127) (lf 918836588765986840) (lf 1237127) (lf 1237127)) (node (lf 4362477585) (lf 7822284278442500816950) (lf 4362477585) (lf 4362477585)) (node (lf 5704851481) (lf 7010483400919983849484) (lf 5704851481) (lf 5704851481)) (lf 3490145)) (node (node (lf 12013723795) (lf 900819985864507420) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 8043744288718243676218) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890896033) (lf 8191210137324945391642) (lf 123709890896033) (lf 123709890896033)) (lf 102266124582923)) (node (node (lf 837756402512576650) (lf 981884785868357686) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13758931077) (lf 1008916276150272072) (lf 13758931077) (lf 13758931077)) (node (lf 1666396739890462770) (lf 1044957166320730182) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981886979388424203)) (node (node (lf 1417381) (lf 9150404814656219037748) (lf 1417381) (lf 1417381)) (node (lf 1712209) (lf 8191020976244990836744) (lf 1712209) (lf 1712209)) (lf 3227927) (lf 117657073336406))) (node (node (node (lf 1155085) (lf 7896107267041817853976) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 963882482657837110) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 5903651739295679725588) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3219847)) (node (node (lf 117110136283283) (lf 112163071459356) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244535) (lf 8043681241621995257920) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 7674701306558673305632) (lf 61029942616103) (lf 61029942616103)) (lf 136350985674872)) (node (node (lf 6375612447) (lf 981890283426496576) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 136353133084792) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791) (lf 1008911878976176192)) (node (node (lf 1368201) (lf 8486367063997741006900) (lf 1368201) (lf 1368201)) (node (lf 6107603027) (lf 6493974564656153624584) (lf 6107603027) (lf 6107603027)) (lf 3211559) (lf 1117019160754192486)))) (node (node (node (node (lf 1597587) (lf 900814493675225112) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 954862085505450036) (lf 95119232770189) (lf 95119232770189)) (node (lf 990909030104334484) (lf 8781442887394336833544) (lf 990909030104334484) (lf 990909030104334484)) (lf 3350935)) (node (node (lf 1695919) (lf 9150566928849641881624) (lf 1695919) (lf 1695919)) (node (lf 12819292311) (lf 1035927978309894198) (lf 12819292311) (lf 12819292311)) (node (lf 69825364451415) (lf 7010456384819777716246) (lf 69825364451415) (lf 69825364451415)) (lf 954846692946640920)) (node (node (lf 1253401) (lf 1117009263874179100) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 963875881829974080) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638257865) (lf 936839987327451174) (lf 15638257865) (lf 15638257865)) (lf 1116991671687872519)) (node (node (lf 53330676293661) (lf 963886880033259604) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698520779) (lf 1117010363788755030) (lf 14698520779) (lf 14698520779)) (lf 17249018081) (lf 117661435486294))) (node (node (node (lf 10000375941) (lf 8264952076524132401176) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 7084387493895012302902) (lf 4228243495) (lf 4228243495)) (node (lf 8120885333) (lf 1044909887320539144) (lf 8120885333) (lf 8120885333)) (lf 3227993)) (node (node (lf 11879587985) (lf 864790088797028380) (lf 11879587985) (lf 11879587985)) (node (lf 1581209) (lf 9150485882748046737466) (lf 1581209) (lf 1581209)) (node (lf 1008928926708908190) (lf 909809593067552790) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 13690437643)) (node (node (lf 10268876937) (lf 112162267037748) (lf 10268876937) (lf 10268876937)) (node (lf 46734143692867) (lf 8486457146985404858440) (lf 46734143692867) (lf 46734143692867)) (node (lf 909417) (lf 1044939574134489150) (lf 909417) (lf 909417)) (lf 963870384875814966)) (node (node (lf 11476967587) (lf 1117019162968784998) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 7674476113383164837896) (lf 5436465227) (lf 5436465227)) (lf 3178765) (lf 1117009264881107028))) (node (node (node (lf 10268844169) (lf 8486340027006813945880) (lf 10268844169) (lf 10268844169)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967193) (lf 747674508655378444) (lf 8120967193) (lf 8120967193)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 981884780365135900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221082) (lf 963872583295090746) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564941984) (lf 1044919782925189146) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 109962706608200)) (node (node (lf 18143888236565) (lf 864793394579767354) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 1008922878454530132) (lf 56630687899719) (lf 56630687899719)) (lf 16510501042) (lf 1116994970222805003)) (node (node (lf 11611185285) (lf 918836590645035060) (lf 11611185285) (lf 11611185285)) (node (lf 123709085573325) (lf 7010438362724686807048) (lf 123709085573325) (lf 123709085573325)) (lf 3195163) (lf 1117012562409111563))) (node (node (node (lf 112711552868493) (lf 900803496814116888) (lf 112711552868493) (lf 112711552868493)) (node (lf 6863008549520194945170) (lf 112162400878646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999920078253867210) (lf 720657308937617428) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408255)) (node (node (lf 954846693886673028) (lf 1035933474257109020) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148527) (lf 900825487046672448) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726957799) (lf 7674728328156437577760) (lf 135805726957799) (lf 135805726957799)) (lf 11543756811)) (node (node (lf 4228112407) (lf 105564660023360) (lf 4228112407) (lf 4228112407)) (node (lf 7047094345) (lf 963886876946251860) (lf 7047094345) (lf 7047094345)) (lf 16577781943) (lf 1116998270033264704)) (node (node (lf 1908901) (lf 7822320306140008218676) (lf 1908901) (lf 1908901)) (node (lf 14295916739) (lf 8191075019440519381000) (lf 14295916739) (lf 14295916739)) (lf 3195179) (lf 94568200765464))))) (node (node (node (node (node (lf 286739) (lf 900803493189877784) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 9150485879449511854132) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 7231871349203642138632) (lf 14698569923) (lf 14698569923)) (lf 3506485)) (node (node (lf 1187975) (lf 1117004867975446552) (lf 1187975) (lf 1187975)) (node (lf 169328347742228) (lf 954863185017077814) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853205) (lf 792714902975676436) (lf 14832853205) (lf 14832853205)) (lf 13691314187)) (node (node (lf 47832447000599) (lf 1008916274136809500) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084410014100092207262) (lf 1117004870659801152) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135255904018598) (lf 1044923081460072480) (lf 135255904018598) (lf 135255904018598)) (lf 112162266054667)) (node (node (lf 12819112095) (lf 1008916279237279816) (lf 12819112095) (lf 12819112095)) (node (lf 114912455598217) (lf 9150593983432754987092) (lf 114912455598217) (lf 114912455598217)) (lf 16712130793) (lf 963880280480464968))) (node (node (node (lf 1409359877) (lf 1008900884732313624) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123812) (lf 963869284760207412) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376054807) (lf 8560145008904202862600) (lf 6376054807) (lf 6376054807)) (lf 3522881)) (node (node (lf 2214731785) (lf 1035911485635477528) (lf 2214731785) (lf 2214731785)) (node (lf 1581239) (lf 7896071256936496496698) (lf 1581239) (lf 1581239)) (node (lf 105785658228184424395685918) (lf 720658408449245206) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1116976279532273688)) (node (node (lf 2214797335) (lf 1117010363385823260) (lf 2214797335) (lf 2214797335)) (node (lf 12953460897) (lf 9150593972437638709312) (lf 12953460897) (lf 12953460897)) (node (lf 16040681643) (lf 792726997603581994) (lf 16040681643) (lf 16040681643)) (lf 98964502642699)) (node (node (lf 123705863905425) (lf 116559776301140) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912724082829) (lf 1035947769519194202) (lf 114912724082829) (lf 114912724082829)) (lf 3195139) (lf 126457528238091))) (node (node (node (lf 13221798021) (lf 7084369463003828371480) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 8043618185729653817398) (lf 16040468655) (lf 16040468655)) (node (lf 8120885321) (lf 8560289124092278980616) (lf 8120885321) (lf 8120885321)) (lf 3490139)) (node (node (lf 1543675923) (lf 981883680853491740) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1117004870257147962) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 8191291199919214952470) (lf 6510338081) (lf 6510338081)) (lf 136348502523932)) (node (node (lf 50031738740763) (lf 98967590256692) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295802051) (lf 9150548940839411433544) (lf 14295802051) (lf 14295802051)) (node (lf 860209) (lf 936856480001867844) (lf 860209) (lf 860209)) (lf 100064618856502)) (node (node (lf 1351717) (lf 7379517383576880857140) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 6124985639985762959368) (lf 7449862223) (lf 7449862223)) (lf 3244303) (lf 1008923973335646294))) (node (node (node (lf 221195) (lf 7896071238244798824472) (lf 221195) (lf 221195)) (node (lf 3557187619) (lf 7896107283534492270646) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449786056728) (lf 936825693676290060) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3375481)) (node (node (lf 29138736029701) (lf 112162668757020) (lf 29138736029701) (lf 29138736029701)) (node (lf 12685107381) (lf 1008908579568877626) (lf 12685107381) (lf 12685107381)) (node (lf 15637979301) (lf 7674593220167616217120) (lf 15637979301) (lf 15637979301)) (lf 116559776374868)) (node (node (lf 1279039888305635348) (lf 1008908582655885370) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4899528773) (lf 1035945575730430038) (lf 4899528773) (lf 4899528773)) (lf 8121147447) (lf 112163071459339)) (node (node (lf 10847144907794593103878) (lf 9150422829054728552500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1008921229322191048) (lf 8191029983444245594120) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3490077) (lf 1035951066443415563)))) (node (node (node (node (lf 1204357) (lf 1035911484024258584) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 1117004869854494772) (lf 11611234467) (lf 11611234467)) (node (lf 5704818709) (lf 6494019600652427411464) (lf 5704818709) (lf 5704818709)) (lf 3424567)) (node (node (lf 1302667) (lf 8486457120597125791768) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 963870384271835190) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 7674701299961603538964) (lf 14832804045) (lf 14832804045)) (lf 810731504870522904)) (node (node (lf 118207768879251) (lf 116561923440668) (lf 118207768879251) (lf 118207768879251)) (node (lf 864796144030826654) (lf 8265096213702441074752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66527500755017) (lf 936838887815823396) (lf 66527500755017) (lf 66527500755017)) (lf 963869282075574283)) (node (node (lf 14966579355) (lf 116561924161620) (lf 14966579355) (lf 14966579355)) (node (lf 127557309112456) (lf 1117009264277127252) (lf 127557309112456) (lf 127557309112456)) (lf 2105533) (lf 1035937872303685643))) (node (node (node (lf 4630618117) (lf 6862999526919656341528) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 981883683269722164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122060220809366) (lf 7674728314962298044424) (lf 122060220809366) (lf 122060220809366)) (lf 3244363)) (node (node (lf 5436219409) (lf 13691617308) (lf 5436219409) (lf 5436219409)) (node (lf 2039991) (lf 9150449853951027707962) (lf 2039991) (lf 2039991)) (node (lf 123710025162959) (lf 747680006213517334) (lf 123710025162959) (lf 123710025162959)) (lf 11543830556)) (node (node (lf 1677893641) (lf 1117012562409111580) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 1116998269160849472) (lf 5033746499) (lf 5033746499)) (node (lf 1654954) (lf 882802288686039088) (lf 1654954) (lf 1654954)) (lf 864791188308672523)) (node (node (lf 1008911880453079192) (lf 1117010366875762774) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 121510062301325) (lf 1117019159881777254) (lf 121510062301325) (lf 121510062301325)) (lf 3547567) (lf 963886877550231636))) (node (node (node (lf 319495) (lf 819738703521300504) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 837769594705231926) (lf 12819226791) (lf 12819226791)) (node (lf 8120967253) (lf 675616914617319436) (lf 8120967253) (lf 8120967253)) (lf 3342687)) (node (node (lf 12013707411) (lf 98964502642716) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814563866) (lf 8265096210403906191418) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490641) (lf 747682205236772890) (lf 141302345490641) (lf 141302345490641)) (lf 98967589650443)) (node (node (lf 85232590957989897410068490) (lf 112162401255478) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490495621) (lf 9150566955237920948296) (lf 13490495621) (lf 13490495621)) (node (lf 974931) (lf 1044946171204288582) (lf 974931) (lf 974931)) (lf 954865384644313146)) (node (node (lf 11611185315) (lf 8043600170231632674868) (lf 11611185315) (lf 11611185315)) (node (lf 14966972619) (lf 666607516339306504) (lf 14966972619) (lf 14966972619)) (lf 3227925) (lf 1117010363385823243))) (node (node (node (lf 1269899) (lf 864774699795087384) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 9150485880549023481910) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 6493929535256949604372) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473785)) (node (node (lf 46732801122309) (lf 1116994970222805020) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058221) (lf 918844288031850560) (lf 12685058221) (lf 12685058221)) (node (lf 15570862244) (lf 7674638256163890004000) (lf 15570862244) (lf 15570862244)) (lf 119858310889483)) (node (node (lf 2214846491) (lf 112163072344128) (lf 2214846491) (lf 2214846491)) (node (lf 7047028807) (lf 1117015866581385312) (lf 7047028807) (lf 7047028807)) (lf 7986798679) (lf 963875882702389312)) (node (node (lf 8486322024707295297670) (lf 7822284277342989189172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229322158224) (lf 693629114103578632) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3277089) (lf 123154631475296)))) (node (node (node (node (lf 1597575) (lf 819749700382408728) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 8265096207105371308084) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960574963908) (lf 792708305905909768) (lf 120960574963908) (lf 120960574963908)) (lf 3440955)) (node (node (lf 1695879) (lf 9150548914451132366872) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 9150593966940080570422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034767) (lf 1044916484390305812) (lf 53332690034767) (lf 53332690034767)) (lf 900803497418096664)) (node (node (lf 7895918115861830975622) (lf 981901273039798300) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 175926223028272) (lf 8043744292016778559552) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908967) (lf 8560145025396877279270) (lf 1908967) (lf 1908967)) (lf 1008905281637974068)) (node (node (lf 35736342749213) (lf 126457528811622) (lf 35736342749213) (lf 35736342749213)) (node (lf 13893214411) (lf 1008923972731666518) (lf 13893214411) (lf 13893214411)) (lf 1720444884563640382) (lf 109959619084299))) (node (node (node (lf 10000343173) (lf 7822230218754297856024) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 9150620987438333214772) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 909801896486158344) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490133)) (node (node (lf 14026940557) (lf 136350985551900) (lf 14026940557) (lf 14026940557)) (node (lf 1482905) (lf 8043681238323460374586) (lf 1482905) (lf 1482905)) (node (lf 1008928926708973774) (lf 8191210135125922136086) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 100059182235655)) (node (node (lf 10805780631) (lf 1117019159478976540) (lf 10805780631) (lf 10805780631)) (node (lf 14161633475) (lf 7896161336625625464904) (lf 14161633475) (lf 14161633475)) (node (lf 16040911055) (lf 882809985267433534) (lf 16040911055) (lf 16040911055)) (lf 112162400288779)) (node (node (lf 2617548835) (lf 119858311184474) (lf 2617548835) (lf 2617548835)) (node (lf 990906280989769868) (lf 5903588682303826657288) (lf 990906280989769868) (lf 990906280989769868)) (lf 3227913) (lf 1008922874092453972))) (node (node (node (lf 1368199) (lf 7822257240352062128152) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 7896071254737473241142) (lf 11879702701) (lf 11879702701)) (node (lf 8120868889) (lf 720652910891106316) (lf 8120868889) (lf 8120868889)) (lf 3514795)) (node (node (lf 14161207443) (lf 112162400288796) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 8265105217603160948794) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345375905) (lf 882790194058133530) (lf 141302345375905) (lf 141302345375905)) (lf 105564660097088)) (node (node (lf 981871590588432522) (lf 1008906383632629814) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295801989) (lf 1035937873914544200) (lf 14295801989) (lf 14295801989)) (node (lf 2023635) (lf 1071978764487606342) (lf 2023635) (lf 2023635)) (lf 1008908580441292858)) (node (node (lf 1482917) (lf 819754096684089396) (lf 1482917) (lf 1482917)) (node (lf 5436465225) (lf 8559955857719852957704) (lf 5436465225) (lf 5436465225)) (lf 3277079) (lf 1008926172627337306))) (node (node (node (lf 9887580933094851559428) (lf 8043681219631762702360) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 981896881167351862) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350171) (lf 7010456383720266088468) (lf 122610379350171) (lf 122610379350171)) (lf 3416479)) (node (node (lf 117108257235077) (lf 954868679756480540) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956091) (lf 8265042170506912530496) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273252903) (lf 8191210140623480274976) (lf 57731273252903) (lf 57731273252903)) (lf 136350985551883)) (node (node (lf 2080595991) (lf 1008911881190768704) (lf 2080595991) (lf 2080595991)) (node (lf 7047028805) (lf 8265105231896812109908) (lf 7047028805) (lf 7047028805)) (lf 16712130775) (lf 1035933474257109003)) (node (node (lf 1908903) (lf 9150449850652492824628) (lf 1908903) (lf 1908903)) (node (lf 6107619411) (lf 7231844327605877866504) (lf 6107619411) (lf 6107619411)) (lf 3260711) (lf 126452293746699)))) (node (node (node (node (lf 1597603) (lf 112161730002968) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 8043744285419708792884) (lf 103915460059277) (lf 103915460059277)) (node (lf 120960574849172) (lf 7231979435594699227144) (lf 120960574849172) (lf 120960574849172)) (lf 3375425)) (node (node (lf 7600842271574581133446) (lf 981868290106933272) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 1116992771602710582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 693636810684973078) (lf 69825364451407) (lf 69825364451407)) (lf 954846689523597323)) (node (node (lf 18143619768341) (lf 116556688949276) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575613) (lf 8265123235300205346880) (lf 12953575613) (lf 12953575613)) (node (lf 16712016073) (lf 999890383050162214) (lf 16712016073) (lf 16712016073)) (lf 1116991672695062580)) (node (node (lf 35736342700049) (lf 981901278542774356) (lf 35736342700049) (lf 35736342700049)) (node (lf 14698537163) (lf 8486511200076538052698) (lf 14698537163) (lf 14698537163)) (lf 17249018049) (lf 117661435084811))) (node (node (node (lf 11074117765) (lf 8486313005409049673752) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 7379535399074901999670) (lf 7449468967) (lf 7449468967)) (node (lf 5839167513) (lf 7674755336560062316552) (lf 5839167513) (lf 5839167513)) (lf 3342681)) (node (node (lf 14027071633) (lf 900818886352863260) (lf 14027071633) (lf 14027071633)) (node (lf 2040001) (lf 900822188511789114) (lf 2040001) (lf 2040001)) (node (lf 1008928926440472734) (lf 936831191234428950) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 116557292929052)) (node (node (lf 10805780617) (lf 954862088592457780) (lf 10805780617) (lf 10805780617)) (node (lf 1459205866317692932) (lf 9150539933640156676168) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 909393) (lf 1071961172301365310) (lf 909393) (lf 909393)) (lf 1008906381149601846)) (node (node (lf 12013838499) (lf 126455380951142) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 5534689829625983565832) (lf 5302214727) (lf 5302214727)) (lf 3195149) (lf 1117009263874179083))) (node (node (node (lf 13490135177) (lf 9150422813661565763608) (lf 13490135177) (lf 13490135177)) (node (lf 864788446912544912) (lf 9150449851752004452406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120770585) (lf 765688907164893196) (lf 8120770585) (lf 8120770585)) (lf 3482023)) (node (node (lf 1220629) (lf 1116992771199516700) (lf 1220629) (lf 1220629)) (node (lf 855787295844155546) (lf 9150566947541339553850) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9445746397716005126304) (lf 738678304516898848) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 109962706092043)) (node (node (lf 18143888236557) (lf 900822191598796858) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 1035944476218802260) (lf 56630687883331) (lf 56630687883331)) (lf 2023543) (lf 102263037575179)) (node (node (lf 1368103) (lf 7822257255745224917044) (lf 1368103) (lf 1368103)) (node (lf 123709085573321) (lf 7231799291609604079624) (lf 123709085573321) (lf 123709085573321)) (lf 3244315) (lf 1117012563684425818))) (node (node (node (lf 112711552835717) (lf 954875281389813784) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 8043735279319965663286) (lf 1482805) (lf 1482805)) (node (lf 999920078253867162) (lf 7010510426915794632724) (lf 999920078253867162) (lf 999920078253867162)) (lf 3441023)) (node (node (lf 954862087250813074) (lf 1116998268757737500) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823216705591) (lf 954875284074168384) (lf 69823216705591) (lf 69823216705591)) (node (lf 135255904026855) (lf 8560172043696106668064) (lf 135255904026855) (lf 135255904026855)) (lf 819754091852234763)) (node (node (lf 6375596055) (lf 112163609215048) (lf 6375596055) (lf 6375596055)) (node (lf 5436416009) (lf 8265123246295321624660) (lf 5436416009) (lf 5436416009)) (lf 16577650871) (lf 105562176995392)) (node (node (lf 1450121) (lf 7896107282434980642868) (lf 1450121) (lf 1450121)) (node (lf 14295916691) (lf 8560009900915381501960) (lf 14295916691) (lf 14295916691)) (lf 3244331) (lf 810731499300290584))))))
set_option maxRecDepth 524288 in
private def p23072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30a2697c37106f234ba714c0350105389e259840108f938960c580d302a911e623c85f689c313842c684da821305f414981089c47100424284a908f938860668e1f8306055270ec15502b2036c23e4e1b813a0faa164c2930592175c0f24d6d8526031c6b685d702110cd619a83589c330fe420b4e17884e042a70ac3f508dd384e2d481c89c2313440d94e0f826a03ea2f7c19102290c16182809e8013068c2f780089c1b0fe46df4e0b8196046a2e0c5cf0b81377e6ef81a29c1309941654e07891e1062702cd8106b1378614086030c420c5a6e9c4c90345374611285928ce706540a045cb821617442e54193832619ca0a6c10b1bee05326e2c2510a75370626881b09b13032c08a4d5f807e02cc11280808b6f16dc0254d5d805a17ce0dc85f3041519de3138318866b0cd42ae4675809617ac6e2467384a20c3a336c60b0c0119960db81c88cc735cc1f7465f9baa082a32ec0651ba117e602785f88cb7159c6f046578146374a32ac5091b1119366af8d5c872705c4326400782e2001a09cc0651b8101661bf81388097012c02c405b8096016a0a5c0670295079602781e480f3019403c407b80ca01ea105c06904150536033814c829f019c0a7436180d60e4a028c05106c1042e026810a821b01340864109809a042203bc06500ed18f633686628c1f19b430745e38cee178a314c6650c79173e33285ce8b8719cc2e145a58ce61692313c6290c4d186e314861a8c1318a430445e98c5217a2327c6570ca9191e32b86468c6f195c31b45e78cae179a31fc65f0cb5187630e864e8be3187431f45ef8cba17ba2d3c6750b4d16a633a85f0801316a400445a78b4e00222d2c5a5001135b60278d6c9b8b03240268dc49af315d46de424b80e2092a10dc071043535a605f8d78874701cc1d141ef80ae07ba10ac0710429045602a81148237015408d406180a60182041c06d0105020603680808233015408c411780aa045a2fbc06f1ad1055e037815682ab01bc0aa415b80de056a0e0c057038104ce0c28055026617da701c3ad07d5375e0548dd68bff15dc2c545f38be617fa164c179009e0a4c1644e018802120a6ffc0bf07d537f61e683b68be719942f981c89bf713741f74df9819a00826b8c03b1ae1079e02781e69ba3374403c4dc7835613726b6c2371ad902160428dc70215373614980029b83009403c420980ce0822330c5b70bfd193602581250215170e2e180848bf316ac0f345d9827603f22aac6770cc215522dcc04b00520162003c125014e08c4001c04b0b7219342fc81e5000e000c6e045b9809616e42ec8dcc9bef17542ef45c5801202142e285a68c571994315462d8c3a18b26e8cdd1010937d62db85c0859303240844209859208226f9c3f7092a11c26f8c069041137be17b83169b8719f430ac6770c29088603680b50442370a6f6c66b0c4537ae2b085849b5319f4321c6770c85184e6d486128cd719b433546338cee18ca6f4c265050516c618b85b10c25379e6d982809bcb15ac24d85989bc70994140467b84d60bfc16646798cf619e46db4de184ca0b34309867b0cce16126eec2651bb917f610580850b8a17f22fdc6730bf5377e2f685b78cca16da6ebc04f1bad37761408d9f0599376e33d86129bb336cc2c240b9806e02e26ebc02700b136d66da85848b7f19d42df4dd58cea17f26e7c04f1b9d374e0b7815f010a01dc6e8c5c30ce616f22e3c5c70109373e0dd81e69b9b016400081089b9701cc1e4809e9b93371c04245d58cca17526e3c5d50cca171a2e8c6730ba137160bb81088bbb19d42ee45c58cea17126e1c03f010117de06581148baf175c32e85f69b83042402c85eb8ba219cc2d945cd8bd6172633a85cc8b5717e404285ab0b91056603781589adb06ec0f2430b8ac235b2184c30b01320c226dfc3490c23123c20b45af8b5e18426cfcd9f0c2536f628c858a9b770b342a984709b7305140b34db78ac216626cacd950c2536d61418db38cd2180e33b86028b5b19ac2d68623062d36c62a982828b6316c430f4daf87ea11c26d6c56d0b3136ae0d083189b5316c430f83189b4f0c6414c8da58c3e182e33d860a9b47067418c46058c0a0c642d686229b4319e46cfc67b0c01367613182829b37041c14c46638cc6155231ac66d0c691906320867b0bc1366632386570c31365e33d86409b2b19ec3334d938b5a183c14c4d918bca363e33686048497092c10a419f84aa067c18e465389120e741d943f18cd619b432943e787ce02341f84d8d8ada0be414b4d8b801e00741ac421b837a086c10a4d89827231141b78c389b0f0ba41704d8585da164a09cc37d06d230f205cc053017204e403040918122025c0104d83837e15726c0c48d076d12e60c484b89aff1264265464b8ce6192a6bec48d077506d60438093036106be0da8089035d35ee4bd82e9155d35e62688d7787960fba192c325017a097a6bac2470a7510d621a8557085d35ce26b84d50b2535be26784cd0b2512ee03983331add12de25d809b096d35c602980bb070e01826b7c3a507920e8a1f2c48d0b250f7e1ef83e5013d35b62c285970cce35ae33d86789ad3036c0ab4d6787fa0ffc0104d658aa20a02124c26b05ea0b2a0e0c1c1049207ba6b1c4951ac30fdc2374d5f9abe110c2238af69abf2bcc22c8b189abb2c6c593844115f5) (q (ReplayFast.packedGroup 6 0x3ace7598439089a1e1a759c78908761f1a5feceaf17f9331e7598e971a2a331a759c6a31d2e1a5c68a844d0d39356e04b809300aa12fc6ad84bc9d2f3a5c75987c708b61e1a759c44508921e2274bc6a30d2e11043504d1580aa38fa663ccc708aa11443c44cc78f6a116c3c24bfd97fa015468a8cc7057e0b0c658805519820dc40498087036632a40988e970d4610e434e8097010e014c2928d25871a0d241f64d15857e2ff42148cb102520b0c157809300ae347c04a869105260c3c69d4cb180aa014c5f3842918752ff602a8435012a024c3e38cb11a2a3ac43b68bfd0d420ac41878d250e792ff6049808700a604740d081b317f93ac602a805317ce0b0415586a10e7a049c692832117f9345615f8055086a1f443e3809501261db468a8eb10d420ac4187873d05f232da758c093010e015408e81a1036632a268ac055086a0b0c09486a09963015421a87d1012a024c02b8053181a32c409486a105820ac43b6830f0e7a0be468a4eaf812e024c02a84bf097a15dc6adc4010865355e00a800b01f9349602a805317ce0a4c6124d239aae348c68f84f31a49355e6ad8d5509ea355a6adc4f709f2356a756c0570aea1412755c2f91b5a3aa618b8ea78c4e1a0a752c60305053a5e3c4869703421d8274ace951d2d369e02b85049b4b025c04383ee8bf308c42fc417982ee05e46d3462f9b4a0c6211fc23f03cd00d601a80b100c118ae315862e9d470ea4750c3330745053e236814e9d3f11a4163814502b22fc2713c489072a389a0a6c1770192057408f814c9d3b0d5c02184ec9d3702fc26e4e939d26186274cc05500a606a40a04e978d121a74076868e9d2b3a5435980e90d7d3a5607280e30e113a4e32384708c8311c432081689d230b942c94e8f87f23a362bf855c9d1716846c2421b8a5e086c2944e2d873a0ee2023c4eb09d2011c7164e89841a14aa743c57f08593a1613880f505193a0e24c846e869f0d041a780209d030be418c4e7f80da01c40ed822c9cfb0d341c64e7b8a2a13a273cc3e109c539de29885969ceb075c2754e7384c6038c1414e7187f215ec2194e6f891638ea736c2ff061539ae33486031bc53326039806f090e33226cdc5731b3539a6304863899930fec2414c55892611c2625ccc9189631ec0b08c549ca7364c33f4cc99ca633226fac49908e104e66fa81389ccf159c13582830cda0a62732c56704d60bd46d34e6380e601c42974e5398ee058c6284c4b82ba057c6254e43822238fe1fc84328b4b12fc04483ec809f013c0db85a49c73032402645c380d60f042e14df7898e132462142d9831a0b640aa4da98ad2165a0dec1bd042900e601c80608cf319e43334cc580aa10d22f8cda908e116ee2f885ba8297330c66284f5195d02160bb80c90295013602680849be3031c0b08177029637dc08546618cc237c26e4c1bb1be11fde2be855c84bb0974176807d04551fce0c580d3023504360b88dc902191f9e6c786228b3f167c2c947d98916105a3d3c40108fd040e066815481ff040c00780fe8de70d2c27446c58de61b143f9851f09d20d2c3d347bb87f6105a10dc24d04351bce36287f30de61484274478f8a42162a379c7a70de60d443dd46f38de61e3c3f387d90d8a1fcc2ce87f70b251f9e22687e69c6f01041d48e2d86660d623fbc06700ca38b41778e3e8fb311343f3848d0f4d1f2624383fb08311c6e1ce8e228d8b1b143fb87c90cd2199c3218d6b1ca61f9c71b87a71cc61f6471c87bb1c96100438d4e399c8638e2731c06700d6328423a87bb07e638e2730c3fb0839397e17b82ce9cbb076c1464e4b891215841ce847d1c9614a271cc35108391f263e4878f1c7211643f344378afe10da3e4ce390fce1b1422784430f761f241a68e5b87f2106a72cc34d083d393e2d084d89c7338e43d34e4b8a62124c2ca4e4984c60be414c4e3b87f2106271cc6c5091a38e43c784530f760d4420f4e398fee0f841a583890a1237aa175c2eb0b2538c61a884ec8d8b037c03380650d8a392a3bbc6171b1e37a2362c5e100ce1b143ec806b1b2e11d465087bb07e6394c3f38e370bca19ac3fb85611c711d661088d868d8b1b141fd84010f761c6e21e87c88d8b394c3f3848501be1b1471d847c8d8b12143fb856100ce01a42498e590cfa1664362875905ee1ddc2d0859305d6393c38d8e310bc11b163fb84930ac2396433e859905e6019c03286c502d617942f08d8f1bb6392472d82db04221bca72dce2d0de53926130826d1c9139662f18e4e9caf12241ce847c9cab15fc08884309ca7113c3dd844308b21f243c783f91b7e1e9a728c34d09d1393e03380651c95393624c84729c87019c03583f307f6390a725c16b0d890eee1a583ba9c930a0c38d4e2d80ce01a417482ef1c59391e0ca84dc9c8b0ba42c94e4388ea1f62720cded063138e671c85849c7f186438d86c50bce38f6076816a9c770e743d34e398a221e3c1a684169c6f019c035848509161f6465087ba9c6b376c2f04e33842214aa718c2651bb60b42717c21105b538b63ac871b1c5709941684dc180ce01940ce816885a709ac17f82d299430fd423a4c9d8912120a60ec0410105090660e81770481307660e8c9d02fe335260ec17d02f206046504c13817e3702120c17b02f232da119c2331826090460e4c29805e1972119c2350466) (ReplayFast.packedGroup 6 0xfac1d68255176219740fe802d17892fee04b808707de2ede2d085930646137209cc05302722edc5e7836f04022f5a5dbc13906e20e0c1008c968caf2edc1b88656976f014c7638bce8273043409c8bb702bd2f562638bfa976f163c2498363012e021c5f68dfa827304e40af46fb80a60dc432a8369188904e6086859306c6025c043820107de07e42ce84d702720dc40868493198a1b5e086805500a6108c1b787cd0fa22ffc5f48deb1da219a415b82ad0c061c346ce873c8273021c1b1809707d6124c662805500a604e45f08c3d084e0f5e28887cc82730eac1d6838300aa341c6888cc318d6029c092813887570de41c18d4a83cb124c662805500a62fe46fb8be1084e1f1a0afc25300a6080402c815f07ae30e20afc36f06e23112086c10d06e2057c5ea810d03ca0d8c1d5837906fe1b5c6a34685846e373a1d5c10d07062f540af83ab09a213340f286851a0e1bec2c98c01176e34f2600c055198605c409280a700ae3b2c69046fb802a002c15686fb0b251a562bf8e428d0b04341c1837917aa057c1d584d1099a07943428cfb0d2a0804697469580aa32ec02b8d1b000e0a3c1498d370d2a0c7c2c94695812a024c1838593002a002c1458da48d0b021c1b1809707d62f540af810d075613340f286850b251a2e223843b0f791a1663e815e899f02a402b8d0d18ba04e609c85b8875707941b1837906fe35246a883ab180213720f2c1e506e20f5c2678d33070608046aa43d7877e08041bf8d3083cb0dc402b81e51a3e133c5e841e584620f5c054838302520dfc0f2817d1b9907962ce85a1012a024c0f2830f0d0a19e415686a68d0b0ab435643d780aa33041bf84cf197d079669c84cf1a7504365ea815f06c601540298c0d0d1619540868bd118722f8461e8373185607f460181b70dae16842ce84d304022fe460b8127015a1a5434283d703c91a160298095012616ae61082ad061d0796118817100920a4c18a81e50d0a16aa086c0530caa30341b180950126015c02a836906ce302c5f28c45185e10a436b85a10b3a134c1008bfb1832049c34a8c33021a30543bc4c33812a024c029877f182b0c54156830f1845043605580490ac237ac3338d6b0b2a16641e283150d0a043234ac6950d5a1a9c18a86798cf237aa36bc6d709c630062c98bed8276005400586fb851603ea36bc01700161054368c48d06b11a2e1b18097010e0fac0af8bd5181a324c75884d1099e133402a80530d162f845fc8c2b024e0ddc2c98053187a080460b8057181208c460181b705161b4400a800b19f91b46145805700a6302402a8be1012a024c00a800b1d160ba408180fb17de0ab4164830718411a2e26884cd012a024c02b805500a60054005836706de301c5ef8bf7180230cc0db8127040230541188d6f05161a2c74582e9020603ec5f682ad05920c1c60f468b80a61a2c15e82ad176e1bec36b86d105f2307a758c1fd09d136961748cfd81f61b3416182ad0dea1b44658c567192b37646ce4c9382be2f546068d6f18fb0a2c1a88c31802a002c0804c0d86c6025c043805318763314658836906de0d9c6218c47186207f41d58c0d0b1e08041f58c4d875a08bc37543ab802e002c1d5841506b130360298cb1198a015c6068093010e137409d86a108be1f3475881aa86db33ec1b68cfc97ab31347608bfd0fd231f43f2850f17a931f65fe87e91d8a111c3e34c4d9d82313263cc093010e04ec0d64c4d97fa1fa422987b497ab3b045fe87e902be117c22386a30f8e03e468a87170fda15fc6f5873f0cd22f4e3018d9c97a3015c75a8d1c8ce70dfc68743bf86fe0e0c6a9415f877e014c5e7815f0caf0dfc649415f80a60efc5e78c9500aa31cc1b18097010e332c268814102520de464886570d4210ec34e87c917d6380c63c815f18f9195e0298bcf00aa31cc09484d1028231f400b800b1cde12a41ac8beb075a31e40afc15f18990efe1b883be82bf057c34443bf80a62f54339865717fa15dc2ce858b06d20d9c7698bd3077e2f3232bcec100a62f54339865717a20d8c6d28ec697a301540298ecf0281195e029836906de0d9c5e98bd7179a3b4c1df86a308be1fa21dfc05306c6012400b800b095239bc76784bb09ce0d645e18bd1178a0eb45f5806b077e2ec432b8bc08ce7014c5ea83630ce63a5c0298055177e3b3c7688bc29da7014c02b8bc7046208045e44ed1824e10a43504ecf89a23b1e1b48bd28ce7014c5ea8055177e3b043398bc306d210a45e984d10f8d19ce02980550ce53b061b18097010e014c26183d91d823b1c1f78bd29d8f130c7634657805a195a766c6c7033a1de2765c23d1b993b067608ec797fa3b1c22c844d08b611043f887bd0d4e1f3407c8d150e3e1fe42af857f0e8636743008d6b1d9314cc2ca4ec797fa116422684410f9a1ef4762c57b1a293b0e15b81009d830f641b18097010e0dc41f78c9299970d8c6d245c182c61702629cc531996058462b4c5382c605746294ebf80aa329c0908c7c9d7b0fe47034ebb8ac2165275cc39d0a510436149823d021917e60db85f89d6f0bdc6db4beb812600540ab4bb7812a024c18f830e976b2ed45db816117d52ed60b1815d1769170603b85c101e1331e3028de897fb2ff41ea82c31d6e331c2bb8e969d6f014c292838e9bc3098c6f04eb580ae014c1b4837f1811))) (q (ReplayFast.packedGroup 6 0xe9c680414f802e002c1ac83ad00ee315a09cc05719ca0f541ba838106da341c273866519bd02160158055010a053c0af813902e20dfc65f41398056000c09580a7004e015c02a81391a3a32fc69880c71bae16cc0f285d109860a4c1c941398056000c09580a7004e0f6409c415f810a057a0a7c0850056000c09580a70126021c02b8055002a002c0b1815d029e347465f8c6719b605c40408155058e05cc11082191a1e34a42dc81b7046e19820b9c015012605541638055197e015c68e8d3102e6375c6e685b31a7217ec16c8dc91a5105ce00a8231047a08dc69682d91a4d053e1bf802a810b02540498055010a05c40b78173193e32d40a7831f05aa0c320a7c08502e201540ba8cc11ade332a042c363012e021c1f7802b000604ac0538027010a16dc2f64085898600ac001812b014e024c02b8055002a068c0b1808518ba314c6278155029e0b5416b8c631ada317a0a7c003005602140b1812b01be015462780531ade31a40a08cc502f902160ae812b00a6037c049808700aa00540058083075a0e9c042814f02ae388c1bc8cbb1ade35240a0817d884e1a820a7c37919ad0216043800b0102057409580a7004e024c02b80550092005410f822505d2055466c8ccd19a2335c6678c9f065a16e4063814f0b6900ae0018085005502be0b180ae82c30874040414f80d206ec2d340af814601da03dc57f053d00ae029805517c20d8c0498087002e002c091814f081a1134207845318560d6403d802b091a06c40d682c10fd101ee029805517c2048c06f8093002a05041eb86a10d462fbc21a84a902ad00ae0158593065206d4269859d198a1f32015c05300aa2f8406380571812024c00a817d0216174c6ea802b17de055425282c705ae3084608823d1b9100ae029805517c2031c08585d30b7e005c005835900ae3024043806700562eec71b83ad010230dc61c821f04460ef460b8255015e38e2015c02b02c201ea0a7c05301be024c00a8295029e055c5f7414f80a601545f0812301be0a5418a8bbb018e025c043800b02ee042c2e985dd010602041eb842b075e135c3d787c5083e05147518753186e0ba40a785931876134c25c44d780aa10d475e87b1028a1d3c17485930652134c0da43af80a60ebc1d88c3906e630aa215c6c11d7a1afa1ebc05300aa2f8409180df17f205040ae8688862b014c02a8be1018e2fac5f781770b96135a14ac0550f921ebc21a849309522ff4104c7b508b21ef2042c00300a601545f080df06c6024c0438017002a002c14a83151872048c02c8427088e10ec1b98c3b18560f0c1eb84e308560214610820917de2fac0aa87c908f60ba40408e048413014c02a8be1018e015c60481090ba617246ea823d010e002c26b8bbb1abe020410f8c03182206dc10444d78056058407840858646014c04a8093094a2fbc186805300aa2f84063808700160b1c1748081177600ac0b0808501e2173c2ef44a581260054252417d80a601545f08093002a05f40bb8c2117de129616a815488570f0c2c943d780aa014c2c484d302821a9a1e1c0170016122c36843158006014c02a8be1052a0c545fc811f018e037c1b18097010e0fac246814108761a7420f83ad177600ac05185c0862b014c02a8be109a2109c61d429580a601545f08293884e11042238bfd0fd10a4602b857b0a0909561188237181d001e149800683cb049409ccddf00950436252861d0bb500a629982f91b51000e001810d092633141b18017001600a4246848b06b200540058139020203f415d868b0f5e114c3e6413980a604e45e78379192104e61b88367179900a60148003021a124c6628363012e021c02a805307d2123c0f28e970272050416081b483cb000c1b18029012e021c1f4848f021a124c66280150016355c08082bb02730d8c759868b0f5d00a6001810d0926331432b802918f204e40f2836300aa3acc1bc837f1a8e32fc20a84270f5d04e62498029198a0d8c0298eb306e20da421183670f5e10546174029802a002c270848b0bb1000e08680030cae00a412a86fb092633141b1805306d2108c09c8e970f8e04ec5ea4139998a04e212ac0530caa124c662805518722f8461e84c5084e1f1c09cc4d909b6162409d87cd08be1a82014c493198a01541b8837f197e04a421386a1058604ec3e684e108b21f1a001c25506e2043409c82551996124c6628363012e021c02b80550006320465783790706109c1e18d1b05223482001c10d02720954665849306c6025c04380550092000c6398cb306f20e0c1e180a9046232ec66181fd1ae60fac6568ca7074a00a40988175197a012c2e185b28007043409c82551996124c6628363012e021c0018c871a5e0f0c1c184271a6a0a4621583ea80070954094823104aa02a4086817f09263314001829505220e0c21386a105860adc3e68db50e190956665810d092609541e18139198a0c541eb85931ae6167436b43d780aa014c5f08c3d0b26109c2ce83d6862b124c1e18cc500aa014c5d88c1717c2109c2c980950126014c2c485a109ae1f343b68bf908be0c542d586a09763021c1b1809707d6124c1e18cc5084610ac0fe84ec885707f462643c38b1e2fb426e4255827204342498cc506c6025c043805700aa014c0248bc9179e2efc5e383c302fe10ac118836f06ce2f5c5e68bfb0eda) (q (ReplayFast.packedGroup 6 0x1a1e07288428cef15f432b467381d2201a332c2630501198e01f80828cc3094c113465783da1412215c2f908551956204815308fd13fe2bd84fe8c5b19dc341461d83aa089a2fdc43d1245055e6c382db031a055a2efcdeb04c6379a283c5750a0d17762bd850687030bb41c045db8a820c5a2ecc5e302d9173e24e846e8b97026c18745c98a9e16622e1c073082e10641998df88b3f0bb42cf45c1819a03ea2dcce2109b916de00187908b6b000c3b045b3832a0c622d5c56d05f2165a2d3c6470d0216522d2cd9f1c11136e17b8deb1b2a382226bcde91b6637aa26ac50b07ae0cae195867e89a736842cb44cf869639ea25cc33b09d112960e3833b09d911e62a38316885718146ce43ef867610421e1c51307850f5e2b48ec8878715d427f43bf8a92150464d43bd81da03a440943af8886116459b43ab87ea3a0a1d3c02104f6057e202855c80b3057c02c439381da03a440243839b1e19121c0c259045d0dee1f084d886eb0d2c276436d8a2e13aa1adc355067b0774276432f8a7a165a195c66b1bd50c9e2998da8864b363c6ce431f83aa13b218ac0030e090c1e0ea84ee85b31134227890a85af075427542d580061e12164c19d02cd0a56226844f08722d1a149c2ff0cf609566e1859684830654179832a847f11342278a06847b0f2c2d24223805a01e2110c4891c59013e0c7804e802f39bc00b421785f236b2104c189182507e61778e7e83cb063c23c41ad80ce01a4715417d87a6093404f417b8a26162a0b9c48b0831058e2b785650ad62eba0afc15f0ca901660af80591889057e1b883be816302c4714414f87f611fa09cc18f02050486188830f05ca0b82084c39b0a5102be1088226810b01040404049835a3a2c0d5402b80561ed422187ae8057113c21e87c6804f1a8c02a8439089e1a843538eaf0869001627c823e8007000c013800506e2015402980df06c6024c043836906ce2f945ef81e500562f8c5d98ccb078601246628bfb17ce108c04287cd0b3a137416181aa810b01540298093002a114c14a87c508da055c5ec404980aa014c06f84d102822f6c096804880ef123c20e40518402053a027c47b02ad01360b880ab0099012e04a8087057a097a002c02706e2001200bc055086a025c0498076800b009c00180df00a60da41b38429000a30bc02580170f8e1164028401786c6025c0498055002e002c21a804f06b201de3e484bc80a30d8c0288e968097009c1b3836900a6001461786fb0006048c2148363009614841e1805301be024c02a86a70f9a050421a8e6f0952134c36387bd0fb6164c74f80ed0eb60b9c38f404b804e0d9c1b48053000a30bc02b8c0b0df6000c091836f0852037c0498055002a114c14a804b086a39bc249869d09ce1f0474c8c050cf21da40ab81b705f60b245f8404b81be025c049808700aa014c00a800b0d421f140a086c102ae3a7c5f887531be22ef47518081010630fc174846d07ca134c62140058006048c013836f0852037c02b8055000a0654025807709aa134474c8cc50eda0b0c3e684530f5e10642ab855b010a0c64179829f0e7a0be43e840858c4619ac6f587d080ef0d8c04b808707d2013c3e3845900a30b0c3e6404f80aa10d475e849317fa082422684530fd1012e02a86a1086a124c2688050800b048c2148367018e037c1b1805500a60504350843509260144254804f17ee05c408585d30bb616fc316804b0009013e0158beb009d01463518bfd08b21a9a027c053176a1a22002c36706c6025c04a805700a6301c00286a509f214ec61a4005812e021c02984f100a20fac002832f015e30b41d38bb88097015c1ad86a51d8a15ec34e84530d4e144c282404982c61a22015c097010e380a013c04f0056000c0428139009204bc1bf8d3102be3184050802700ee16d402540778142009c2df8078809304e402780030056009c0b98121009201dc0af8bd11bae16d42d481fd0cca19ca03bc087001601dc041404982e6031c09080a901be0d8c0498057009205f41df81e5070634846a782311bae16cc2e881091a7a0c84609817b1aa9079600b800b074a12ec3e4835882fb05cc09080a9004e0d8c0be8bd11bae16d42df807906fe319a0bec097010e0fac1d281210152009c02585b30b6a16fc0fe84cf046201e46b4804918d231940bdc17f0b8505ce054802700aa0dfc0978cbf009616d42df815f00f2313a0afc08700160eb40414139809e00ac0018139010a34bc1b18097010e015c02a812f06f232ec68d80c71bae16cc2e883ef00aa32ec02b8d1b021234dc6b984d1094a352466b817b1c2d053e0fc84ea82730dfc1bc8d46810b08041938363012a024c043805700aa00541df80850356304c08e8325042e0ba41568155060e09041c18d21198634ac6b68d3c810b025c043866280ef0efc1d683aa809f00ac042804f19da0e0c1008d06809f000c02a8085194e031c02b8ce501be00ac75f8093002a375c11885b30bf617440848cf3009e01dc62982d902aa33ac1638dc880ef000c015808501be3afc02b8ce51bae16d42d48027010e002c04180771a0e0e041bd8d03075a33ea03bc05719ca19940fe8cde809f015465380c701be3afc02b8ce51bae16cc2da85a90b9216fc054802706c603c420681391a06053c67d837b067a341c03b8c5703fa337c027806b0d0e) (ReplayFast.packedGroup 6 0xc8c19486c701da0c4416e84770b250006000810a86231d0c3fc80950126015c3ad83111bd20bfc3008c7f191a35ac27c8da8825704ac3f486a30f8e1c5c3f2850b0fda14cc195849319891c5e35187c70af6000c3c4851d1b4d047e08f83188d4704ac3f485650842025c043805300061e2435182bd055a0adc39f871704c600ac3b980df0506182433885850a1234941c747738126021c02a805303620502351c12b0fd2112c35141b3890e164a095c12b055e1cfa095c12b17fa124c66287c7020e06ca095c12b03670b0c351412b82560ae438b412b855e0afc3b9811d010e024c0d9873f04c6025402a80530fda0c3c2b682f91c922f74652860d02563a926d9c26b05ea0a5a6d2c2e91c5d36561a687b486f712341bd4d73823e35ca5eac51d0ced02be17480ae844702941114179890a2f520b7c16f02f105ee2ba817a9ae705c406346fb8916138a01bc03700c10d3e27486fb069d35be0768de89adb36e46b4cd911bd1357e72085848fcf1f9c6864d57893236b26a8c06d00e60ee26a4c06f00e6120a67dc27719f534ce1a884e89a630d1c2744d2f85ee276a696c1cd03d609d40e24d2b83d60712632c56118c92f9e24984dc908b0bdc42246058c0a2f9a687c1cf09d5327e6878b2e981715fc605416382c6327a5aec45d16b931ce639843d08a62bca5eac4a90f4d17365ea89b881e317340784d2989521372693c34707fa107268fc5510b31057e2bd815e9a3b14a41d28046866701cc199494985f20bdc4a44d1b85ee0b3267ec277048d304e1e584be97c30bd44eb424788023a32121c243048e14aa0c5c0891825034e0c580d302290cce199802094d729ac55c8453159d29ae2278cfc818f031c0854337866e0e8a302cbe108b229aa2aac605050111ae30a855508d60b32632c16318c934462b68e489a1f2bb417a8a9e9a1b0bdc18c4d0181920132535ca6514d6113c5374cd78afa09dc2ae4bed99ae2fb25e8c2f7147d13265e884c899fb11645594cfb8afe057a67ac987089e2602137c26f04e2008213bc27504ed30564c589b9089a269213bc27700412cee60a887308ba2cea60ac457089e21e25f6caaf05fe297a5a1cbed168630545c342cf85ee16646e182ce8fc33a14146826f004112563f687e1092a1f4264bc7c108721f42585cb0b192d33ae1a78ce58afe101413b855c97d733ac6728bea84ab0bdc12a82ce99e70bdc17c8a4497cf2f9c5424be397c62bec589844d164d2f8e5f18453089e2bda675cb59171e11345d64ce588a6113c5aa4cd18b5633442cb4cdf952a09245704cdb85ea218266ccaa505fe295266bc2f919a30bdc5264ccf950e2b4c1248b14999b044c21b4ccb85ee0b2c6e1859a99832c8424c8b26997f033c068855c997b09941318a48997739ac6f54cb381aa10ca5afcac116be32be17b8326995b114c50e4c9f8ac62e6a51cc5851bd628e2195c32b1d750c16181830498d3327c63484550876226264fcb7d112611245a04c97992e2c4a585cb0b087a2c2c22b886698d32d2421f887c96172c2c225886496f72dec6348455087e2d1a64bcb1b087e21b2649c83708be27f2648cc9108a6115c40e4c919302117c4104c8188a6117c4444c7d98fa10f422b882298fb2674225882098f331e4229843d130531e64ce8447130131ce5788447161531ae21d845510712dee5bd889108922cfa634c87b0876225a633c4330bde10b236ec0030db931962b48b9898c7022c044830e98c316841754c5f8926085a62ec2f9062d315e753859698a70be431685aa989f15d42ce8dbc8be315ac24e83f70be21652626c3f507ee2dea622c3e307ba027a621c343083930fe4f68e0d13d530ee6cb8dae986f39a42084c0998121802336c66d050530d62b583f7093a17c42cc45198a3217fa619c2171b421992616cdab0fcf1f9c1414c199b2e358a60bc08d097d305622d8b3e87df0fd414684ed01be0fba609c09b07d1304622a8a02981f147c2ff4c0d81ae0462605c4030ab930266cb8470980f126c1eb4c058ad22d12601c263053130062be850486b3124c75d407b822201ea00fc011003e0d625fdc3f51be92fe61a284ec97db2fb45a14bf7889e114c22b887897e30d2c5e64bef8ada165a5f6c45108aa2d4a5f5cb8908b22d025f3ca97089a29ba5f2c2630ace0a5a099c133085d2f8e5f18b0e9473158c51c423f847e281c519844d143508fe5f2823f08b227f25f2ca0308a6285a5f1c45915e12f86540845314d52d0e451887b089a22421d7c0030d2d0a565a18295075e2f825bbcbcf05b52d0e5bb8b4317c52dde5bb8b87088e2cea5a1c43d08a62d0a5f1cb5308762e525f0cb7b08822cfa5efc5610ace158c54e4bd9839a13b25ebc44313fd2f564148445135d0b7e037807105bd2f4622e844308b221d2264c4c90896117c5a144c990f2111c44a44c5898a35042648cf6898b131c2628cf4979f09e413d8020979b148c2744bc78a9e11d25e2cdb108e114062be81ed0a2e14025dec26105012eee2ab858a97733aa42cb4bb5893a3aea5d9c5ab05f23aa25d8c34d1cf51eee24e85948b9f0fdc2e747b5890e1eea3d8c19b02cd1c16071819908550df61398e8e86df0df41bb836f1a8d1bee0e684ea8daf15ec2ae46d1833a3a022d6c5ad0b091afe18782da8d4b0be46f0468b840e08b2344c19d0855)))) (q (q (ReplayFast.packedGroup 6 0x2a605481290ce9211e0228100908b361c0c682da901f203c48d80e9119511de0c7847702b11a1e4228846877b0ef434388ce9c430bdc17c8a489c2f03640aa4e13817600da5e8c2f917a1383e5438ad305ea2c5258ecadd151e0bd458e4c058ad63012702c19d1b71354624783511aa1380e1a68e189b33122c72c4d059a0a085a64ec06d00e2163c11647e79b3211d22ffc2650fcd12ae038806f04e6361a1cac58d0bfd091600e8407193a23f423e421985d2086412282e1031a027a13dc395095611f20a9c01d042209ec719852f1b0e0f440a983a2867b0d5c19e4dfb84220ba40578df9845a02d40414df7839e38c26fac1d51c6137ce17781d1044d315e17b8c571a190ca617b83291a1937c61e88dc4905b20b442580ed1001379e2b38dd90cc90eb61d68c1c9bbf069425884dc9baf159c6af4dd3840605026e7c5311d75373648e80e9119904e664e813908f9372606f8e3a9b7b123c1a8841699f733ec010462b840a017c162436192fa0c9c4bc433f822210ca196c32d06c218ac19f4da987f238ec20b804518f536461fc8e549aff39bc2458045082d2cb617f826b05952ab670985f494bb2cb455682ff14b916c612482f50b61358e247841e9a0b3a9c7404cb39d361362654c5050a75042e00d80fa819303240854ca785d603ea64bc48b09b9045e737848b032210641ff811698ff122c2d0859298f7032c7074025804a016a619c08901360faa08dce6f0b42122c26e814108320aa40c880d781ae046a5e9c26b059923f60c78154915f0e941f547ed9262203c0d088fc815b02b46e947e58a2613aa3cec39d193904d609a811981960462015c79d132200ac4cc843d131e111c4bf87db8a1239423cec02b13321f6c2bd879c8fb700ac4cc850b132e142428281f109d51dce659855c8057142401589910ae626543b9893d05860abc15f881f129e25bc131899b05f230b4336c0e3115d15ce2ce85fe80571dcc49e802b131e0b0c157881f129e03a42b9866d133500ae3b9893d0a1200ac4ca859d0b16155c2af8579133605cc4a780df0cdb098c16182bf103e25bc083866d1c9100ae3b9893d13360abc4a7826305860afc40f896f020e0be401547c78a8e3aaa3d6c2e705191e7628589968ee7142473a43cf879e0e8a3b6c55b0ab210c23b4c5330a1639b23b0c3a108f91d6e20284328e2f16742c546b38ada394c6d6417f82fe109c06344958a4613aa1f8c52305ad0ca663f8620829f121c0a7431186921a6a015c56b1ca63792013c329004e15840958003062201540298443005611743c387c90d4212540a081950f120e341c5850907aa16141f884ca804f04ac194831100aa014c013849b088a10e45fe86a70f7a16dc0a087c9032a1f6c3b082f30e2e132c32886431be6050c359841b083e1b1c2ad8591028a0b743ad471788721ef402987168ec3014c6f286810c9e35fc38bc3d507161ace1a487a8804f04ac18887cd17fa12543e487af08a20b0c013432986521acc16187f88d671dcc3e843298fa204ac22286ac86230c443e8812b00aa110c22287f90d5a2ff409d84270846131c6534311802a002c08081b502560c4424a8bfd06521c343e686b30e7a1c5c06f8db70ea72f4c33e47178d661fb422e82bd0d411ace02b80550d660bcc14f82730ea60bdc22e876d05521a82359c0030f0e014c6db867908ba1a0428486a10c9e0e3c15483d50d821db40ce84ca86530c4424a8bfd0d661dcc3ed8bfd02560ca422286a6865304ac2b58bfd01be0ca43a18d9d0c0235ac6cb85951ac61c2629884bc86532ff4095813b05523b3419446b397fa1c5c095431186221c24359471788861c7a384c3fb0256110c5fe85b71b7e1ea2359c3fb0fc90c46188812a864336440b3431189360fec001879d0e1106d6190809501260c442bc830f0aee2ff424a812b098e015402981b50d6605043e48717192e3a5422287ed18f51ace190801500160b0c07d4321862204ac1908443089e1164359876d0ed21d8470687648d6704ac19084430f8e0c440da812b0642117422c844f002a002c2bf86b301f6005c34e46b3998a124c02a8053002a002c0a081010f5a1acc3988e0d0e691eb63ca8e0d0f591ace02b805305f2085c75586790d06094c2848627040a1acc0e38c3286430c440958ecd06411de66d08de886431c7c18887790d8e06d419083298f9a04ac04b809300aa0ca425f8ca908523412190c57f0e861fe4215832101da1ef23bfcea71a191de6095877917fa15dc3b6849b0efd369e17a87c49a4b015421a873c8d67368c35947ed8eda0be439e44bd872214a2188c3110fda12f263fc6150f8930c60a28df28fdb04ac22187c68fd303b46ce47e580061e743c347c780061e1c2ab802b0f3b36fc3ce47c584ca0b323c4c3490f391dce221812a8e7f050c33d44958256125424d84990f891c5e356849b0d4112f615f84bc8e131e1c24d8794897b0c4415e86a70f9a111409543298ff2126c3e643218aee16dc70687a88623155c18883290c220c4400183210f050ca6001832106a21e0a190c097012633146ca84bc862315dc09583110e3e113c384431182560c4419083288d4704040a04329857a113c34e432182561174188c0970126331425e857702561ef4618831108a21a9a188c5770afe15ec3f88cc50ab2015402981410642) (q (ReplayFast.packedGroup 6 0xb2c0a381b90011060e47b88ff08ae2012024c5910b1e32cc26e818300910c866f4819906412d765ae8dcd01ca038c50d4b5d91222044076884096872f844f44ac993b219ec4e24a7981c619d252ec0e302ed294e6c788ca94233adc6e1868491eb347c68d48cb919637a44fb4079814601e2460c2f517a5221617b82f511c110de479844d11f50cfe6868e0f063107160ce8d0c82ef06642ff414d829a0abc460843709520ba40a6857f02ee100417782ed067e22140e2845716b90a6e14d843291830ba40a6857f080210cc712879c8f4f029432e41c592222d8450780ed03891e3e5b8844f16c510de0a6840105d216443d38e25086d031e1e380c68e7f35a42fa45b98a420b5a216cad3089e2bb2167c2cf11d203a440142cf81da038c42b414d82ee0bbc17482ed0b22163c3c7814d085a0b3c56489dd1582239c0768689085616e456242cf9c4e1004167442d88022a8c71382cf873a395c3ce8ea3096a385c36b414d8f1e0ba4176859102ee0bbc0a682cf085a0bfc57f89ed11ea33f40768493168637a2216ceaf02ee0ba41768591029a1e3c16782ff1c2609ac2008be30aee10b42198493020a1aca167c40114f22c220a6c2e905de05dc2c8878f059e10842348cfd0926053452e8ac8829b0bd4135814d042d0b3e3c782f50b220ba417782cf14a62844460873f033a124c74087a70c42050c7604a5385d20bbc3c782cf0b22294c2498cfc94a70bd42008da714a62f4a6d3c6190c36185432786830c42085c4678d29833a3a9c26542cf8b2210046948e13146a15b472b879d0ca6124c0a182ce9a53283453ec1790952389421a48d781b235fa3c7c2ed05d20bbc0bb878f11ae100453cce5714bb389c20084b5073a1e74294821b1d46385c52e84ea94a7050c3ce48d794fa294c53989c911ae34a4520478f8b22163c3c78a7d14a629cc4e488d7148229e407684a909ba06542ff478f8b1e1e3c6d34e13895233f26d3c0810e360d2c3024d2981da39e2564cb63122628445648a7d01da098c17a82830c02180c6ed86211b4e0c640a1819d02f22dc239fc2171d6a19f450686150e7e05e22dcc1951a510b3e10382ce838b283c4888ac7160e2dbc73c8b7482ef164417782e90b1e1ed41a381771c7616e40e28d0e82ef16441778ecb05da1f240bb8ce5058916e62008d491c7616e41cc8d15836a34526d4cc1d045133f620087a71c4a10ba0e2c4010b22105c1a384e706ae163c17485b905de3b2c6a482ed1b5210bc7098cfd058a07dc1cc820f038a3b362ac84329d971004764c57718f7386471d835718f610ca3c7c5770f1d1de63bc8eb69c3f057468644df82f212a470f84de9cf306742ff4e13836a356a708c2c91c6a1a122dcc179095216e2342c2f70f89175e5e982cb0192175c3424d7f907e120a6a3c2ff1b59310e2b38561151d0e6607980f7004109161cc824483130624708411b8352046a13dc48f18850286242827a804b0284012417f824605fa0b1c58302c50eb61fc8d7e816f02dc1d64c818916107a0b1c56102c52dee6408b7a9873123473c410d84ea1fda063c10d018d05de07d80ff008a1ed2064c177019130be09e8e12915f0f244574c2b98560dc41b48367185d30ae615837906e630e2615cd4706fe30aa763c48d07c20d2c1d94ec589363ad2760c61517a535de6bb83cb011212fa75fc53106553ad60ce8d049c1709ac6cd40d781ae382c20c434f8a460d3a759c53306153abe1a583078a460c1a629c53318a53aa62468e449d4f152418d461d85da096430e45f581da059a2dfcba9028a24e2111c5f50b7e088a752cb1501da2402751c52f0a523a7e126853a99033a7c2238c809d3f3a7c2258457166d3a7e439843d10e917f603485fc9d370ab415080fe826704cc26e4e998866032c6334e978426071274ac265050915362a68e779cee14aa0a6c6b30cfa1a0c30186150c4e37a4686814d1a353a4617b8de4815b04b4056422181c603a447b40818ca613b4110803f043a0202746c34b09dd3a0e6db8e7f8cfa36ee30a86431b7520fe0aa815b031e11f2407c80f1cfe0394076883e9cff223c0718a189ceb16847484e6d85ea0bfc57e4e6b895e10d20abc2e90422054c0ab4e6983b613b272ec1db1c5b164471684ec94af33cc52b4e598a5e08b41e88ea29ca70844174822c9b4319946d085aa9bbf0bbc137828c974f163c2c88dde8a0b15842b18ba70ace2a540f6855f0a2e1412724c2ef1cb9149e114822f0b22149c1db4e43803a004c07d4e419c82245c0718a149c83039407488c69afb0f846be488590fe221422788869c730b940aa4e2f87f236f2716c34706ae10543f04e298692358a66dc5310a552fde1d08528968736846d64b3b8532109c6d64aeb842214ba329c39d0a5d020604080b70ca5213e0ea836c8b8f02ac2e346878d0e213c17c82ff10a12a7629d83d10a5d1eb613687ac8b8f08d42e3418b874a062a0f3c4f703cd1dde3bb87c494bb13f42ae4a4b968625ae59d8bf708be1164446495d90122034227881092b7297457582f51539252e52e82f905ee292a4a4c86f1296257417f897c90df25244ad82f512d5213e3438cdb10dd1a1e343884e993f2fb464f4e2394b60bfc5554c6d825204bc0988c6c908b0ba44224d87889e27cc22780ed11f5232e58988ff01da27da33ac3bd1125) (ReplayFast.packedGroup 6 0xca21bdc0df1cde163c4ea89cb08a6271c1bd89c88a5b0bdc2ff89cf117627540a28db90ac217846b58d971bb6165c1668e5f0a62154c1038475072214b232fca9511c2275c32f81451bd218043038d971bb6179c7158167040e065426e849308e60e44297465f81be39bc6e645c981be39bc53c452784d6180c30a828317a6037c0a28e6f0165146629085728307124c0c144b18cbe174a1dfc6490c8e186c34088f4877b186430d86470d061724238429f979604a463841f3824e2efa0c3c06d0451044e0a28b8301da28b205ec3191bda37aa059cb8501da28ba011c2ad004502a648f84531219023e17b85ff0632188430f85e31ad636dc03dca2d1b722332011c07b0222053417782ed0b22163c15784b10046023c0548803196502a624980a91026247c22b8938815302a444f889314be210a054c1990152115c5d48433147502a650e8ea71709023e1778049877a19d448f80e31439008e177811100f60abc258802316ba012424982f71b6e1a0c3138def0a8e19e2024c57f05da16442c784dd1966044c0c3876d053e07dc16b402380f6044417b82ef05da053415784b101fe15fc14785910b1e02cc24984dd198a0124659808f0226061c666876d18ee31c414f8405080607d40f981eb00422f2c6428023015102ce17b851901660efc22b80bd118502ce51688cd10820664059451985ee37a430086031ad618842cd85411bdd12c62bf83ad1cde03ec0658e3e877f1ffc741883a817b0bdc0cc80b3145a1dfc6db40b385ee05146dc85e11ad6376c47a4019803203ea03dc2af1cc60ab42c8857f05de21a417485910b1e01ec27180bd15a2217c22a80b3157902f617485910b1e138c05e885708be02cc55940bd85d216442c784e308a6115c42980b387c2232a03dc4b105d20bb4059808700f606aa059c2ed100a082417782e90b2221440d380b3017a221474d85191b4e232c1df83b70736149c67281d2877f0efc644853f1915232e5608ac708ae2152442c57f0b2221a61fc8c7a90a312c417682ad0355201625882ed0b22163c1568cb2896312c4401c1130869146640188e908ae23ba088c2ed05d2044428c88510b1e1644177814d17ce39bc06f83ad1d820a0c30086091bb619c44348885100a23fa442c2830c1219c430385e70c02365c6f58901164636e40a2819509ba124c238854f1b6921a65588deb1af52146130826304ca3a3c51e480596422cbc0a287c517da1df6672869501f51cfe2828db48a330bbc17681111c5e27b209bc4dd026e0614659411185da04441864433828a03b439f43258a7214a2186c5910b1e060e26e88d319f904460a682ef05d20bb42c7849309620564088818310d22c3422b84551642303c57a418381fe163c0c18aa513de23dc432814501c60c34589845f178a2bc40ca8c3915fd0c360718573178a04c41018bc08307163c186880508aa060c60788f2861b163c186832510a2115c22a8d7b066f303c550432587ea051423886450c8e363c34083251196115c6b78830864b35bc418845513d614641eb89f4861b0fd41de8ab113f208e60a2888482230bb419b82390562044458a8b2f08a62bf41f08b0882230bb411c82b1066e05340888b21161a114c57a83e11605044611c81110afe0c341f98432861b0c9417782390562124c176830d162627bc47b814508e21924323861b0d0238ac75d83df840e336a186c32504720ac417682e9096201ec088857f066e12c424982ed061a0f7c22988ff0efa05142388647160e1a046228e8907ae14e459543df85da1d8c4798afb028a11c43238aef0d0231146e78e88861b053425784b107c20c3473183df041a14ba192c23905620bb417483371af62a942298aa107c22a8a11cc14d05d2124c17782ed064a0b0c11c4a5f828a0fd4442cc091bd10a160a283f51c6908e617482ef05da0a1411c88851d9623fa11cca5f14b208e452a4a5f85fe297c5898e831619297e2b682ff047227c42cc80ed0ea50a1617782e905da35ec4718a3d13b22a94764856104c603b43008db51ad6371c6d6423987ea051423886450c92363c2f4861b159238ac3e2826501da38f411c8d5d05090c965308901156227e45918b151d4a0fd40a28471064a191219bc493029a0bbc17482ed0b22163c27181951d6a163c17682ad0b22138c0ca814d05de0cdc1618a5e9c6b3a4c5e94a5f9af623fc4fb8b211626297c0a285f51c6a19ea764ca3d0fd2276219bc2ed0ac2124c0a6813f1d920cdc4428ecb8cf23b0628482d6866f0bb417482ef09263b0433c8cd905fe0cdc4e24ec185da0bbc2498dc71d813b2617782e905da238c51e89d9154a098c22980ed1b6a2a84284838e9d833b044f88e83828a3a0a760cdb70cfa18543e28337028a2c3275ac901156227e45918ea51d4f05145e2433781da37a426b86011ad614f475d430d866e10ca03dc1110afe015c04a8433061a156c03d4e7981da2b4270bc9c311a203b452148f193d223c40768ad29b9b275c47080ed150d371e17482ed0a16213c4a541d38396074c01048d3826e10d2442c88512020bfc4694dc39c82222c076883a9b4f369c167c2cf105d369e07180e513bd33f626e8cfd1965347e1fc87d8978b059c2f285e11b1e365c5e24cb39966371a67ec18508692f9e1fc8ec890030abc4004be1832a2f9a004c0ab059a))) (q (ReplayFast.packedGroup 6 0x18946868a3481b7036c63a415980120bbc2c888c908b2113c45f8e031185036e0ad80db02b1060e514844f1429008e50e82f700463a0a0acc159031e3332089c2d102de044c239416f87220576103852e8227126458a405f87e2017a088c375121d038628a8d0f19d639ea05bc50f109e24c202fc59101be02dc71d805f0b0600241568604816f037c2c180090b2238ec525405f80120bbc174805f016e113c47680ed13c902de2c882e900be037c05b8e3b11d102de2c882ed05d20bbc02f80b70ace037c004814d1c762b3c566819d01c2161402f82ef05d2044424c88f08223164417682e905de017c05b85450996196431385470639038602f800905d20bb41778591016e2b3c0ce86710c4e3a0447840b781be238c4ec80ed1c762a9202fc00905de0bb402f8d8700be09ac06f859105da0bbc2c180090ace38ec5f189ef016e19a42c2850b018f213c58840b78c060a040e3837515fd029625d852880bf0bd4135856701be002421082ef0b2238ec063861504922f4c052826b0ace0bd4063861517a609242c1812d02ba257402f82990b5e183c3388623016d017e0ca860301be04146b981410ba616a402f823f0cca00c40dc81c8818f0bd42b386210cd202de18b80b38a8e1612052c3191cca188c09180c90c1e174c14b8dd5046e06ec1054023942e126450a4009829a0bbc17482ed0222008c28c8009030608ec05280b305ea16442c780b7032a1374249837a816f159c17a80e118ad02ce210858f0b22037c73780a5018e0bd413580b3015202dc27181951bae0cc42aa40eb838e13aa05bc3e1122502ce210858f0b22037c73780c70ace0bd418485270b9203b4059860d0c4219a45d3833f028a2f9418b858502b206546ee81df04a614242718c4b038e18ac05b8b4106ee334a063c2f50b22163c1de80c7119e28bc50e8145050a2f4c249861509ba18842d940c78a120bd426184790c2a09245e98207018e230c22988bf09d214bc295834106960f441d140c784d6159c0b7814502ba390462b8d05018e3992052c0df1cde0bd42c78591061210845ae8ba702b2044c51d8a2d119a1c7450d856d01d60514142840f0cf6124c250849f19a6186c30a84d909ba02dc3418621032a3144668831b014a08d432e411382262e3c076893882272d7408e82f504d615b40d18d0d06523414310861f022618546b5892f049211ac103854c83470bd413584c3032a137424982171d561acc33e80ab02e235cc30a85d517a617b408981a284770024088818305ea09ac2c7859105d2008c28c814d08420bbc197846f050618043018d6b0c16376c310824917a606b42df856d0bfe334410b8d111bde0f1c11d81271a0111be51d8a2d119a051433d86190c36179c341807b17c2085a197c0090222060c0a6858f0b22146421082ef061a0ef4237832f032a023c7328493020a10d2197c56705ea09ac21084dd09263adc04786b3024e142c19744798b22163c310867d06322f8475b446f85ea233c517814517a618543108478877b159c17a8dd70b0a0654334866709ba18546b5849317a63adc4678145145d0cbe135867d0cfe185430782970bae0a62186c56705ea09ac73382831b6a1804301860b1bb618845f28319024e142c2eb418380120ba42c785910046146408882ef065e0c342b38183077a27a41318db51c06144455f43bd9cde0fe4099849305f236dc33c867d0c0614447018d9d13b5060e08880090b1e164417482ef0a320bb4011832f061a053425c818286f719e429e837a861b2bb44f3842b1b3a065430084dd1ad6317a0c1c18305de0ba419780090ace0c34249853d0cf232544f4430d85da0c320c1c51905de0ba419781110b1e1644176800908de060c1de44b98ace0be45a18e0f15c2098c1fa8d9d1b6a181c284863709721042237caed13ce1d4c2d543bd85de0ba419781110012159c1bd89e904c63b046da437b8f8e0caa197c2e90222146400482ef01be39bc47882f90ada0dec197859706161a0c313854718b90cbe17c832f09263aac2a1867886f7279c73c88ee865f16442c784dd032a038629e8dd6801314640118111029a0bbc174800901c2037c7378e1681c30444177802305d2053428c8009138629342c78591149e158407084dd032a0ef41bd832f01790dee0a682e900460bbc08885190012291c2c78591149e270c52680e108de128424f84dd032a12f418e862106f6188a25ec2e9149a293c25e86710a8e37aa25ec2e9149e0bbc4e188d10bd218240b6828705d21cac01682fb0f4d11be1de8ebb09ba065423786210cd20c742a18dea88df14c430186430506154c23740e182220bbc01182e9029a146400489c3149a291c527849301c20ef475d852d0cd2180c6d884bc8a5b0ba45278dc71bd512f629884930c8611be25e846e877b19f433f837b8c0619ac1438deb0663071c077c50909d5038633c8db70d06189c23c40098b1e164432f82f706f6124c07080090ef2237c5498145077a1a12004c2f701c2130c06f8e6f001103864e788bb1d062752004c00901da19d4542815d1421002613282f711ba1ae435b88df11b2158475b845707ea0384077867d0cfe1a0c31e86030c2a190c313828108de34346f7833100110dee17b858f0b2213740ca852d01be39bc1bd867511be02f42b0853d18ad19d60768a7f028a) (q (ReplayFast.packedGroup 6 0x87c03d8009029a0bbc17482ed0b222f9c017807900be0b0c0d780ff011e0abc22880db14861c1456940db81c606e2047c58f0586303c0ce808f01c203b422688531092051406d40e185860abc425408f833a023c0888856811f10cc226885280bf00bc2c7859105d20bbc4278be7043e01ec60782c301c2017c047880880bf098c0d08451123623a42b882f500be36ac61685550c2a188c07382490c1e36cc0f185f281c3038415788d881c31144400405f8342188402f4079843e00bc0a6859105d20bbc5f3807b00f223ac13289170586202c0748c2d05ea0abc46e40798b220ba41778be7043e01ec004814d00f22b3416182af1b86038203cc07b01da00bc10f858f05d2053460782c300f22adc43b8265185a0bd41578a6880f31134017c14d0012163c2c882e905de2f9c10f807b005e2dfc6078b4b08aa0b0c44d402f8b1e16445f3802f05862b3c42d8c0f08aa2ae2017c5770b1e00bc48c858b0586203422a8525120d00be0a2802f00f2038c161888c80f3068c54082b106422232017c14508420fd407684331ade065c30086071b2e376c2f38637194211c43428e3d08220f040178079094e192c2de421f80f6008c004814d05de0ba41768591043e2aac58f88fb164e05145f38b0f1ade03b41fa86010c0e365c2f38637194238f4208839100ea0cec1dc8b04843f087c0a682ed0b1e1644177802316422f9c5868c0f089a2bd210fc2ed0046087c2dc8b131bea2c1a11accbf108d087e00482ed00f60ba42c7844d043e15dc2c58337046a149421b4235828a10cc6b784c71876180210fc40d004600240a682ef05da35ec47f8145043e36bc529864480f71644177807b17ce002416182348223051408842358b1e15dc2c58525044b08d41128c11142d08d6419883d089a20da112c45b08a227f203dc009029a0bbc01182e905da164411289e7119a28b40a289f71466067403d865109960f541ec8a07141e383450d83f50c8201d41dd407b93ce2334516814513ee28cc0ce85e30c8601ec6d780df1c76286a112c2ef0012008c0a68a2d1466126451d421f99822cba105c6190bce191c2fa84c71b5d077e526868915d907262ff8ba8837335a470241a39b3a367c460403387ea36bc6508411089a125c019832c83071a141648bac82b70ca45c741139c762e1a088c2f50c262302070c26511162dfc53f82f51859028e10f822509da38dc297408f88a21134403405f91d2343448f40238046056c132805f029a37a43008d971bb6028c0478db50a9e141405bc1451c5605bc23a408f8a22023a051c02300be056c0478009014602dc26b893481471164047c02302b6017c0a684210b22028c070830d0222023c7018de90c06188446a81131b561a54403411385ee2432047cde90c06188430385e7038a38140478b508223008c02f815b01c237a430385e7014605340888e0502250446051844f120607540884113889e37a43018621122e07145c240e1829a0bb4051802302b6017c2c880e107f2380c6de8aee81c3113c6f486011bb6365c1328b0d11ee051408940a38046056c132805f00120534176859103062bdc58f88fb0ee2380c0a28b0f07ea038452d8de9086618043038d971bb6179c31b8ca108e20b340b584110782060417e80a318510386176800902b61dd4095802300be0384592856304ca142c6da4183801204ac011815b04ca017c0a684210306068c0a28b4b0fae14146da830d152203842858b9e8347008c02f815b1bd2181c31b8009029a1644483892b1c0624641fa841106760c1a0c1c02300be056c6f486011bb6002434281a3030624d20d1c02300be056c6f486011bb62304004814d0b222d2c5488e0316fe115c156889a8307008c02f815b1bd218046ed86850c0e179c004816b00ea2d54011805f02b637a43008ddb04ca1a146cb80090b22380c3c78591069613a41dc850907222f1c6da415b83060ba4004815b1bea2b120c1c2e90012056c53585230de62b120adc2e902b600242278a6b1d5e2b020adc2e905da056c22c8aa11c1a2a8a0adc2e902b611644728e0d11cd056e2c88e3b05d20bbc22e845903060fe420b80450046017c0ad8da30c42180c6ce8e030efa28fa0c1c8531c1a21520adc2e90d2a023c0accbd1157d023e2c88e028047002417782e90046279422789df08b2276c70689dc8047002417785830046023c11f8eaf141902ce202810f085d023e0ac8009029a0bbc0118a29028a0bb44f9815b0b220fe471d80f7011e060c3108669062e1df44e885670165060e30a864317a60b344e8855318aa3952047c2f50d2a2742011c15b02b2053417782ed0b06017c01189f1033a060c0d18493011e28ba0d1cd91139e0bd46eb850908b239445004183829a0bbc01180090305008e0ad81590012053417782ed00be008c0ce81a3089e27ba0d1c2ed05de017c004815902b6053401181a3033a06e434a89c505fe27e20dcc2ed05de056474189f8834706740dc40239b7217a42f386590c4a113c01181a313dd06e624c89f88347116461f4023838a0c6418e82f50046124c0d14023804636444eb41a38a92132a0adc1590012053417782ed00be0ba40ad882f107620f441881450592179c31281c51085056e177800905d2056c22e89e482b70564004814d05de0bb402f845d13e628a40cc8db90bce) (ReplayFast.packedGroup 6 0x1e1a095c12b0b6e000c15e845d075d097e0ef85b68413156c76641df80060b5415e8457075d0096012828c831335ac6a3405788ae1f0426a80570f71032617e86a1087a1a7204ac4871cc1024e38b855702e5015623483a2804b156c20e40038006032402a802480af3314249829680ab145c291878c804b077c02b8503004a000c1648097012a024c043805500a632a4756857d0af60c3c10487910d4e1fe43a187cd071e0be40838bdd011e04c465b81891949082604a80570a06025c654857b004a000c02982090f0e1a841c6878905f908260128053089610f41d7869d06220e320fec1d70929077e064800300a61e341c781df07c21e920efc05300061e341c7838d012e021c0b6c34b07d903260b680c90a4614842db40c982da014c0ef838d06961ea40ef8053071e0e341a58087012e0fb438b85790ae60b241a68025012a015c15c82d704be08140e381fd0dce10fc356869101921a3a0fec70d0fa2032439e41df82da000c1648095012616dc15787950e620c3c17c879509e2025c04a8057059a14ec0dacd451a3213dc69f416d836a05b40ef84ea82db07f40b68025075e115c16a41b58a46014c1c6834b07e21b82012c2ad000600940da82c30f2106d615b8025062a06d4001873104120aec3c6829105b10aee28580eb1bcd082600180250e620b242b385090a2e16143c686671ad600a43ca41b5804a06d40efc1d50db906d6012816d800638c43c1404b83be32da012c025009607f40ea86e702cf014c73e404b80ae015402980150016059c15b8523040a012c183834d0d45059e0498087027606c46cc8195004a0aec02b805305861ef40b385090a1608143dc884f0095059e3de85670592375c2c282f50ce21d3c313831d04a602bc3734101836a01540138d5b086903262998da0804b0aec02a831b02020c8401286c1086a124c365829709aa1b0a012c56705920ca418e86230cd61614284802505ae012a012c0530592159c194831d0c4619ac2c28509071e18842f1811d0006015401281410192082421a80ed056e1c32012c11d0006015402980df0276059c0b68ca3004a2fd2194c40d00aa014c00a800b032a3b0c0a04321887a0c6a080c2b705760c6c206800b002a04041298567059201540298141032a0c8419683290a1216146eb866905f2180c6ce8724865b103400580150202014c02a8141032a0c842b3832d0a12161433486031b3a1b32196c40d00160054080805300aa05041c78209086a10f4375432980ae014c0ea820486430c8419480ed0e32213c366432984a6015c02986c30a3a08140ea86ae86430b24190850b1bae0be43654321859203b42858dd705f21c9218dc2bb06360b0c36382c9056e1c7c0768d9d0c0235ac01487f886370b0c3f8884f0de9032602a805318de321c5e4816d02ce10a4012c0250bd6032215dc3210636124c692832905750c6e15d831b0e7a0b0c3a1832986520f8439a432980a60e2c21e873906921cd218dc74706420a5c26a874085770aec18d432185861d0a18dc31b02560154029873d1a4a124c0a08bfd0e860c842278738864303e468a431b825604ec15d873d1a4a005c249873917fa113c3a142bb8256108422187430576009a186c3e10f510bf622b844b0f5d0b6616c8453088e1eba16cc787087a1e12166c0570a6214cc283878c859316d40298523071a0d2c3b24299869a2f3214bc057052217742848ebe850b147c728423b98e62c6c21d8b12843f051461a421b8aca310a0f1cd67083907866058cfa83bf109c2148d3a809f007402741c98aba06e620484070041069e28f86f2826f12142ce84010aee12a409b843083470c94751418387623072061caeb07a238ca02ec05d034e030a0bec20f0a55056e038817c829b114c2278986822710042184111884213245a9844510f50386316832681b7132444b8b4708b62e52047c423084e32d2042c3b7010a0eca03dc33b063d00ce00489270066247403d843b121501ee17788cd12220d2c17488ef0012249c2c8858f09da071c6e8821b0102378c6be8391125e180460c893280bf071c6f140339bea2442017c20f1a55008e1ff80fa80130ba42c884210012008c427807b043e00bc019893311de24dc132805f123a38ec06f8de90c02182c6ed808f0342204434a88df0ae20bd44608249053236cc06481e103c612c2047c0df0bfe24e202fc02f004600cc004893312220754276834b05b100ce0048023029a00bc10f807b05d200cc572859100be2e1c04780df0225023e5d08145034637a454b86070bce36e40cc86951145017e5d0814501da35bc30086071bb6179c0c14033829a00bc011803300be01e61f88b4e80bf113402f40338066017c011802f05d2051403c844d157901e6017802305d23abc563403380f6017c076840d043e0674011814d005e0ba42fa85e50bc2363c31a8d9700f22fec21680331d2901e66b78ade80bf087c0ce8023029a00bc174805f17062b440a282e9004600bc10f8ad102b601ea02fc21f00460534017807b0b22017c03c819d011e05145498e3b05ea037c663408f9c76037c70881a3153d01e602f821f00460534017807b0b221a5403c889d1b9206e203cc19d01c6036c0e4405f85d200bc011859100be217c701845b1579017e2c88e3b01be0ba40178023043e01ec34a81de805f))))) (q (q (q (ReplayFast.packedGroup 6 0x3d417782bb1be638dc02082070a523a8c66785a901360f4c60e818300a60d1409583ef19bd03d64378256804b05b415982b90b6e075c00e81fd0b5a0adc5ef84eb0a1216143338d6b1cc609b41c98351019a0b5401282c90b1e252433c8327017a124c0ca84dd0765033614580f5019909b65ef84eb0a12161433886270ab607462ed830a82db0acc2db81d709d600740fe85ad040205b45ef84eb0a1216143338d6b04da0b540e8426d97be13ac28485850cce35ac13682ef03a109b60e882bb03f207a671b852d183905b615982b90b6e075c00e85ad03fa0adc144828b02d907464a4836082db12fc7428351019b104c20a85bd0aba164c2c085a3086a384c2578526803b0acc15c85b70b5a07440eb87ad05ce09b40f482b703fa13ac284801d1316266471884c8803b01147318bdf0b0a19c4313801d12fa033401083451335033613682e7019a0b741798256803b2f7c2c286671ad6011413682e71cc600740b6830b0b560bcc16e80cd129e0d14010416d97be00742c286710c4e011413682e70a6214a40b680cd05ba0bcc2ed401d808a09b41738e63061e0c2c17982dd019a00841a3801c861f14cc4bc42e192b20be4070819910510b6e4a48257863220ac0cc88b883a309b415981d1042202bc12b84b883d33a5c10981e903090636022803d1af9061616d830f05b60634170412587c20e3a030c125197100ee01d806081af061406b45bd81a636242f7814f0136149a1c9c357072516de0eb836c8b6b06e423f45b3813a172a279c4f509e6344a2d6c1d709d90bd65738b2905ea2a622d4c08b011a14ea1b9cb1d14ae0bfc6798aa686df0dbc1b98d4d06d2352a1b9c37306ce354a19cc3a10671156e2ad81588ae337e4113455b993e114c2a7ce0f19b20bdc17c8a42885b14bc21685288a9b121432a45499cc6078210ac2150a79151e1cd852e8667398c199454588da3102199c15f06660082293cea11d45132664889a508aa20a2012c2c90049005600a84c90a4d14f654e852a8a5b0234751442d849a085207ec0450859007600e801301f9149e293845b0882225a293c8a308922e5228ec35107cd14563428e1f1bd10b3617f8326800738c41a88df703ba000a0fcc1db17f2076c0fc835b059904462238990804b349c01283570221141e6a8834f86a236f45ec834e85ab0b540fc8e691c92349c1ab812a8a072204223887089ef073c276419b833625da1ddc3510f690e4e1a3812a84430e4c110886483c70eec51a4087810e078c45f44d98a2a13fa122c489048909ee1fe827a89ab15ac59d42df9cb214aa10cc06d043104e62448138829b053460a42d583f20b52137c2df04dd133628b8d3289730ba425c414d99ea053422c89a0876f0edc2278443122912fe25f845708a6218a25fc86508be2bc225ec4bd087a115c42c44bd90ae112c56544b9908a1afa258c45308be224a253c4a7169210f45a044a98b0613240b98b7a894f111c2298b7c820f041c68844a18b4206a461c449784d60b4223cc94b12b511c62b185650ace2a32099c4a9026508ae115822688df142c59e446b86ae0d1c0104437828a0b42217c5610b2d10b665f80fc86f70d1c1bd440f87fe0fb2201c4030a1213a416b850b081e0d2c4cb440f8a22142c4c444038a1219da1f6c1d9039a00821ecc34b07c20e221e0c08b013a0fb21dec345066d0dee1ab837a8777279417b89f2876f17ec48c43b38fda06640ce88a08457198c11543af868a13a20d8c08d013606c21d3c4850b250e6620084b5199902260448c16871b0fec2ae437b812e0a321bbc0090459032602380c8869f123c1fe809705b20d4c20f418f897e063c241434988ae114c4194343868620dc2258a12868710f422b88388683025c16c8172867f150c18b433782020782199c4030dad0cbe0e3868a865b151c29e8bb286530c2c2a085ac86430bfc6ab8499028a39fa18ec3f5186e37a2099c3f9091604cc737431b891a138a18ac48b1d15044e0bc84a91c4a044a0acc15914a205647368aa082b3056417a8bd114e10c460458e1a861b095c12d809e8357023404d81aa860b112c59842fd85ea06843178e0a83c7021c33940038006078a0adc00302b5072600181c88373000c0dc41e1800607820e9c00303a50b66001839885ab000c72e42cd8006377a164c0031c590a460018dca8433000c10c428d8006335a13bc003074d09be0018b7683bf000c1a7416d80060cca0b3c003060904ae001826e8237000c622411180061f82080c00304ed036e0018bce8193000c2e1409f8006027a010c0030041025e0018d66810f03b4072883280af06640718cc680a73874240404786ae3a7420e40278a2e011a00bc00303721d8401040158222036a005c3430c21000e00182bf05920054005829102560c340804015804e002c0958015010e014c1c6809702d900561f08167002a133466280c8802b000c5db84930192015c34d400b8522005400585b703be0a3407d8016804f009c29185b6804f0b24148812b004e148c0ef4027802a002c07d8017004e122c08d8385083d0b2615e80028577076c1174297891a3182148c2b3000504ae095805304bf148c1c7412b84be04ac14885b7023739bc029800302360a32148c25f0256122c00185a1002a002c27181a9194d0a36146845f088e1a82146c6970896) (q (ReplayFast.packedGroup 6 0x514516421d828a1f120c6cc650b3100be13a802e810b02341cb83dd0109008e714818d0045086e17d85c4839709cc6d2402f839600ba10cce57073a075a10ac273008101761f1807d04b601720c3c21d077102862468d490142027a038c071030d008e6df80231c51075e0eb8528840b0e6c01040d381a610c2084c1090a56084c010407f828a2fea036cd3d09f2345a01ec2e9042202bc729854700da01fc06d826f0b6600f20fcc1450cb50616108818483d7199449d41e9891a3a2a0e8c5311c65059e1ce8aea818708446d280c304ba059a0d8c2111c6614e40c2417d84f23a5a0b1cd6b0c1613520aac6690ce2180c30a86270a2904ce00482f08227081c26d41118692324a005c3fd0015005e037801681ab0d8c11d40b5813a068a01ec0b50431004e6fd82e1007a004c04a80a595d6030c1d1406f80de01cc2404083867a0d1c04180d506f5020e66483fb051900961b6801f803e04cc041801d01de160c73184ed06ae0d341a381011d1e058c2c286690cce19c430186151ad6189c05281b30c9a05f401281130221029600f84ed069a020c731834706ae040474780a5005e0d040d840a58106007c73184ed068e0d5c0808e8f069a0442020c1eb1d2d00960128443088e2ae428a8906804b009468685151d6e131c491402595ae116455a401f808200940778133003e007421e80a502270b8427640a582c616143338d6b0cd2180c0528929144e35bc56e40a596022d9c6578ac2808304cc012816301de16143338d6b003e13b41708b6316be2bfa012c583010604cc00f8025010604cc00f84ed05c20ab402080998a4e06ac25784e1079a0292020c57f0225009667284ed1cc600242d1859309221004123827500823a1c117839909660c3200fc1d1003e12544b5401f892a160c0e88b7b0132007c0e8808304e613b42c182470a4e12bc14e8024803f13b400f824b0a5e37c4295409989da07440f48d8b003e0854135809902aa05e463e41e9810604cc0e884ed0b062dec139857f048e1574293809b035617dc16e858f0b2203f627183cd01f907461568082836706cc2218459169106ce5aa8447172d06c6281845f060904ce1538082822b0f7c59640cd803a24f2058c0ed186e1fa2041c083019a0e0430e884f04b202c40e082050a4604540f484ec822b020c066838101620964427861d0382081418a8523003a03bc2768211183a023408a8bdf0a4e16143e4866901be180c6f480df01de32545204115941a11644fd40cd892a0454066897e822b06cc2758517092a13b404185a10266362c08a82c9090a05e417284df186638e208ac083092a06cc2c184ed09d6145c0998d8b0a4e026c25782bd022a0092099c5a1026606c20d9c495022106c624583470a4e06c429484bb079e393a0d8c3cd07a6393a0bec2d508b22f5a041c08304460db40be8053001213b41a5834506b60d44731858301220ae4010855b09da0d2c1b6800906a213ac07782f5075214a4751853107a60c2c21a810f059505f61b680830446014c07784ed01060d2c1a88c7306da11c42c286710c4e160c11180910ab607442534053873a3ae42448aeb1d460f4c04d805281230ba410882de810705f41118091001213b4275836d092a007c6c58083067105f611184ed0122002417084eb0b060db40d8817d0a4d06c624381b282fb002418740918122086c276822305c203bc24a82bb18e60ca425340d5841e05f42978537074502462768347069a088c19e84eb1cc600742c1836d0b0202441b085268123027429e820f012e02442ae8cbf01aa12a40b981b081070bd4020c041010616a40fc4361871a0d8465f87c886c3121c1fd82e104fa35fc107817d073e16a46ba8da88673149c187c08d183a0bd6100822e85df164411742e19bf6010472942d59442111c501422389d6145c11141b38366384c2d1422389da007407782e104460d2c5ef85850cce35ac334860305aa114c173c8ad129a1fa449d42e19c62088e0778bdf04461612088c11112fd0b6e1ce8eb91d4616a41e6808485ab25444b889a30052269a0d8c1b11ba5088e3338d6b132e266c4b78029129d00160db822300090b2e2588b4108ae21f2164c5a1074d0aee1b9844702b10ae610782de85430a842e642b795ca2b4421c8ada85430a8422e844310450a86413844b13550a2e499891d0872249a144c50909d1046e08d8d8084db0d54276426b842a027429341fd83fa008212bc20f0ae100f66fd803d1ca507f60dc833883f314ac0388bf70041060e0d0818282730fec1ce81390f91075e1e98ea2803b0a8400e4183833222d20b6c127063104ae17a8e211c4503f61e48528819b11644ca4025886a2dea00ec2b3003a075c275820105720adc0128c9f019a2bb44548b2f153e09ac4e08df3040e0b2c30a86210632066449c40cd85660ae400e802503fa16dc2d681d709d6080473182b7025603f41c98351019a0b540b640fd825605b417782bb1c6e14a475185a9013630740c181f90b2603f46c485a31cd616020b6c9bd05c222da095cafb10da2c1c7188455162503d6713839d1d450096012816d05660ae42db8bdf03ae13ac28485850ce2189c00e8e630b5a0adc07a839306a2033416a82da81eb00940b682b30b6e2f7c0eb84eb0a12161433886270cd218cc30a801d0402398c0fe85ad056e) (ReplayFast.packedGroup 6 0x29a40b78a6485732354399828701be03b45328003129909c62018dea847f09c4519894303aa0fc412c823e83c705143f38e5e837706ec518884f128506ee0dd850b04e228ca0ddc4f113e61c5451a856904e228cc51c86690cce19c430a8d6b0c16189c0f189d10b56085c2988535057203746868def049236cc0ba80ab03750ae6719894283c713c41388a331472199c6b581e284e316e44a141e3946a0c9c4a182f30396078a0dfc30305c1043e1d782b881bb03740878ae481bb03741868bcd03aa0d2c4b040dd81ba043c5358ae4821f16e44b34003891e000a06ec0dd15ca0abc06e8ae5021e0cf442d8a49057e2aac19c8ae6821f03741618ae481bb2ae43ab845f088e216c56b8e2f07f2009406e8e3b082e03cc16740dd8d2a29247178025038e0fe455c875701ba1b5c0df834104e2279407cc5111bcd037634a8e2f004a2ae4571850f01ba073407c40dd87f203cc08780dd0ab21d6a06ec0dd08ee10d207cca490eae11ac7178025038e396c07c89e50bbe2b9a1a0c27d01f20e4c20d433d803a279219cc70511d90cde11088bc844b00740f8c1f1106a0d4418f881483e320d411281f1068621020f8c225106e07c419b8c6b10650cde1f0851f1d1a0d2c0fd838a844b0cdc0d383370a32089219bc841066e0ce20f8c83703e220e2021c34d0916366402180d0867320cc22381111c5e20e219bc8351d5e205219ace17050d0cae44e8b8308aa2d3a185c01d140d07f64b6898d06160cac5da82f7092626144af854d03f905be0a2816e800f34d46908cc31a0e34f40038c3c865300744e641f781ca038c4e5404f809e07da187c1d505c10c361ba802486072bac0e781dd02a60e8401042cf868e0fb2123c32d01790836201820c846b0d7c27284fa80c3309c0308cf8840308042dc89a084032e1c4d080a3170e080454089a1003a285c5c485670f6e08d448c85850cd2199c6f386151ad6071c170809f159e2dfc121c1450cf508d676089a084570bdc16a4201970e0a9c5878b890806080456782f7041b0b546f586710c4e176a100c9a103962e240e8c2f303a20b520d2c2cf050d063e0c784b6832311a425d40d181fe03ec0688416828313ac1ce82508147075401240178caa0204329821306aa005a04fc0810ca6083c72583550371021e2ba858a80e3021c439890301c627f202ec1d509d63abc0ea8e3109da080411580a30486080429082470606080c00e81d509da08ac17682c500ba08a40388141034a083404f414183aa13b411585911c62213c00e84dd024600242c084c1032208d40a0430383aa0804276822b001238c42908eaf055a2dea123c52103aa38c427682010456002475782948487075427682010456164412183971bfa14a2121c1d509da3abc100822b1c62028a115c593076208ba0b7cd6f0c02365c6ed8ca102de38aa06dc9bd01b62ba43fa80c316e50636121822a81b72ebc06d830c82f312640a28dba81b709fc06d8de30c0618840c68bab16e612340bc40db81b62cac17b83031c121854310818d1756185c6c78de904fe05e424582468607071c10389bd04fe05e42c8866101b62cac17b83170c42180c6f48b7304fe05e42478246831b036c59581c5126d05e606d8b2b05ee28dc49b82db0d0606346f485ff0c02180c0ce8ddb0c422eac3e28def028605145d2817918ca15042cb418d81be091c71d8b99031a12743e48ba481b72dcc181830f15d226f43fa835b1b4a08442a380da86070c3c57489bd0606084429e430f975e24dc4de82ed054e2a6c5b98053174a0c840f98baa861b007451b41f788f60f3a0f8c43f087220f2085c1f103ee13aa008c01102150a3623484b682130424703426f8b4a37a20d8cdf7053a36f2061c35b05d2059c1088e3315d6151c13780db1be21d640618845036217dc14642e1842213b4048865305c10c1613182f918590bd62908716815f1dfc748401f860a02bc57982f5061a2cdc4c181d5057e007c5a3430d815e2bcc15f8b4708ae0af443a40af96920bd45a28533061a2ad40578da114ce0c3c1578b46861f0b54179830e815f0c3455a82f5180a071c1948bb904a602bc4c1432985f2299c179830d156a0c3e0e58982861b0bd460282f7061a165c34182db12090c3617a853316890c1600e89fe85f715f41bd827306690bd6427898282130ffc6b1835302110b6e31386090c36145214fc5851bd6158c5ab428b9a5e27aa105c3b7051504a606d82e2824f049c0948bfe82c3122402982da82bb09940a2816104160e440ae82d084a314bc05a81bc82c303b40a28e950706328201fc34b09da133c751852f011a0f6c1da803f02c106161748e3304220d6c2a3826f01b609440c241f38b420f92091c84f00a5023e636808f024604b45ed408f98da07cc5e1404b811e012a097c29f025e048c5ee42f18332314a16ec87d114e0d7444c42d9879a14ea00fce31003d0b56201830a85970124299880e846f13dc14e87d8837706ec11b85fc8593105c1a382d885770d141aa83368573343c01081dd09d50a7619e809684f312242cf4275805e0c7c1ad83bc84d7122c1a08097068e105a12ec489073a35fa12cce31004907b60f685171801002e0058e31081e36f2125c5790a26195a080c34506aa040203fc2f7093201fc0a283be848f2e2c07689368477269407688b68447))) (q (ReplayFast.packedGroup 6 0x1b8c00c8eb90912194c298824d037a005c1ac86fc82cf1c2c650871082cb0a9c04bc6d902ca00643c0809703a2072a04bc1670cd2185404b416780320594138878082cb059c36c827f0e5e0064031821b0c2e09e40c28766812f007413c40198032025c14586d8812f0a2c04b8123803a1b3a04bc29b0516025c033806502461a340cc80e302ca17946c78e73055e1b4a14dc6b1051716e404b42798e0606b43a541e3803a1c2a0edc01d0e4d05a6089874c82470b0c04b410983b61f9204bc6f7012e048c3d540978dee1b2400c877b00ce01943ee82791b821fac0b580df00c601ac03480970f7e39bc0b987cf07e60ff43fd81e30be21d7429881090149025e36480190ef6019c032827902d20664354806300d6328471e86490e42186c15180970f5606143ae42798032019c03585e11b2e328423a86f70f7e0fdc13c87cf01321faa13cc06700d639343fd41c581d208020b3c01d0e05057e46086fe80330afc00c413981ca07c200cc6f7003207a43d54097835a057a00cc2bf0ff604e400c82bf012e1aa415a87210fba019c0358e4d09321924323861b0d0206b43ae82a70e8a15b42ca85311c661bda04bc01d003204e415f87dd0e421fec033806b1c9a19242f480970d9104e615f86c90272057e00e872082731bdc0af81390f7d057e03380651c7a17846ed81ad0eba059c3d541398f56059c09c4019857e1faa006c00d0031054e6e086b4819f071411f40998012347c73783ad1c5e0d1c12b8153019e03cc0af8a7d0131095e73181d304ae0082111c22313cd08161a6830680e701cc10241319d1e15fc1fc829a824f049c09841e583ca011c2e0841882632fa40988caa84ef0fe43b98c6683ef20b40fb88d901d222ea13ac4050ee5060e0c180fe84d30074511426787fe0ff40e98258838b37a406e419b803a08fa0c1c3f91d3105e60bc87fd1036067441341798306066c45541419bc60372057c0af17e21104057817905ee0bfc22182c7093615ac26181410cfa301c2ca8531038a0ce41e18af8838b14c41598eb90a56081c0e281451862192430d8e2b140e0f0c50241c594d20aac5a74141815e05e417b84430c06190c61881411ade378c0e38e3104ea2bc20a0c643186202bc0bc8443058e130c0a0833902b20a941454141858e0acc5038a0104f205020bccde50d06189c33e81790c06110c21c8441038a099c159826904eb2ce459f8279130109a67188351038e1ed46f18a0084cf2bd41dd8af0815f02bc1348267057e1104577426784d210e414282751bca1a0c313844504ce071457f4275850a0bfc17b8a7305562bfa134c44304ea10e41348b6084eb110c2208b3284d309a42218bb101b509a6603867d0c8630c4221843904d22db46ca8b6084d3301c340864f08721a0c313849b057e0a1457f82f71a51099e160887e831b14ac29e85a90319094e00e8a18828305042898160846f06942dc8818834b217c0d280e70a22034414c84bc83fb007416240e790be206400e8253046e199c6b581a510b22184349830d04ce071c42e8c0701ba039c0fe4267834a217c5d884bc84a7034442f81a5088e21620d2c1a510a908de4308deb10bd069642f81a50a121bcc28880d0834b217c00e8e2f10ae06940e3830d08a603420d2c86110be07c46f586690c0606920fecdeb0cd2180c0fe42358aa2089620185848437159c6c7866b0cca0cc42c241fd83e232ec0d240d1844a07f443d869910e220740618853100e0344439844f087a05bc43c801f0e3621da068c35b04fe000c247835101a107f62dc881c837f0bfc5f74045808a32fc07d419f84a637ba0c0c5671805044e73181be81cf0d3411b4085891a0212001cd510005002e6a8800a81070d44041409781c61ec2048c3951c75017e15c8041855e017c731809700820244061898a8123039c4c58e6303aa06fc04840e7863e262a020ce63054e09cc2018041004a07540ec81cd03c2007c4c680e709d2145c08940e7854e00940e384031cc609cc0f0801f0aca16143348603050209a413382870ce2189c3338d6b0cde18fc17d8c7904d61b6c36f896d131220741eb8533064e039c0cf8181094608d410d40419cc609cc0fe801f0afe339460583ed008213b41aa827683fb0a9c73180c3080607b40898351084231e2089c5650b0a199c6b58e6317b213b40ec898d03fa14cc4c440979cc6017c157827302263a3c00f8349080615942c282590cd2071c0ec81cd0c06025c14380df1c0e09640ea84431329044e1568a4a80bf0abc1a0835f00be1e640898b41087a007c4c682751669044e12c81d506f60a7a02fc35f00be07540128e31067a16840ea8c9d004a09c413a801f087a240c559815515e1017e13882a70cd2180c089895f00be0db2089c95f131a100c089822b12d9044e29885330a56044c57c429f880607b414f437b8cd2180c4af8de306c3071c12c435f957a242c1a9c349167e262c599816f02462d3a1a4c98b1bea2cca1a0c2a70b460d24201833d12be0d040e3836d053e199c6b5898d12da32bc4c44349854e168c4c5805d16650d0e42780da868332ec4c6433d83aa0174012433996a62d6455e890b15f602be0ce80ae859f2d645aa844f16810ae615c82d712990ae653887330a1214845378deb0cd2199c3018d6b14c6235415c81c7129a0b8404f8e31147e) (q (ReplayFast.packedGroup 6 0x13cc03640c792e2031c0d98533162906ce0d281ad055e2c4a0d6cb15034a0b5417981ad04e636944b841ad834a2c5416a8aa5060225c455281a50106199c6b586690c2a2c540d28403003a27bc65d81c7004a135c47b803104ca1dac04f8b0d0be610da0d2c971034616e458941a392e2068c5888a550ed62c543b48aa501862bfa0d1c84f12e105ae6a184c719f105a6136802482cf378c4b0415f893a2ed43848d608107100c6f5815f0106129c11285630aca2e6c2678b68810708942018deb0aca057c4d882250ac6100c6f5856502be2e6c3ea808304ce2ec43ec81b282bf04c40af416588b208020afc15f044a158c2018deb02ca2e34229809516ad0596427815f844a158c2018deb137e100c6f589a708a62f544c64017802e171a0aec0170bf1013600b804c82a716a416c83cd115e068a05bcddb1b2e02da091c29d05921062090c1ef0382070c0904113933e22cc07ac0ed0e7d02962c286690c06378c475806b1599025e4aa88b31bce32c407681c701be267c7148024812b07541864081979a0d2c5054069936e01a41f88b5080d703b414385051bb101a6034889f08be116c2248ba9174614645c9406980d20b0c5d440698fc6114c22c8447170a2e8c5c98259075a019e0e6826a80cb15b4149403d80d600740f8803d046e01a40e38065102222440ae8439113a225c4148401110e07740e7879d04ba03d406c833280cb221c408803d046e0194436801d03e20d44040889d028a019c3008d971bb638ac10388290a5e0c541c888a31c9a22a2033c01d00d2071c0f8803d00cd01a6034806b91460194436888703d220a2034c4c3110e0dd47188a4a80cf378c11b40659152019401e81a480cb20a400e81f11022018e16d8683195e0d0a01ec6ab1052030c4434019995a282200bc019007a19a400b82250ac61b142b282710fa604c43e1845317aa1e5a00bc0170032019401e86690ace161428886fd07e21e5a00bc019002e019401e86690ace161407781c700c619f417c85ab0a62150c7198de102450196031830f0da5018e031875f03b601a400c80170e92092410d861680c700f4334801900c637ac0338069002e00642b08255007a18842a18dee80c700f43348019002e1cb46f5867d0b5618842a18c5c807b0074035801900c6071c0b28065007a09c411282730f86159474787d2807b018c0e3815300ca00640128017062600f2032c615002e019c032809502be1c0204ac06500c6071c0358615003206b4396856701de1612032c063038e05940358615003209c4112856500ca06b43af40658e1604c4387406380d6006404a806302ce1cdc301806502ce025c031815300d600642b385850a12044c69880a4812f1c2c332873a80c7025c0b38153002e0c4c031818482cf01ac301801904e208946b28726812f01ac00c8095812a1854301801700ce025a04ac095044901960b285e302ce019c032816882cf10340b5815282cb01ac0b2415382a606f20b2c01901de0c340b284530f2d05966f5801882a7006412c81c7003a01ac30180190d9e199414082350da5025e04b88c1035a093204bc7010cca1cb204ac6150c06019c034855105a20a04380406b803a025403586ce812b025403581670cce35ac2f180170626007404b81530375025e10880170626006404c870f0e4e159473b82f305f2072c37f4095803a01ac30a801700ce01a404b406b8c2a06b403586d5012a01ac0b38165038e38c20b2c615035a1034301828701be0a2a04ac06b0c2a06b43a6406b82ce190c30181d1043205940e382870502037c2a9809500ce01ac0f1416583be059210cc1df03a200640b380250032180c0e38665069a1b4c1be86df088e1bb20efc16706a2059c30181df038e0a1c06f827b00c6123c207841c83c711d437741df9c62059a0e8c60302ce0b840e382870502037c130800302af044c0ab41678c2a018c0de81670f360744061875083a306b40f141678cce35ac0b341698e0e38f435e416780d6019c3218ca1037a185400c8063003a05a40b582e102ce074404f872682d3007438387a1035a05a20b5c1cf03ba007403180c302ce05ac0dc808102021fdc10c41bd8dd2048c03385e300ca06f20b2c0250031025e3808e5f0e4d005e00c801702ca1614288850b0d8a213c36f8017003205942c2850b0d8a018c0ef80970af609d204bc01902ca005c2c287db0a161b14267879f0032025c225843d057a1a7a126c01d0dfd059600c85610ace05943a441d18c2a178c0338065035a07420b3c6430c2a019c035816704f206b412642798c8618543a881ad02cd0936650875482cf019c0358166802f025c0b2801682d718540338069049a1bfc24b8700802f005c3338d6b00c600740b5853104f21bfc39381bf0e02030c3834279802e19a4126860300c6030c1708303038e2ef40ab424d8c2a06b430185e30032019c032872d0d76199471e81c704b21d420c6c211018606320b5c0170cd2185413c86690c2a06b42f1806700ca093471e816b01be38cc145c74d00061d4213cc01d00ce01a437f87271c660b4c380424d9c661aea0e8ce3d0d75005e03380190cd2178c03286d3002e007412c86cf0dd206f671e86b0802f19a4321860300ce01ac0e380170dde328437486e3037a168437e8e4d0de106f624782eb0cca1b3a00bc6671ad6) (ReplayFast.packedGroup 6 0x147c38b857912a9015e052819900e2005c0018079189e01a400e870505f2015a052c8b3013f01c400b80790a3e0b5a03cc9b500f201c6038845f013e07544da409f80e2117c04f8e3116d9027e22f811d00e20d8c1954071800614640388449124101c60388003013e029405e8e6f01a102f60528071003a047405e80d1855e01a43828449151102f62bb82af03050296001801f0a4215cc2248b16813f1154038801f018e0abc53f870500d101c600e80710892287a038c01d055e273c03480030ae6007c00e89f1118e066417c851b00af0384515400380d2015c001801f013e2aa447c80af162e02942d18b21089e031c00e8e2f00e20cf40da80d0814b007c00185b912e9000e0348003003a231c04f89e300ae067417b80e1012328ac42789408007015c04f800311d601a417b80a5125e02f446e80e30586202c0d0830501c2037c04b892d0a360242071c92105fa0b0c40540bd813e015c00180a5055e24ba052c09f00ae000c475806905ee01044968459089e005c5d88916800701a40ce80a500062b7c082844f0886291c566813115a9000e13282f70bfe15540e380ef017a26d40018b6c814b0674052826505ee02ac2ff855501da071c3f28b811c622daa052c5b912c9015e00e823f003e027c06e8b1f125601a40528a9105ee055402b808311360ac45d040a580d20b6c34185ab0a6214ac10385410b61027e08480e3014a027c07a8069003e00744f882f9033a3b1436880e1143e187c5158d6b0a3616ac29884fe81eb01a405280e3013e007c29080f5061e25d207ac263033a0be40758554814b029407a409f81c6029400f801d022a27c45908a59163e113c0d28071013d045603480f5022a0c3c4da4115820a042618789b2820b0be40ce824681eb0c3c4aa40e3861e22ca052c0a504e6038c15789b4814b09cc05280e3895606ca052c9b3089e110c4cf837d1351025e07180e9122d007e153801f057e26d415f801f16da0afc00f8a93125e0074516800300d215b404b400381be03b40018b82812f0afc00e801f145a2a4c13187df01862b7c17f8097040e14ac29884d30505025e17f826f1459007e07a8097003a007c50a80a303d2113c11f401f812e028c07a809700d207a400f851105120d2c00b401f8ac2398c061801f038e029200fc30d003d03d604b80711bea0342038c51100e1034601281c7003a282c6f38a76812f0074068809712822554459899f04c6115c07a8825132614442508016812f007c04b82890696264a04bc0970375034600e8105002e1f6c0688954820b14440dd809f12a9034604f894080e31f6c00b405f8c02180c6b58621067e165a020c50b1d65007e0b28017803a01c415f810902b2017c57c801705e60be417b8a6d1576072c4c4401780be2be4038801714da0ac4068890900be045402b81051575005e02f8af902ba2cf40ac81150f16010426180710b0615b448480ed0fd21c1421581630c02180c0cb801f1ad6188409b85990b2e0c5c5a6849f002e18a4233416385f2098c14181630c0105760ac811500e201042ce805f02ba155c2af857902e629b406f82f91b3a18043018d6b0c42166418c8493032a325a0aec07105ea01020acc071008216740bd805f16ad045602f8a05021301c4020859d02f5041602f81051311010602f8115021200740208a04822b04241258070821301c415f810915ee23cc5288afd030201c42ba87e5022a2a840578321003e2bd420086d71b06007413e80d90f3a2bba08ac1090ec625b40c28aee821300740848a0916aa06044868a7104c61e641898071033a263459a87e50186071c0ac85548213060408a807102ba04244a64115830201c408a87e5038e063400e893a831b36842a086a48303017c03885b91311048e245812280bf017c08ac5b900e1041673182e90319017e082898d0a662634038801d0a4224ec02f80eb1b41041603882bf12d902ae65782db0d05027e1b08de680e301c4147805f00e2007449d81d11412027c15389ea813f276c0e180830cce35ac1158caf0a62140450240718386007404f815d0ace076c07785850cd2199c33886151ad60454038898d005300a405540718386007404f815d037e076c07785670b0a19a430a86671ad6045465880df0c1613ac18982e102b201c46af8181032a04146e941db838e075449d898d1bce36842a186a4837f070c12c81c7003a05740ea893b1bce1424699897e813f070c00e815d0ace027c2c285090a160b5c4b6898912fe0b5c26682bd1921027e00e815d0cd2180c04f81c703aa07aa04fc6671ad619a430a8603038600740ae8259022a027c1738980813f070c12c802509da19a4301809f11e61fa4063409f838609643338d6b0cd2185473182ed05c207a4167809f05be081c5968a6a822b24ec50481d113b604540df41d19cc6030c4fd41c38616242c1a98abd13161e4c0618b32838307ec10184ea837b07640b4416588a605920ddc01d128106d604186690c06059e01281c702cd06ce06181568363379c4a741758a121bcc288846e82cf059c49e406d8096014c03681b480df01bc2da4141828208fa0aec2b9138d014e5b3826902ba2de44d689250f96030c02981b315b105764d687cb036102ae2d58217078e0be413186270c1216bc18b83190cca3634055817502b906ce0b78b9080db)))) (q (q (ReplayFast.packedGroup 6 0x4c403f8112839700a41878321024501fe091802908a20c8403f8019022a0aa409b41c988021b5a007c057001e0082088c0d502220bfc05041c3885232e20a5c423084e052a048c389012106fe1328263014501be037823e837b18543018de3065e38220ddc321014106d60ab80ef02ca0c84066403d909e036a00cc019007906ce00c822281b7006406d41b1803225120d6c019047506a600c82b6834b00644cc41a380322d72019c0190065065e00c8c4c832b00643914185803211820c1c01908c9060600c846282eb006456d4173803228920b4c019155d059e00c8b6082cb006453d415f8032283a0aec019160d056600c8b6e82af00644884155803224ca0a7c019116d04de00c89f6824700644f3411580322752089c0191435044600c8a84821300644d24105803226e2080c01912f503e600c89c081eb006437c40ef80322dd2073c01915d9038e00c8b9c81ab00645c740cd80322b1a05ec01912d1028e00c8a4c814300645684095803228ea041c01912b101e600c88fe80e300644774067803224e2015c019135d00a600c88cc804f00644934025923a006600c802b005201c4013801906fa00942c182ad0541009604186690c0601c400c801d00ce0094372893d038e07340ec828704d619b440f40278032009c14c8028804f006400580830cd2180c013807180ce028a034c3fb0005019e0058018805f09cc2ae402b85320062013c01d02cd006600c8095002e117c00c809503aa01e40778067109e009c01785830056224c44788090a660c3c15380e702aa06b2015c019012a0282013c019055a019a00cc5830032009c05e814c804f114c00b8bf1089e265400cc069005e00ac6f586690c06009c1478665038e0062013c069005637ac3348603004e00bc03880cd061a0282066c0d5037a398c0e381cd050209840f080cd132103564a780cd97e20286229801680e310f4013402b8a22005c5f8802a80d3009c229801717e2266a013c9a700e2031c01380a5131d009e03880c7054e00640e3801d0ac200bc05486090ce216140138175131d009e2b0802f003a01c406382a70032071c05486090ce2161414482510b4202f4034802703520e9418d407180e2028400b80bd97e2263a050c1bd1cc6117c22389510142071c01284ed020202f40f0899c817b100c0178d2d042a081c26d89628143020c3348603037a398c0178de3050209844ce81e1055a034411b4071805e0a3c17c8019038e028200cc30d003100be05e801d019a02540ea884f067a019c0128c9d00f2035413682a7005e0c7c0b081010006078403840d5861e0332068c2131a590336066801d17e2005c229893e817b06f400e872901a2251c04a81d5063e00bc00b80250202152405e40d1803a251c033c09500cd01c63338d6b0cd2190c0af804313c20bdc03840bd943a10ec51340a98cca378c19a40a5891a39d2050c5610cca017c6f34057841e194a007c00f073a06e402b811b00fa028204fc47d0005025e0a7800281230dbc00b40818876005a03cc083003101d6615838b002d010e02185b912e5010e58080751636010c433876f069d01d603a80d5002d01d658d809512e5010e08e85831616010c22e8b188087047422f8259002e0074021406f8eee0372035c27302ad01a60148019038e007400b845f08a6044407c884a805300640fd802880cf075400c4029801600a400c801d002e117c0f88067038e07540d840678a22005a014c50700520f9c00c806909ce016602c8016805300640148e6300cd01a675880188053076400cc017003a03bc12c80251cc60064061806b08a605946f5848d1cea199c33881a31ad62544014893e803313ac0128069002e0964229801901de000c0358deb0cd218544a888b10486258a035c01708a6269a00cc017003a03bc12c802509da0d140b484eb1cc601ac001845302ca07a40d1854f00de00640548a8703f22b4a037c0ef00e237aa035c1610ca63ae410784fd004206e40e480d90f3901a628b816080c712240014057895a054403740418a1a005a011c45b002d007e17c86010c0635ac310821717c20c62001c02300060b0c02089b480070104001801f003a015c2ce8069125e2c8451687df16da030c0318ade80af015c020805d16d9015e16180238082008c01e85b91049010603a804100f2020c03488b300e20bcc17b81cb11d5010603c80830082015c034815500d61ecc56682730366267a035c40300d6010203cc4030082015c00f88f9018e01ae0358453038e0c3400b40758082015c00f807511f2068c52c80ed1962142416b897480eb01d44aa804100ae01a4131832d022501d6034850500ea0be417b830f148d01d60388ec10b0901c633386711ad6189c2ed842e808301a400e801f13e201c44e782f900820242038c01d003e27c43898069041a250417b8a0b0186278a02bc0571bea015c01281cf0046000c44187a30245015e4c980230a0e2092011c003003a0474038801700ae01d40118043004901d602b807508ae2d6a03ac05700ea115c48b40758102025c03c800300ae01c403480170332115c3828a7f0696020c6be866900ea1762040c071002e00740404079803e007403880570006005c08e830d0086115c063405780e2005c001801f00f2027c02b851f07b225ba02bc05700e2027c03c80170006) (q (ReplayFast.packedGroup 6 0x2a43008d9701c6044424c84c701aa10cc033402589862fac0a8860503760092019c345063d00ae1ad802a805f006400d81bf02cd00ae03181210a5214bc02b808f004202bc06c809f0aba0f4c0c7857b1d45009e6f18189050d004e009858f00b9006600d84c30032069200dce63004e006c176801d001e00ac01481f300d60802015c027003601440ac401b804e06940828109052e123473a800f003602f400781a50212053c015816f02423b1c0404027804e03e401381a503c206b4084801b005600cc080816303da020a00dc14f005e02f40b78065003500ce013810503c2053c08080db006600bc05e80ab01f100ce06d81a5010a00ac07c856f0a663a8c1c881210b9e12742d3402783c2398c027803300aa009c035c155007b0374035816f00c500ce02780ef019a055c01e815c804f398c027807d00aa12341ad827f00e601c403c803300ce099400981d517f213b403d8021067614a4297831d0a62081c0d18ccb09261274059802680f70bdc1ba84ed1c6e06f41178621033d004e27b81cf041e004a039c3f506b6013c731806b01ce05a403985470a5614bc66d8391072e01ec01081d309ee0dd419d8e3701620ddc11480a3026e04346ba407b81da0294252809880e7398c03580ed07ea0d6c107807b072201cc05281c709da0cec20880b1014218c2052c287031a1804050c0a31b2e33942e7817480f7083c731806b06b614a4298808f004201ec04cc0ed07ea104405886310c72028c6b5860919ca0a0c0ba85510f75023e1a2818717f101f6246835b024202d4294852f041e015c03e883f0186008203ec48d015e044c04f811b00fa056a035c35b1ade05bc30081211bb614bc103820f1c56050c02bc08f024602bc0104055809e03540638025014200f6055803c809f078413f802900d6013c01480ee809f003c1748211005214ac08a815d0a62071c6d08164805f00240f081ad01ea013c13981a5181600bc1f98055050e071c27680d1057501566728009021203d4303863708220cec1f684ec809f0784004804f029e042404180f902021fa417c86010c0635ac31085db0b55013e00481a5014a00665f8814c802708b41d4852e8013004c27580091d7a07540ef4013801238ec004801309ce396a009c1dd00123af40d280091cde3af40ee8159012a04c400981b4801338bc0ee81a503aa38bc00c8009041100660ee8019009e02640d2404f83ba002400c813103fa07a470c834701e603dc2d1801d1ce204c473180210b2610d409981d700aa05f4109804f021e015c171401983ba032c15e80188197047403f81dd03c6008c0ac40099c62032c00481de819707ac1a8835701960d1c12b81dd03d60d440d241eb9c3207a60f4848f03bd07a620a831e83c7081400581df834a07761618577026209da0dfc3f102a1062603880ed01410456276822d044e096c60e41119c2a11cc0a2802481c7039c06e83ab0141015601082130a5614bc1e88054811f030c08a812280ff007415f800f00fe0a9c24685a10b260b9402882bf0312006404781e3037e1804305808303ba038c06d802b087e366c266811081c735ac0ef80e283bb023c24685a10b260b940ee8e4703d5077609081dc83bf182c0df843f1b36002c08840e381c60b340ba407f83be014615f85a105da01441f2815680a3007415f800f00a2023c2d0807f1b3a0a0c0f48ea9054e05920f4c01d001e0a9c0df407f803a003c176808f0b4218043038ddb0bce36140f4807f03f2083618780cc83f308741208db883130afc00e800f057e07e40c482a70926023c2d0816502ae36743008d97062a36140b3807f07ea385411c839115d603320fcc2bf034a062615f82a7031207a40414189891a16846c2801d057e0a9c249808f014a003c0f1860101f2062405e41eb829e35b405e41e3837e0a0a0f0c01d001d077e15f81a4811f0afc047801d057a068a0eec065013d023e0ee82bf01be168415e808f0031045e623854517e5023e245841f09c613746b88117011d07761918c7e8083142402081dd0aea1c5c0ec41dd86a2010442781a483b7025404f4041808207661a6851c83a3037c02fc069012a1062020c34d03a20b0c0e882bf0a1215cc00e80930e2e15e42af804100a6076402f8173114d017e06f81db03e221346ce82f900bd076e0b9805283b305cc43541d18082036a00dc12100c610b4091809f003623f2017c57f005d016e1b1805a830b0d8c0c2418386c6060a00bc365002d07361b5801683970da400b41c986e2005a0dcc379002d06ce22a801683630d9c00b419586fe005a0b9c449002d05861ae801682bf110400b4151889a005a09bc4690815000e23f80028247120c0014121873a000a08ac3a10005044e0a88002821f12d400140c3880e000a057c40900050256243800280ff121400140658802000a02bc24f024100a673180c2801f06540d8815f01860d6c04a80570052003c11f40298006048c23481950362057c02b823f005207a40d9813705ee087c0b98099022601fc65083910a5214bc298820700ca095408a856919ca036c28b810e80ff0bdc32486470c361a0472f8d1b040e154473b400f891a0e740b08245064a003a02bc1b1032a030c091802906b601fc057800302e612241ce805702c206e470088d7039101fe0e5811500520c3c09180af02e6) (ReplayFast.packedGroup 6 0xfc00084c301360024034805f0406032c04c80970032062c08140218002002400a401b8002026c004820300aa00560af80d880030024000801501b200bc0b980c6802b000406d801b020202ac004806b015e024c2ab81350fb201041c381270029006e00080db091602ac00d80d1082e155c03580ae8037000406d80ab006602bc049855700361f6200ac02f018d000604d80210002009c00a840d0916035c03780bf09a200ac20f803d025e060431d85d10062072469d8cb502fe3232018cc2517ba05fc5e5402b803600c2013c0010136009c00a802b006230bc0208033184e072469e402b8916024c015841e804f040400ac0090042010c00e823f01ba009c00a80f8804f2e5c545804300a632bc01780f711290006004802100160004013810116c9009e01f80ab01a2105c2ab8027015d0006010809b00d600fc0558009081a02bc2ab8419082e04d40228041070e018465c8c2719f2061405381710c76016c2e880008043026c055800900420244027803f009604d420f8419070a02ca025c00b001208f4025404f809e008204cc3cb1826062c0c7404f8012024404d802f009e35dc0254091813602440208033015900ae24580e700be064401581d6803f122c055800902c20b7404c801f109902b600480931a7a04d40e14091813602ac64087d90aae02bc0358031985e0152010c09b004200c4037c0f50126024405c801a8063008404d800901ae00c4068804b0196022401ec13f007500c601f8009082e01a4146804a804304040cd810101ba026c206827f197a03fc0378105021205140a38149007a12740108cf71a8219f43018141019e00c409680f10159042666a87c5093a109421386171b262a62082c0090fe6012a037c101012e017c0a180df00dd040605586fa81ff0024146849304fe00f42b585990cfa180c0e880ce807b0a6401e40ab853202aa037c4c500dd02ae07f81fb015613aa07fc0ab0152016469983e681f30024017884f104503de131867d0cfe1a0c301860f0c4e0a0c08f8d1081eb01ac10180ca81e7114403340d1805e021c05ccd99008b0a6400dc3510172007409d80d11bfe016400d804481df045c0e48d4f1aaa11b466e40d5950603a44e94057809207dc17c80d500ae04e404f40ed807e1062073c0a909b9035e01f800901ad01b604d806c8197032c0ca81cb1841032e61181c91a7101b603680cb01b2052c69140e5842614f2071c0a1015d015e02b8336801f05ec00740db80ae04aa06cc05706e5035602b822081a3015c0d540938126003a066cc0f001d032e02b8478818f015c34340c38e2e003a05ec573001d02de02b8c62816b313c00740b39776003a058c057032502be2c5800e8157162400740a98b3a003a052c579001d028e2bb800e814315d4007404380ae010a04fc057018d027602b8b048137015c184409980ae21aa047c05712ed00b60168aac80e701cc46c408780ae06ba041c01d047e003c02b859d05860abc0f88083011e021c607809905f210fc0214099801e0b0c0f882af087e0ca2043c00f0586021a047c057018e0be44e54087810e07c2041c00f058607c42ce8083181e021e0d980808107003c16181f1010206cc00785250b3a35e404082c303e203fc041808581ca10fc4624083801e015c1578c99191e042c2d98dc5087e320c64d84f500a5020603988c280ff015c00785b91035016e02d85bb0305008e0d980230401018e04d808d013a0f2c031407d8a12010402c403d803a08fc49a807d00e600a63f789bb16e200a401e407d805e002403e889902be229203ec17300462e5a03acd5903923122039c07500e201cc03e820102be080402b80c71d8a003c0d38a7280fb003c1618073040201d4222889280e7003c039800f0586015c007801d00e2031c03e8c4f00fe272c0f882f1143101fe007805700fa149462780c700fe1c140e08071024a29ca03fc07f111d01f600e807500fa05cc0f8407d801e167403e803300fe021c447407f80ae003c2ce80c7015608dc4108ea910fd01f60b9807480f7003c2ce808680f3166c29f84ca80eb003c03a82af0b72254203ac07500f200bc4494079801e01e41008519001e0b0c444407980ae003c06382f9033a1b44070861f1ad616ac29880790786014a03cc00f0586148427f888e80eb015c0638075003a284c3828b7c80eb015c00780c7033201d417c87051d02038430f82531ad6144c2d585730a62080426c802280eb003c039c5b9134d01c6157800e80d714940074067838a08fa031c2910031015e15f800e80ab01540d881b91841015660f81c91a6d014600782bf02f1013e01f8119181a106201fc48f09160094007803303820a1402c40338a42003a017c2c3001d00ae28d800e804f080c03a4025801e0a141f3401b8b0e003a00ac0dd047e248c52e8b96802716e4007c01d004a213c00a80130036003c06d802b004e0c9c341815d05b6055a015c02500360832013c01b0026005417b815c802700940098df501dd009600d81a4804315ac2cc8493093a025a00dc00b002500560098299057a004c004807f0029006603481da8027398c00d84c3003200bc014801d0026003c015802103520a540cb820b06ea02dc0e38601004d0086731801b09860064017801300560074007835b005200cc0108ce5004a0dd401f81c70722))) (q (ReplayFast.packedGroup 5 0x408e8057000900260008005001202f4079808080130014000808501010016009801d001200145f8893c801300144a3800907aa13ac0fd80588013000400280070152130c041800109d2003c0a98d1c800f00040114005800a002c05e8043000210fc04f4005800a00340048015000e01c421f8a8a800f001c00a800d000a01c421f8952800f02a40068007000a005c00c8ea900e229d200cc071148a05dc46d4017887e0056002807100230004039400d817a002e004800500e2004c4ab4009800a0004038845100e5001e0008005000e02f40388a8708a22a62003c001000a001c0388a86800f10fc0028071151d000e03280cd0b1a000a002c001000a027c21f81b308a2010c05e809d1d5e023a002cd9d0c02180c3058621000e002421f8451000a00a449a4005815202f4002400980023674300860b0c061884003811d00160024634400b80023674300860b0c06188400380bd004600260008bf116c5001e68882f902d9000e05180d3000500165b4805d13610006055803301c60a6405580050916008407e8101000e0fac0608000800f0084002810100361f6424580ab01fa0e9475140018066008400280c3014a002404981350202006c3ec8041005e35c40938299000201d400e848b008e03ec062801103e2037c05580fd07d60c4405b81ef09d6001c0e381c9078a0a1c5f48bff183608cc00f804c80030084002801b005e00740198093001a122c07381e51c86030c0528047015603f400080b11d3e04a2002c01b0016001409e80ec800b005414c800b002e07fc0024017803630bc05d8d7100ee0fa2002c00b053207ec01a80010156001402882ef1c890016005829903f600d40108005002e33846778d0318b207d400c4017853200840e6854b19d90016005829903f600d400a8021006634246838cf119c6316c00b8cff007607d40458ce9000a14ec685401999ce08c40db802d03cd005614c800b006602340178039007613ba005c02f00120074005801b007e011c20c828d0b8200fc14c800b003600cc20b805900fa0094077400b803600cc0008095004e025c00c8015001603241c783c101c9005600a802a804b0e94012401580660052015c03300b1009e019802700c6097c02c402780120224005829900660fa402c4021803600fc20b80450831006e01980ab016500566998024800301c40178001002a130c04340158532000426180ab001200fc00d80af0aae028420c8135002a016409e81f5006e022c04680890a7601b200ac0ab003602bc01f8557082e0004261809b00120264020801502d5006e00d80010986008404d8009004e0a340ec84c4804f) (q (ReplayFast.packedGroup 2 0x1408e8049000a04b40008005001203a404f800b0006001c05e80e10632188c307807b000203a404f80d5020e014a001c00100160474004800501d2027c00680671b56068430f862501c235ac3278de500f2124c24c800300a6213c4ce400d8002002c08e8009000a03a404f80b5002203dc16585aa8017) (ReplayFast.packedGroup 1 0x33005e000400180131055000e0018001003a07c40098071102e03ac0c6400380fe000600e80710002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23072 : (runProg 6 (evenMask 217) (s23072,get4 s23072 0) p23072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23072 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4736 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5355,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u121 Z2121 121),Z6798,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3563⟩,⟨⟨(R Z294 u78 78),(R Z4850 u38 38),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5466,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),(R Z7100 u99 99),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3885⟩,⟨⟨(R Z491 u78 78),(R (R Z4990 u78 78) u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1568,(R Z5599 u38 38),Z1568,Z1568⟩,⟨(R Z2661 u113 113),(R Z7468 u99 99),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z4259⟩,⟨⟨(R u7 Z725 7),(R Z5248 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1837,Z5763,Z1837,Z1837⟩,(R Z3069 u127 127),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4774 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5383,Z1114,Z1114⟩,⟨Z2189,(R Z6849 u99 99),Z2189,Z2189⟩,Z3615⟩,⟨⟨(R u7 Z335 7),Z4884,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5509,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2417,Z7185,Z2417,Z2417⟩,Z4014⟩,⟨⟨Z548,(R Z5021 u78 78),Z548,Z548⟩,⟨(R u92 Z1638 92),Z5630,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u114 (R u84 Z2707 84) 114),(R Z7616 u99 99),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,Z4307⟩,⟨⟨Z777,(R Z5270 u22 22),Z777,Z777⟩,⟨(R u117 Z1914 117),Z5821,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3306 126),(R Z4523 u38 38)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4797,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z5420 u38 38),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2247 44),Z6872,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3733⟩,⟨⟨(R u71 Z370 71),(R (R Z4941 u38 38) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1439 92),(R Z5532 u38 38),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2453 u127 127),(R Z7275 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,(R Z4086 u78 78)⟩,⟨⟨(R Z594 u108 108),(R Z5200 u22 22),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u114 Z1741 114),(R Z5671 u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7788,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,Z4350⟩,⟨⟨(R u65 Z849 65),(R (R Z5312 u22 22) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z6732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3375,(R Z4586 u127 127)⟩⟩,⟨⟨⟨Z189,(R Z4825 u127 127),Z189,Z189⟩,⟨Z1235,(R Z5442 u127 127),Z1235,Z1235⟩,⟨(R u44 Z2263 44),(R Z6985 u99 99),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3835⟩,⟨⟨Z450,(R (R Z4965 u78 78) u127 127),Z450,Z450⟩,⟨(R Z1498 u125 125),(R Z5565 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2505 u108 108),Z7406,(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R (R Z4210 u22 22) u38 38)⟩,⟨⟨Z657,(R (R Z5224 u22 22) u38 38),Z657,Z657⟩,⟨Z1791,(R Z5715 u38 38),Z1791,Z1791⟩,(R u57 Z3019 57),Z4422⟩,⟨⟨Z932,Z5331,Z932,Z932⟩,⟨Z2067,(R Z6757 u99 99),Z2067,Z2067⟩,Z3451,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4741 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u22 22),(R Z5362 u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 Z2128 121),(R Z6811 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3570⟩,⟨⟨(R u71 Z320 71),Z4859,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1317 92),Z5473,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u126 Z2382 126),Z7123,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z3974 u78 78)⟩,⟨⟨Z514,(R Z4997 u78 78),Z514,Z514⟩,⟨(R Z1601 u127 127),(R (R Z5607 u38 38) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2666,Z7481,Z2666,Z2666⟩,Z4274⟩,⟨⟨(R u71 Z740 71),(R Z5253 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5773 u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u92 Z3115 92),Z4486⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4782 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1125 u118 118),Z5390,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z2198 44),Z6855,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3620⟩,⟨⟨(R u7 Z340 7),(R Z4903 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1426 92),Z5513,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2428,Z7199,Z2428,Z2428⟩,Z4043⟩,⟨⟨(R u44 Z555 44),(R (R Z5028 u78 78) u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u92 Z1651 92),(R Z5637 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7668 u99 99),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,(R Z4312 u127 127)⟩,⟨⟨Z803,(R Z5277 u22 22),Z803,Z803⟩,⟨Z1957,(R Z5837 u127 127),Z1957,Z1957⟩,Z3323,(R Z4546 u38 38)⟩⟩,⟨⟨⟨Z88,Z4801,Z88,Z88⟩,⟨(R u71 Z1167 71),Z5424,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2251 44),Z6883,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3741⟩,⟨⟨(R u1 Z398 1),(R Z4945 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R (R Z5541 u38 38) u127 127),Z1461,Z1461⟩,⟨(R u44 Z2472 44),Z7298,(R u44 Z2472 44),(R u44 Z2472 44)⟩,(R Z4115 u78 78)⟩,⟨⟨Z618,(R Z5208 u22 22),Z618,Z618⟩,⟨Z1749,(R Z5679 u127 127),Z1749,Z1749⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7800 u99 99),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4367 u127 127)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5316 u38 38),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u71 Z2007 71),Z6737,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3388,Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1245 57),Z5446,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R Z7019 u99 99),Z2295,Z2295⟩,Z3859⟩,⟨⟨Z456,(R Z4969 u78 78),Z456,Z456⟩,⟨(R u126 Z1535 126),Z5579,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7421,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,(R Z4215 u22 22)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5233 u22 22),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u44 Z1823 44),(R (R Z5724 u38 38) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u57 Z3029 57),Z4430⟩,⟨⟨(R u84 Z944 84),(R Z5339 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2078,Z6762,Z2078,Z2078⟩,Z3458,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4749 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R (R Z5372 u38 38) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6822 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3579⟩,⟨⟨(R u71 Z326 71),Z4866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,Z5481,Z1355,Z1355⟩,⟨(R Z2396 u78 78),(R Z7145 u99 99),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3990⟩,⟨⟨Z529,(R (R Z5010 u38 38) u78 78),Z529,Z529⟩,⟨(R Z1605 u127 127),Z5612,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u56 Z2683 56),(R Z7550 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4283⟩,⟨⟨(R u71 Z749 71),(R (R Z5259 u22 22) u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,Z5791,Z1871,Z1871⟩,(R u126 Z3209 126),Z4506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4786,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),Z5398,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2238 u108 108),Z6860,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3707⟩,⟨⟨(R u71 Z361 71),(R (R Z4927 u22 22) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 Z1430 92),(R Z5520 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2434,Z7224,Z2434,Z2434⟩,(R (R Z4055 u22 22) u78 78)⟩,⟨⟨(R u44 Z564 44),(R Z5037 u78 78),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u1 Z1678 1),(R Z5654 u38 38),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2825,(R Z7713 u99 99),Z2825,Z2825⟩,Z4322⟩,⟨⟨(R Z808 u78 78),(R (R Z5284 u22 22) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1968,Z6713,Z1968,Z1968⟩,Z3341,Z4558⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4813,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),Z5431,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2255 44),Z6923,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3759⟩,⟨⟨(R u65 Z422 65),(R Z4952 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5549,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2489,(R Z7336 u99 99),Z2489,Z2489⟩,(R Z4194 u22 22)⟩,⟨⟨Z638,(R Z5212 u22 22),Z638,Z638⟩,⟨(R u114 Z1755 114),(R Z5686 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u57 Z2941 57),(R Z7824 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4383⟩,⟨⟨(R u84 Z901 84),Z5320,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2019 71),Z6742,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3422,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4838 u38 38),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),(R Z5453 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7044,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3864⟩,⟨⟨Z462,(R (R Z4978 u78 78) u127 127),Z462,Z462⟩,⟨(R Z1547 u78 78),Z5588,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2613,Z7442,Z2613,Z2613⟩,(R Z4227 u22 22)⟩,⟨⟨(R u7 Z710 7),(R Z5237 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1827 44),(R (R Z5737 u38 38) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u57 Z3033 57),Z4441⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z5344,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z2082 u120 120),Z6774,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3489,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4770 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5377,Z1105,Z1105⟩,⟨(R (R Z2185 u108 108) u122 122),Z6834,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3595⟩,⟨⟨(R u71 Z330 71),(R Z4875 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5493 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z7165,Z2404,Z2404⟩,Z4004⟩,⟨⟨Z543,(R Z5014 u78 78),Z543,Z543⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5618,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2700,Z7604,Z2700,Z2700⟩,Z4294⟩,⟨⟨Z770,(R (R Z5266 u22 22) u38 38),Z770,Z770⟩,⟨Z1902,Z5809,Z1902,Z1902⟩,(R (R Z3234 u61 61) u64 64),(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4790,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R Z5411 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2243 44),(R Z6864 u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3715⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4936 u22 22) u78 78) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5525,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2449,Z7263,Z2449,Z2449⟩,(R Z4063 u78 78)⟩,⟨⟨Z583,(R (R Z5056 u78 78) u127 127),Z583,Z583⟩,⟨(R (R Z1706 u99 99) u113 113),Z5664,(R (R Z1706 u99 99) u113 113),(R (R Z1706 u99 99) u113 113)⟩,⟨(R u117 Z2864 117),(R Z7777 u99 99),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4330⟩,⟨⟨(R u1 Z817 1),(R Z5296 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1975 u118 118),Z6723,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3357,Z4570⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4817,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1219 84),Z5435,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2259 44),Z6941,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3764⟩,⟨⟨(R u65 Z430 65),(R Z4956 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z5554,Z1487,Z1487⟩,⟨(R Z2501 u108 108),(R Z7377 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R Z4203 u22 22)⟩,⟨⟨(R Z649 u78 78),(R Z5220 u22 22),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1760,(R Z5707 u127 127),Z1760,Z1760⟩,⟨(R u121 Z2957 121),(R Z7832 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4403⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z5327,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u56 Z2047 56),Z6748,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3428,Z4631⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4842,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 Z1279 121),(R Z5457 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z7061 u99 99),Z2334,Z2334⟩,Z3880⟩,⟨⟨Z482,(R Z4983 u78 78),Z482,Z482⟩,⟨Z1560,Z5593,Z1560,Z1560⟩,⟨Z2632,Z7459,Z2632,Z2632⟩,(R Z4248 u22 22)⟩,⟨⟨(R u7 Z719 7),(R Z5242 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1833 44),Z5756,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u121 Z3048 121),Z4462⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z5351 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u121 Z2112 121),(R Z6786 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3505,(R Z4730 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4737 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5356,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u121 Z2123 121),(R Z6799 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3564⟩,⟨⟨(R Z295 u78 78),(R Z4851 u38 38),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5468,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u125 125),Z7102,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3886⟩,⟨⟨(R Z492 u78 78),(R Z4992 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1581,(R Z5600 u38 38),Z1581,Z1581⟩,⟨(R (R Z2662 u99 99) u113 113),(R Z7469 u99 99),(R (R Z2662 u99 99) u113 113),(R (R Z2662 u99 99) u113 113)⟩,Z4263⟩,⟨⟨(R u71 Z733 71),(R Z5249 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1838 44),Z5766,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3071,(R Z4470 u38 38)⟩⟩,⟨⟨⟨Z35,(R Z4775 u22 22),Z35,Z35⟩,⟨Z1116,Z5385,Z1116,Z1116⟩,⟨(R u44 Z2194 44),Z6851,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3616⟩,⟨⟨(R u7 Z336 7),Z4887,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1423 92),(R Z5510 u38 38),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2418,Z7191,Z2418,Z2418⟩,Z4022⟩,⟨⟨(R u44 Z550 44),(R Z5022 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u92 Z1644 92),(R Z5631 u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u114 (R u84 Z2708 84) 114),Z7630,(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩,Z4308⟩,⟨⟨Z780,(R Z5272 u22 22),Z780,Z780⟩,⟨Z1919,(R Z5822 u127 127),Z1919,Z1919⟩,(R (R Z3315 u120 120) u127 127),(R Z4524 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4798 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),Z5421,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2248 44),Z6875,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3735⟩,⟨⟨Z386,(R Z4942 u78 78),Z386,Z386⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5533 u38 38),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2454,(R Z7276 u99 99),Z2454,Z2454⟩,(R Z4102 u78 78)⟩,⟨⟨Z599,(R Z5201 u22 22),Z599,Z599⟩,⟨Z1743,Z5673,Z1743,Z1743⟩,⟨(R u56 Z2885 56),Z7794,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4362⟩,⟨⟨(R u65 Z851 65),Z5313,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),Z6733,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3382,(R Z4587 u127 127)⟩⟩,⟨⟨⟨Z194,Z4826,Z194,Z194⟩,⟨(R u57 Z1239 57),(R Z5443 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2265 44),(R Z7002 u99 99),(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3837⟩,⟨⟨Z452,(R Z4966 u78 78),Z452,Z452⟩,⟨(R Z1499 u125 125),Z5567,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2506 u108 108),Z7409,(R Z2506 u108 108),(R Z2506 u108 108)⟩,(R (R Z4211 u22 22) u38 38)⟩,⟨⟨Z663,(R Z5225 u22 22),Z663,Z663⟩,⟨Z1818,(R (R Z5716 u38 38) u127 127),Z1818,Z1818⟩,(R u57 Z3020 57),Z4424⟩,⟨⟨Z935,Z5332,Z935,Z935⟩,⟨Z2071,Z6758,Z2071,Z2071⟩,Z3452,(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4743 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5365 u38 38),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2131,Z6813,Z2131,Z2131⟩,Z3572⟩,⟨⟨(R u71 Z321 71),Z4860,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1326 92),Z5474,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u126 Z2386 126),Z7127,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z3982 u22 22)⟩,⟨⟨Z515,(R Z5000 u78 78),Z515,Z515⟩,⟨(R Z1602 u127 127),Z5608,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u56 Z2671 56),Z7488,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4275⟩,⟨⟨(R u71 Z742 71),(R Z5256 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5781,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R (R Z3118 u108 108) u122 122),Z4493⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4783 u22 22) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u118 118),Z5392,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2207,(R Z6856 u99 99),Z2207,Z2207⟩,Z3635⟩,⟨⟨(R u7 Z342 7),(R (R Z4924 u22 22) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1427 92),Z5514,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2429,Z7200,Z2429,Z2429⟩,Z4044⟩,⟨⟨Z557,(R Z5029 u78 78),Z557,Z557⟩,⟨Z1656,Z5645,Z1656,Z1656⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7671 u99 99),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z4313⟩,⟨⟨(R Z805 u78 78),(R Z5278 u22 22),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1961,Z5845,Z1961,Z1961⟩,Z3326,(R Z4547 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z5426,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2252 44),Z6892,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3750⟩,⟨⟨(R u65 Z415 65),(R Z4947 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5542,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7300 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R (R Z4118 u78 78) u127 127)⟩,⟨⟨Z620,(R Z5209 u22 22),Z620,Z620⟩,⟨(R u114 Z1750 114),Z5680,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u56 Z2897 56),(R Z7801 u99 99),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4371⟩,⟨⟨(R u84 Z891 84),Z5317,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2012 71),Z6739,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3412,Z4604⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z5447,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,(R Z7020 u99 99),Z2308,Z2308⟩,Z3860⟩,⟨⟨Z458,(R Z4971 u78 78),Z458,Z458⟩,⟨(R u126 Z1539 126),(R Z5580 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7427 u99 99),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,(R Z4218 u22 22)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5234 u22 22) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1824,(R Z5727 u38 38),Z1824,Z1824⟩,(R u57 Z3030 57),Z4432⟩,⟨⟨(R u84 Z945 84),Z5340,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2079 u120 120),Z6764,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3470,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4750 u78 78) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z5373,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2171,Z6830,Z2171,Z2171⟩,Z3589⟩,⟨⟨(R u71 Z327 71),(R Z4867 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨Z2401,(R Z7153 u99 99),Z2401,Z2401⟩,Z3996⟩,⟨⟨Z538,(R (R (R Z5011 u38 38) u78 78) u127 127),Z538,Z538⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u114 Z2694 114),(R Z7598 u99 99),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4284⟩,⟨⟨(R u71 Z751 71),(R (R Z5260 u22 22) u38 38),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5795 u127 127),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4508⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4787,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),Z5401,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6861,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3708⟩,⟨⟨(R u71 Z362 71),(R (R Z4929 u22 22) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5522,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2438,(R Z7241 u99 99),Z2438,Z2438⟩,(R Z4058 u78 78)⟩,⟨⟨Z573,(R Z5040 u78 78),Z573,Z573⟩,⟨(R u65 Z1692 65),(R Z5661 u38 38),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2830 56),(R Z7715 u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4324⟩,⟨⟨Z809,(R Z5285 u22 22),Z809,Z809⟩,⟨(R Z1971 u118 118),Z6714,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3351,Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4814,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R Z5432 u38 38),Z1182,Z1182⟩,⟨(R u44 Z2256 44),(R Z6925 u99 99),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3760⟩,⟨⟨(R u65 Z424 65),(R Z4953 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1473 u61 61),(R Z5550 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2490,Z7362,Z2490,Z2490⟩,(R Z4195 u22 22)⟩,⟨⟨Z644,(R Z5213 u22 22),Z644,Z644⟩,⟨Z1756,Z5691,Z1756,Z1756⟩,⟨(R u57 Z2947 57),(R Z7825 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4386⟩,⟨⟨(R u84 Z902 84),Z5322,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2023 71),Z6743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3424,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4839,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5454 u38 38),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7046 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3866⟩,⟨⟨Z470,(R Z4979 u78 78),Z470,Z470⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨Z2619,(R Z7454 u99 99),Z2619,Z2619⟩,(R Z4235 u22 22)⟩,⟨⟨(R u7 Z713 7),(R Z5238 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1829 44),(R Z5745 u38 38),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u57 Z3034 57),Z4442⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z5345,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2083,Z6777,Z2083,Z2083⟩,Z3491,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4771 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5380,Z1107,Z1107⟩,⟨(R (R Z2186 u108 108) u122 122),Z6837,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3596⟩,⟨⟨(R u71 Z331 71),Z4876,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1370 92),Z5501,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2407,Z7166,Z2407,Z2407⟩,(R Z4006 u38 38)⟩,⟨⟨Z545,(R Z5016 u78 78),Z545,Z545⟩,⟨(R (R Z1630 u30 30) u64 64),Z5623,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u84 Z2701 84),(R Z7605 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4295⟩,⟨⟨Z771,(R (R (R Z5267 u22 22) u38 38) u127 127),Z771,Z771⟩,⟨(R u117 Z1903 117),(R Z5810 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z3235 u61 61) u64 64),(R Z4515 u38 38)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4791,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R Z5417 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2244 44),(R Z6866 u99 99),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3725⟩,⟨⟨(R u71 Z367 71),(R Z4937 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1436 92),Z5527,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R Z2450 u127 127),(R Z7265 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,(R Z4067 u78 78)⟩,⟨⟨(R u92 Z584 92),(R Z5196 u22 22),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7779 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4331⟩,⟨⟨(R u1 Z823 1),(R (R Z5297 u22 22) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1976 u118 118),(R Z6724 u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3359,Z4571⟩⟩,⟨⟨⟨Z163,Z4819,Z163,Z163⟩,⟨(R u84 Z1220 84),Z5436,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 Z2260 44),Z6944,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3789⟩,⟨⟨(R u65 Z431 65),(R Z4957 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u125 125),Z5557,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2502 u108 108),(R Z7378 u99 99),(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R Z4205 u22 22)⟩,⟨⟨(R Z650 u78 78),(R (R Z5221 u22 22) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1771,(R Z5709 u38 38),Z1771,Z1771⟩,⟨(R u121 Z2963 121),Z7852,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4414⟩,⟨⟨(R u114 Z908 114),Z5328,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z2057,Z6749,Z2057,Z2057⟩,Z3430,Z4642⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4847,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u121 Z1280 121),(R Z5462 u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z7073,Z2336,Z2336⟩,Z3881⟩,⟨⟨(R Z487 u78 78),(R Z4984 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1562,Z5596,Z1562,Z1562⟩,⟨Z2634,(R Z7461 u99 99),Z2634,Z2634⟩,(R (R Z4250 u22 22) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5245 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,Z5759,Z1834,Z1834⟩,(R u121 Z3058 121),Z4463⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5352 u38 38),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u121 Z2115 121),Z6788,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3517,(R Z4731 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4738 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1019 84),Z5358,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2125 121),Z6801,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3566⟩,⟨⟨(R u7 Z317 7),(R Z4852 u38 38),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5471,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2377 126),Z7119,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3923⟩,⟨⟨Z493,(R Z4993 u78 78),Z493,Z493⟩,⟨Z1582,(R Z5601 u38 38),Z1582,Z1582⟩,⟨(R (R Z2663 u99 99) u113 113),(R Z7471 u99 99),(R (R Z2663 u99 99) u113 113),(R (R Z2663 u99 99) u113 113)⟩,Z4266⟩,⟨⟨(R u71 Z736 71),(R Z5250 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1856,(R Z5767 u127 127),Z1856,Z1856⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4474⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4776 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,Z5388,Z1119,Z1119⟩,⟨(R u44 Z2195 44),Z6853,(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z3618⟩,⟨⟨(R u7 Z337 7),(R Z4888 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 Z1424 92),Z5511,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2423,Z7193,Z2423,Z2423⟩,Z4030⟩,⟨⟨Z551,(R Z5024 u78 78),Z551,Z551⟩,⟨Z1646,Z5633,Z1646,Z1646⟩,⟨(R u84 Z2712 84),Z7631,(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R Z4310 u127 127)⟩,⟨⟨Z791,(R Z5275 u22 22),Z791,Z791⟩,⟨Z1951,Z5830,Z1951,Z1951⟩,Z3317,(R Z4534 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5422,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2249 44),Z6876,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3737⟩,⟨⟨Z387,(R Z4943 u78 78),Z387,Z387⟩,⟨(R u92 Z1443 92),(R Z5535 u38 38),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u44 Z2459 44),(R Z7277 u99 99),(R u44 Z2459 44),(R u44 Z2459 44)⟩,(R Z4103 u78 78)⟩,⟨⟨Z609,(R Z5206 u22 22),Z609,Z609⟩,⟨(R u114 Z1744 114),Z5675,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7796,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,Z4363⟩,⟨⟨(R Z859 u113 113),Z5314,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u7 Z1996 7),Z6734,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3384,Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),Z5444,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2266 44),(R Z7016 u99 99),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3854⟩,⟨⟨Z453,(R Z4967 u78 78),Z453,Z453⟩,⟨(R u126 Z1530 126),Z5570,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2521 57),(R Z7416 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R Z673 u30 30),(R Z5227 u22 22),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1819,(R Z5718 u38 38),Z1819,Z1819⟩,(R u57 Z3021 57),(R Z4426 u38 38)⟩,⟨⟨(R Z938 u20 20),Z5333,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2074,Z6759,Z2074,Z2074⟩,Z3454,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4744 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R Z5366 u38 38),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2136,Z6815,Z2136,Z2136⟩,Z3574⟩,⟨⟨(R u71 Z322 71),Z4861,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1339 u122 122),Z5476,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u126 Z2388 126),(R Z7138 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z3983 u22 22)⟩,⟨⟨Z518,(R (R Z5001 u78 78) u127 127),Z518,Z518⟩,⟨(R Z1603 u127 127),Z5609,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u56 Z2672 56),(R Z7494 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4278⟩,⟨⟨(R u71 Z745 71),(R (R Z5257 u22 22) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5782 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u126 Z3202 126),Z4494⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u118 118),Z5395,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6857,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3651⟩,⟨⟨(R u7 Z343 7),(R (R Z4925 u22 22) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5516,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2431,(R Z7208 u99 99),Z2431,Z2431⟩,(R Z4046 u127 127)⟩,⟨⟨(R u44 Z559 44),(R Z5031 u78 78),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u1 Z1666 1),(R Z5646 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7698 u99 99),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4315⟩,⟨⟨(R Z806 u78 78),(R Z5280 u22 22),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1963,(R Z5852 u127 127),Z1963,Z1963⟩,Z3333,(R (R Z4550 u38 38) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4808,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z5429,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2253 44),(R Z6894 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3756⟩,⟨⟨(R u65 Z418 65),(R Z4950 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5543,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2482,(R Z7313 u99 99),Z2482,Z2482⟩,(R Z4190 u22 22)⟩,⟨⟨Z621,(R Z5210 u22 22),Z621,Z621⟩,⟨(R u114 Z1752 114),Z5682,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u57 Z2939 57),Z7810,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4379 u38 38)⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5318,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u71 Z2013 71),Z6740,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3413,Z4614⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4836,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1268 121),Z5449,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,Z7038,Z2310,Z2310⟩,Z3861⟩,⟨⟨Z459,(R Z4972 u78 78),Z459,Z459⟩,⟨(R u126 Z1541 126),(R Z5586 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7437 u99 99),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,(R Z4219 u22 22)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5235 u22 22),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1825,(R Z5730 u38 38),Z1825,Z1825⟩,(R u57 Z3031 57),Z4434⟩,⟨⟨(R u84 Z952 84),(R Z5341 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2080 u120 120),Z6771,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3471,(R Z4670 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4768 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,Z5374,Z1070,Z1070⟩,⟨Z2180,Z6831,Z2180,Z2180⟩,Z3591⟩,⟨⟨(R u71 Z328 71),Z4869,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,(R Z5487 u127 127),Z1361,Z1361⟩,⟨Z2402,(R Z7155 u99 99),Z2402,Z2402⟩,Z3998⟩,⟨⟨Z540,(R Z5012 u78 78),Z540,Z540⟩,⟨Z1614,(R Z5616 u127 127),Z1614,Z1614⟩,⟨(R u114 Z2695 114),Z7602,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z4285⟩,⟨⟨Z758,(R (R Z5261 u22 22) u38 38),Z758,Z758⟩,⟨Z1899,Z5800,Z1899,Z1899⟩,(R (R Z3232 u61 61) u64 64),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4788 u38 38),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R Z5402 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6862,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3710⟩,⟨⟨(R u71 Z363 71),(R (R Z4930 u22 22) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1432 92),Z5523,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2440,(R Z7258 u99 99),Z2440,Z2440⟩,(R Z4059 u78 78)⟩,⟨⟨(R u92 Z575 92),(R (R Z5041 u78 78) u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u65 Z1694 65),(R (R Z5662 u38 38) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,(R Z7716 u99 99),Z2842,Z2842⟩,(R Z4326 u38 38)⟩,⟨⟨(R Z810 u78 78),(R Z5290 u22 22),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1973 u118 118),Z6715,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3352,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4815 u38 38),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u56 Z1202 56),Z5433,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u44 Z2257 44),Z6937,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3762⟩,⟨⟨(R u65 Z427 65),(R Z4954 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,Z5551,Z1476,Z1476⟩,⟨Z2495,Z7367,Z2495,Z2495⟩,(R Z4199 u22 22)⟩,⟨⟨(R Z646 u78 78),(R Z5214 u22 22),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u114 Z1757 114),(R Z5692 u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7830 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4391⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z5325,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z2030,Z6745,Z2030,Z2030⟩,Z3425,(R Z4620 u127 127)⟩⟩,⟨⟨⟨Z247,Z4840,Z247,Z247⟩,⟨(R u121 Z1276 121),(R Z5455 u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7053,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3868⟩,⟨⟨Z476,(R (R Z4980 u38 38) u78 78),Z476,Z476⟩,⟨Z1554,Z5590,Z1554,Z1554⟩,⟨Z2620,Z7456,Z2620,Z2620⟩,(R Z4246 u22 22)⟩,⟨⟨(R u7 Z714 7),(R Z5239 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R (R Z5752 u38 38) u127 127),Z1831,Z1831⟩,(R u121 Z3046 121),Z4444⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5347,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u57 Z2089 57),Z6782,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4772 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5381 u127 127),Z1108,Z1108⟩,⟨(R Z2187 u122 122),Z6838,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3613⟩,⟨⟨(R u71 Z332 71),Z4881,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1373 92),(R Z5502 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2413,Z7179,Z2413,Z2413⟩,Z4010⟩,⟨⟨Z546,(R Z5019 u78 78),Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5624 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2702 84),(R Z7613 u99 99),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4305⟩,⟨⟨Z774,(R Z5268 u22 22),Z774,Z774⟩,⟨(R u117 Z1905 117),(R Z5816 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3302 126),(R Z4518 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4792,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z5418,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2245 44),(R Z6867 u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3727⟩,⟨⟨(R u71 Z368 71),(R Z4939 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5530,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2451 u127 127),(R Z7272 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R (R Z4079 u38 38) u78 78)⟩,⟨⟨(R u92 Z586 92),(R (R Z5197 u22 22) u38 38),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1714,Z5667,Z1714,Z1714⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7780 u99 99),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,Z4334⟩,⟨⟨(R u65 Z843 65),(R Z5305 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z6726,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372,Z4582⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4821,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨(R u44 Z2261 44),(R Z6964 u99 99),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3823⟩,⟨⟨Z436,(R Z4958 u78 78),Z436,Z436⟩,⟨(R Z1496 u125 125),(R Z5558 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2503 u108 108),(R Z7381 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R Z4206 u22 22)⟩,⟨⟨Z653,(R Z5222 u22 22),Z653,Z653⟩,⟨Z1773,(R Z5710 u38 38),Z1773,Z1773⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4415⟩,⟨⟨(R u114 Z909 114),(R Z5329 u38 38),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z2058,Z6755,Z2058,Z2058⟩,Z3443,Z4643⟩⟩,⟨⟨⟨Z289,(R Z4848 u127 127),Z289,Z289⟩,⟨Z1282,(R (R Z5463 u38 38) u127 127),Z1282,Z1282⟩,⟨(R Z2342 u125 125),(R Z7075 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3882⟩,⟨⟨(R Z488 u78 78),(R Z4986 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1564,(R Z5597 u127 127),Z1564,Z1564⟩,⟨Z2644,Z7463,Z2644,Z2644⟩,(R (R Z4251 u22 22) u127 127)⟩,⟨⟨(R u7 Z722 7),(R (R Z5246 u22 22) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1835 44),(R Z5760 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u121 Z3059 121),Z4464⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z5353,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u121 Z2117 121),Z6790,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3519,(R (R Z4734 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4739 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,Z5361,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6810,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3569⟩,⟨⟨(R u71 Z319 71),(R Z4857 u38 38),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5472 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R Z7121 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z3931 u38 38)⟩,⟨⟨Z503,(R Z4995 u78 78),Z503,Z503⟩,⟨Z1600,(R Z5606 u38 38),Z1600,Z1600⟩,⟨(R (R Z2665 u99 99) u113 113),(R Z7472 u99 99),(R (R Z2665 u99 99) u113 113),(R (R Z2665 u99 99) u113 113)⟩,(R Z4271 u38 38)⟩,⟨⟨(R u71 Z739 71),(R Z5251 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1857,Z5772,Z1857,Z1857⟩,(R u92 Z3106 92),Z4478⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4777 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u118 118),(R Z5389 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z2196 44),Z6854,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3619⟩,⟨⟨(R u7 Z339 7),(R Z4897 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5512,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2426,(R Z7195 u99 99),Z2426,Z2426⟩,Z4042⟩,⟨⟨(R u44 Z553 44),(R Z5027 u78 78),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u92 Z1649 92),Z5636,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u117 Z2761 117),(R Z7636 u99 99),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4311 u127 127)⟩,⟨⟨Z802,(R (R Z5276 u22 22) u127 127),Z802,Z802⟩,⟨Z1954,(R Z5831 u127 127),Z1954,Z1954⟩,Z3319,(R Z4535 u38 38)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5423,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2250 44),Z6881,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3739⟩,⟨⟨(R u1 Z389 1),(R Z4944 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5540 u38 38),Z1447,Z1447⟩,⟨(R u44 Z2461 44),Z7284,(R u44 Z2461 44),(R u44 Z2461 44)⟩,(R Z4114 u78 78)⟩,⟨⟨Z615,(R (R Z5207 u22 22) u127 127),Z615,Z615⟩,⟨(R u114 Z1746 114),Z5678,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7798 u99 99),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R Z4366 u127 127)⟩,⟨⟨Z864,Z5315,Z864,Z864⟩,⟨(R u7 Z1997 7),Z6735,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3385,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4829,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1244 57),Z5445,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2267 44),(R Z7017 u99 99),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3858⟩,⟨⟨Z454,(R (R Z4968 u38 38) u78 78),Z454,Z454⟩,⟨(R u126 Z1533 126),(R Z5571 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u114 Z2602 114),Z7418,(R u114 Z2602 114),(R u114 Z2602 114)⟩,(R Z4214 u22 22)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5228 u22 22),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u44 Z1820 44),(R Z5720 u38 38),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u57 Z3022 57),(R Z4427 u38 38)⟩,⟨⟨(R Z940 u20 20),Z5338,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2077 u120 120),Z6761,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3456,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4746 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R Z5371 u38 38),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u44 Z2151 44),Z6818,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3575⟩,⟨⟨(R u71 Z324 71),Z4863,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z5480 u127 127),Z1341,Z1341⟩,⟨(R u126 Z2391 126),Z7140,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3986⟩,⟨⟨Z523,(R (R Z5002 u38 38) u78 78),Z523,Z523⟩,⟨(R Z1604 u127 127),Z5610,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2674,(R Z7547 u99 99),Z2674,Z2674⟩,Z4279⟩,⟨⟨(R u71 Z746 71),(R (R Z5258 u22 22) u38 38),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5788 u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u126 Z3203 126),Z4495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4785,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u118 118),(R Z5396 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6858,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3665⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5519,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2432,(R Z7220 u99 99),Z2432,Z2432⟩,(R (R Z4054 u22 22) u78 78)⟩,⟨⟨(R u44 Z561 44),(R Z5034 u78 78),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u1 Z1672 1),(R Z5652 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7705 u99 99),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z4319⟩,⟨⟨(R Z807 u78 78),(R Z5283 u22 22),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1965,(R Z5868 u127 127),Z1965,Z1965⟩,Z3339,Z4554⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4812 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5430 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2254 44),(R Z6910 u99 99),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3757⟩,⟨⟨(R u65 Z421 65),(R (R Z4951 u78 78) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5544,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2488,(R Z7325 u99 99),Z2488,Z2488⟩,(R Z4191 u22 22)⟩,⟨⟨Z625,(R (R Z5211 u22 22) u38 38),Z625,Z625⟩,⟨(R u114 Z1754 114),Z5685,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u57 Z2940 57),(R Z7821 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4382⟩,⟨⟨(R u114 Z897 114),Z5319,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u71 Z2018 71),(R Z6741 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3415,Z4615⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4837 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),Z5452,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7042,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3862⟩,⟨⟨Z460,(R Z4977 u78 78),Z460,Z460⟩,⟨(R u126 Z1544 126),(R Z5587 u38 38),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7439,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,(R Z4223 u22 22)⟩,⟨⟨(R u7 Z707 7),(R (R Z5236 u22 22) u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1826 44),(R Z5736 u38 38),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u57 Z3032 57),Z4436⟩,⟨⟨Z969,Z5342,Z969,Z969⟩,⟨(R Z2081 u120 120),(R Z6772 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3472,(R Z4672 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4769 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,Z5375,Z1104,Z1104⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6832 u99 99),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3593⟩,⟨⟨(R u71 Z329 71),Z4874,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),Z5492,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2403,(R Z7156 u99 99),Z2403,Z2403⟩,Z4002⟩,⟨⟨Z541,(R Z5013 u78 78),Z541,Z541⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5617,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7603,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z4286⟩,⟨⟨Z761,(R (R Z5263 u22 22) u38 38),Z761,Z761⟩,⟨(R u117 Z1900 117),(R Z5801 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z3233 u61 61) u64 64),(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),Z5410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2241 u99 99),(R Z6863 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3713⟩,⟨⟨(R u71 Z364 71),(R (R Z4935 u22 22) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5524,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2448 u127 127),Z7262,(R Z2448 u127 127),(R Z2448 u127 127)⟩,(R Z4061 u78 78)⟩,⟨⟨(R u92 Z578 92),(R Z5049 u78 78),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u65 Z1703 65),Z5663,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2863 117),(R Z7769 u99 99),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4327 u38 38)⟩,⟨⟨(R u1 Z814 1),(R (R Z5291 u22 22) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1974 u118 118),Z6716,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3353,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4816,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1209 84),Z5434,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 Z2258 44),(R Z6939 u99 99),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3763⟩,⟨⟨(R u65 Z428 65),(R (R Z4955 u38 38) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,Z5552,Z1481,Z1481⟩,⟨Z2500,(R Z7370 u99 99),Z2500,Z2500⟩,(R Z4202 u22 22)⟩,⟨⟨(R Z647 u78 78),(R Z5215 u22 22),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u114 Z1758 114),(R Z5701 u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u121 Z2956 121),(R Z7831 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4396⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R Z5326 u127 127),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u56 Z2036 56),Z6746,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3427,Z4624⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4841,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1277 121),(R Z5456 u38 38),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2325,Z7059,Z2325,Z2325⟩,Z3875⟩,⟨⟨Z481,(R Z4981 u78 78),Z481,Z481⟩,⟨Z1557,Z5591,Z1557,Z1557⟩,⟨Z2623,Z7458,Z2623,Z2623⟩,(R Z4247 u22 22)⟩,⟨⟨(R u7 Z716 7),(R Z5240 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1832 44),Z5754,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u121 Z3047 121),Z4451⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z5350,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u57 Z2095 57),Z6785,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3503,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4773 u22 22) u38 38),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z5382,Z1110,Z1110⟩,⟨(R (R Z2188 u108 108) u122 122),Z6848,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3614⟩,⟨⟨(R u71 Z333 71),(R Z4882 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,(R Z5508 u127 127),Z1393,Z1393⟩,⟨Z2415,(R Z7181 u99 99),Z2415,Z2415⟩,Z4011⟩,⟨⟨Z547,(R (R Z5020 u78 78) u127 127),Z547,Z547⟩,⟨(R u92 Z1633 92),Z5625,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u114 Z2706 114),(R Z7615 u99 99),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4306⟩,⟨⟨Z775,(R Z5269 u22 22),Z775,Z775⟩,⟨(R u117 Z1911 117),Z5818,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3303 126),(R Z4519 u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z5419,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2246 44),Z6869,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3732⟩,⟨⟨(R u71 Z369 71),(R Z4940 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5531 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2452 u127 127),(R Z7273 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,(R Z4082 u78 78)⟩,⟨⟨(R u92 Z589 92),(R Z5198 u22 22),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5670,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7781 u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4342⟩,⟨⟨(R u65 Z845 65),(R (R Z5306 u22 22) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z6731,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3373,Z4583⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4824,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1232 u120 120),Z5441,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2262 44),(R Z6975 u99 99),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3830⟩,⟨⟨Z440,(R Z4964 u78 78),Z440,Z440⟩,⟨(R Z1497 u125 125),Z5564,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2504,(R Z7404 u99 99),Z2504,Z2504⟩,(R Z4207 u22 22)⟩,⟨⟨Z654,(R Z5223 u22 22),Z654,Z654⟩,⟨Z1779,(R Z5712 u38 38),Z1779,Z1779⟩,Z3018,(R Z4419 u127 127)⟩,⟨⟨Z917,Z5330,Z917,Z917⟩,⟨Z2061,Z6756,Z2061,Z2061⟩,Z3445,Z4644⟩⟩,⟨⟨⟨Z292,(R Z4849 u38 38),Z292,Z292⟩,⟨Z1288,Z5465,Z1288,Z1288⟩,⟨(R Z2344 u125 125),Z7098,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3883⟩,⟨⟨(R Z489 u78 78),(R Z4989 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1566,(R Z5598 u38 38),Z1566,Z1566⟩,⟨(R (R Z2660 u99 99) u113 113),Z7466,(R (R Z2660 u99 99) u113 113),(R (R Z2660 u99 99) u113 113)⟩,Z4255⟩,⟨⟨(R u7 Z723 7),(R (R Z5247 u22 22) u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1836 44),Z5761,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u121 Z3060 121),(R Z4466 u127 127)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z5354,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u121 Z2119 121),Z6791,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3521,(R Z4735 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23072 ok23072)
