import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s35082 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 1130534360165761072) (lf 90117)) (node (lf 10625756950164884652048) (lf 819740901605031964) (lf 114362766786634) (lf 10625756950164884652048)) (node (lf 1017928978064244931) (lf 1026920777309962294) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500755045) (lf 981901274516242516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 819749693805658123) (lf 8560009900915381501960) (lf 42334217805837)) (node (lf 15637815461) (lf 1008892085954936860) (lf 15637815461) (lf 15637815461)) (node (lf 981897982089117834) (lf 1026926274868150330) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 1117012562812010586) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 112155286781963) (lf 999900281742016524) (lf 14161207443)) (node (lf 1450033) (lf 954857687458938924) (lf 1450033) (lf 1450033)) (node (lf 186922681532436) (lf 7822338327135587500096) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563640414) (lf 1130493675819008012) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85231410240267290920763402) (lf 119855223881739) (lf 882806692772347936) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 864790092957876276) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 981894678385999944) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326245) (lf 1130496975696117792) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3342697) (lf 1130511271360757822) (lf 1335435)) (node (lf 1335331) (lf 7822284264148849655836) (lf 936859786321412164) (lf 1335331)) (node (lf 125907571875973) (lf 900819988146356278) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016101) (lf 1117009263874359380) (lf 16712016101) (lf 16712016101))) (node (node (lf 385041) (lf 94565113888779) (lf 936856483759947784) (lf 385041)) (node (lf 90067113590792198824411146) (lf 7379508371979579588652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769868) (lf 112157702848570) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859763) (lf 1035953267077333092) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 900825487919087680) (lf 7010483405318030360596) (lf 14295408787)) (node (lf 3691421747) (lf 1008900881645305900) (lf 3691421747) (lf 3691421747)) (node (lf 16711868629) (lf 8043744292016778559552) (lf 16711868629) (lf 16711868629)) (node (lf 3449251) (lf 1130534357749841932) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 125352782102539) (lf 882806693040783396) (lf 18143888187405)) (node (lf 35738356244527) (lf 9150503893848021368884) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556818464) (lf 109959619412040) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359031) (lf 1130496975964553252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 16443375686) (lf 4630814725)) (node (lf 15369281699) (lf 7896125283639350624284) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 963870382929657910) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 925797) (lf 1008923972731666518) (lf 925797) (lf 925797))) (node (node (lf 1433759) (lf 963869282075574283) (lf 936830095748923404) (lf 1433759)) (node (lf 3288703013) (lf 864785690750566444) (lf 3288703013) (lf 3288703013)) (node (lf 1071978771065200842) (lf 1117010363385823290) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7986798647) (lf 1103458883646619656) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 1116998270033264704) (lf 882806692101259286) (lf 47832446984211)) (node (lf 169328347742228) (lf 1116987274044571692) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909905947) (lf 1008911877164236864) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 1130491477466808342) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615890572) (lf 8456634379) (lf 1044936280029069354) (lf 8117414157133615890572)) (node (lf 105015575691422) (lf 963869284760207412) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 9150566957436944203852) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 1103509463061299236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 1103509466953613406) (lf 9740205138888510980100)) (node (lf 1499311) (lf 8265105201110486532124) (lf 1499311) (lf 1499311)) (node (lf 1044949476249731208) (lf 1026920778115612726) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 1008926170412744794) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14026940553) (lf 100059450884107) (lf 936836692818788364) (lf 14026940553)) (node (lf 3288719403) (lf 900814490990870572) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 125352782102586) (lf 6107619411) (lf 6107619411)) (node (lf 16712016057) (lf 137997836664840) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416458903) (lf 112158642372619) (lf 101165405093914) (lf 12416458903)) (node (lf 106115288719541) (lf 1026919677798334516) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853205) (lf 8486421118188385828936) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 1130491477735243802) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 7527082315773431414812) (lf 104465953243198) (lf 10671579287)) (node (lf 7121298999747529801888) (lf 9150611980239078457396) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099005867797004452) (lf 112157703094348) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260747) (lf 1130534359763107882) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 16845832262) (lf 548871)) (node (lf 10625756967207516209168) (lf 900805692213379100) (lf 1071978769453793374) (lf 10625756967207516209168)) (node (lf 55530505183301) (lf 1116992771199549494) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 1008922872280514644) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293082253) (lf 864785690750451723) (lf 828759097586614280) (lf 95118293082253)) (node (lf 12416589961) (lf 1026906484464451612) (lf 12416589961) (lf 12416589961)) (node (lf 5167996941) (lf 1116998268757737530) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 1026943868799320160) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 119852807700491) (lf 7453340366678639755276) (lf 1220629)) (node (lf 11216124826914795126800) (lf 963864885371519020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 8486421113790339317824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018049) (lf 138001058463756) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194837147) (lf 123152819290123) (lf 999900283084193824) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 8486403092794760036404) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195727) (lf 1026930673317609544) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 138001058627616) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3457393) (lf 1130525565012131902) (lf 1597603)) (node (lf 1351843) (lf 8486367050803601473564) (lf 1044949476316086346) (lf 1351843)) (node (lf 125908377182341) (lf 8412634131997808754742) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960523) (lf 1117009264277127252) (lf 7449960523) (lf 7449960523))) (node (node (lf 647179) (lf 1116987274916986924) (lf 1044949471886901256) (lf 647179)) (node (lf 783720904639398026) (lf 8412526040109193527340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 981901273039798330) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1117018059967430756) (lf 2007269) (lf 2007269))) (node (node (lf 10537312389) (lf 981890277923356683) (lf 114361558532116) (lf 10537312389)) (node (lf 3959840787) (lf 1026915280154820652) (lf 3959840787) (lf 3959840787)) (node (lf 1761481) (lf 963875880890449984) (lf 1761481) (lf 1761481)) (node (lf 3383707) (lf 1130493676355878932) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 126451354222603) (lf 1071957877390688292) (lf 1279039888305586188)) (node (lf 34638576148527) (lf 8265096207105371308084) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025113761) (lf 9150539935839179931724) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 138001058660388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 138004682096710) (lf 11074117765)) (node (lf 11611185285) (lf 9150503880653881835548) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 8265123229802647207990) (lf 40136939708425) (lf 40136939708425)) (node (lf 827437) (lf 1026938371241181270) (lf 827437) (lf 827437))) (node (node (lf 1187857) (lf 1008905281906409524) (lf 6272568601973985820684) (lf 1187857)) (node (lf 97318390292621) (lf 94565114003500) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 1035947767908483130) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130743) (lf 1130488177992351752) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291965446) (lf 1008916277022687304) (lf 1071957876451164182) (lf 10256777044239291965446)) (node (lf 9002857884217955877012) (lf 7896026217641687826484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224209946) (lf 1026926275673751616) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 1103478675795738646) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 8043555121041219354652) (lf 8191210146121038413866) (lf 4228128799)) (node (lf 175926223028256) (lf 981883681927544884) (lf 175926223028256) (lf 175926223028256)) (node (lf 1035953273856082082) (lf 1008918474234003532) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 134702523826218) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187977) (lf 864776899690758172) (lf 1130534363923857512) (lf 1187977)) (node (lf 1450149) (lf 963856089681149980) (lf 1450149) (lf 1450149)) (node (lf 58829979639883) (lf 1035927978309894198) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902830) (lf 1026940568922259546) (lf 16040902830) (lf 16040902830))) (node (node (lf 7674638256168252833928) (lf 963870381587218443) (lf 765688907164893196) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 8412634126500250615852) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 7517061178) (lf 14698602707) (lf 14698602707)) (node (lf 2056413) (lf 1103503963624030216) (lf 2056413) (lf 2056413))) (node (node (lf 1319061) (lf 1117009265149542484) (lf 1071957876719599642) (lf 1319061)) (node (lf 12953526455) (lf 98964502691892) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 8412670170690432434248) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 138001058578458) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 8412526031313100505116) (lf 1071961177267748926) (lf 14966579351)) (node (lf 9445602264933327044768) (lf 9150620987438333214772) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 112158642667596) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1130507971886301232) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 16846028984) (lf 548883)) (node (lf 15100813469) (lf 1008892084880883740) (lf 114361960546366) (lf 15100813469)) (node (lf 112713432342723) (lf 8043645207327418089526) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642313) (lf 1026937270387376212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093893) (lf 963864884028997643) (lf 909828288926007304) (lf 112710479093893)) (node (lf 1044936280432214152) (lf 1035913684658733084) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 112713566560397) (lf 109959619084346) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 1117015860944126048) (lf 2056439) (lf 2056439))) (node (node (lf 46731190509573) (lf 126453166161978) (lf 8191264172823892541452) (lf 46731190509573)) (node (lf 106114751783085) (lf 8265123224305089069100) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672326) (lf 8043735284817523802176) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 134699570216972) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 123154631475296) (lf 8560172043696106668064) (lf 8043492070650799079562)) (node (lf 12953559221) (lf 7822338320538517733428) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708973774) (lf 1035937872572366920) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244337) (lf 137999447277600) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3473779) (lf 134703328313412) (lf 1409359877)) (node (lf 15235113123) (lf 864776898818342940) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 7896161326730020814902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181262891) (lf 981902373625217110) (lf 7181262891) (lf 7181262891))) (node (node (lf 81605370723245044590002182) (lf 819754097556504628) (lf 6051198665889813790732) (lf 81605370723245044590002182)) (node (lf 95668988559498) (lf 810742499382820908) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 116555346772026) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 126452293779558) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 1008911878976176192) (lf 1044916484390305812) (lf 14295408773)) (node (lf 12282388643) (lf 1035922479409578028) (lf 12282388643) (lf 12282388643)) (node (lf 1843413) (lf 8486484164185122619456) (lf 1843413) (lf 1843413)) (node (lf 3260681) (lf 137998641971220) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186381) (lf 7517061131) (lf 828759099868315690) (lf 103914386186381)) (node (lf 96114251527134608588390430) (lf 954862084565925940) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9445746397716005126304) (lf 963882477557563468) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506491) (lf 1130511269615927332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 1103509465611436106) (lf 13221798021)) (node (lf 15369281669) (lf 8265096193911231774748) (lf 15369281669) (lf 15369281669)) (node (lf 1477220814650114056) (lf 981884782781349942) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129856929871) (lf 1035945570495938646) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731785) (lf 98963160465419) (lf 828747003226963980) (lf 2214731785)) (node (lf 103915728511117) (lf 8043645201829859950636) (lf 103915728511117) (lf 103915728511117)) (node (lf 941365585509941392) (lf 119855223881786) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1117028512710705334) (lf 1103475376321282056) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14429905047) (lf 109960491941960) (lf 828752501724708890) (lf 14429905047)) (node (lf 11437512784544503578646) (lf 819754095744565300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1035933474928508992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 1130511268676403222) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 774704904928591900) (lf 101166881488944) (lf 6375596059)) (node (lf 106115691389105) (lf 8412724202890844700724) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 1026932872340865100) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 134701583482922) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 981870486713761799) (lf 828743704423596040) (lf 221195)) (node (lf 1515697) (lf 8412697168098940895260) (lf 1515697) (lf 1515697)) (node (lf 99740291233317385788735498) (lf 1116992771199991862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 1035947768177016922) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 100064887128118) (lf 828759097855049740) (lf 1812127763)) (node (lf 12819243183) (lf 9150503889449974857772) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 8456634426) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 1130534357481406472) (lf 2105533) (lf 2105533))) (node (node (lf 1515681) (lf 117657073172566) (lf 1071941381092065306) (lf 1515681)) (node (lf 16711622839) (lf 7896071253637961613364) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 954873080621727816) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 1130514567479771162) (lf 3178785) (lf 3178785))) (node (node (lf 35736342749213) (lf 9150395794262824747036) (lf 999906881764573252) (lf 35736342749213)) (node (lf 5033730115) (lf 98964503085108) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012188368994) (lf 963886875604074580) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3359063) (lf 138000521019440) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 138004280049768) (lf 1204357)) (node (lf 15100813457) (lf 1116978477548388380) (lf 8781650082664010203198) (lf 15100813457)) (node (lf 125908377182403) (lf 864791191127326774) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659657) (lf 1035944469642133588) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7526974222789667537028) (lf 981879286095626284) (lf 1071957875511640072) (lf 7526974222789667537028)) (node (lf 32438613270563) (lf 1116978477548830748) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301325) (lf 1008918473160097850) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 1117015861346893920) (lf 2056419) (lf 2056419))) (node (node (lf 10182981046450943836164) (lf 9329049658) (lf 828747003763834900) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 981879284283686956) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038103) (lf 954868681233039424) (lf 14967038103) (lf 14967038103)) (node (lf 3260675) (lf 138002669076492) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 125351842578439) (lf 1044949473497514016) (lf 1286173)) (node (lf 12685058205) (lf 8412634130898297126964) (lf 12685058205) (lf 12685058205)) (node (lf 1008928926440472734) (lf 109958679838792) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391797) (lf 1130525562998865952) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 1103509465208782916) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 8486403079600620503068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883331) (lf 9150539923744552026166) (lf 56630687883331) (lf 56630687883331)) (node (lf 925803) (lf 8412724221582542372950) (lf 925803) (lf 925803))) (node (node (lf 1695889) (lf 900818886352863243) (lf 7010429357724455305228) (lf 1695889)) (node (lf 3288703019) (lf 8264961094718503436332) (lf 3288703019) (lf 3288703019)) (node (lf 16040730831) (lf 981902372551442490) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 136347495825514) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136348821) (lf 105560632983559) (lf 828750302432985110) (lf 117110136348821)) (node (lf 29140480991253) (lf 1116987273641803820) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040033) (lf 981890280339488832) (lf 2040033) (lf 2040033)) (node (lf 3195149) (lf 1103509461987557396) (lf 3195149) (lf 3195149))) (node (node (lf 8117288054694580748428) (lf 8456585227) (lf 101166478835754) (lf 8117288054694580748428)) (node (lf 105565935550638) (lf 8412679166894570913844) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913024067) (lf 8412697194487219961932) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 1130514568150859812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 774704900767711243) (lf 134705745363048) (lf 581639)) (node (lf 125906229436549) (lf 954848890426392604) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035269) (lf 1008906379606097974) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574799) (lf 117656200806486) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715085) (lf 98965375549492) (lf 8191048000041778364428) (lf 10805715085)) (node (lf 846773498580123788) (lf 864785693971841068) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 1035953265466703930) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 138001058430984) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805764245) (lf 112159515033676) (lf 8781415875692177211418) (lf 10805764245)) (node (lf 12416639127) (lf 918833285130829876) (lf 12416639127) (lf 12416639127)) (node (lf 9224371956933029609626) (lf 105561572851776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 1130525562327777302) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 6715425576528734748700) (lf 855780690921766960) (lf 10805829787)) (node (lf 141300197744801) (lf 1008905281033994292) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134550210374361710628) (lf 1035940071595622476) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457353) (lf 138002669322282) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1269899) (lf 85769423388683) (lf 936833394015420424) (lf 1269899)) (node (lf 1908921) (lf 981870489130188828) (lf 1908921) (lf 1908921)) (node (lf 8043708269824413548682) (lf 954868679756480570) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584161841) (lf 1117012562409242714) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013707411) (lf 100064887291958) (lf 882806691430170636) (lf 12013707411)) (node (lf 16040452267) (lf 8486457131592242069548) (lf 16040452267) (lf 16040452267)) (node (lf 186922681647172) (lf 8265042170506912530496) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153058959936684220) (lf 1130488178260787212) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 32437539397651) (lf 1008926172627337306) (lf 828752502127362080) (lf 32437539397651)) (node (lf 1515701) (lf 8486367063997741006900) (lf 1515701) (lf 1515701)) (node (lf 53332690034719) (lf 963880278936961096) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 1130531060154433562) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777233) (lf 7822239228152575868956) (lf 13960151110) (lf 53328528777233)) (node (lf 14161584323) (lf 900819985864540214) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 8265123246295321624660) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 1130525564072607792) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 138001461477438) (lf 155653)) (node (lf 10625756967207516225564) (lf 9150404801462079504412) (lf 122059750834270) (lf 10625756967207516225564)) (node (lf 1613893) (lf 1035927976698921014) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 9150566961834990714964) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 80999653353768227677749252) (lf 819749699509993516) (lf 828752500516749320) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 1008892086894460956) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 1035933474257109050) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 8486529217773582450784) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 116553870163979) (lf 1044936278015803404) (lf 12013756563)) (node (lf 62126769446959) (lf 8043744281021662281772) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 7896125303430559924288) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884563640382) (lf 1130496974353940492) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85232590831888008332066826) (lf 119856096591962) (lf 101165807747104) (lf 85232590831888008332066826)) (node (lf 2039993) (lf 8043681235024925491252) (lf 2039993) (lf 2039993)) (node (lf 105784551419033653416149022) (lf 1008916275210747976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 1103478676466827296) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3457387) (lf 138001460543550) (lf 1597579)) (node (lf 2885984291) (lf 8043645193033766928412) (lf 999913479639646276) (lf 2885984291)) (node (lf 125908377247941) (lf 900819988549009462) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241481) (lf 116556689129556) (lf 15638241481) (lf 15638241481))) (node (node (lf 647185) (lf 94567328989228) (lf 114358336667656) (lf 647185)) (node (lf 90068884478223274941366282) (lf 7527082324569524437036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 1117004865827602490) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 125351842627684) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 954868683447631936) (lf 855785094202769428) (lf 99516339626131)) (node (lf 3959857203) (lf 1008900882047959084) (lf 3959857203) (lf 3959857203)) (node (lf 1761493) (lf 8265105220901695832128) (lf 1761493) (lf 1761493)) (node (lf 3482023) (lf 1130485979774369812) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635348) (lf 125353654730852) (lf 101166076182564) (lf 1279039888305635348)) (node (lf 69823350956091) (lf 918833288486420532) (lf 69823350956091) (lf 69823350956091)) (node (lf 23623114784) (lf 1117002667207360584) (lf 23623114784) (lf 23623114784)) (node (lf 3408183) (lf 1103478676735262756) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 16846028870) (lf 9463472261)) (node (lf 125905692565667) (lf 8265060165114212745244) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 963870383332311094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 925773) (lf 8486529212276024311894) (lf 925773) (lf 925773))) (node (node (lf 1695903) (lf 963869285632622644) (lf 8191020978444014092300) (lf 1695903)) (node (lf 3288702989) (lf 918828887084318764) (lf 3288702989) (lf 3288702989)) (node (lf 114912858317001) (lf 117656200593466) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986667575) (lf 1130480481410842632) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 105561572507659) (lf 101165136658454) (lf 10256632915856606773254)) (node (lf 9002857885867424759972) (lf 819754092120686644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909840411) (lf 9150593972437638709312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1103472078725873686) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 9329164400) (lf 1071957877793341482) (lf 1302559)) (node (lf 1581121) (lf 8265123228703135580212) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 981896877409255500) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 1130531060825522212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989884648439812) (lf 85765799510023) (lf 1130531064717836382) (lf 1188989884648439812)) (node (lf 1892527) (lf 8412679153700431380508) (lf 1892527) (lf 1892527)) (node (lf 1663051) (lf 1026920779055136822) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567638062) (lf 1008926170815397978) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879587985) (lf 100064886734902) (lf 828752500785184780) (lf 11879587985)) (node (lf 4228259887) (lf 9150485875051465343020) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 126450951569466) (lf 14698586323) (lf 14698586323)) (node (lf 9445854497302812360888) (lf 1130514566271811592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319063) (lf 963886874261880843) (lf 114361558581274) (lf 1319063)) (node (lf 12416639157) (lf 98963160514612) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 918844282260521032) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 1130493676758532122) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 7822230220953321111580) (lf 909831590682116158) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 1026919679543509044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003056068993060733092) (lf 1117004865827848268) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342667) (lf 134702523875376) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 134703731900490) (lf 155659)) (node (lf 12953329823) (lf 918820090991296540) (lf 1071984267011932264) (lf 12953329823)) (node (lf 55531042054213) (lf 7379562420672666271798) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 9150593983432754987092) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479126669) (lf 864785695783780396) (lf 855785093397463048) (lf 112710479126669)) (node (lf 15637881009) (lf 1026906485403975708) (lf 15637881009) (lf 15637881009)) (node (lf 114912724082885) (lf 105561572507706) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 1035951067114553440) (lf 2056437) (lf 2056437))) (node (node (lf 29139004465171) (lf 119856096297018) (lf 8781505939988143390732) (lf 29139004465171)) (node (lf 91882494649641645491191824) (lf 963864885774172204) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 918839884214009920) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 1103486371706159116) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 123154631360608) (lf 1044936279357980704) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 900818888634728500) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195679) (lf 1026930673720262728) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 1130507970812559392) (lf 3309867) (lf 3309867)))) (node (node (node (lf 873787397950750852) (lf 3482023) (lf 1103509464806129726) (lf 873787397950750852)) (node (lf 11476967587) (lf 864776897476165660) (lf 1044957173300133982) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 918834386655871030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960491) (lf 8265123247394833252438) (lf 7449960491) (lf 7449960491))) (node (node (lf 385055) (lf 94566456066055) (lf 5534689831825006821388) (lf 385055)) (node (lf 783720904639398026) (lf 810742498040643628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1008922871206674490) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 125352782200932) (lf 2007253) (lf 2007253))) (node (node (lf 12147990677) (lf 981890281211904064) (lf 1044936278552674324) (lf 12147990677)) (node (lf 12282405043) (lf 1026915280557473836) (lf 12282405043) (lf 12282405043)) (node (lf 2040023) (lf 963875881829974080) (lf 2040023) (lf 2040023)) (node (lf 3178761) (lf 1130496974890811412) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 126453166243942) (lf 7231979450987862016036) (lf 88521223397525)) (node (lf 69823216705591) (lf 8412670159695316156468) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305041) (lf 954875279644983372) (lf 15101305041) (lf 15101305041)) (node (lf 3391803) (lf 1103486373316771876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 134704134701130) (lf 13221601413)) (node (lf 15369347237) (lf 918820094346887196) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 8412697182392592056374) (lf 57729259986953) (lf 57729259986953)) (node (lf 630829) (lf 1035945569153761366) (lf 630829) (lf 630829))) (node (node (lf 1140957193) (lf 1026919677798285323) (lf 828744804203675660) (lf 1140957193)) (node (lf 95119232770189) (lf 94565516656684) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 119853881704506) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 1130491476527284232) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 1035937874786959432) (lf 828750302701420570) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 8043600170231632674868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558295504352788506) (lf 9150611986836148224064) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178773) (lf 1130500273559961622) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 8264916049926136627228) (lf 8781505956480817807402) (lf 6375612447)) (node (lf 175926222913568) (lf 981883682330198068) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 9150593979034708475980) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 138001058709546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646729) (lf 900805696709787676) (lf 5460866824533992112136) (lf 1646729)) (node (lf 1515685) (lf 9150548916650155622428) (lf 1515685) (lf 1515685)) (node (lf 58829979607107) (lf 100063075188790) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 1026940569324912730) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 981884780365135883) (lf 7453250294686092181516) (lf 1204243)) (node (lf 7449600047) (lf 8486421102795223040044) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 136347495776314) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 1130525561388253192) (lf 2056381) (lf 2056381))) (node (node (lf 1220745) (lf 116556688949259) (lf 8191210137324945391642) (lf 1220745)) (node (lf 12953526455) (lf 7379562419573154644020) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 8486457146985404858440) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 1130507970409906202) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 8486313007608072929308) (lf 107764488126532) (lf 14966841503)) (node (lf 9445602263833815416992) (lf 1035926878798266420) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273482311) (lf 1117004866230616140) (lf 57731273482311) (lf 57731273482311)) (node (lf 3473749) (lf 1103489672657010736) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3539297) (lf 134705074077790) (lf 548899)) (node (lf 106113677893777) (lf 1026906483658801180) (lf 999913479236993086) (lf 106113677893777)) (node (lf 125907571876035) (lf 8265006136212335362102) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282160193960349040712) (lf 1026937270790029396) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835717) (lf 963864887586111532) (lf 114361558433800) (lf 112711552835717)) (node (lf 1400875) (lf 85769424027676) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 954875276826345530) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 123153758896224) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 7114014731) (lf 8560199054298754662412) (lf 46732801187861)) (node (lf 12953460911) (lf 8412697176895033917484) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672278) (lf 8265096213702441074752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 137998105100300) (lf 3195139) (lf 3195139))) (node (node (lf 981871590655615114) (lf 125351439925255) (lf 114359947280416) (lf 981871590655615114)) (node (lf 12953559213) (lf 7896125296833490157620) (lf 12953559213) (lf 12953559213)) (node (lf 8265145767599913156766) (lf 1035937872975020104) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260721) (lf 1130514567882424352) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 3506547) (lf 138001863196740) (lf 2483101701)) (node (lf 1351717) (lf 7822320292945868685340) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801067) (lf 981902374027870294) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187979) (lf 98965375107124) (lf 6272559594774731063308) (lf 1187979)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 116555749425210) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 1117019159479058534) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295670933) (lf 1035933476740448320) (lf 1044949472692207636) (lf 14295670933)) (node (lf 12282388627) (lf 1035922479812231212) (lf 12282388627) (lf 12282388627)) (node (lf 1745097) (lf 981890278997311552) (lf 1745097) (lf 1745097)) (node (lf 3293449) (lf 1130514567077117972) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 9329049706) (lf 7010555475006696325162) (lf 121506572230797)) (node (lf 106115691372719) (lf 9150539922645040398388) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 963882477960216652) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 134701180829732) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 1130534361910591562) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 8412670146501176623132) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477237857281687560) (lf 8412724203990356328502) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 69826572574823) (lf 117655261233238) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473609) (lf 98965375500340) (lf 7010456379322219577356) (lf 3288473609)) (node (lf 103915460010125) (lf 8265006130714777223212) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 123152416636986) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 1130496974085505032) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 1026932871938015239) (lf 828755800259641370) (lf 118209782145171)) (node (lf 1396180759362289686) (lf 9150404814656219037748) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 120410684874907) (lf 1035933475868033088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 137998776188950) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 774704905331245084) (lf 114361558761520) (lf 4228112407)) (node (lf 106115691389089) (lf 1008905279691817012) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 1026932872743518284) (lf 7047258149) (lf 7047258149)) (node (lf 3260743) (lf 138000118366250) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 981870490002604060) (lf 936830095480487944) (lf 352267)) (node (lf 1450121) (lf 8486484144393913319452) (lf 1450121) (lf 1450121)) (node (lf 113813212455107) (lf 100064014762038) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584211049) (lf 1035947768579670106) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570256915) (lf 100063074762763) (lf 7010555458514021908492) (lf 5570256915)) (node (lf 16040468655) (lf 7896161321232462676012) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 136347898544186) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007261) (lf 1103463281961631756) (lf 2007261) (lf 2007261))) (node (node (lf 1515657) (lf 117655261069323) (lf 8781559990880253329434) (lf 1515657)) (node (lf 16711622839) (lf 8043645206227906461748) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 8043744296414825070664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 138002669191194) (lf 3211553) (lf 3211553))) (node (node (lf 53328528793629) (lf 810733703289798684) (lf 1044942878038360132) (lf 53328528793629)) (node (lf 6644342851) (lf 1116991671688364084) (lf 6644342851) (lf 6644342851)) (node (lf 13208400238713586335814) (lf 963886876006727764) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3408215) (lf 1130514568956166192) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 134706147819630) (lf 1335429)) (node (lf 15101075617) (lf 85770363158556) (lf 8781695118660283990078) (lf 15101075617)) (node (lf 117111747322053) (lf 864791191529979958) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257893) (lf 1035944470044786772) (lf 15638257893) (lf 15638257893))) (node (node (lf 7527046280383705464964) (lf 1008900880973791243) (lf 7231979435594699227144) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 85770363600924) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 1026932871938015290) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 1035953265735155812) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645083369476) (lf 136348770959418) (lf 7010456383720266088468) (lf 10182981059645083369476)) (node (lf 12953460881) (lf 9150566939844758159404) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553951382) (lf 954868681635692608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 1103503963892465676) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236565) (lf 125351842578443) (lf 1071971071261786144) (lf 18143888236565)) (node (lf 12684992669) (lf 8486421107193269551156) (lf 12684992669) (lf 12684992669)) (node (lf 1004422578034032798) (lf 1117002666804592712) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424565) (lf 1103509462792863776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 1103512763743715396) (lf 4630618117)) (node (lf 10773348927599370608644) (lf 900805694495195164) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98530627489893313900199942) (lf 954863185017077814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876645) (lf 8486511197877514797142) (lf 876645) (lf 876645))) (node (node (lf 1302667) (lf 900818890849321012) (lf 7231790286609372577804) (lf 1302667)) (node (lf 24741897609229) (lf 819749697295401004) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1026938369496236090) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 8456634474) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136283269) (lf 105560632983563) (lf 936836693489877014) (lf 117110136283269)) (node (lf 169328347856932) (lf 94566456573996) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040009) (lf 8412724209487914467392) (lf 2040009) (lf 2040009)) (node (lf 3244301) (lf 1130531059751780372) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 9329164394) (lf 909828291207708714) (lf 8117414157133615939732)) (node (lf 105565935550622) (lf 963869283418030132) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913024035) (lf 8486484170782192386124) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 134704134389796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 774704907143184412) (lf 138004280246376) (lf 1122313)) (node (lf 8412526040113556504708) (lf 9150539909450900865052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 9150593966940080570422) (lf 15638012101) (lf 15638012101)) (node (lf 69826572574767) (lf 1117010363788755030) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456909) (lf 1116991672963498036) (lf 8781343810401557757964) (lf 11879456909)) (node (lf 846771849111306380) (lf 8412616112101741101100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 125351439925306) (lf 5839167571) (lf 5839167571)) (node (lf 25233924200) (lf 1130507969201946632) (lf 25233924200) (lf 25233924200))) (node (node (lf 12416376981) (lf 112157702848523) (lf 7010555466210603302938) (lf 12416376981)) (node (lf 12819292311) (lf 954862082686664756) (lf 12819292311) (lf 12819292311)) (node (lf 9224362949183415074970) (lf 1116998268758130752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 1103509462121775126) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 810733698726395932) (lf 7453340386469849055280) (lf 10805829783)) (node (lf 106115557105825) (lf 8486529193584326639668) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 1035940071998275660) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 1130525563669954602) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1400971) (lf 85771236016156) (lf 828750301493461000) (lf 1400971)) (node (lf 1908873) (lf 8412724189696705167388) (lf 1908873) (lf 1908873)) (node (lf 927853687049044106) (lf 963875879145439290) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657386792662138928) (lf 119855224012890) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161191059) (lf 105557411708939) (lf 101164465569804) (lf 14161191059)) (node (lf 1564847) (lf 954857686116761644) (lf 1564847) (lf 1564847)) (node (lf 186922681647124) (lf 900825485704495168) (lf 186922681647124) (lf 186922681647124)) (node (lf 69826975227999) (lf 1103469879031496716) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50029725442067) (lf 119856096428122) (lf 828755800662294560) (lf 50029725442067)) (node (lf 16711622837) (lf 864790091615698996) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 963880279876485192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 1130534358689366042) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293661) (lf 8264961085922410414108) (lf 122058139484230) (lf 53330676293661)) (node (lf 15235326147) (lf 954863182198292534) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365787996386) (lf 8412697198885266473044) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391835) (lf 1103509463866605616) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 134703329247300) (lf 286725)) (node (lf 87046201075363972919820304) (lf 819740902544556060) (lf 127557308973160) (lf 87046201075363972919820304)) (node (lf 46734143692867) (lf 100062672142390) (lf 46734143692867) (lf 46734143692867)) (node (lf 66528037642343) (lf 981901275455766612) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 94561892663307) (lf 828755799051681800) (lf 81000833945388945089052676)) (node (lf 15637880997) (lf 8486529180390187106332) (lf 15637880997) (lf 15637880997)) (node (lf 5167996997) (lf 105560230330426) (lf 5167996997) (lf 5167996997)) (node (lf 679987) (lf 1026943867457142880) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 116557561364538) (lf 1071957875780075532) (lf 14161240211)) (node (lf 62126769446957) (lf 8265105209906579554348) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295802005) (lf 8265060184905422045248) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563509310) (lf 1130500272888872972) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590957989897477251082) (lf 1026943867054456839) (lf 909828290536620064) (lf 85232590957989897477251082)) (node (lf 34638576115755) (lf 8265042163909842763828) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658223678075989245982) (lf 1008916276150272072) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 1130500274231050272) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1130514569895690302) (lf 1335443)) (node (lf 6644080675) (lf 8265006121918684200988) (lf 1044949475913433156) (lf 6644080675)) (node (lf 117111747289221) (lf 900819989488533558) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016073) (lf 1117009263874408532) (lf 16712016073) (lf 16712016073))) (node (node (lf 253963) (lf 94565516541963) (lf 936859782294880264) (lf 253963)) (node (lf 90068884532267570048622602) (lf 7896017206044386557996) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990906280989720716) (lf 112158642372666) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9224480056518695862450) (lf 1117018059967381604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 963875879145439243) (lf 882806691967041556) (lf 117108525670547)) (node (lf 3557187603) (lf 1008900882987483180) (lf 3557187603) (lf 3557187603)) (node (lf 1843415) (lf 8412679173491640680512) (lf 1843415) (lf 1843415)) (node (lf 3514795) (lf 1130488178797658132) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635340) (lf 126450951569419) (lf 114361558663204) (lf 1279039888305635340)) (node (lf 69823350956087) (lf 7896161325630509187124) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321425) (lf 954875278302806092) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 1130500274499485732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 138003608223814) (lf 13221568645)) (node (lf 125906229436579) (lf 918820093004709916) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 9150548930943806783542) (lf 1646665) (lf 1646665)) (node (lf 925741) (lf 1026938369899003990) (lf 925741) (lf 925741))) (node (node (lf 1695919) (lf 981883680853491723) (lf 8559955859918876213260) (lf 1695919)) (node (lf 3020201997) (lf 954857684640153644) (lf 3020201997) (lf 3020201997)) (node (lf 123709085573325) (lf 1008926169741606970) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 1130484879457419272) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044682629126) (lf 105562445430848) (lf 114361558548502) (lf 10256777031044682629126)) (node (lf 9002857885867424759956) (lf 7084369478396991160372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224275530) (lf 8486529200181396406336) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 1130493676490096662) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 7527046286976412385308) (lf 7231979454286396899370) (lf 2214846491)) (node (lf 35738356162593) (lf 8412697181293080428596) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 8412724216084984234060) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 1130534359360454692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989885118226438) (lf 85765799510027) (lf 1130534363252768862) (lf 1188989885118226438)) (node (lf 1892535) (lf 8486466129995403804700) (lf 1892535) (lf 1892535)) (node (lf 50032947060803) (lf 1035927977370370102) (lf 50032947060803) (lf 50032947060803)) (node (lf 110621361578709332299202606) (lf 9150593986731289870426) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14027071633) (lf 864791188308672523) (lf 828755799320117260) (lf 14027071633)) (node (lf 7449485359) (lf 8043699245025388494892) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 126451354222650) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 134704134160392) (lf 2056411) (lf 2056411))) (node (node (lf 1237129) (lf 116555346771979) (lf 999900282681540634) (lf 1237129)) (node (lf 12416639157) (lf 98963563167796) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 918844282663174216) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 1130496975293464602) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 8043591149838238384156) (lf 114361961480254) (lf 14966579355)) (node (lf 9445602264933595545760) (lf 1035926877456089140) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099004218327990436) (lf 112158642618444) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375445) (lf 138001058758704) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 138002266783818) (lf 548875)) (node (lf 15100813471) (lf 954848888547131420) (lf 936856487383826494) (lf 15100813471)) (node (lf 46734143692805) (lf 7822284278442500816950) (lf 46734143692805) (lf 46734143692805)) (node (lf 62129454227529) (lf 1008922873220038740) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552868493) (lf 918828891312324652) (lf 882806691161735176) (lf 112711552868493)) (node (lf 15637815433) (lf 1035913683316555804) (lf 15637815433) (lf 15637815433)) (node (lf 121510062301387) (lf 109958276907066) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007267) (lf 1035951068054077536) (lf 2007267) (lf 2007267))) (node (node (lf 46731190509587) (lf 123154631229498) (lf 909804095509413900) (lf 46731190509587)) (node (lf 11216124835161333678096) (lf 9150548925446248644652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641470535) (lf 918839884616663104) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303889002688) (lf 1130507969470382092) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120407194820755) (lf 1117015860944044043) (lf 1071957877122252832) (lf 120407194820755)) (node (lf 1414164371814563866) (lf 900818889037381684) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099727) (lf 9150611991234194735176) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178801) (lf 1103489671583268896) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3359091) (lf 1130531062570352702) (lf 1089541)) (node (lf 1400995) (lf 864776897878818844) (lf 8781695136252470034526) (lf 1400995)) (node (lf 7822338331541218279556) (lf 918834387058524214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181459531) (lf 8412697199984778100822) (lf 7181459531) (lf 7181459531))) (node (node (lf 647199) (lf 94566456066059) (lf 5682263784414951669772) (lf 647199)) (node (lf 95669055742090) (lf 810742498443296812) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 1026937269984591930) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 126451354255462) (lf 2007221) (lf 2007221))) (node (node (lf 14295474325) (lf 1008911876090232839) (lf 1071957876316946452) (lf 14295474325)) (node (lf 12148170915) (lf 9150611975841031946284) (lf 12148170915) (lf 12148170915)) (node (lf 15101239497) (lf 8265123235300205346880) (lf 15101239497) (lf 15101239497)) (node (lf 3211529) (lf 1130507970007253012) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 1117019160754192486) (lf 8781505953182282924068) (lf 88521223397517)) (node (lf 69823216705583) (lf 8486457135990288580660) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821457) (lf 8043744298613848326220) (lf 17248821457) (lf 17248821457)) (node (lf 3440955) (lf 1130507971080994852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 138002669584458) (lf 11074183301)) (node (lf 12148056197) (lf 7896161312436369653788) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 981884781439172662) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929895) (lf 1035945569556414550) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 1035926879670681652) (lf 7453160222693544607756) (lf 2214731789)) (node (lf 103915460059277) (lf 94566456180780) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322191048) (lf 119854284357690) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 1103472077786349576) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 109960491827272) (lf 7010483408616565243930) (lf 12282159251)) (node (lf 1499191) (lf 8264961099116549947444) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1026926276613275712) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 138001058545686) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 8412490002516081475612) (lf 1071950177185087530) (lf 2080595991)) (node (lf 106115691421873) (lf 9150566944242804670516) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258211) (lf 1008918475173527628) (lf 7047258211) (lf 7047258211)) (node (lf 3162439) (lf 1130507971483648042) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 918820090991050763) (lf 828739306377019400) (lf 1138699)) (node (lf 1351817) (lf 963856090620674076) (lf 1351817) (lf 1351817)) (node (lf 99739700883462732043010058) (lf 1116992771199942710) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040706222) (lf 9150612001129799385178) (lf 16040706222) (lf 16040706222))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 8191120057635816423436) (lf 1543675923)) (node (lf 11879702699) (lf 918828889097732140) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 8456585274) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 1103509461182251016) (lf 2105589) (lf 2105589))) (node (node (lf 1515669) (lf 981902372551442443) (lf 8781505947684724785178) (lf 1515669)) (node (lf 136902151184567) (lf 7527136372163099492404) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 954873079279550536) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 1130511268944838682) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843104918) (lf 810733701947621404) (lf 909834889216999492) (lf 8191210140627843104918)) (node (lf 1597507) (lf 98963563561012) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 8043744303011894837332) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 1130511270421233712) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 138003608961118) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 85769020981276) (lf 1044949475510779966) (lf 123708011454621)) (node (lf 117111747289283) (lf 8412580088802280210486) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282196226605860044872) (lf 9150611997831264501844) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552966797) (lf 981879282806915079) (lf 999900281473581064) (lf 112711552966797)) (node (lf 32438747504683) (lf 1116978477548781596) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301381) (lf 963882476215304250) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 1117015860944175200) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 9329000506) (lf 8781559983183671934988) (lf 46732801122309)) (node (lf 12953460909) (lf 8486484153190006341676) (lf 12953460909) (lf 12953460909)) (node (lf 12618104419007622332438) (lf 8412670166292385923136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3219847) (lf 1130514566540247052) (lf 3219847) (lf 3219847))) (node (node (lf 981870491076804746) (lf 125351439925259) (lf 1044923081460072480) (lf 981870491076804746)) (node (lf 12953559197) (lf 8043699249423435006004) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708973726) (lf 9150620998433449492552) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3309873) (lf 138002669240352) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 138002669535300) (lf 4630585349)) (node (lf 55528894341157) (lf 8265042150715703230492) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 954863183674900534) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076604459) (lf 9150566962934502342742) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 864790088797028363) (lf 6493920523659648335884) (lf 1302673)) (node (lf 26941055131685) (lf 7896026213243641315372) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1117009263874179130) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 126452293828710) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 105560230330379) (lf 828747003898052630) (lf 99516339626117)) (node (lf 819754100241744018) (lf 9150620983040286703660) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2040021) (lf 981890279399964736) (lf 2040021) (lf 2040021)) (node (lf 3326217) (lf 138002669142036) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 136347495776267) (lf 792726997603581994) (lf 88521223348365)) (node (lf 106115691372703) (lf 954862085505450036) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 9150548943038434689100) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 137999715713060) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3506559) (lf 134705074274398) (lf 73735)) (node (lf 125906229502117) (lf 8486457122796149047324) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857281671176) (lf 8486511180285328752694) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 62129856897103) (lf 1117010363385987158) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288604689) (lf 98963563118599) (lf 7453178237092054122508) (lf 3288604689)) (node (lf 846773498580123812) (lf 8412580083304722071596) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1008921229322158224) (lf 123152819290170) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161192) (lf 1130500272620437512) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118209782210711) (lf 1035940073810214988) (lf 7453250302382673575962) (lf 118209782210711)) (node (lf 12819308727) (lf 819754096684089396) (lf 12819308727) (lf 12819308727)) (node (lf 9224371956933029675210) (lf 105560633327680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 1130514567211335702) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 1044936280431722544) (lf 6375596055)) (node (lf 106115691323553) (lf 1008905280094470196) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 9150611993433217990732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 1130514568553513002) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 85769020735499) (lf 828744803935240200) (lf 614411)) (node (lf 1908913) (lf 981870487788011548) (lf 1908913) (lf 1908913)) (node (lf 120410416455883) (lf 1116992771602710582) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210993) (lf 1035947769519194202) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659219) (lf 1116992772475125814) (lf 936845488911941644) (lf 10134659219)) (node (lf 1433771) (lf 8043735273822407524396) (lf 1433771) (lf 1433771)) (node (lf 1744981) (lf 7527172407557188288576) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 1130484879725854732) (lf 2007229) (lf 2007229))) (node (node (lf 828750302433935496) (lf 117656200593419) (lf 1044949473094860826) (lf 828750302433935496)) (node (lf 12953526453) (lf 8265006135112823734324) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034767) (lf 8265105225299742343240) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 1103503964831989786) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293663) (lf 819740897981153308) (lf 1071964475802632260) (lf 53330676293663)) (node (lf 5033746499) (lf 98964503134260) (lf 5033746499) (lf 5033746499)) (node (lf 16040927463) (lf 9150548947436481200212) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 134704134488112) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 138004682702958) (lf 1597573)) (node (lf 123708011454609) (lf 7379562406379015110684) (lf 114362363199556) (lf 123708011454609)) (node (lf 125907840344261) (lf 9150449851752004452406) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016103) (lf 1035944470984310868) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046286980976582794) (lf 1008900883859898412) (lf 936853185225015304) (lf 7527046286980976582794)) (node (lf 32438747488291) (lf 1116978477951549468) (lf 32438747488291) (lf 32438747488291)) (node (lf 990906280989769924) (lf 1035940071326974010) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056371) (lf 1035953266137808996) (lf 2056371) (lf 2056371))) (node (node (lf 10537312403) (lf 8456192011) (lf 8781343814799604269076) (lf 10537312403)) (node (lf 864788446912544912) (lf 8412724198492798189612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101255893) (lf 9150539929242110165056) (lf 15101255893) (lf 15101255893)) (node (lf 3293443) (lf 1130525561656688652) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 125353654616164) (lf 828755800930730020) (lf 18143888236557)) (node (lf 1564735) (lf 918833287144243252) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 109959619362888) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 1130531060557086752) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 1130534361507938372) (lf 2483200005)) (node (lf 11611185315) (lf 900805694897848348) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876621) (lf 1008923971792142422) (lf 876621) (lf 876621))) (node (node (lf 1433739) (lf 954862082686615563) (lf 666609715362562060) (lf 1433739)) (node (lf 3020251173) (lf 819749697698054188) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 117654858416186) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 136347898544234) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957683957892) (lf 105562445316160) (lf 7010555464011580047382) (lf 7822230220957683957892)) (node (lf 169328347856916) (lf 1116987273641852972) (lf 169328347856916) (lf 169328347856916)) (node (lf 1117015867253227720) (lf 8486511185782886891584) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3326221) (lf 1130534358286712852) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939724) (lf 136347495825419) (lf 114361558712362) (lf 8117414157133615939724)) (node (lf 105565935485086) (lf 963869283820683316) (lf 105565935485086) (lf 105565935485086)) (node (lf 106993846205060452603936802) (lf 981896876067078220) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3408193) (lf 138002669273124) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188959098322862084) (lf 810733698323546123) (lf 134706148016238) (lf 1188959098322862084)) (node (lf 1499299) (lf 954848891365916700) (lf 1499299) (lf 1499299)) (node (lf 128106595131529) (lf 8486529194683838267446) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324327) (lf 8412724223781565628506) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14026940557) (lf 98964502642695) (lf 828750301761896460) (lf 14026940557)) (node (lf 846773498580074636) (lf 8486403088396713525292) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 125351842578490) (lf 6107603027) (lf 6107603027)) (node (lf 16712130793) (lf 1103489669972656136) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237141) (lf 112159515082828) (lf 855785094605422618) (lf 1237141)) (node (lf 16577454263) (lf 981883680853540916) (lf 16577454263) (lf 16577454263)) (node (lf 9224371956382669815962) (lf 105561572900928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 1130531059885998102) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 7084360458003596869660) (lf 1071953475719970864) (lf 12819112095)) (node (lf 106115288670369) (lf 1026919678201331764) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474179749) (lf 9150621000632472748108) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 1103509463463952426) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1663115) (lf 1116978478823964700) (lf 7231844327605877866504) (lf 1663115)) (node (lf 12416589989) (lf 8486511165991677591580) (lf 12416589989) (lf 12416589989)) (node (lf 981897982156300426) (lf 981890277923356730) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 1117012562409291866) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 105562444922938) (lf 909828289194442764) (lf 10403111059)) (node (lf 1958063) (lf 954857686519414828) (lf 1958063) (lf 1958063)) (node (lf 1531270608053633044) (lf 900825486107148352) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826975227967) (lf 1130491476795719692) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50031738724379) (lf 119856096477274) (lf 936842191719186464) (lf 50031738724379)) (node (lf 1581241) (lf 864790092018352180) (lf 1581241) (lf 1581241)) (node (lf 69825498701903) (lf 8265123239698251857992) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260709) (lf 1103472079396962336) (lf 3260709) (lf 3260709))) (node (node (lf 53330676293649) (lf 8412535038512355262492) (lf 127555697705030) (lf 53330676293649)) (node (lf 14161633475) (lf 963870381587251254) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 8486484175180238897236) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 1130531061630828592) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 16443179078) (lf 548869)) (node (lf 10625756967207516225552) (lf 864776894657544220) (lf 130855843856494) (lf 10625756967207516225552)) (node (lf 46734412161093) (lf 100063074795574) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 1008922871877861460) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017446539126980612) (lf 94567328596012) (lf 8781415865796572561416) (lf 81000834017446539126980612)) (node (lf 15637717129) (lf 1026906484061798428) (lf 15637717129) (lf 15637717129)) (node (lf 42336231399437) (lf 105560632983610) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 1026943867859796064) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 117653516009483) (lf 7231979437793722482700) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 8412679162496524402732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 8412634137495366893632) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 134702523580428) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 123152416636939) (lf 114361558630432) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 8412616116499787612212) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 8486529204579442917448) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 134702523744288) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3309935) (lf 138002669486142) (lf 1597587)) (node (lf 6644129827) (lf 8412580074508629049372) (lf 127557308317766) (lf 6644129827)) (node (lf 125907840311429) (lf 8043699250522946633782) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 116556689178708) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 385035) (lf 94567329038380) (lf 999913475613114376) (lf 385035)) (node (lf 90068884532267569981440010) (lf 8043591158634331406380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 963886874261880890) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 125352782151780) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283283) (lf 963875882702389312) (lf 101165002440724) (lf 117110136283283)) (node (lf 3959873587) (lf 8486529189186280128556) (lf 3959873587) (lf 3959873587)) (node (lf 16711868617) (lf 963875880487796800) (lf 16711868617) (lf 16711868617)) (node (lf 3547567) (lf 1130491477332590612) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 126453166194790) (lf 1044936279626416164) (lf 1279038238836817932)) (node (lf 69823350956063) (lf 8043735278220454035508) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321377) (lf 954875278705459276) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 134702523777060) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 134705744511046) (lf 10000375941)) (node (lf 12148121765) (lf 918820093407363100) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 963870384271835190) (lf 57729259987013) (lf 57729259987013)) (node (lf 827469) (lf 1026938370301657174) (lf 827469) (lf 827469))) (node (node (lf 927837191354318986) (lf 981883684142137396) (lf 8781316788803793485836) (lf 927837191354318986)) (node (lf 97318390292645) (lf 981879282807029804) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 1026940568519524410) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130775) (lf 1130485978969063432) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044238822162438) (lf 954873081494143048) (lf 1044936278686892054) (lf 10256777044238822162438)) (node (lf 9002839869819446395028) (lf 7822239241346715402292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275482) (lf 1026926275271098432) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 1130496975025029142) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 7895981168451274506268) (lf 7453340383171314171946) (lf 2214846487)) (node (lf 175926223028272) (lf 8486484157588052852788) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1008918473831350348) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 1130500274902138922) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 85771235573788) (lf 1103512766159634536) (lf 1122437)) (node (lf 126456052433058) (lf 963856089278496796) (lf 126456052433058) (lf 126456052433058)) (node (lf 58829979623499) (lf 9150620988537844842550) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 8486529214475047567450) (lf 16040902862) (lf 16040902862))) (node (node (lf 14027202705) (lf 864791193341919286) (lf 7010528436916257636364) (lf 14027202705)) (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 126452293746746) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 138002669043720) (lf 2105595) (lf 2105595))) (node (node (lf 1515671) (lf 116555749425163) (lf 1044936278955327514) (lf 1515671)) (node (lf 136901614297269) (lf 1116991671687921716) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 8265096218100487585864) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 1130500273828397082) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 8264952078723155656732) (lf 999903583229689918) (lf 12819095703)) (node (lf 9445602264933595480224) (lf 1035926877858742324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099005867796758692) (lf 1117004865827897420) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391829) (lf 1103486374122078256) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 16443375800) (lf 286739)) (node (lf 12953329821) (lf 981870486714007580) (lf 8781532989073698357310) (lf 12953329821)) (node (lf 97926681079912863791333380) (lf 7896071254737473241142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 8486529211176512684116) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293049477) (lf 954857688331354156) (lf 101164197134344) (lf 95118293049477)) (node (lf 15637880969) (lf 1035913683719208988) (lf 15637880969) (lf 15637880969)) (node (lf 114912724082829) (lf 109958679560250) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 123152819372128) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 125351036928011) (lf 936859782563315724) (lf 46732801122323)) (node (lf 11879702701) (lf 963864886713696300) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 9150503900445091135552) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 1130511268005314572) (lf 3162371) (lf 3162371))) (node (node (lf 711654513434574986) (lf 123153758814219) (lf 882793492593016864) (lf 711654513434574986)) (node (lf 1414162721943142426) (lf 900818889976905780) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099679) (lf 1026930674659786824) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211569) (lf 1130511269347491872) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3391859) (lf 1130534361105285182) (lf 872488965)) (node (lf 12013887651) (lf 9150449837458353291292) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 9150503894947532996662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181459499) (lf 8486484176279750525014) (lf 7181459499) (lf 7181459499))) (node (node (lf 647215) (lf 94567329153068) (lf 5903624713299868942348) (lf 647215)) (node (lf 94569476931722) (lf 9150395803058917769260) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1035944469373550650) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 1117019159479009382) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 1008911876090232843) (lf 114359141974036) (lf 12147925125)) (node (lf 12148170899) (lf 1026915281496997932) (lf 12148170899) (lf 12148170899)) (node (lf 16711950549) (lf 8412697187890150195264) (lf 16711950549) (lf 16711950549)) (node (lf 3227913) (lf 1130511268542185492) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 126453166358630) (lf 1071946878650204196) (lf 86322065875085)) (node (lf 96114251527134608856825886) (lf 954862084163272756) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101206689) (lf 8412679180088710447180) (lf 15101206689) (lf 15101206689)) (node (lf 3473723) (lf 1103489671851704356) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 1130525565817438282) (lf 13221666949)) (node (lf 15369412773) (lf 8043735265026314502172) (lf 15369412773) (lf 15369412773)) (node (lf 1477237857281687620) (lf 981884781841825846) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 69826572574827) (lf 9150621006130030886998) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 98963160465415) (lf 6272586616372495335436) (lf 3288473613)) (node (lf 97318390243469) (lf 7527136367765052981292) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 1117012562409111610) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577650871) (lf 1130493675550572552) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282224791) (lf 1117002668079775816) (lf 8781370839695903424538) (lf 12282224791)) (node (lf 1396180759832092722) (lf 819754095341912116) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 122610245066907) (lf 1035933474525855808) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 1130507970141470742) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 8486276978811053899804) (lf 882806693846089776) (lf 4228112411)) (node (lf 106115691421857) (lf 981883683269722164) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778806309) (lf 8486529206778466173004) (lf 6778806309) (lf 6778806309)) (node (lf 3211591) (lf 1130511270018580522) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 954848892238331932) (lf 7231754255613330292744) (lf 106507)) (node (lf 1908901) (lf 8265123215508996046876) (lf 1908901) (lf 1908901)) (node (lf 99740291179273090748661770) (lf 100064014712886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 1026940570264436826) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 1008906378532012043) (lf 8781415867995595816972) (lf 1812111379)) (node (lf 1450159) (lf 918828889500385324) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 136347495825466) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 1130531058946473992) (lf 2105565) (lf 2105565))) (node (node (lf 1319049) (lf 1008923970718318603) (lf 936856484967907354) (lf 1319049)) (node (lf 1515703) (lf 7822284277342989189172) (lf 1515703) (lf 1515703)) (node (lf 14832738461) (lf 954873079682203720) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 137999044624410) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 810733702350274588) (lf 114362364133444) (lf 1318945)) (node (lf 4765294659) (lf 1116991671688314932) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 8412679184486756958292) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539285) (lf 134701986136112) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 134705745166440) (lf 1138821)) (node (lf 12953329809) (lf 85769423634460) (lf 1071971073275052094) (lf 12953329809)) (node (lf 125907840311491) (lf 8486367065097252634678) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 1026937271729553492) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6346382602072256233604) (lf 981879282806915083) (lf 1044936277747367944) (lf 6346382602072256233604)) (node (lf 58827026571307) (lf 85770363551772) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724033677) (lf 981896874993221690) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 123153758945376) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931262867980292) (lf 7516667915) (lf 8781650055176219508748) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 981879283881033772) (lf 11879686289) (lf 11879686289)) (node (lf 14430134423) (lf 8486457142587358347328) (lf 14430134423) (lf 14430134423)) (node (lf 3252619) (lf 134704134193164) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 125353654567012) (lf 936859783905493024) (lf 981871590588432522)) (node (lf 12685058221) (lf 8265060178308352278580) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708908190) (lf 1035937873914544200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 1103503965234642976) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1130525565414785092) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 8412616103305648078876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 954863184077553718) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164155175485482) (lf 981902374967394390) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433745) (lf 864790093830291508) (lf 828743704692031500) (lf 1433745)) (node (lf 26941055131661) (lf 8043600165833586163756) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 116556688949306) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 1117019159881777254) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 105562445267008) (lf 7453178242589612261398) (lf 117108525670533)) (node (lf 1482805) (lf 94565517049900) (lf 1482805) (lf 1482805)) (node (lf 1843401) (lf 9150566950839874437184) (lf 1843401) (lf 1843401)) (node (lf 3178765) (lf 1130525562193559572) (lf 3178765) (lf 3178765))) (node (node (lf 6936696433977169445004) (lf 136348770959466) (lf 855785095679164458) (lf 6936696433977169445004)) (node (lf 864796144030826654) (lf 8043744285419708792884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 8265123241897275113548) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 1103492970386636836) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3539327) (lf 138003609157726) (lf 188423)) (node (lf 125905692565637) (lf 954848890023739420) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 1008906379203444790) (lf 14027399365) (lf 14027399365)) (node (lf 62129856897071) (lf 1117010363386036310) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 98963563118603) (lf 936833394283855884) (lf 9731940489)) (node (lf 792728653582860428) (lf 864785693569187884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229187940496) (lf 1117015860944044090) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 206716307161192) (lf 134702523547656) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 963870386419851410) (lf 112157300195339) (lf 936842191316533274) (lf 963870386419851410)) (node (lf 105015777091735) (lf 864790088797077556) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675162) (lf 1116998268758081600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 138002669158422) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 774704906270769180) (lf 1071957878195994672) (lf 6375858207)) (node (lf 141300197744817) (lf 9150593965840568942644) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778560549) (lf 1026932873683042380) (lf 6778560549) (lf 6778560549)) (node (lf 3408201) (lf 134704134438954) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1155211) (lf 85771235967004) (lf 828747002958528520) (lf 1155211)) (node (lf 1515657) (lf 981870488190664732) (lf 1515657) (lf 1515657)) (node (lf 120410282221763) (lf 900825483422728250) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913457) (lf 119854284488794) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 100064014286859) (lf 855785093665898508) (lf 10403094675)) (node (lf 12819226795) (lf 8412670155297269645356) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 8043681241621995257920) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 1130485979237498892) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 8781650062872800903194) (lf 1269787)) (node (lf 12953526453) (lf 8412580087702768582708) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 963880278534307912) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 1130525562596212762) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732817) (lf 7084369465202851627036) (lf 111063023042630) (lf 35736342732817)) (node (lf 13624713411) (lf 1116991672091082804) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 963886876946251860) (lf 16040911075) (lf 16040911075)) (node (lf 3490135) (lf 138002669371440) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1103489673596534846) (lf 1204363)) (node (lf 8265006124671624773776) (lf 7527136358968959959068) (lf 1071964470836248644) (lf 8265006124671624773776)) (node (lf 125908377215173) (lf 8486403093894271664182) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 116555749605460) (lf 15638257865) (lf 15638257865))) (node (node (lf 253969) (lf 1035922481624170540) (lf 8781505937789120135176) (lf 253969)) (node (lf 58827831894059) (lf 7084360466799689891884) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 112157300195386) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 9150621013826612281444) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 9329164346) (lf 828750302298767380) (lf 12147925139)) (node (lf 1466419) (lf 8486511174787770613804) (lf 1466419) (lf 1466419)) (node (lf 14430150857) (lf 954868682575216704) (lf 14430150857) (lf 14430150857)) (node (lf 3318163) (lf 1103509461450686476) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 828759099465662500) (lf 15944730714125)) (node (lf 35738356244535) (lf 918833287546896436) (lf 35738356244535) (lf 35738356244535)) (node (lf 23623114846) (lf 1117002666804641864) (lf 23623114846) (lf 23623114846)) (node (lf 3522869) (lf 1130534359092019232) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 138002265882694) (lf 4630683653)) (node (lf 12148056227) (lf 900805695837372444) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 8412679167994082541622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876589) (lf 9150593984532266614870) (lf 876589) (lf 876589))) (node (node (lf 1695883) (lf 954862086377865268) (lf 7453151215494289850380) (lf 1695883)) (node (lf 26941055082509) (lf 819749698637578284) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 117655261069370) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 136347898544240) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1116998268757737479) (lf 855785094336987158) (lf 1237015)) (node (lf 1387137825643986964) (lf 94566456623148) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1008911876761583680) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 1130488178931875862) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 136348770959472) (lf 999900283755282474) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 9150548929844295155764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 981896876469731404) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 1130525563267301412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 810733704162213916) (lf 138004682899566) (lf 9740205138888510980100)) (node (lf 1892515) (lf 8043744272225569259548) (lf 1892515) (lf 1892515)) (node (lf 15638077641) (lf 1026920777712959542) (lf 15638077641) (lf 15638077641)) (node (lf 69826438324303) (lf 8486511200076538052698) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456905) (lf 98964502642699) (lf 7010483400919983849484) (lf 11879456905)) (node (lf 1433647) (lf 900814490588217388) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 1117018059967332410) (lf 5704933395) (lf 5704933395)) (node (lf 17249018089) (lf 134699301781512) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805764233) (lf 1117004867103031372) (lf 882806692369694746) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 1008905279020417076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1116998269160849472) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 1130534358420930582) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 7379508363183486566428) (lf 882809992917844030) (lf 14966595743)) (node (lf 141300197630113) (lf 1026919678603984948) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004484) (lf 1035940072937799756) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3244363) (lf 1130531061228175402) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155085) (lf 85771236130844) (lf 720650711867850760) (lf 1155085)) (node (lf 11879620745) (lf 1008892085552283676) (lf 11879620745) (lf 11879620745)) (node (lf 981896882577490058) (lf 1008911876090232890) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 119855224062042) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 109955995090955) (lf 114361558466572) (lf 12013723795)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 900825487046672448) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 1103472078054785036) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738707987) (lf 1117012563684425818) (lf 855785095008075808) (lf 50031738707987)) (node (lf 16711688377) (lf 9150449850652492824628) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 981894677446475848) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 1130493677161185312) (lf 3309861) (lf 3309861))) (node (node (lf 10625612834976808796176) (lf 819740901202378780) (lf 130854232637510) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 981884780365168694) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 981901274113589332) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490139) (lf 1103512762401538096) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p35082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d02004c1830ec21d9438a871b0e821f84058800908d90f560ee82f107aa0ef2055c0ab20392c16078805700e61b9458280b1052a0a5c676818119961d7c2bb871125ef1dc41004b0581e2015c58252f5877a031c1e184a703fe02c44148770a5e71b94978c07903254bbe1e082f107d502ae17d83d301564004976c3d125d70d541dc52e78e221cac02e43d383ba0f4c1de40ab86ae3f8405582b51f8a0adc790804900ee0bec7cf82831de24b9c0cc809706aa2baa973c05501aa4b841708073115607ac0f381e320ca3d7c7bd92cf25af03c40588b058e7e1d043a187110e2a1c5c3b887610eae08040c18573028922ae1aa83c0912b078c965428582860174102c753108a1caa0afc8470e9902ae0af820501564aba102c6e50d361a440f581e720ca0a147af40ab87860d5c7f086e502be2b1c58b829f11322254055807325ae02dc06282f12002081482f8f9f24a2419496792db01a605bc7784285a092146c2878b0282bf02ac1ab8fe100e60a1445588af159a2cec14f8b0525ce0f0c0af80b7018a0bc480082051f3e4ba61e9901ca5cf0a149578b058d361a440f581e720ca3d7c582904882bf0a140af8b0f87a240720afc3c306ae3f845668b3b053e22ac05580732002057c0f581dd20ca3e7c96780d525b5057e1e183571fc22b3459d829f115601cc055900120be1bac37386e50d361a441e0836907d6494483292cf25b641240af8f5f160b146c2878b0e86af01ec1ab4285850a2c1417d92e586b60f020afc6eb0dce40041f580d302be3bc2971c48f08f90a165828285255d4b5607580f125a90a1614290651ebe015c58280ab0dca0f0c97180b7017a031416f82f105ee40047f08073040a3e7c928905ea5c72c1496b526780fa499a96bc3c106d24072957c2fb07790a162bf8571050a4abc34d86910a3618ec5844b058dd61ba437386e50d361a4405a80bb018607ac0f381e303ba41947bd8f9f0afe15dc2a192d720a611f428d89c7160a06f424785b0a5bb1b9496e435785ee0ab2055d2e11f3e02ac7bd81cd1ebe40741ab83d3077102ae9708f9f0386029404f86e500f2064c0d58199035a3cf4790803701061ce438a878f25c23e7c0e180ab013e0bec1de83c307aa0c1c80052e183861b940e281c71ef63d7c96fc07925b90a1617d8284a5bb03f40cb52db860e4b66058878d1053211439f42058dca0354183878d0f261c4438d873f0eee02c496790650b2e1674102819925ae064c7bd428590522bac1dc86eb0dce1b9434c868b078202ec06181c303d6079c0f181dd20ca3d7c7bd80f125b2414c24083f70bbe1794142828107d54b667bd8f9f25ae4b3c03886eb0dd21b942a189c9030606f40dd8765008e026c38d84830fc211b41f8903d092e417a96bc1990336067479e8f2125a7011c04b52cf895e4122575c0b515c702dc1e0482995c61b9c348868b0c420dc437147238e4620a2571cae315d64b4a966c3eb07792bae1ce85fd24862cfc2fe839d248618e459d4ae38d321a2c2ef8ae3259e4b34834868b0d32177c34886050bf62baa966c6e515c2229c59b8b19083a104c9668aee95d71b9456e889f16622c5420e8413259a2baa967d0690c1218441328b3295c71a6434585df259e2b8c13292d6a59f22a43728b1b1672107420992cea5af2cd4834860716794b569658f7aa5a72ce4968c63916794b3e57892cd88fe119c82952cb8dca4b2603c8196a4871ac492143bb86aa40721dcc3bb01820ee293ec2ff0ce2030c1de47a78c2249f2393c7270f4d4b1e19e9291a5221ea2045c3950ade022a962c4fb25871fb436c87258e4a2102958c6b125724ac442552c187161a142a352bf8d66182436a52bd82fa068a95dc7ed06461c943ce833ca5731ac4382528ba5161ea295bc33d256b20e43ccc8490f314ace41c86d8a5531ab495452b18e5220dc36c52af965618e459452ad89b613ea955c6bf086e1442954c32b06894a9e084833ca54b212c394879706794a8e342833ca5431ac436c529f83f6168294ec7e909f54a6e26e8546a5331af4382529787920d443dd87a1909a1e8294ac59f0f371f9c424880a8e431e6c1e487210f7d4a4e4259291909a1e5a947c32106791fa641e87e8a51b1f943fcc84d0ff14a2e4268836a5131c843d28350a50f14443f287f1909a1fc2942c76b250720f43cd408b8426022c0de5281872a1be2154c2f7055149fe2b58423093949f636a927b8b3e135e41d883d1019133626680b909ad49e635485dea4ef1af493ac3a5069d49ce26d84f8a4e30064013842c9bbb1ab41ba83910685373e6e792710bfe182c6ee52719bce18046ed4dcf9baa374c3028dcea4df0e4c37c526d8fa649ae4128758a4d302fc015526789761202932c6c70b21498e25f80c6a4c3159c250525f83be164a92ec53f24a2494a92dc567094949662d49257896e135292ac0c1043d494e77185431dd5493e356824f0bcd165603e83f7249d16462ca80c30b2149460ef85a9096e165a927c48b096a11e2926c259048a00aa925c56f07361be2924c56f0df1491e11682a8902f212440b52458ace1be2921c6d724831c0c91fc837247b2134425523b8d6a1b6291cc6b70db148de27284e7005548d691a863f049e2fb291ac24b049e2ab2919c327073e0e22918c22d05ea099a2a2c57309c21512917c437089d) (ReplayFast.packedGroup 6 0x4cee19d929107154ce642687a8a66f19dc82d533581860f02789c6e500fa11f4789848f20854cce06a80d31d954cc615c82a29f87353c7e186531ab14cbe1be92eaa65b4ad436b532b838e07347b053118f0a4c441845329856a3c02993c03100b94ade95b86d6a64b211c39c52d9a5b20c22394c72910961c12991c049012d4c860e2819d0162021498fc73f108a1cda98ec0770086025a4f5c9cf13d608d4542531599ce193c67152dd896a4b72971c4ad096240fa38bc74301611c46058873f0e861c4438b872b0fa23b867708060a5bb01dc37292e29e670fd42878442960b0094158489fa6063e123cad2511fed1e3e2588ff08e2b18d41fa854308e10f4e03c92dc843b169c2cb400981560bec00492fb160a08740e183bd07820da41ad82651fca1b9c37583eb0786070c04f82e900e61b9478482b7113e0c1c3c6878f0e221c543c1873907a649440728eef018e4bcc0d584b50332020c0028037054618d479943d383860f4c33b8f5720b607341378f731f7a4bcc0cc931487a72ccc98e8b36843b02ac582800925f60bec3ca81dd07a60ef41e0835b04ca3f9478483c30dca0adc98f84a70966227c06380e5043a165c82b489f915e228c32e889ea63b197459f479585f61bac373931d07d60ee41de834d06b607ac0f18fe505d201cc78482b7019e40547a684b300ae02c439f87110f1a0c2433b879504f6406298ec2e900e60bec135835504ee0ee41e083c303d6079c98e9321263e3bf477b8f0125c23b0a990cf851f4a3b549708f4aa63f01cc15b80cf26154c7625984b120892c1600492fb06ae0bec0558fcb06aa2c141e0531b8eae050a98cc6e509663f649288fda86170c2c05853178c6a403298ac0cf00724c4e04183070e724c46423878ea61b01f4603c4b5018d0eee6038abd053631aa004c00904d6002417d807725d202ac37586e70776070c0f581e703c607741f583b9069a09b47a6930d1fc94c3e7d880b0a61b4c1c3ca45df8bbe02c292ec8350ead3f0e6ae8d550cba35427d8c757106a1d0a3caced900ae0b940698f691f8603c42efc74524d6050a1ddc2fb1f62002403b92e901561bac37383bd0782031c1e183eb06b64c0c1dd82b30bbd0c2e3a3830b0e3f1c7c3ca45df8dca177c77792511ee607347ab4eef9dde3ddc0ea8f3e9ddf07340e88f588bbf177c7f24ee1800e10f22efd307094e4c2c06986e504da09bc1328ec91dc2177c77784b524ba19dc2f68e72a6170b9496d8057261301647a9530780e201cc7b245df81a63b9a1ddc229009201dc375869d0d361a64345809b036a0d14083825b24d209bc20b85de80130bec03b92e901561bac373869d0d360b5400483bb077a0f041e1835506b63ec41f580c7260606d408393071f963d347f28f6905d2073403884a700ee1a6c34c805725b6034c8088ed9008612d404d9269092e1002983cfe525ff4bfc7d441b580ee06d496952ff856a3f2a96bc8450ea50eee37582fb00ee4ba416a80ab016a070c0f581e703c60774582807305d20eec7d28f451ec63dfc7df80d509664b5c794c0770332066c04b80471e510eee05582fb00ee4ba458282e900e607740f381eb03860eec7c28f4b1ff212cc97092ff1da94b5e02b92d6a5ff09dc7f252e180ae00cc06892cd80ba02c4414c8290e550eee05582fb00ee4ba40048b05044607740f181e703d6070c06186eb05aa1a6434882b507760d5413382790bf53f0e7a6901500ae12cc05843bb80ee1b947a6901100ae0eec971900c960b07740f181e703d6070c7e38f651e8e3f6c7c082e500e2015c25980d501621cfc388878d1f960b941aa83b9078609e418686771fbd2bae412876487770ba403986e5095a18d458b82a30f0a1c543a080b101aa3d842a18f988013009444a802900361bac17d807725d20b5405586e70dca097412f83b915d60f041e1809b012e030c0e181eb03ce0774241819909020fac13b827900120eec7a58f451e7e3d547ac82b50c6a150c58b43bb80ae0eec31a8b0516762cdc3298b30960b18d425686e5160a0ad47b18fbf1f86150c33b8e76960b3e147b38ed51ff20344582400980123d1a7d8c6eb0dce02d406c92cc961f3ec476784491f690eee17480731fe63ee47c9904f056a035425992da80133e047e38f651fb63f5406a82e500e203c42598543001102ae37580ab161e01dc1dd82fb25c20b54974c22d05614b86976901ca5ab17a422152af87860d341dc43bba55e070c58780ab05963f8403982cf20020b840f59065259e079c7af805703ba3e7c06a80b10e7e1c443c682b3060e0f0c1dd83b8a55f2c3c9708f9f26063dec974834d25fe3bc402a92af0e221d4c1ad8f5f25aa4c160e68142a55f2c3c05582cf20024bfc77880d305963f8417082b30f1a0c1c1e192aea60706b497952e9a5c23e7c97483b8a60301740188f3ca5c30bec97052ff85064072970c1ef161e02ac16786eb0dce0f041de836907d52c3e97080bb161d4b8605592fb0dd64b8413482da961f02ac97d82f1161e0ef297ec8470ec14b8679080ab25f60f547cf80cd25c20bc403782b30dca0b1c1588fc5004a00a401c88951ef6067404187370e221d7c97e83bd018607ac0f3848120ca3d7c82980f10a86060a97ec0ab161e4bee37582d905ba01ec17b822b05614be6247905e8fc321143e6471b908e)) (q (ReplayFast.packedGroup 6 0x9947bc85e1166217fc59443dd84e20f723d4cb3b07562aea3a9c753073e0eac6ac475398de0e8c60c43dd87a60eec34e869106be0f7418a8b3b0ea62aea1eec69d0d220d7c1dd83dd183235643a9c3ab20050f7634e869106be0eec80183a3073e31ba1ddc69d0d2233b45648315061e33a464283bb07ba0f4c138835f0f510f76676868b0d323dac1d28c051ed209f414583711ef21784675860b19b50eee1de81e3265d06b60d68ced07764d8c1ee936f04ca33a4671866926c10f7699783bb877606b4676868b0d3a1a641ee8f6b1ed209f41458f630bc2336c11a8b631bba0d8c642874d874a30121eecced0d3a1a441e9827106be30141ee875319090f7648a86e5199633b437586e707ca0c4c18d81d90326031c10a8cd30aee405425b9010877706b4676868b0d321d2c3a6935f07763fa41ee8c85074a30141b1826b04f22d8c7d285e1046a336a1eec2b325963f1c9af86eb0dce0f9c0ec826b07b90eee9af82b325961bac3739365190a0da41bf837507ce30146758b6303b20c84981932904660eea9b9d2b506754d961828ce8a6bf0f4c67686eb0d3a1a4437383e306be32143d4cc050ea70e94801474d9ed23d9c0d6874b1ed6245467682b30dd61b94373874d016e0304062826b1ec60ad415f8f651df20abc17c801b1ef6025c37f8f770b2e33a41828c85042a0f9a3a6c1ad122a0acc1568f65056a09ac7b1474ba65e4d8c0f1934f11563f920d6c74b0f5221343cb81ad26c64d949b782650e9a19a4004474da6de09949b1868b0d3209a413a85e10cd202ac3a9935f26f608d474d86531d450e1635d857b0e0906b69bc83850e961ea442687bb035a3fa43a6827d1f5a0f1c9b9474d870a400a0d6d379070a3dac1e98f4f05664b2c7e682950e9a1d2c3d4884d0f2e0ad415b8f0d035e3cb407681ad26f70c8c19d5379870a0acc1a6936526de4b2c9bacfcd200609ac1388fad056a3fa29b8cf1320494b2e03c92caa6df4d8c9b3c1e307814d961c28f6b265f4cbc7b44385a6ce0e12965c2af055a009406092ca870b0e141ce874b0f52213441b879705661bac34e86910dce4dd49b883a326ca4dbc03c83d306be30641f18313055a3f2a9b8c385073a1d341e9936ea6cb1a2c34c936506d20dc41b18d591aae2dec35886d7067617f411985e126e14d96345869918de30649b2837f067631b411982350d621b5c62f85fd0bc14dd61c2839d26e91d2e3a5839d070a0e3c193937586464dbc1e9874d07464dd413583d300f21bac34586e50d3a1a44373835f18322d3c1f2834503b203dc0cb53758d3a1a449ba93651bba0d7c5a753758dd61a2c34e8b7b18320d8c1a1536f85663d949b6c07b045a0aba1c2c38526da4dbc1d1937526ef09ac7b453759ec60ad47b38f6926e71a2c34c828b0bc24dc460c8c5f046a4d929b8c36906c62dec11a8d46a6df1a2c34c8c6f26de3d8c15a8f6726e60a2c1b19370a6e71bac345869d0d320d0c13a937197e2178411a8ea6a6df3da413e83691ece35641828ebaa6db0e141d5839f1ab20df47b44385870a4d9e1d5875287bb0a4c1ee930326523c1415d8fa48ea7191475d43bb86761e7c3e2884324710e161e98385073a1d341d1875304d60f4c159869d0d220eea3a9c3d305661a74348875307770d7c32283ba8ea71a743a983631bba30623a9c3d30e9a1bac34586990dce1d4c5a78c1906fe31b43589367056a08d415d8c5f0bc20a2c1f38f0526d70764981536786764d163cf87c510861b623a9c68b0d320da413c85e10c92351a3a6c68b0d3a1a643488c6f06be09ac13c85e10c923a9a3a5c6eb0d161a74348838b071a0ca41938323052a06b46378bf106c60d141a1874b26960f4c1af474b9ed64d9c93e8269001106b63a681ad26be3b247b4828905063d9c15a8f62835b0acc7b58edb268a3c341e98f4f01ae4c740d68f8b038e06bc796805702861d4c422874b26d600f41368faca68b0aec15b8fad04fe3fa23a6d3451ed64db47c581d926063c34065874ca6db03443a643d383c20f4a3a6d36900aa0acc02e872d108e1d349b58f0d05760adc7d682691fd14dae03c86e5035e3cb408b81990326065405a8019012d06be03c86e5035d4da603c86e5005e00c47868f2d035f03dc0d78194a68b0154039936326be4d9c1de80c30386079c0f581dd1e7e3ddc7b080d102861d4c3ac8845104a1cac3a280b1095e12ac9a28f70a6cf3da49b2c36906ea2d3a9afd3630dd61ba4372807903c64d2c0c9934f11560ef49af807f03820f547f2536385fe0bc4004535f83c64d2c375868b0d3a4d7c18983d107820d141328bed0cd22f949b0c65301554d7e0f186eb0dce002478282ff260622ac1f5534f83c60c0400482ff269d4d7619383ab071506d606c81b4a6b7125c04d535985fe4d5e25c866c9097213442592b8a6ab3d9431a8f70a4a7494c7645353897e19b29a8c4b9018d4d3e1e082650cd149f61dc826524f94d3606b931ca69703dc44a52d3816a02ec9694f25a6963c9477a819b1df13c960d0819d1e494d2e7938f61033e3bf29a4cf93038e3d5299dc32326754cae9958f3f038a3d029a3c1c31f0207140e38f6507a63d1a9a0c2a301621c6c3c25329a6824ca478153459e2600bc02e534381a6033c7615341857e0adc7d0533f8eea1cbe41a872ea67b015c0588fb10295) (q (ReplayFast.packedGroup 6 0x21143e6870f275e413c240904500520fb41fb8267002a40dc2f48141089210fa9d7c4a920894eb68328fb98c6a413a770c0c301823b847cec4b30cda4b3a770c1d903c6015477087cd108a1cac7ce80331f724eb47c54fb99f3a00cc77087cd108a1cac9c681d900aa3ee47c093ad81a201729d1c2eb1fc13ee677087d1106a1d0c0ec81c300aa016c03982e71f7202c4068933304e23e127dac63527453e7677087d1106a1d0c0ec81e3038601547ce826b27563eb47bf807305ce3ed27cecee10fa220d43a1938d03b2078c0e18fcb1f3a01cc7dc8fac9f3b0d34060822904ce09bc7ce4fb980aa0b9c7c48fb581a202c2186c3c506193e7606180c10d321a4433685fa9dc30d341d880c3018202ec02a86e51dc23e74587822904d6099c806826f0bd2120480c900907da112c21e4b0f818602ec02a805b0dca3ee42408fb507da0fdc2878b0f08754eae9c68fcb04d63e827cec3b100aa078c1a68ee125aa4e3406180bb0dca3e747e58fd51fa609e4240850f1fbe0fb49d552d58186030405d86e5204a1204811802907da143c96a82669f3b01cc77083b103b2070c06180bb00aa1b9417392e11f123e4c13c84811f3a3e441f6850f2757112c21d539f8a1e330a770d38d076205dc0c981d903c6070c03a8ee10c6a3f347c082eb1f9609ac9708fa09dc30d341d880551dc24e7c2f48f331f6a09ac80453a99f8a09ac80e539f81860304133867104523f12770c075271a0ec40ec81e30386030c060939f0ce201d49c680550bd23ccc8118f911dc23f4a9cfd02f1f3e3f84770c2e725c10ec60bb819303b207940f183d3038601547a08f4f1eb24e34068939f1e8e01cc17380b10e7e1d0c42288350e561f441d8834d27523d5431a8ee11ebd4ea606180c10176015437284811ea600a41f683f704ce3d442f48f5d889210f21d8c3d303ca3d649cf81e31e9e4e347a382e703b23d0406881c300aa01cc0588745104a1ed43a188350fa21cfc422872b1dc23d7c37f83b1078a3d341388f4a9dc3030c06080550ce24e9c2f48f531eba112c77053a7818603042fa8670a74b12cc96753a38cda3e7a5ffc6e518a20e8c5ff53a18dfe0ec29cec1c301760154372814303fe03ac9ce52e7a5ce1cfa9cfc4af1ea54e760cc8194a73749743b153998e9a321238dc01501621c6c3895395a72a3dea157c22b055d4e5e06284d4a72b0e1c7f0539389023fca3eac22b05b10b263dc87d4855b01dc16482aca7230bcc336531fa63e02c29c7c74101614e3603d92e8858f4bec1e542af80f60b1c157533fa67e07fa9c5c0550196020c02f93898e5e1cea9c3c0f102854e1627085730a8d4e0e2b98e88a703078c9bfc2f107794df61d183c6a6f30f4c34e869102ea4d2c1af5377909e1eae42487aaa6cb015406881c703fe050c92e87748f1320943c453238d6215dc3d342cf80ee036c1679322a6bf0f547b352fb8fce1efa974c22d05ea0ac23c5c78b002a201438e527d9eb21bfc7af4829816220a402f47258e4a1fb2637c4d70b4120ee35886d68ff721243fd47e7907a20ea3c1c74701611d4e7b583d31e9d1d2e1ea92fa87bb3d341e98f6887771fdc4088854859721243f341ad86460cf20c9c1ad07761d2c637875307a60f747f48f4f00ae1e0c7c581c70326030406181e520520b2c9748fcc85970b2c758c66d205d0b2e2598eb083270f4c1ee8f4f0f063e2c0e380571fd231bc37586e90dca065c0c98025004e03dc0e082cb1f9a49f49af902f1d62129c256936189024092758c2e100e60354758535f8cda12e4813527d98de1b940628481204a0bf47f48fcd05c201cc06a902f095a3ac696c87a9a00619dc13c902c85970f4c7a781c701aa015c37292cb05620b2c04a80c505be0be47d6847d205e409403a84ad25b24b8480186771db60a3c816478398de0f741e98f4f00ae3fa437281d9032e064c9818025004e03dc0cc8f0d1e5a01bc067803701061ce439b8847108a1d043c187a90562031416f82f9090240bc81284ad204e02c492881d520511ea6786806f1fd23f3417082a304463eb4135900287bb0f4c37586e707ba3ac43d48f6307c60f9c0ec930304d60b72758cc6f0dd61a74348835f04c24ba4135836905aa4cba1eecc6f0dd61a7434883c3265e1d341af826125d20f723a9c74b1ed649f4758874d87861d4c3a68cec9d631b9c37583bb0e963dac93e8eb11ec549f6130927ca65f2b2459d83a315ad49f63a583bb035a3dac63786eb0dce4ba4997927d15922cec1d18ad706d20f8a93ec6eb24f94cbe7b586eb0f5249f69bb82d49ec71d4c64247a98f522b22758c37d07c531be375807b00ee0b64451474b87761d2a602c4b91ee50f7613582d4877706b41dd936307ba30149b781e3077a0c541328b370cd24d845984c05835a0eec60283b907a23da2602c1ad07761a2c34886e7180a0c541e88b3704ea09943718f791662181459c4c05835a0eec9b183bd03d63ddc0f38f3f038602ec1ea8f6104d209cc93e92e91ec63b240558f65260e12cc17492e087bb0eec9b1868b0d322cec18a8ebb07720ef40f18eb087770eec345869907ba3dac60283150ea631bc1d18ebb1d6309a413a82651ef2178475885ff1d4d31be1dd83dd1ed6301418a8753061e09943348fc31ef530161ee8f6b07761a2c34c8b3b07562aec59b826904ea) (ReplayFast.packedGroup 6 0x5049c693071ec6070c02a82e701621cfc422872b052e3c24967cf6d1ffb00d47e1c44900bd3c261c3873b033a09c47844f63a7664e340a081c300aa12c425792e31ef63f84055906520be4b7481781df03d23c841c38f9f1ebe067439d4f5da76240a40ee8f9888834bb480a430ba5da3d3214bc1410386030c060805506163d9c14b8fe903ce07ac0048f4b1ff219c49d380f10bd23ff47f8844b095e143c0a2926d08810a5e18580c301820a5c3c7866d200128260ce8a08852f0c2c14b8ff08f1b18d4235c2a50c9611ba009c2e7070e0044009818708d60a9a14bc141271a4c1c1858fc705ce070c02a80b10e8620d43e880c301761b943c68ffd08960a5c21e83ed07ea4e4a14bc0c3018217a42f682968f1b0c2c13c8fe48e23143c37f8cc28617030c060866d06150ec622580550e210c2e1858141271a4c1c0e1805500124f1c7b18fc3271a00249e3830b02824c1c0e180550dd61b9c967933101620ec43a18f611f020f9c41a8387191632143e886351eb90ec60ef830b00124e349e38fc3259e050498381c300aa02c439f88450f1a0ec437f8fdb202a09ac96a8fbe876305049c6930700124f1c0e1805501621d1441287b51f860ebc39f88450e56076c18592cf26160ec49d5530b82824e3498381c3070e064c14d930aa59f05049c69307038601547cf8fe103be419496780b10e7e21143c693a925ab0ad41834fc3a71a00249e3830b02824c1c0e180c3017601543728fc325aa3dec7cf939503b6077c7af906501e24b3c05887410e86211c41a87610fa2061c2a19053090241241f683f70a1e10ec224903ca5ab01540a0830b00124e349e38fc325aa18ac98c4f5da662030c05d80550dca1bfc32e8f5d03be3e4c2408f9107da0fdc21e84491f1d3d7606180bb00aa1b948278481208a0fb41fb8f5ca6634edc2599330a6334c1c0e186910d363e047b2931903b6077c0588f471fb61d0c07886ff106a1d5c7e9850f0a36052c1cf8cc2a5ab4c1c0e181930e9a0d3496a8f812632076c0ef8f471fb603c499e850f1fa54b560e1838719da1bfc96a8785108e1d0405893b7266312c40ef9044a5ab0ae41524fc3a71a4c1c0e18f63a7623e2c7b5902f1f9a40a40ed93c51e9e02c40788741108e1e143ee87a90c6a150c238801326611ea60e193c501621d0c41a87d125aa0d3481186598a1e4cf2328d38d1f9a050498380c30176015437280330446005415183ed0c6a4d82185c0c3018219b4004830b0ca20f143d4902e8ca3030c060866d00121b9c37581ef07ce0c2c7b1938d278e050498381c300aa1b9432c86511ef63f849ca8ac118fa321416c92db08d2417c96e90528ca305049c6930703860154328465982824e3498381c300aa40bc328d2db0ca219646ac4f6381860304336938d1ec640bc7e68677056a40b41378fac9ec70c1406180c10cda4e340a09371190a3d8c9ca82651f854dc618280c3018219b49c693711916193c7f082b527514dc606180c10cda05049c69395053619dc7ef82791f950c2e37386eb03de030c060866d00120f9c9c681410dca0c2c9b88d5d1a6a321c6aa829b1fc23d947e686ff02fe05f41d58fdb03d24d947a35371a71a0f149ba430ba71a030c060866d00124f1c37386eb03de0f9c0a081c300aa1ba418583c526e23dac03f819d037a0b644e9430ba60e0c2c6ae8c871aaa197c9ca902ea6e3030c1e2902f279e12b42589370a79f05049c693070386015496c52e3a5c641242549052a79b40a40f48f4ea7971cfc05853c9a5ba4092560c3c5070e2b029e3ceb105c63f32186c0b125b21cfc422878d061a3f3415a8faca78b12bc81153c39e424b7482f4f5d9eba40da9e0c62908e14efe3728fcd1faa1bfc2a18e74a77b1bfc1c3862b19d94ee637293b91f154eee31a8ccaa7733e4c1c386350a86332a9dbc4b11f214ed631a8fcca767030c060866ca763077c0f58f8a905f21244178686a75f08ac16e4d3985660a825ffc6e517fe0e7c1d28cd098231b946088d39075631f29cec05507614c6e39787908e7703c4038873b03014b9e24b80989f3b169481347cd81a2019602a80648e771b943b18761106a211c3ab8773028a0806100850b0b3a16421d8c03300b90abe7f082af1f890a5e33890008283030c060938d0f9a0a147ce8140850b01cc03780751e063f5496e8fd882834e340a083b103b2078c0e18055050a3f347c080d10e7602c43a18297106a000c98d473ba71a030c06082eb0cda3f8214bc1d9271a3e040688ee0850b1cec0a083b103c6070c02a828500064da40a182e7261d0a1639d81410762070c05d80550dca0a5c0ca80eb05091cee065873a9f6b01549664eb185ce0b847f4429783c6070c06180c100aa0a5c39d8ee101620b9c1748eb09dc30154973473b82ee064c0ec80c3018203447ca8efd25ba3ed47c94297833205dc0c981c300aa032c39d829725991cee06587cd02820ec40f181c300aa020c39d8739106a211c3ab8741029202c428782e720451f369c68141076207640f281e3038601548148f991fb6034403982e70f9a02c439f8743108a20d43b88757273a0f1480a82711ff11f360f280c301824114258866d20c905061d881d903ca078c0e180c3018202ec02a86e5069a3b848148f99271a03447ed901500e60b9c1358fbf0066088c970805d0e56)))) (q (q (ReplayFast.packedGroup 6 0x370c79087111ded2c3e34d86910a3601fc0cf8dc31e7a1c4479142a582824e3498382a1054a088c7e28fbf0c6a2c3a784d3b302824e349838f630386015498c80b11a7205a40304f018d361a4428d8fe11e8e1c447ed4d39a766050406180bb0dca4e8c2408ffd07ee3db2030c005271a3f640308141271a4c1c7b181c300aa4ecc98c80b10e82211c3c28761052e0e1c0c0800f05420acc780478d890611f2030c141271a4c1c7b181c300aa4ecc98c80b10e82211c3c28761016a02ec0cc80610f1a3c9469c83871e12061c00780ef05423cbc159804b012d34e67c0819b1e551e360308199000a05049c693071ec6070c02a93b3263202c43a088470f0a1d8414b80b5017634e41c38269030e3c3c007878d05420acc04b8f189a7300143a6d38d1fb1018600286e90dce01842ce85b103d234e47ca819b0e9a3c8a69cc0050dce1ba403085b103d216749c68141260e4ecc98c8f63038601540588741108e1e140be829704d23c3c0cc8d391f2a1d360028141271a4c1c7b181c300aa4ecc98c80b10e8620d43ab873f108a1dc49c38207069a1d3482f862b1fb101869c68141260e4ecc98c8f63038601540588741108e1e140be82970e8620d41348f0f02f606643ab86e500c207a42c8850b1f423f0c0a28f409f87066c7948f229f4305049c6930703863ca469ccf471dee3d1496982231a713ca602a81449e1f06747c08f7f04460aec1504061828200141ce81ed00c2066c0ae8f348f1b4e349d993191ec6050498381c3009e011c7848f0e80c34e349d99319073a3d8c0a093070386030c05d86e51f3e3e047cc8f0927723e3c1fb8480800b05049c693071ec6070c02a93b3263202c43a2882510061d0c41a87570e82211c3ee873f108a1dc496a93a3000a3f847ea83f526423e049b8806126c23f6c2a193c080c31cfc422872b052e4e3402a819903360b3c7958fa1008e00cc9738fc31f9d00169d992d5274605049c693071ec6070c02a931901621d044238785070e001415082b30f1900169d98141271a4c1c7b181c300aa4c64058873f108a1cac14b80051e52112c030478d8f1a4ecc96a93a3070e0a5c780cf011e6f112c794c27104ea4062780c141271a4c1c7b181c300aa4ecc98c80b10e82211c3b0873f108a1cac14b80b504d20184001802f006606047bf8f291e013c2602a930a8f1b4ecc96a93a3070e05049c693071ec6070c02a931901621d0c41a87d10e82211c3ee87850ec202d405d81db03be1e3478490371eb2419482783f101e218d40c082a508de066415984830102027478e4f0980aa4e9c37f903d20a63d7c22483f10a1e10ea3c6c1df03b64ecc96a93a3070e05049c693071ec6070c02a931901621d0442387610e261e34016804f00a2012c6e193a70dfe414c7af8fc507ea03c411180149b873d6479b8f1d01e2067c0c0478d83be076c9d992d527460e1c0a0938d260e3d8c0e18055263202c43a088470fba1e143b0878d04420a9c9d6838726b64e9c1fa8f088f1b077c0ed93b325aa4e8c1c3878d02824e349838f630386015498c80b10e82211c3b080bb005603ac0c38dc3274e150c784c6ff20a5370e9d992d527460e1c0e18141271a4c1c7b18055263202c43a088470ec21e3405d802b01d606040cc92e70fba1e149d4904f1e3a0fd49d5478da7664b549d18141271a4c1c7b181c300aa4c640588741108e1f743c287610d321a6c00e83ed0802370c1c3935b27523c240ef878c9e130e1c0a0938d260e070c02a80b10e82211c3ee87851e1207a43c6c78d209d3c261c38141271a4c1c0e1805501621d0442387dd0f0a0e740f68f090f1a3d52784c38702824e3498381c300aa02c43a088470fba1e143b080f1030206649738f091dfa3e4c9d5c635054a02042374f09852e070c02a8f08a7530e1c14b81c300aa41940ef81e91f3e3d7c784873b03324b9a9adc3870dca1a4434d857126b6076c28d93a70dfe3d7c829850f0a8632e29d3c69b0ae21a4428d86e519a2330c2a1850f1ea94e8e9c68141273f064c9aa8f7aa6b70e740e180b501764d6c0cc92e7272606749dc8f9ea7273c54790854326eb18d423852e7816a02ec973535b870e1bac37481850302150c007905305421bfc1598a1b26b606f26e1c69925aa1a6c200801d02824e349838f63038601549d9931901621d1441288030e8620d43ab873f108a1dc405a80bb0dca3f847b28fd526423e049b88497013206649b08fdb0dfe150c73d863d1b854d860a0938d1eca070c02a9360a6e34e347c081411eca070c02a86eb0dd23c0c0de819d26623f6c9b0c1e91e8e4e1c39d839f03fd4cc637286ff0a8629e2990c1c303b6077c7a38fdb0a1e1bfc2a18584a6330b9c9d152d59ec64ecc0a0938d260e070c06180bb00aa1b9423e848b25ba120c96a8fe11f9e0bac985cffd01614b567b193b302824e3498381c300aa0b9c05892d51ffa40f47b68f0f0dfe0e1c017930b2642076c7c7530b8ae21a4434d851b273e3d427fec73f108a1cac02a8ffca5ab05049c693071ec6070c02a82e701621cfc422872b25aa077c7fe9036a5ab05049c693071ec6070c02a82e701621cfc422872b25aa3ff47c752d585ce3d8c0a0938d260e015496a81e91eee40dc9858f1ca5ab0b9c1ce8f6302824e34983805503da4b547a88ef71e7e4c2e01a9320a5ab) (ReplayFast.packedGroup 6 0xb7c24083f7271a0bbc7e98fcf1f8e00d422480d310513bde069846b25ba3fda6e1c17f052e4e940e8807100aa1b9438a938d1fa64c64058874d0b2a3ff47e7471580fa001406480d301961c5406384b51fee0ab478c4d398c9a33c2587c02f010d05fe2a1817f1a72150c6e18fd5052e2c3a6e1c17f017a4ba2232c0d101a611947c9417f852e150c829938d1faa0ba49d281d100e201540bf80b101a2034c7c98ff307aa40941c387598dfe370a0bfc2970a864e347ea81d1000a01543a188350eae1d6481283c1069a05fa3acc745104a1ed481f905305d207441c386ff075e1d6477b8ff3078a3e4c0b0900c9def414c6e1cced0d321a4467882750c9a17ec6734d39a6c64092587d3bd20a51d8e17e8200852f0bf49ab82968e23034c25483b0852f0a5c82b465187a240520bfc35b270e05fa14bc2fd052d11ae06980cb1e0911961ea8ff2852f4d5c10085432099080625e866c82f312e40a0c2f90cd9001606080c30282001406581791df23dcc96e866d274505e600280cb01860304372846503ba077c3288f130e2219b40bc82012052413c8328387277508060bc8711000a032c06186511e2611940ee86e5052e332c668846b0dfe0802235c7110dca0a5c66880c1018619b4232905f08d632e42bd85af198911ae0e18141271a4c1c388846503b607740bc80c1018619b42358763106a1d5c7af80f100aa1ea62858144852f11940ee8651052e05e632881788e231944061800501963c4c81f865108ca077c2a190448ca311940ef81dd03b60014065938d0dca1a4434d851b2766194439d87a9070e332c65c8cd10fa618d437f87590e223d623e9d0650a1e3d7a3d4c69b0d22146c37290291e9e40bc8138f0d0a1e4b741008e308e771a6c348851b0dca3f347a38fdb1fc2143c37f8e368ca34ecc34d846503be1a440ed851b03ba001406580d3271a1c5439d8749070e1c443ac85430ca23fe2388d3c30e221e2e78e92dd20ad1d66829904f0dfe4e9a328d38d000a032c23281df0e2a07743a4838703b61cec07893b30142050498383f50a86419431a865104d23efa3a4d029204e3c342a193c88e7705fc77b92dd1ead1c567ed8f031fb2150c96e8fd488cb001406980d11f0a11949768f8888cb001406880cb1dfa3e5496e8f93271a3e049d98f9f0c6a1b947c58715070e0fc46658f8f08ca125c64f4715800a03440658efd1f2a4b747c9938d1f024ecc7cf863501a63e140508141260e3e2c9dc83871f3207a47a080f10ca209a47bf465180aa00cc111878b054d11ae7af902f01e20e1c0c34007800e017a14bc387204505ee3a480b0800b00140bd829686170e1c167c635002611aa0bfcf590a863d520bdc271201105e69c68fd280c34c643e9400582824e3498381c300aa4ecc7b180051ef63d9469c82e90161001600293b3271a1b940bf817900c2332c0bd81eb1f9a40bc32882018c6a40920bdc6e502fe05e40308ccb19a21c549d9814103da02ac04ec64f199901860bf81790e2a00140e1805500c202740f593b10e763d3a04ec17f0e2a3d8c9d98141271a4c1c0e1805503da02ac04e80b105d21d640788f46813b01840bf87a880c305fc38a8f63276605ec03081eb0eb202720bfc715000a4ecc9c686e50d221a6c0f781dd03be3d747e6902f0ca23d3c28d850f204a18d42a18e3082f305e438a80051ec64ecc0a0938d260e070c02a817f040202c458786e50d221a6c28d81ed059e02aa100c715000a0a5c0a0938d260e070c3a088470ec2060c078830b1e9d05fe0bc8715000a3d8c9d98141271a4c1c0e1805502fe08040588759161f07ac3e9cfcd05d240ba3acd38d0282070c06180bb00aa1b940f680ab05d23d1c7ed850f0a863ca47ea8759090220941f683f70fa610ec2248fce840300140e186e50e7e1d0c42288350ee21d5c3d4857103d64ec49e682011e511ea63a188350eae1cfc42287710e2a0a5c0a081c300aa07b49768f890f5207fc95793868f531c5406180bb0dca3d642a18f5509023ff41fb8f508e2b00147b193b302824e3498381c300aa04fc0f393cd1f9a40bc17480b10e82211c3ee86510e2a4092328c141271a4c1c7b181c300aa00149d9902f1f9a0ba405880c301761b942408ffd07ee40820bcc005276605049c6930700aa1b94348869b02fa05e432881ef03b607740ef8f5d1e9e146c7e6902f0a1e0ba471886350f51194603081eb2766018405581e7271a1b94348869b0a360274167c2e91e8e3f6c2878e310cc238da04ec06103ce0a5c9768f6302824e3498381c300aa02c43a188350eae3d34794850f202901860cc80051ec64ecc14b8141271a4c1c0e180551f9a40bc7c582e9033606740588f2d1e1a1d0416792d3108e3eb415987130f0a1942002cf6327660a5c0a0938d260e070c02a931901621d043a28847104a1d843c28803000a34e403081db03be0a9404e8b0f03023c0400780ef01e20a8479182b304d206d47a282bb1ded2c3e9c683871fb10a9698386e5054a33440c380f124f90a969ca83871e8e3f6c37f850f0b0902760cc8141271a4c1c7b181c300aa4ecc98c80b11a7201840ef81db000a1d0c41a87d10e82211c3c28761052e05f47808f09161e09a46e1809d05660a8415282231e89027606180b501761ba43728097013a007402584810939370e34d86910a36)) (q (ReplayFast.packedGroup 6 0x1b94822859720923c947e9838719963e8631a903e8ca3004c03890651fb619447ca904e9f3b10442304f53a70e3d4a7cac3f526e93e4673d8e610af638c2662c6e519a233142bd8cb89f1f143c0a24f8ba71a1e2c7ed41d1839e074481443d1800a0bc41de83d107aa3e227bfc6e500f64ed44bd4f5d8dca129c0028f5c9ec706749984d39870e18c46654c9d908e1f7223ec07b05da031a0bfc07d08f9004e002817f0026327406480d101a6032c7a787951a720bc41ea80771f2a3cde25b80c6993b3cdc372817f000a32747aec5970b4a410a7a8c0b11f62051279bc17f0dca001464e859700263cdc18580091f393d3e3728f4e800f02c439f8743108a20d439587d1000e10ea7a7d02724a23e2a79bc6e502fe001464e85970b36004c03880551e4a0bbc79693911df24b8c14b82e91e9a02c479b8f009e9b05dc0e2932b25ca3e2a79bc3f50a1601543a188350fa23cdc21d4297a71a0a5a784c2f11e113cb6372925107aa409a676c6e5194b01f4240475999da194c3ac4c9d802605fc25f84b7204e002400280c5002605fc25b9027077a0f448084759a62a3392167cc9f194a197464e401382fe1b9400980d1059e1d62794c4b720850b3e0bf801301a2032c69c807701a61e540648005059e3c7617780c6859f05fc25d82ce9a731b9478c92511df91e5637287951f092b363728a0924a23e041568efc94133c641568fd88f1b3f841568f20859f004c06580d3014605fc02a84b719c641347fb8f1907ea0ab47ec82cf108e1f3c3c68f2d08791e360698ff708963ca2167c7610f0a1f74167401382fe001437586e50f1a0a4c1c380130976165c69c8a091e4a3fc4789830b1e3a01fc15b90490cbe0b645664f2f8c7e0a82504cd3902fe004c25d878d070e12c4185807d0dca05fc25d848107ee00142cb847d02ee1bac374903d25f24f0c82f844924a2131c7cf81bd141134e6372817f000a004c25d85970b36142c03e848107ee0fb423e84830f1a0b9c0e7807100aa02c439f8743108a20d439b87d11a7240cc01a8f251fe23c4c15b80869e4b01f4372848107ee11f41778dc3018e036c92d4d3980aa10ec22485a52069004e0bf80131a7240fc0bf878d002634e41c38469094e3c74791d39125c53c761ce86eb0dca1b9c8218ff124a23e441f38f0f878a321269cc6e5000a129c2cb84a91e01004e3c682e7039e01c402a80b10e82211c3b087850fba004c69c82cf207d34e6009817f1a720c2c8244d39897e4122009c78d05ce01c40e7805501621d0442387dd0f0a1d840bf80050dca004c1678d390b2e3c062d2904c9a731e341738071039e01540588741108e1d843c287dd00260b3c0bf84b720990b3e1c382e7039e01c4167401382fe004c1d79052802705fc00286e50026031417e8d390b2d004e3c682e700e2073c02a80b10e8620d43e88741108e1e143b0817f00263bde00280550dca338c2cd85970a16110c2f486711a73169482f4ce3896e12fc82f47b580fa1b9425d848107ee00142cb847d073a05dc37586e90dce3f4c7e784b108923f847ec92dd040249442638f03037a0bcc7c083e7033a3f1c1e28a1c8f1b05fc3c5d38d0f16001414bc6e5052e165a3c5c4b71fb11d667c8925120851d26285933c8e2b12dc332c5a50b2d0abe39f88450e564e7415743af897e0c2e17e866c82f312a40bc42978b4a3f620bccfd502f241320bfc29702fe0c2c1d78651088240a2328c66500e2073c328466581961e2a328d06505d21b9482284b100fa0154058873f108a1cdc3288ff920ae4b7425a87471e39194600282ef1b86415a1d7c17f061601f49748fda86170a5c0bf90650d321a44827830b01a2034c0658f991ff23c741ea9029055a3f6c31a8387208a0ebc2fd90630bda338a1d7c28b20290ab617682ac861705fc827830b075e40a2220c44100110ebe14b817f00120014178865107790c2e14b817f20ca12b40388055039e0bac0588741108e1d843c287dd271a0c2c7ed417f852e00140bf8715075e199406880cb0e920bec78480088ccb1c5414b817f075e3be4174807d274a074403880550dca02c439f88450e6e19940048fe9204e3c043a44747856e1e32332c2970e2a05fc1d7800505de370c81392ed20210ebe0e88071070e1d641778ef700fa1b943ac80c509020fdc1f682ef05ce0a4c9d280550dd602c478787430e8a1d1c37f8835104a20143e887b5104e0ebc79192dd05b22b3469c86651e4a0c147f84f2580aa199421e830508923fb23acc07d000a1d6406480d30196031c9e184b50dfe3fdc792800500fa032406384b52086034c7fb8f2d8bda3ca613a905a9e4b1a643488ce719e309d42fd475985ce0a4c372807d274a001402a86eb01621d1441287b50eb23c3c37f83af1e464b742ca84b505b211f40638cf1159a13241828fed192211247f84f239fee33c499b827920213c3e9d282e700aa02c439f88450e6e400403e86e52786417c780c2b7096a1e363c68b0e8eb31d647804f099b860f547ca4dc380fa370a69ccd3919d93c0603e800520be370e25a80e7018d1c560bf8297274a074403880050d221a6c6e18ef9271a3f4c7e682fb07820ef40048715069a0d6c1e183d51e8e146c7c080f10a1e4d9499e817d197a19846614ef9815640ba6e1c17f00fa0a5c9d281d100e201543728dc3018a) (q (ReplayFast.packedGroup 6 0x3ac7c74359854a1d32071c0db01c60702157c7e10e550a9625c9390853f004400286e51ed63f340c2c07903090a5e00880050dca3dc47ea8185960a065a009c1d303ae3d641e98f768023001400880c901a6004c0c2846b1fee01dc004818785fe4d420c2c013002203441e840138022034c0688013030a0a5c0c3879512f63fe20c3c297000a004c00880d3019606140c386e50d321a441778dc3053e3be481290230c6a09d481685fb0bda39c214fc0050026004406980cb030a061c1778dc3052e032437283871996242c78e84b7053e11047dc429f80260614372868b0d321a44373826904e209d42f090690bf61b8c6638cc90c02333a14bc01101a60a5c235807725d23f1a14bc0050026004406980cb030a061c06886990d221e34566938d05de3f6c6e1878b0d3609d47ef85fb0bda4efa0c3c6e51fee409c82f8a09070e110466590570c6a413425d82ae830b00140c284b927220044064846b00ee0bf40634185802205e60698ff7013b09c48084011852e004414f80088023004414b80130dd61b94373809d053e4e940bc8187030a0e1c6658cd10cbe419492883e71f3e0a861e28c7c830b004414f93a51df20614814429f80220bf4253866c83a32ffc608409d8022129c04e93a5030e07442588cc483a30014372866520c9061e00893a520be415c0c2c4b11eb905e63c79000813b004404e8fcd1fa612bc0bc87b51fb50276253814080230a5c008800900220bfc00283c10e2a02741709357069a01c41ad830b1eae0a7c79780f1039a196204ec01126b21d32008c715052e004c038805503a24e349e380b10e82211c3b087851c6e0a9400890230d364f1c0e880710dca0e1c665890b030e061404e800f01de066415082b3056e0ad47898fa10e7500461528e3703a201c402a8715052e4e349e380b10e82211c3ee873f108a1cdc00986e50022409c77c8f95204a01f496e84b50e8e3c32008c2a51c6e074403880550e2a0a5c9c693c701621d0c41a87d10e82211c3ee87850ec2004c00286e5070e332c668890b030e0614008800f01de066415082b3056e0ad404e83590e76110432e86510886142c2cd473b9e7a3c847e2804d1a710d663728013070e242c6688071017212dc25a865127261bfc04b8f3d009a3f1204ec6e519a2332c04e905e854b4e347e58fd31dee4e347ec8fcd1c6e074403880550e2a0a5c9e380b10e8a20944018741108e1d840098177000a1bac37286e706b22ffc60883e724a205841524359a71a01c4372834d06b21cec7a3859b01e21d2277bd38d1fb23f3471b8fe103a201c402a8715052e4f1c0588741108e1f7400986e5096e12d43288fd50dfe0fd4236863d1cf538de0e8807100aa1c5414b938d278e02c43a088470f0a1d8417e8e371dee409c25c86710bd217d481183b120593bde17e801300e21b941c3890b030e061400780ef03320a8415982b7056a4d5c79a8f191f7a0c2c02680b9012d38de17e938d1fb212e433885e90bea3f4c1d88fde9c63015402e4d3981ba025a0e8c1cf038a3d3c0e84715852e1c540048715052e4d647fb4715852e3fc414b8fe9039e01c402a8d3920020bac0588741108e1f747fb8013000a1b949c68fc712f61c543284d39852e3fdc25c830a92f73fa42209000852f00141778297094e25ec33693a5198b3d74822497b894e0bbc25484af055e370c79142af8dca415c8268f250b2d0a5e1778005052e073c7a683d51e5a074214bc2ef271a004c0388177000a015437586e90dca0a5c66283d5077a0f041e1834d06b60abc33680ab1c620ba40588743106a1d5c69c80e71b86031c03b897b037a18d44398f93033a3c52718c0051fb23e047a380e701e2031c9b28077033a3c0a157c07100aa3f4c15782e901621d0c41a87571ea534e602a93871ead331614b82ef271a004c002869b0cda34e47d68cc50f1534e68138ef901ce370c7bf80c6998b1b947c5478b8dca3f847e68fd90dfe039c4c180c68d373ca47e982af20464114220c6e5070e1bfc66842afa0920a7e25c9042852f0bbc0098071000a1b9415783c1069a0d6c14f9391015634e4078869b0882166c14b850b05d24cf214fc2af000a0bbc1e0835b069a0f549c6801300e2015414f80ab1a721a6c22084b709763f6482682e919891a6e348869b0ae2146c3c54d39855e001417783c106b64e34009807100aa3d5c7a38dc305d23d54662c0b11f2a32743a0478b80e21b94078850f1c6238dc330933c853f01c437486e50d221b9c34d84bf09723cbc2d8851b1fb23d5c66280f10a1e38c414f933c855f0bbc9c6801300e2001402a86e51a7219b403080b10e821d0c42388350fba1f447d882af0ca2165c792878b1e020fd47ca8ef6855f01c402a938d05de34e433680610162004c00286e5055e3e2e1c38cd112161bfc06380e720bd34e69c6807100aa34e4797806101623e2c81384b720513e2e3a088470fba3cbc9c6801300e23e2c32884b70976338c7ca904c9e5f12fc25c90569a730bbc9c6801300e2001402a8d3900c202c43a088470fba3cbc7d8cfcd204e3be46e18f9520493cbe038805501621d0442387850ec2004c37282af070e332c0c3800f1e5d0abe177938d0026001437282af1fb21bfc6e18e7b0c523f5269cc6e5097a12e482690271a723f627bfcf7f20493eb69c68013000a) (ReplayFast.packedGroup 6 0x9dc13685fb0426065c37582d920023e7c9948ac08617073c37386eb07ce4e3439d93071f8e3f847c084ad01aa0f1413d826d1fbe19dc49c830c852f004404e86e70dd60f9c0bc81cf271a1cec7ec838704f609dc13686eb05aa1a44983869925c617ec109829701ae4c7437586e9054b05ac0dd4297a0be065e0cb86350eb1065e0cb82971f0a033c77e429781aa0334782421380b240220cbc0b10e7e211439b81971f0a3e94782819d00720aec0414197a6524b62008c2fd013a1b9c37583e702f20c2c25f866904ca09dc0084179a71a001476a8213075e0a5a04ec005054a00140bc809d04e600147788005271a3b4c1c386350dd61b9c674875904e209941f28196813b0bbc9a98005013a0a961398eda813b001404e817984e63b8a04ec09d04e605e204ec2a501390d6617c8670802749440094197870e065a156c0051da6494c2208eea85430ad4563429f8c9e321a14bc0051de23b4c7658635070e3c3a142c6e518fa322c827857f0aee31ec2928c7e843b1d140584213800a1b947698ed51d96494c1c382a0832f18d49cc4179800a1bac3748ef124a63bac76584411da60ab40de8f631d85004600881d081c7039c79b40aba63e021a030c313018d004e0028ee68023150c80a4005800a004c03082fb077a0f041e1834d06b6004405583d5265605e425d80e28157065c008c013043a4d3c00980110012001410e807905f64bcc1de86e70dd60f041aa83eb0426031c25f835b00c23d2c0ea8ff880230874009800505f60f041ad834d077a0f0c9c683d501c600440bc84bf01550876009800505f60f041ad938d00c23bbc1d78714832f004c004801305fe08020c3c8250ea10046030801103264d1c31a934882f31b9403c8005032e03ac979819907a601840bc936503aa3e620bccf4103963d62030c01302f201843b1800880c3004c0bc8061000a0bec1e0835b069a0ef41e1938d00fa1b941ea821d25e6065c14280e3033203ac25e869b05d202aa030c013000a03440308f0908d505e6009801103260014372938d05f60ef41e083c3069a0d6c0c3817908ca018403c92f3032e11ac0cc80eb07aa0a9434d86350155061e009800505f60f041aa83bd271a1bac3738297053e01e4979835900120fac1098187269e3fda1acc29f000a004c1e0805b07aa4de214fc0110e2a3d941708f67054a3dca14bc013000a0bec1e08355077a015437586e50dce087403c92f3032e03ac14283eb0426031c253829f016201cc03a8296853f004c00282fb07820d3402a8743106a1d5c0a18013000a0bec1e0835500220f72142c6e500f200140cb80eb25e60664009934b05f60f041ad834d077a0f0c9c6805507aa038c34d80b9094e01cc97a80b11e4e00c4770421d8026001417d83c106aa00447b4406181a60344009801126be3d82009c011000a0154372835900263dac3a9807907a6065c2358025004e03ac10e90250902408c06284a7097a12d425d829f05620184814807303aa1964058421d8022004c3a98f6b06b211ac9b4819300ea4e347e6873b0c6a3be410e8fb503aa0ebc814421d8952408a009c3590022001437283d1271a1cec3b180130dca01f40088005043a3dbc0cb8027090212d4821421d8dca01f40028055043a19440cb846b004e03ac24084a7096a12ec32c82850161196602a8743106a1d5c7ab8f8f20ad1946008800500aa1b947b38f3f260e3dec06984b101621d0c41a87d10ca233b41f683f71eda112421d850b0a1e166c7bb421d802201541e98f67260e3dec06984b101621cfc422872b0ca233b41fb92ce8027004c25d859b0a320872328c011096a3dca1e8c01103260f449c6871507a61964328903f07a24e3438a86e500f200140cb80f706b211ac98c805500ea199497180b08ccb00440c9938d00aa1cfc422872b0cca18d49938f2a8ccb1cfc422872b00aa4c02328c3d106b200440c9938d0e2a0f4c23586590e2a1b94002931925c61a2c3288f010cca165a328c6e500f200140cb80eb07a64c64008819300aa01d432880b10e8620d43ab86650f52166a345c7150dca01e4002819701d60f4c971801103260154345807501621d0c41a87570ca21d1c31a87d302891d1e02a8f8f1fb519463288f5e8d1701547ea8f55209e01cc2878f5087a30f44185421d8022001437281d30392004c10e8f4088d7001406880d3113e11aa1e8c3590022001402a86e5017e031425384b9097e05e400983d1032e009407b82b10e761a2c81f8f3100ea00c4966468b86b2031405f86e5000a0f440cb802505621cec00884bf002612e433485e90bea1a2a39dceb1278e3f1a345d05b1fb241347fb80730e210f460088c0486b30d6400283d1271a0bbc34580e38dd61ba437280e28e2b00449cf43d1818a0d649c6868b07a61b9405f8005032e00941e886990d2233c234dcf4726ca3e02345c011032600147b98f7b1b864d52332c0c5017e00440c980050dca12dc67184bb1ee641340cb8635004a0ac47ec465983a63d7c7aa86518c6a3d1a1e8c69d0d22099c138835e86b30a941ac902681c701e4979819701ee038c063435985e60a940bc866d002212fc00984a7017e0d641738073054a001402a86e501621cfc3a18845106a1cac3ab86511ee63cbc1e9819707a23d5a328c011000a01543728f6f032e03dc9938f3087a3))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc1de4c119016203416587e709f619f436c4c058b8617040154bff89f604240e081ef0b452c3e35486f8960b4bec1e44acd82720d22563c73b1353044c0d349a5935218e44d24ac186460e3a504c22b05550f8e18a83e292f701c4037893983f60692455c39107c9227e3f386d8909b13742a5484985ee4d9a045c56f01160e5406380770379211e2b184808ca31c7432848458096026241ec17f194a0fdc92d48358196034c87a482787ea112c413483383be039479b477580ae143c3ba926d02951cde01b8057019a20cc14292d70e6d20ce0d08082906300d4069844d00bd02ae067803b890e00ec055482d8ad20702415c0350892209e21e82af855e017a412c0430131208e25c866a90431634274846a903f078407e818e903b02e405b866c902b040c0c7405d878a072402e48118bba116c217480f89d2157c2c3846a900f063c978810508d51e7e15a82230f3d2016019805e900715b437c47ff87320d0a3fbc2370d361d6a3fac3f908590f6e1ef83db0df11fb634983e08fc70cac1a147dd83ce031a3dcc0cb0f711f2617881eb01c51d660f587c88547088c151875904711f6e1f7843a8fb303d40ab47d387f210c23e8c02f033a01723e5c4bf0f491f2617f92628f8b0c8c1c447c3869a0eda3dcc02f1c611ede19d87990f7a0f1a3dac2d30df11ece287814a8f531d5c97b47a585fe19ba371c1452736060a331c6e30cc51e7e170931105451e563a086588f1f4b5c2ae478d838a066c018805c8f17037424b809a8f13081471847878ea20f221fcc3fb07f21a923c2ce31040a15723acc7590f0d1dfe3a2859e8ef7033c01c82bf00de4c4a055c06f01551c4603a87108ef3071c970429f85ce0a7a3bbc0751f291dd62558f328edf01bc9c54285838e0a123b6c06f161d018e02a806280bf015402f418180e20602043c06f010d0a8e03982a2830701c40c1443f80b210fa21ec0590879020e037808288df01d4237443b80b210ea221c0590885052e02b814a828b015c0a2414780ae051a0a4c0570291050e02b814288db01d4236408580de0212238c07508e11da641e881c8ecb20f43fa4761907a1e923afc8490ed11d6641a877a8e9f20d43a74757908a4f2a2f0c8450bc11d4e42287da8ea31f143e1474d8f8a1eca3a4c7c50f3d1d1e3e2876e8e8b2044407474390221ffa3a0c8110fed1cfe40887ec8e7720443b647399056208a38ec82b103d1c6641587d88bcf21342f347158f722082389c7b9100d1c3e3dc87ca8b7b20142de46e3900a209a34dc8050efd1a2e41288028d0f20943bb45e3908e178a338c8470f91199642387788cb320cc343465190621a1a2f3c82d0d0d16f640a85bc802b1c7400a45e58e3200522f1c71300291786387801480bb034402a805c8abb03c402b93048ab74d8c45542a980f60aa22acc0e524b111e603e8478813701dc04d45578d5217821a3c6ad068d0d26356834888f701f423d447f80fa11fa158c07b05610aae03d82aa8aab01ec92345098dca155a256c6e50ab11206372855a88d71b942aa409980ee026204bc077012d11a635485e688cb1aa42f144418d5217921f4c6ab0a110d16356834486971ab41a543438d5a0d0a1f0c6a70dc5064603c8190831f01e40c7419580f206521eec6e50ab90f460028eea861b0014762430b800a3b22156c5c10801017699f805c83731c3437c41b783721bdc0db42a7872e0b52152c2e301aa0f14183429f80e6073c1c38181053e0a9a150c5970b3213a42ad429f8f121d920e8c0e509a106be40287b683570fa437883e082f31ee43f140b1908a1d7a008c1ab201a00440d59002802300440bc81af02de02c20d7c1ab200600440bc81ab013a01d40bb869d0d220f4c1af81930dce1bac1f181d108d24e34136873b035e1cec7f28f8903a6015c06a83c525fe4b6a0d7c07507a64c240d741ab82f2004400281ab04ee3b8a14bc06f019e0afc01c8082835709dc0d541af87a63d047a58f45039203541e292db05660ad49658f46835701e400286eb0dce3b6c76a80b105c60f9c97481ae816301d40ec92f30356066498183d3000a1b9476a8ec726863b0c76282e300ae074c01b829701061ce4423874101623b9c25592511dd50a5e00282b3056e4b2c76941af80ea0f4c0028ed526663b1c765805703a60f140d78ec501da0a5c0f28eeb095602c439f8743108a20d43b88757040e050c0a2834d0ae6074214bc00507a63b1c02b80750dca4bcc0cc81ff0eea1ddc41a88250eae1d140a280b10a16129c255859b1dd506be0028ed31daa1bac0d78ec305b20adc318932e850b03b40a1419780f20794071409d800a3b62009d3172039004600280111d9209dc7b44011800a0274008938d0dd605e40cb801304ee09b416a900d050a1b949289010850b0e1c3728fe5202a150c56382b51f51004e0cb838702f200449c6800500260a1414b826b1db10a5e0028ed50dd61b9476782d505410a1600283af24a5004e00286e51de2004c1564197a71a001476982771f9505e6139800504e23b62008c011000a027676d82772005004637386eb013a0f9c9c680111fe63e4c7ea83c5070e322c6428285075e0a7c82940118dd61ba404e938d0e761b9c1f3817900220a5c18592e3032e038413682d5054a4c72109c14d020d065e1c381cf271a4c1c34c869104f6) (ReplayFast.packedGroup 6 0x91c16b4887848e0d2a24fd1c122060adc8ea415b910e127c29c815b02c1226630c9278893f056c24f816182c222a2449c649133d21fe1c8834290f70afc872449f893e21ec295897090f718fc2958892893f127c1ca837d0e1202f405d820f07820f923e8c1c50fa1127e28588b106fa02fc05e80bb00f2127c2c983c1113245948f383ab10f605f443f4899913225e42bd8982913315cc44c499187ea1c6a44cc57f1321127e285870906fa0f741f08899093e3dcc38483e10c5a127e03e807712b2117c22d849e92b302fc059807d00ee3d8244cc5631ee6158c31643dd817e02ec03e80790d2a16641ee488f84360faa441d23d0e05196632c873f09f1216e2b784a08c5b192c4ac415b82b60df4441885b0c59223612785568c5b223c19386b70c59067688f9119033a42da316c07d00f61b6441c8f6d111a226441788a30c5a18bc8dd489980fa01e426c84dd108e226242dc85b1105227641c87990359216e7bb807700f2227442d8395025a06fa44ec869113205f491c88390ff614c4291889d270a224a7bbc56b1ee73db44464f6fa68a0cf27b6c63d11453d9e12582d6933b0e5403b807913393d8e1d592429ce320e43cc937a933b15a410a81bc932f17f42ab49598c7e2562485c4dd09f521a603e80790ac221a2478c79d0e7e4ab2476c4fb10e70cf4437c7490fdd21a6271848090c301dc03d82da82b302ec0ac801f02ae14ac407c9b70c7226fa28bc397101d058632289be82b721cc32289b282b321bc03d85171156056443080bf017a01f403c866d10d223b40ad86290c5645520adc07902c244740ad916882c301e403b90db0342453c0b0916891db23c41d589ba90d302ec00f81570a2e22ac437815910c201f403c817d10d221ee4c183ab11d921a6274851907b9209e254882690c31bdc03b807b10c20e7c434887b10ce216a43dc64510f522c67b9888282b321bc0ac88b1062a21da458c6f700ee01ec16c887790e626cc32288a290e718e431f88a690cf0c5416c47bf8f7e190431d89b28f7f265c31c899c82b321bc28b81590f7e239a407c24705b51efe37b807700f63dcc44182d905b60c0411983c70f7a1e649bd82471161056643786f71156145c09f807700f60c9c35b815910d20d443d187610f561efc91983c706020ae416c885a82b302ec05e83b71156145c00f8157016601f403b887702b2203c10f886702b63d9c03c915c90cf01dc03c88731edd05660ac886690ef1adc193813f1eed21be43b816702c60574455851710de3dec430486f8a2e02ec00f8157121621dc0b3816302ba148c455813f1ef621ba485c16702ba22ac28b813f121639c44308727075621fa738c51702ba059c43b81631ef5242e18f8327064639c445845bd8b7a005243bc01f0176055c7b18517027e23b4193890b0e4f1adc39348739eda44840cf90de90cf145c455887311da1adc193813f017a02ec03b83b712560e7c43383511eda0e2c3d587a290df1adc193886f10d213741cf83510f461eac41792330c5e21da7bfd28910a13dbe7b7914c9ef705f403b8079229643440d091188e4f0d4436c872710853dde0be838b25121eb27b9c63f11e13d8626a84a082b305640ad88ab11da21cc7b0892a9ee3193c8b64f6b8aee151a7b1c07d00f22436274848092170eac4c14905841e0f92471c07700f215a410881bc90cf1adc193839f252d145e28b8867115701dc03c815d02c606da28bc8e3003e02ec0ab813f00fa01e47b58f630a56246c35b890d0a2e1464291815d02c60f74482890b09ba1b6441c883705961e8427d8f7102260d44459839d11553dc618f83211ce222ca486c0bf017a02ec03e80790dce1bbc3858919123e0a84336890d095a242c48a85770c9e4822789c3931e25221e443864512313dae1be8f6a9edf446c0d090d29edb066c0ce90b89ed7059c7b1c8fd11c602ec05e83b71ec223f447180bb017a0edc03b807902b2247c1d2915d21ee067c8914f6180ee3d8c7b08f67a1ee06748bf4f6380f245747b0c39f074a247a162c04b013508c63cc82c5068108be11782310d493d7e3fd8f5d901616827acc12f06953d5e0f1818e9eab1ae43814f538c1e182c6c94f519d42190475a4f4f8c0a18243008d8a9097212c41b4f4d80a21f4a7a5cb0524713d1e157843a9e8b039406c90c09e831c1c37c4181839a03c40c04f3f80f60bdc0634f3d81da03c48564f3782064b222f1c5e30e593cd602b8f509e671b343524f31896217b421e40fd83c203f40ab4f2f86560e641a24f2da5061efa795c56f012a0702794d23d0e013c6626d8f189e4f15ec792c3851e471684790c74510a93c661c284fb0fd22142789c31507d53c3e09583449e1b091c1a14f0982660ddc1a24f058e121be2780c4e90a113bf620184f88cdf12fc3374ef981ba134a77bc6e50df13bc604a82dc886b18842ab442b8856007421a4eef81ba026a775c04b09223b9e1fb842c9dc71a842204ee18aee168276dc4db059613e276cc4e307d13b561d1838c9da709541a44ecf86ee0d2a765c1511d931b3c28d4ec78d9e0d7a762c57b0b413b0e19083a506a13ac619583469ce30e441a24e37884611026e1c7ad250606b269cc6cf02a20d7a678c5710a11338e10a83e499a30b2c2bd8cc99016167a662c5c30055322e2bb8548990f137494e87fc990b)) (q (ReplayFast.packedGroup 6 0x4fae31c8e94a7d3182c3078a3ca7cf329425a84a489af168426b86d4a7cb15ec71653e38f5a4f86358889ea5cf0e4c7824d899b1218ec31c8d8a9b1336643208d88a43b4b9c90e53df83f64f761cf8f4aa7b707ec9ecc3a51e954f5e01280270562031465253ab8182030c9d553d585ee4f4e0f183bc99931fec66453d182ee2b029e7c4dd279b02541cd8bff0db54f2e31d8e6aa79318e473e53c78c763aaa264c4c9018d3d063538f40a78b13ac01553c38c8239da163c2c70db14f0631d8e6ca77f1af41d28702a77b04240bb81bea7770ffc6524bff8ade20e442082cb0e8a2ffa9dcc4d501ca06f2801c5b70d66400a9dbc6391c014ed61d1883b25161f129d8c1ad256a20ea9d6c4bd05f24eae158802919494c169b0930510a14ea631c8e20a74f18147c953a5883a4ba29d1c6110da94e7e20e8898a737194c3029242a7330e945a753958f4e2e2a9c9c6d924a720e43cc82cb24a54e4643784faa717039426a5387a6e61b6a9bcc721251d4dd630b85bf26b54dc631092e8a6d3185c3ae53678dc241ea971c31525c54d8635c86530e014d7e31d8bdea6b34d6470f535b8d8a17ea6a7cd550ca6353a9acc6531c314d5631c8e26a69f193c32e8d92a693193c32e8e1aa68f193c32e8be6a68b3fdc41c4e3b8afe38ea9a1c39d10954cee74885771cf14cde2bf91e6a58b136c9625333a5861402998c63919b93c163538f04a5232b04948937aa65f193470e532b8c72346a994c4370bdd18de2db865d0c6d4c9e1d18cbe9e4b15ec1d181fb1e494c8608992aca63f102c939531d8e7e210441d5319862a0b7298bcce90c82336a5c3cb871b314c563208ce8a627044c0fd906925594b1608992c4a623186c2ab530b8c9e490a973c63b25cd4b4e9698d54a58b1ad496253098c82394a806d00d24714c1e213825708814c163f3883aa6072a640898e24a603194c7aa4cd58c72335297fc63917614be631c8e56a5ef18e469452f584961102979c63916f94bb61d1933aa5d3092c23452e78c723aa2972c24b0aad4b8e12582dca5c3190470f52db83f6068a96ad26d15254b2e9658d54a5a719046a352cf822607ec88f52cb8c763522957c0f702794a760fd8d5aa52f18ec31c8d48a513076410f527d84920b72937c31705b949b631c863b1511498e31c863b1d0d496e31c863b1c2549665f3865d17e9494e95184faa4a32a1c923c6411525487675c86411d4945a68b491c197ba18e45ef51698c8218ec5f6481180a22042824c0d520913ec60378fb08eeb07543ba45158d6a1452043c039010d3ff62258ffc9ea718047a9477789521dda3b7c02f0edd446e0f2911a9e1f0e64787503f806e40fa7f2c56f1fc90f7636383dc9e130e447845165874a4a62142c05705091db6065876c9ecb01c4039938d1ec93d1e3728195004e4bc40618ca503c600422a7c1e50a9d25c61cb89709e5f04ac797400d80e201cc5604007800e00040068f46887f0fbc21f515d856a0a921acc4bd06b10136026813ca2ab182c3028e9a9ba3453c8aa86430c8237428aad14f1d46191c6f0514f8c7218f431d8dd29e9f2bec3228e1e8a2b136c28a4e9f8d7e1ad435d8eb69b2b183430386111d3d35a65c38d970c9a36725c3c6530c9e364251bcb871ad2044c51b4d8d8bfe18343058d949b0f36347a78d868a9f04142a7482581ae20928a6c4e30a11448e2e3802aa24304142a992c8a23712ec2a885969f7b0e5c7de46698452099a333c667018a19a288cc07101e2073438d50f58ade0702824c1a1209143962b583e8a1bf1a3c344851aa143137427c50698596202c2d150638a3614f282fc1c701aa3cd282dc6a91f15409e36d84dd204d414e1e585a30e8a1f0234dc69b0471413e0ea904d8a1e0512824c2bf0105411690e844d244d410e2269030a06b0e8c42545ab8b5640d281fc1a1019a021281ed279206f1a7c1f450358b5a1be2043c2bf010d1d762df92788e27160c389875ca0670a6c919502f8e4a1b6a816c653074a3d52814c6a30d2e146a813c72509f140960fd85a29097212c41d50238d6e4086996928ea0334d140d6500d90721e64947500985961402801c6d50bce20da800c7250da93ff622390a09ff316fc2ab4fc38d5a3f0a7fbc79906813fce01792cc9fe311248f74443801a110a7f6c72524e53fa635887009fcb02542524c6f98de1b6a7f0c3f508d93f7e09e81749fb749740a44fd98f320cea44ec89d0db5178e2f1805e9fab07bc0ba4fd389b64aaa7e7c6c906da25e23dbc3210f6d20ae1f7882a9e534c6c18448099e5220227e6c7050eff1dfc42a4fc7878e3f163a888569e570e6c7954fc3873249227dfc5650df13ef612a8ee306851e5635f879525553ee62cf87f110113ec617280cf0e2d153e2a792c89f5b0ffc35248218ac611d44104fa9839a03c40cd86e2960b2c1436d4fa58c7a30b27d0cde10c962cda6edc63d1bb53e7e31e8da69f3318f45234f958f621d0c2a34f938d661b527c7c6cf0d493e2e385926e9f1305443678f8091db19f433f88ec9f0b15a42d84f2f86ca3cba7c0c4e90a353dee1bf8978913316fc44c4ee78aae49e40288ee69eef0cbc09383489edb0e6c04a82d88827104c210802a9ec30e941e4499fa3ea426422491fe93071b144bcc70907c122c6458815a92e301dc03d825505b522c603b807b062a) (q (ReplayFast.packedGroup 6 0x52f635894bc8bf317e4352482d872a0854416551183d60ef2267c4b5099d543e64281dd03c606f2a86c5c30486155aa1fc18b023a06fa71ad43f1c6a3992a66d4cd1abd542e0ee81b6a9933a7ca6455098b0e3c02567c63d159d541e21b8e5aa3630ad41e3519d883213941f4487ba36221ec8ce54f980fa53e2a81c6e52a0554161d1838aaa0753c47c75501896e1662a7fc2ed0aa93e3e2748f8ea9fb0a842565497816a525aa7dc1bd038201e444a80f72696013c00894f987ee00aa23fc47f0b820fdc2204ced81da051217bc2f70561225601480250dca4b2444a80c319da0042390c721067552c605a94b08a831eac4178541071552f674f94bc9d871af476154cd99e60e7c63a542f87460f22934c56509e2062c9349489090149a62b294cd0a1211ec0c592688997132ca178e02a9df062428446cd8d9a53c435254dba9b653ba5fcc3a317f153de05b80b50779048e091802aa9eb0cb4197802aa9e30cc4a78478b80961e2aa79c4e9299953c6199802aa4831ac492054ef99120eac60e4e358af638d29bbc3a30e0a4ddc1c654ed9eee0d24196802aa9d7104ca74c6cf09da0ccc35254e7996e4dec5da54e5812a216aa71c12b06955386765853c97fb0e8c1d28bfca9bf0e8c1c4400780b2001aa6ecc7907563032a6dc3a507463022a6cc56503121202a6bc1551d9153563b088509e8315a47a040f981f203ec35254d383ba0ef2a68c1bd02d206faa67c56f094553362b2846a9ce339c441d54cb87464c02a64c6b31ca1531e1cd809524cf092c16d483d894220f42399266a98b1ac435a8e58a9871ac435b8c72a98303f40dd54bf8c02182c5f354bd8d72393aa5dc6031d6552e6a3986d4a96f137426d8e32a96b529c1a154b3874a0f1a994c64d26511c0635d94ab0e0152c605c859a899713742708df4898b132c26280c68e5315c439454af8aee4ac2891c5c5224552b620a83e8a9570eec28954a98c8238029f0c38527c22142a53c23f049a00aaa52cb2d0c7e3a9259bc6490c8218ec59b4b398c9218ec59c52b38d6e4acaa51c86f09fd132627084c90a8d2c7658e8e848b07087434585828123024487a54a182ee06ea791cf230e0951461bf9450a88f511c31c863f0c762caa404c8090b41527e2bb857b1c65512620590a09e5b3cb419e44c9a892144a261c4c3099152762b985a0a93702e42cc5241a4821b62a4cc6451611525e06184cea92b13ac2004883873a220c3f2417f897605faa49c24f08c933466689272a92315ec9b0548f87060f82a46c41324f1522e32793be9ef718847bd5489897611ea3e3c40724e517862f087c7081d521e1b58d38a5871adc96190a0a80b49ec36c4aa395465012a42c1bb037e036404d5443803600a42164f338d5216fc7994f6b89ba3daa573cae72885520e1288468a9030c7c9c3547f882e11027a7cf4f0c7218fc57e547d8d7a1c0aa3dc56f003a024421393e6a8f318e46b65477821207bc87a54759cc618e47304e079c1218e470354738d621adc3598c68a8e3170c1208440a8df4e142b98cc8a8db1914555546b8bf6098c336427d87ca09f41f3546983ba06ea5c4c6111711519e5f6861117152e165c2861117a9519603c8077037d518e09683e8a7cf4f9c2515461896a32929f5d3eb1d212cfe1fb847a96772cec31f8b3ea8bf09ac1f0544b8cfa152aa03c42315db2bb431e863f0c722bba58bcb171cee18fc58c4b178c722c5a968d44b0c7e4b42578caf1280d517631f86391579516e3228abaa8b315ec3bf8fe8a8af07bc0d552a789b21a149534fc79f8e1c0aa2ac57f1fd12b9e31f863d15cd2cfe31c8b3ea8a7107c44c52a7a54e0fa2a28c61d1305513e3698a9328023ae259dcebb0c8a2cea56bcd550c8a2b5aa26c64515253e861fb847e95db3e84321864515d9512e75c8645167151263b287fc962f191458b5447a88e19043228b28a88f3a8c3248b36a88b4ad41a054439b8e192c59053e58aee4f92a20c3a5070950fe2bf85771c7d50f61908f6ea87704249a254398afe38e2a1bc5c30482155a6efc6b10d66377aa1ac6cb0d4930a631e8c28a86707ec7b05431a4f620ea3dbc3a50f6d504e1809412a85f136c71a542d881613e2a15c051086150a632e86b90e014ace190882f2565509e31e8db8a6f307ec9bc468d8d121a342fd487390e61402a12c57b0e01508e19086c10bcd50862db865d265133162348557084e3312a0fd41f2842192470854218c7e507e57b863b15f550763a2941b8af6167aa0cc2330aad4e4626d9391251d5056a0a94178c76505aa0ad415150d4dce9b99238a82f19244e854158c7e273258ec63f1639503ea078aab0c922f72a09c1ef079550461b883e0a81f18ec31f8aa8a81b08d455a4fad86420cea1fec3fd1f592bc631e863f15e12a8e31f863d1545502e25e80c6a81304249c954079672192c6f154059556192c5ce540182264e4a40dc0490131206640c881b0e921cfca00833ea8070c0416a539391da4e4a9bcc3a526f137166e28e850c8e371aa00c68509fd371631e863b1b894ffe06e8098a7fb1a4c93c53fb896a11ea951d2a309fd4e669cc8bf08f0f1e1c42b53f984960b529b9c32126e54fde31c8878a7eb26c43208994a7e718ec4cd53f1896a135298cc39326314d169a286d8a7df4d1c92153ed8cea0f1a95ad2b50db5) (ReplayFast.packedGroup 6 0x178a150d5c1053b0a742fe8867000a016c05f80bd017601f403c941106e225a413286ef0de21c1c33695bd054212b41ee842d074e24444d789a707463dc2216c07912fa24644e1898b0aee0e8c8b543a78bfe181c1d389bb1346092c31f88ae874f01f403b806d00f601e4329915922da45c486d917305ce0e9c25480cb2b190f7603c8945127a24cc498892b0ca615dc8bb429d8bfa219c02d8383053a0f74132893d0a7624cc303892087bb251447e80bd01760ef405f815911ce178c1d586c707ba166c493933712550a7605e80bb0bfa219c1c183bd00b602fc14e842d11660e8c43581590bc61b1c1ee859b11864cdc463486b84ca236429d88cd0c0e22ea216c5fd10ce0e0c02d80bf0166008c00b88f90d92504429c85e30dde14ec29a81631156057426a8959085a26444a4886b259e251a47cc0bd0bfa219c1c1802102b2178c36282668bc702ec0598077003e005c03c83e10a7214d437786f129a2087c7ef429d870617f443380bd01760ef414e8265138614ec4d7860712a10a7648f805500fa01dc036807b02b223e41cf91e323c244fc8db90f7089612a41fa81cd01e2032c01785e3053a20a24d6c3231e5926462fe844b2089219e7e7886692d302f405d83bc929f12a44c843ff87fe3d9a46dc959083a54921ffd5c52b8602fc05e807b0bfa0ffc7e78315136e26b448d866b137e22a414d864d04e6421a1ffc7bf2b8657142fe9267135a26dc05f80bd016601dc00f801700f601e4335831d137e25c4972824b0c0e193446d891b05b611a44a786f70736107420f83ff10fa04f44b4897f022605f488e5267817a02cc03b807b28221bc4933831cab8b0994ae1c7bf0bfa3d9cae085bf2b864b940ad55c38b7e4b9405e80b306393d9e3df8f6710ed570605e95bf8042099a7b3c07700f63d9a1dbc0bd0176056c1db45d5a162175485d43dd80fa01e434a83dd0abe1202adec0bd016601dc03d829105b60c72433c07700f6056c1c9886687c70e4c1f148a7914e26cc14d89188c4b1894a085581848e033a81bc56b084640dc71b447d85b611f416e4847804e13bc423958108d556ee0968f2aa75f0e6c04a818b031200acadd93af1ed956ee188831908ea11ac07184a0ab730b6cadbc0db01310c962e182431c6d042e192810b067956d61d1954f285d4e2613d81748edb4e243b655b38d521a9ca5fc2650c4d3f66a5f8bdb0c0a2f7a40bc8171fb21a0c2ec55b18aa2497aad7c0d31fe94cb635b932d1f59562624780dd2b1156b66f786411be556ae71386411c2d56a63208e1aab4f18e46f84d679ace044c51a55a5892210caad1c497108956864e986411399567e2da9422ab3b190471c559b8c82190c6d755998de61a3c05f95230b25565e191829b071d56561bf83e2a8070e7c91983c70526500a401c6ab0736200aac9c10911395646069939ca8231b24a0853298c0e4ca2ac7c56f0ad215946db558d805e20a2a9dc2e104391dee1e282e30ef54c6e98d939ca9571aac372953a9fd315dc7f440d78d7652ac3824083834200dc06680830c9640fa021c04301ad4a1e93984db250d320e1d583270711067e641819f2b19354e2b683e88fc70d8c3f14c838342563260bcd5319060eac60b4fc585f20ac27b0cfc51ec14c9e69493271cb1563686e819b21a1067e0cf914a8f271a1c3c9558b872a06f20c8c53f03211fb62ee87eca6374c6c1835589896a1342185cf470615561e1fa84a908792b6e322864115b504060808156ab0b12d459f5583864e0e2aac0c1e5031d55fe0398071219d55f60148027066a0fe2abdc5bf0c2e155aabcc4b30b3d4c462df931086a7015c1a9557782660d2a3f6c05104b50dee1bd824f2aea0d0c37887ed0aad55d6350855687f70de41fd5573a9ea00ac08f8344aae315c4235531d89b64c7427d43fb849e50dc9278557068e0fec027811f00550ffe34f850909020ffca44556f8ca618147b146518ca217ba429c71d10a50d861c88360aadb2a0431c8a7eaad70e441278360aad319244e55567a8a218847e7923086c30d843f15565864e24e41cf876726720e2aab1c05129f13be62478ef89fdb3fb49504f7f8d7a3dfc94c4c0783b201e40728c06aac307640c7482980aa20a21ecc4a907ea10ea077c0ef038a060a1e7c3d9079e1be23d9c1d50f65553eaa787bca29b15848a6555f85961f5aaaec8f10359556e069805eaab31eac3de942eaaaf3f14a174fb989b63ee42885555873e5522aa9c8412aa31d142d1554f8f565522aa6c17d2709552e089928eaa930c8c1c5554789b61442aa2c17726b948962249224aa871eac1c4554182261402a9fc233288954f619185e6aa77158437c54e3a06e1102117c22f05614b8e1c992e2a09300dc82454cf812a533a067c39929c5021e0678086aa13157ca8445df80ae177aa9cc1c719d90c6618c8311018d54de1258ff89e1b0e5c7865535a4f250dc2095533822606b2a98c3970df154be0729350a50b4a140d6552d985654ae3218c6a9e5b3cb4a17488d8b7e22326f3cde71d72190c6f14de78c7218f46f3552985ba0b6c18882b0aa4f15dc94c552580ee01f4251552380f201f4240552184d60d7aa8fc3a30e41547634a8697020d035e06b809aaa37170420c9278aa3311a42ab85c10859545e0db80fd02e95456350869306bd544e1af82610779)))) (q (q (ReplayFast.packedGroup 6 0x51485690bd0a7e15443bb90be81c3001c17a90b300e60b7c17790b503b22484855805705f642e40e9817b02f20bf486380c5039a430c0a290ad217a09dc28585a701c2497c85f853f0eed09de00382ef216a076449090ab05f642e40e982f5216601cc16440e1897656c2003c1cd218609dc0a290ad217a2484855805705be009c00f80c1218220cc25b90af018e071c070906b000e142c2d285930a7e154485f807507ea4e3c3ab8fb5193a1cac01a803308da17dc85d90b1090620448624007839a430c0a290ad217a248485582df01d63cd40038075089242fc85d85510b2909de00f80c10192031c25b90c0839b07340ec89b2839b05148568277039a0d3442490b300e61dd2164c2df0761073613b82fb124242ac0ea90bd0a1e0b7c07581cd267a01cc9c690b2839b42f40ec847b039a42d422190c684ef42f400f80c104ee0b2406481d9218242d40ed82ef218e0734221c5ed04ea4312164d0b9217a03ac49090ab04ee1ecc92e81d50a1e015c16f933d129a42cc17a894884ef248485581d5217a143c16f834d0eb242d485b81d904ee09ac4ae906b216200cc02f87350bf220a416485e90885257613c8277218a112c8354949804a01cc15890b28eeb248485582df03aa42f428783b181d63cd20e6d0bd124242ac075801f0182032406390c1096e12d48618775217d051685e8921215603ac00f8025018205140e680c903b2430485a82ef1e3a076c0718267096a431c861834d04ea42fc86285ed0ee907360bb81451292248485581cd00e242f416f895d218e42dc13c8277218a41ac2f683b092bb01c449090ab039a0b7c02b8177028a252410e926b01d6009417e8267069a050a4a4d0bd1242007c01280c1094e12c425790c721860bf413380c70666041c27884ed296105160bb8921028a24ac4a44145a18205dc4ae82fb134e248485581cd217a03ac00f80c10bea12e486280c70bee038439592d70289269e49081d908f642d413a894892bb26bc0bb8921003e03042fe894905fa257425380c721823d1407380e1134e42ba4aec92102ee17f44a482fd08f617a449090ab039a01c485e82df216e09dc1d8906a929354740ad85fb0d3e041a2fcc2df246242cc039882888f7007c06080c908f6031a0a2c0c1209e0514861850b0b32169c2d2875901d117de86080e120d6112c03242df85be431c17289b285bf0b7c23dc4b921810b7e16f801f004a030406382b1216619ac23d895c83cf17dc2fc41db85e64d42060c0c11365076606a80d3129242ba060c0c1216e09dc135906b2162270c399871f03ce42e40ec90ab03b642bc8ae82a521660acc2aa41d9a16e09dc0f389bb218626fc96b89ab215e076479e904f2179079e4df92d7217a070c0f381e303d642ac79e904d218526fe39589bf1387270c862827504de42d4ac890b0938726cc0698065089642f24ddc1eb03be26ea4dfc94520d526ee4d590ae93671d6485a49af925643124d5c7590182269e85a897da0d642e41e282e301a224cc858931b05660ad42aa90b28eb309c485b45d592fa42d2050c44b015e028416f815907ea17542f4923104ce19a4859802521620b8401990b500be1cac3f0843b0a16268c855850f12fa1d6486149a383ce055a2eac0a1104e00cc4ae447b88f641ac07090c088f7088c11990bd0bea43142f480c9017200cc225805f104e1cb485f897d0cca42d415a82390baa0fdc860848b08f5262e2ce820692fb039c860495da16e09ac85849558332063a4a8c1c905c61d5a4a6c07305ce1c5a4a5c163215525260b7906a86130ad4184494786aa42da4a2c173216d250685d893d89165612499c26b216d24ae13c90b69243059c85b491f9b865522044c39b011207020cec19f0339246660b8ce7073e31a248acc631a9a0e7c6704911922230541d58c8092230e941d18c0091fb305c1d283a3180523e6334829091eb536ca6648e781a207fa466cd1d145e044c5bf48c3a9e23b1a45dc56529dd22ce0cf911e915f03543cf477d87de3cc20c3c1870ef9224e02586a90d56224a455c04f0279224e1fb95a4911b165c14a80c690ef0e945fc486b987632dc1cf8d1e90cf330c623839f1a551efe27085108cdb14e429585908bc7006c01484308b3707ec95e45178272145a0acc7bf10ee05642fe859b04964c44234841d0bc618f44ae860512a9178e0ac89b30c0a269a2cdc1590bfa166c4a686052a6e252a2cdc1590bfa182430895371355145e1cc856d28c9119e0959464885b0d9475843ff849e4c421eed239251648ca040c29b01010ede03b807b0a2d020603e807700f601e404090eb219e119c0be8914874f15ac2119524854308cc988429d9ec2459214cc07d00ee128214ac6e5017e02ec03e807929f9058603b807b0de20b6a0acc29d02b205842fe8867052905860b0829d02b20d8c1958f0d128222a4ab5889282c30a740ac83c3052a0d8c1958f0d02c10a5619583630bfa1b24a08896906be1bc40ae92a882b302f4adf829d0bfa05641bd87be82b71a5c35085fa82b317f41ff829d054201dc03d851702b223d448d8055017a02cc03e807700f601e40ad88a9076e25041cf89bf063a0c148ad91b323b243cc8ed913d05320a5425483f5019600bc88c42a186c60cac786888d112622a214ec3ff101e0e0c14e85fd10ce056402d82a10d8a) (ReplayFast.packedGroup 6 0x188c5664f7fa2d22fb43228aab039a2f945f8870717de1c2c5bd8f7f27353fce362861728be55ea7efc6071fbd3fb63298fdfa8a22f927dfcef31e5b45a43548bed0c8a2aac7968f8a9f432fb47b8d4670a0e182c5ee939f039a2a8a7b3c6a924893cc6798852517753cc67b385391e622fba7b3cf5f173a2fb429c8bef28ce141c7b0c60b1e6b4e7c5ee4f319ee23cc45bd9399169e2fb45f88f672486210c33a875129653cc65f886bb1e622fb429b853917162fbc9d18837247a0df45f886bb1ec215341ce87050afe2f243728f349ee33d7c5ce8f3111a63dc45bd821b06d616c47d0854d1ec13e861da83b309893dc65f886bb0a722fbc7b38837247a210c3a88f711eff0e8c5b14f7197e21c0c9f68bec9ecf2fc435d8bed0a6e4e8c5c54f619de63cd27afc64317d93d5e29c8bee9ea719045ee4f4597ca19148b481cd15553cf61cf958303363d2a79acbed0c8a45a482d8aaa9e632fb4796c5671e3b190c5ce4ef584821192779c9ed0dca064c5b1817d17913bbe1c9831527f13b8e30b8fce8347044c0d14ed39cfe05f454d4ecf9d9e3acc32e8eb89d9f193c3298eae9c5f3adc75f864d1d79370e2b18477082e128a6cac06f00aa032c7f94d8d897213526c3c5b70cba17c2518cd1f022628c22e3c5c7056134ae03993409a3b16fca1a4cff8dca3efa673c6532602214c2f84ce386460cfa66ac6211f9d330e17d82669903085c6074c75864e20ba634c5231c4131467bf884f10ae1e643d58751035a50bc7d49504987718acaa14c1797762dec5b18c1587460e12607c31b07d5300e22f84cc97f31aa49839502959b107423449c3a57226fe42787ab0ff64b024ddc18f032a079423549b380fe0adc43d49af804a00a4a218cc5086126ae1b58904934f0e7c1d58cfe855f1124157498b837a011c0dd42af855e0f624a7c075129d25f605980bb043d03ee07d93c492bb49e42e093e692ab191c31e8ea6929b301412a84409297011c9ff444384aa1bdc22189499dc60d224a3cbfd181d2516a6d8c74901315dc40449418aee3d7c2a349339c6a3a62003c0071b2a24cc30786091d3924ce6ca89331d5124f6035861f052124ce2e58d95297524ae1bc80ce88cb30142324921aa6a50dc6028413290520ae7d69293277d20461cb94f506911f0e21290e48f670e44767436586560d9409783468f3f0cac1b28d388f23190472e478f873606ea3bdc5c50bf51dde35886b31cea1adc1328c508eeb0e5c7694771872e091c3f147598c72190c6de475780fa0bf4a0547119b7e191c73545f98ae639622fbce2f0af6397a2eace63293e39fa2ccce8b0aee3ad22cac6411c91154634a86a306bd1536385839519c5141e5f2860517d911ee073925688db044c95d850088871064214850729d90f9e3569530879f4d8c1de43b187322b32184ccd519a50bd606a92d885bf15b4a3142c98c82314a162c4031fd909de1198e3684a753040ba422d83d616620edc25302760d220ecc0dd012d0736125931081c312447d040c981aa09da060c1a10ef502be1ca83e68143078ca85402d891e3bbc00e93fa800f361c7a98d8d1b3d000e24882c48003000400190b905c626ca001c75900060d344a2906b039a000405781d9019242d407482e505c2431c85990bd135e48c405085e9217e20ac4a04003924242ac4a2906b039a00040ec80c9000e03043ac90b505c20b8c85990b9217a26bc116844b00ca000c395878f2159000e7ab82a9259215940444001800242f40ec8945096212bc8608f45218e038486140018592076c0008759216a248485581d9019225148358055259a00b400180350066177c85d90b1069a0ec2000c9212156076406480b7128a41ac00380c11dea3bcc039807500e20294000800b216642fc8568e31045a3d5c39582a925924b5c2a6814301120f3c3e142c983b2248485581c705bd076e4d981db124242ac85c81d3128a41ac02a81d901920b243ab872b05ea42ec184802d006642c41d8c22903b202dc4a2906b000e099c2f494f9217e09bc85e871121890c2649090ab2172074c4a2906b00aa076406482c925990bd64a2906b006a076406489451c6241aa164c1d921720b2416fcf45215d0b264a2906b00e242b400080070182255402e41db83b642e2102c143040a4e720edc1d90baa076c03890ad00160d3449090ab03b22514835800701823d1485783c512aa4d920edc34d124242ac0e981d90192251483580550eae1c5c3b8925d124242ac0e981d9128a41ac00380c121823d1407390af216a15741e290ad12aa239a0ecd0c103b60bd485982fd218e26cc0ec894520d624ac8628677126642c43cf82c90c6a1e4485f872f127a20c485d41db8182430498690bf217a430406081db218612dc0638159135d076e86089af1366251483580c102b2031c25c90c70bda0b940ed871085930b84184427785ca1c5a0edc1cb03aa252c85741cd82e242da0bdc44b1e61051607381da81c30384060814505e6038a070c07d01c1051685790b5028a0bf44be414581820bf44a383c081c342fc25490bc800f009c85e8145215a001c25384af0952430c85f85511949001e0e690c3000e0bd485982fd218e01cc16f82ef216a076449090ab00ae0bec85c81d302f605e413b87570ee2031407580c101c242bc1e28f3503a6142c4c5859284ef)) (q (ReplayFast.packedGroup 6 0x27d44318a149423284419086bd26f23dbc50c4a1197f64e4c6044865996e32d450693db1955218e1908113143621945088a1910c60e94393924125624f640ea95390cbe19840fe930e9f1f3e3c6594f93942a003a7c7ca1702262d92628c39f064e31448b24f718c72316250aca15022632c27b0d2a5253132b6656954b14253d7e9e38eba9e8b318431d8c6a9e7f190431c8cdb1a8e4df47534f3584ea4e3416b4f31861e0c5c4464e818a463a02796ce95253a2a62740c52b1d013c7611992ec9df30b841514ef3833650ba740ce811de6190c31e839b1def513c70f4ef38c8618f475c486f880611b219fc86f067d3a0631e8397001d361e1d192b09afb289c0898d149ae7168c3cd954099e32a245ef8e1328023aa2676c519103e3c0248ace1728022a2a488c9111229337e543800f1d4a50047084c4782ee33c260bc3a32a912d865b08cad1426500466f4bf1a7d22a224ddc9bb0901040e081819497df0eac1c24bed87564a625f2d3c11cf12f7635b86b1188d2f4e31c8d7897774f2c73b4baf9c6a3a025cec121026200aa1ebc1d707ad2e2e35c8d8696f7071c0a44b638d765092423c477108d2d3e1c9959491cf071c4734aab81a60192340c0250d0127b62548fe091a7039c6c6477b8d961dea0edc39703b523462b594ac919f0de4ac047d78e1225a23bec0bb2b311d3e25a8ef8828312f40a045858da61612391c06f2afd07860f092de86f718841bd471381ba568a345c3932a511a0600c92688cf71baca7d465781a6209a32ac6e51f1d161635894c88a0f35cc6c0857b1af9137e3898cec885f012c1fb8491085d0f5e17593a0879b078c79f4329879a0f5c37c431985f22822188c4470ef9003e0078bec843b50bc97d92a0801f3d1418c8b7b06222f4c5ee81ef043a07d419481fd001d0ca618c8b7b0fae2fbc4698f93107e1c8c18186570cf508761888bd306322dec3eb8bef0a0e2ebc4698bdd0c862e740fd89ed1f2621043a2883f0e3a1acc32a86450b3e2aac257839b012a17bc3408bfe81df136c5ff400f919e234410e868b0e2e1d3c3eb8bef11a60c445e9831916f6141c5d78f9310821d1441f871910720b2c0078b8b0a7a168c0fd80ef0a0213e422a803109be045a077c8d30fae2fbc1888bd306322dec2838baf1f262e2c3228aab10821d142d181fb13da0e6c41c86b30f4e15c42858837247a0b2c2038b9d1e5602540848bff121613647658585205a2d3a007c8cf11a24e3c97e87170e9e1f5c5f788d306222f4c18c8b7b0a0e2ebc7c9883905961eac2948bbb215a4ab49398573007e2f740fd80ef022e19145b1800f065234ac1c74bdd86222f4c3eb8bef11a6554c7c94bc983f6414a469c7d71f422fba283c7d717de234c28394670c16514c5ee48d391a6148c5dd48d39e3a1f5c5f786b50daa21043a288d313da1f5c5f786d510821d141888bd30c8a168c55581ef2b75234e1888bd3063240945bd47d797da19148b48aab0fae2fc45f6831117a607345f286670c0e194c35c852b177615ec60b8621245922ee2bd8fcc8bc315eca208f21253d0c661888bd306322eec5f8857b0bc22fbc7af8b9d117650c22f0c31917762fc41888bd30af63cb45f643af8b6a16ec2f04319a1560ebc5f7831911773cd428346fb90721eacac1431997da51b41d78bef1ee21bec4f68bed072a42ac5f8883b10720b2c3fd88410e8a3bcc5e484e9117653cc23b856f0a1220844698095063249f49d74ef38d6215bc1888bd30aee16843d381ef1716421c79847d79f7e2e2a1d7c5271fbe1c2435386fb13da42ac2b783950a162fb41888bd3171614845d787d7080642bc5ee86f926d21b945f2866717e22f2435c86530aee0ebc83247d78e121a9c2b783951de61f5c22a80051e093bce16590a11dee2f2237dcbf117da3d843298be50d963d7c5ce90b5179213a42b190b31fda42c47808bef0df61bfc0bb8f350daa20e43d581991de645a435485bf0d4a0c7c1c58b62a1672fb47b0865317ca15c485950b586222f4c2bb90b0a1673dc460b8bef0d7a2d3c7719168a1632fb41888bd31fda2fbc35887a70a522e2a7f6cbed1fda3d865f6852b17de3c743588f7106222f4c5f68f61106e48f47f4870317922d8c1d58f89169d3f7e5f68fdf0a4e2e2a857c40b0a422eba115c22b1f8942b65dd86b5062250145e94fbf97da45a432286430c462aac9d28b9c9ee315c45f886b1182d3cd65f6860b1e6a519a7b0d3a3274e1b545c58f6117c9305e18883af17a6305c5f7927b2475305e60b853b1715305e5f68311075e2f4c5f887a717de3cb460b8f57a83a215260bc50b17e20c4460b8bd29e5b0c445e983811ee22154a488be51306185c7a949ab872a26aa14ec1fb05390ebe5dd8bf106222f4c5f68f2d17ba3d5c5f783af0bfa4c145f2861927290ebe7ab8bef17da2fc41d78be50a0e4c121d7c6cb0b7e0ebc2fd4f5797da2fc47ab8be526c221547b8c7450622167c5e94f578b7e185c1d7935a9e63147c5d74f2d8c822fb2188c3111ead24863118920907b0984132866a86232fc45f68f711e6215c4425839d16c60e8c5bd870b1f7e08540578395042a15a47988bed0c8a190c7968aab173a1b941888095107a065c0de50ab9ebe2e72843c4dd1216151c835c1092941413e2df8e36a09b10747bfc62325d13cc67bf8f30a08b) (q (ReplayFast.packedGroup 6 0x18443048a8f039a2fc24edc71b0a460d4c022839b13b6293c52e89f98aee361a4edc71b008a148c1a981fb043a38141a9871b03f60874022839b0a460e5c0be89db171e18440fd821d1c4d276e0fd83230db64e1c41c884304661d7c3d5875112720e3c1e5807f13f11c6e29183530a4a01141cd871b13b637e40be8a5093b71494291839b1ace01141a98323022629bc26e89db0db620e416590a1270e100c11985d714f6110453f85bf200629f24edc60f0c1229ec0e68a7c8e3714941cd83530ec21c6c0898a828e370d4c29285230ec238321d7d54f07910d4e291839707363e3c1cb839b0c723e4a113c71b09ea0e4c1cb839b044e0d4c29289db02260ebc5af49db89ea01141cd86d3072e283c4ed92c309ba4dcc20185d7256608cc5b088b58b66110238dc39b044e1c6c2918a0c8e370e4c1cb839b044e0d4c292852319560ebe0fd93d914310d4e5038b570226148c63c42278d6e01141cb8393064e30345138c1d044e111432086d90c72190c41c883705961e846198353021a044c0888b73116a2ddc5b684dd21424e7c63a83f3075e2de2113c393072e14946068c1d144e011419386b70db218e441c883710821eac16587a10e8a0d4c619810d022604445ba8b73116a2dac0be84dd21421e9cac1838f18ea0fcc2ba85790b460ea411381f90e3530ce1cd8393145530765138393181a148c5184a27808a0e4c1cd8c0d0d6e0e5c60e8c331446277426e937325661b6411985cf0b6620e451382cb1dfa1102619c11316f930761c98c0d0a46346a606c3270d6e0e7c91c88370f420d3a604cba90aee2e9a5c7cd71147e2e3c4fb8d8085af01dc16b42ff85fe0ef25fcc63915292f661e492fb10752f4632186411bad27e614989f8974318e431e8b9e96b318e40074b538c7a32825a1c027003a04f252dc6a10d3e292e0a98106949328641a04a318c7234624fbc17d022627da50fc52719ed286e0be84dd1f2a560a4e1c17d1385282e05e8a0a93eb2d0c4fa811317f528665b48a1b022632da508c6410c720a8a11ec23d049200aa103c0d5060e1e4c1034a0b85f6230a502d39318f1280e5ab935d168927ee083912293f30c0416b49bb873e560a486cd05080e33e2432c1fb285d218e3208b9e8f6b369431c8da6886b1a84199948c808b14a40224331952e5004711429d881611b2022c0450dee0e6c67688630b1e16342c3829d0d9e13a4a91839306de544c7988dd107361bdc42394f1271a024c12482d6808b0a741b7852310c610d437b839b19da163c2b8829d0d9e3a042749523072e0e4ca8986a1102a0cc4199890d0f6a100c1fb88ab2ac653e45fc8557008a17f40ba81ef137621946518a4908da36a2432c86513f2324ca008a0a90cb219468049f9843a251652594011b551ed635088630b0e15c41cd829d1d0213a437b9523072e0e4c37a86eb0de2110411987b504ae53c493c8dc30bfa25144ddcb6d16b22e8c81a8ba0928b0c7ca408deb1b96328c5248d0f03f6547a21ac6f70736148c2748435004e170442389bb0c423b9a21ac39b10c61bdc676858f053a1b3c2749523072610d4a7883712a2510d637b839b19da218c2c7829d0d9e13a41c9801904ae26ec21a86a12a265224370842708d12196a008a1e90c70a74367839b0dee3c0440f8f808ec34f8c60b472797a227a40fd8b768df7190431c8cde89bf18ec98a429d8a460e6c1cb839310c6219414e84df073e0e8c502886b02264e4c4a28527184a11b4201840b26e2244226fc525143221941c983970736148c43184df0df61c9c6198a110a56382a393c39b0a46219450c84df0df60e4c1cb886303f627e42958a1114b51bee70681fb14b9137e50c829d10ca0e4c1cb839b0a46218c29f850b09be14ac37d811303f64e4c74c46fb86462a7450293930e4e48e47d486fa89bf286414e886507260e5c1cd852310c613a429f850b0dee137c0fd87612a9205dc284857118a214ac9588a028ec30e4c1cb839b0a46218c14e832310ca1eb43f387610a564a8450147618f5a1d8493b44df864614fc28589fb18a215c40e58f0102ee55543d6874d25061d8442b833d1d864efc25984de93f727ec08993930a56316a50cc393072e0e6c2918863053a0c8c43284e90a7e142c37b83c90f7a1f043cc87ab0e8a0cf4aa481772a1214242b885a11432044c5418c5113f528667068c5118650a764328393072e0e6c2918863053a2d544ec8525169a07ec295821d16a528562749289043e163c284429d90ca0e4c1cb839b0a46218c1cf829d1e9628444f981fb0a4a2f6214ec397053a14ac5fb429d90ca0e4c1cb839b0a46218c19386f70a5614945eb89f103f60a742b88f0102ee5564a82486587260e5c4328a150a562dfa50ac397072621945a28b810736148c4318a118d7a0eac37b92b10db215c441c8f010f5655124fbd285034521961c983970736148c43183230a5621946af8c1d119a536c4fb85711ec127de1c9852307360e5c4668c1d06461bdc7808177258e560a432c393072e0e6c29188630dee13a443289f728023032432c6b70db2406441c883714621eac91e83ab26ba311c94c486390c631e45ab8a07022614ac9c98c8890c714944318b6913b62d7c5a183a503f63d2c2958b6690c7142c29588651422044c4314a11a726335c5088cf290cb21945fd4863941a) (ReplayFast.packedGroup 6 0xe6c1cb83930566068c2958c8902fa28ba0d1c52b09ba13d46448a2f127e23340d3890b2a922b043f287ef05ce1fe43a387490a8e21340d18ce30aea15e431881f9044634aa0fec52b0a4a01141cb839b00760e4c0fe89f116fe2f5c0fd8f5d16ce27c45e6817d0ff64a6c2918bb283fb0e5c292803b008a2f345eb857717ed07d60f292f0834f1eb43f4890a833f18e46ab415f982e4b6c74c41178a46382a088c2c918b100ee0cf803b022e057c088889d0c22182430781a7072635420d3c393039a35220cfc03b022e057c19181110a4a01141cd81ad0f2e1fe499c819f034e07d49d892b70cfa1ddc0be8ac10a9618c474941f5807618441cd80450222045c0af819f034e06b43cb93390ff2149480c867d0eee05f4560854b0c623a3a0d3c1ad0e92210c3ce873b25424b6c36d86111da5067e08b811102be06b43a4884300761b4c1cd852327261b6c95f860f14aa0734513403b8a4600ea0c1c6410e2100ee08b811102be060c0d6879d0e7600ec022839b034e166c0cf41a78222045c1cd93930711067e9c981ad0f321ef452788651c09060e0228393073600ec08b815f0222148c9c981ad0f2e4ce43fc83231a2228840be81fc8077045c0af832302221494022839b07260acc0c1819f19f234b4512892d0a3e05f468984dd03ea304c0d689f70f2e1e743fc93390e761cfc42685470716069c27f84ab03ae0ea4066803a83eb0e4c292815f1262045c08881f51a7a1acc1918393256e18146a0419f822e057c1918111008a067c11d817d044d08ee08b811102be06b43ce873f03061494022839b146a29bc28f8a5109ba13fc2018f7e833f045c088815f035a1e5c99c85250736305c11d819f150508ee08b811102be0c8c02282278eee3dba0d2c15106de3b1a0cfc1170222057c0d687972672305c3ce873b0ff2060c29281a700fe361428f819f09122134706419f822e04440af81ad0f2e4ce41918c170ff201141cd851f128a1bdc20e895d094617f4231944b256d060e08b815f02221494022839b0726060c69d8a7b1cba05f40d687972672305c74441838c7619042928e8e82bf149418481830a46044408b839b2726057c50641838a46045c08883931409057e0fd95530db219fc19e95510f39051eaa986da823721dc64841178222149402283970726045c08d8b5f16ae2d740a3852316b5051e0fd8c111dc22da208dc525008a0e5c088811b1786148c5d481470fca242a0a3c6f7072e01142928111022e046c291815f17862ea40be87f9109a118c0a388390ebe069c03f848909462e5a0afcbc31752137420184ff0e7e21040a3c529170a1b6a08dc117008a0e5c1c9811b16e607ec38d411b822e14940228397072604440be811b03f6051c2918b6f12164a3494d414783f615dc5c0411ba57a1dac3f4890b0236148c5b7411b8a46152208bc397073627bc1cb8b588223148c2928045072e0e6c0c1839306a61bdc08881591192231c45f885f02fa1212088c38f02a20e5c0c18529008a0e6c1a982270a160e4c1b78103022207bc0b78117034a08ec0be913520ee067c076814700621dac3aa926b0fd2057c398811b00c61134850423b9706183c3048bc5039a2f1a0d2c6db10721d7c0cf817d0e362dca0cfd13520ee069407681470062032c3c4411783060e5c292804507360d4c1c989dd13ce27944fc89f282230e6c022838f06de040c0a88183072e14a429182270212142c0ba80670222045c4f189df13ca13745b08a0713d21b6c1258839059642842018a5b0881045e159819f03360b34169913522a645440768147007a088c3fb4111871e0544084836f02ea0e6c0228103072e148c0c1839306a6089c28582b32272452c07681470eaa057c3328117073a0e1c0be819f16e62e9c5c182d3160a0444307823b22f10e1e0c1839707260e6c4ee89df140e2c1208bd13901da452c084917f070e09b48bd9179059a00f445981168207040c97881e31a711c6e10e8bce890b1b6c41c875f05961fec850884d1ed6100c242846317022e8c49c807f094515265da83a31812270a1c7c183044e0e5c1cd89d90a462d1c0228b4b072614945a28b4d03f60d4c0be84dd12822d520c1c523030507f61c787610e3615220c1c393030607f4438d32b1a311d863188d188e3715dc68f41fd872601141cd81830226288c26e871b06a60c8c0fe82330ec217f436d88390596428420184410b7e28ac8018a288ec311a47fc8557080628a42d986b30cb107f61c980450736060c0898a230e36172c1a986d326f61e743a4873f1086428436d86d90806286435981fd14511c6e0c1804507360e4c38d84f5022635f451184dd16c214a450e471b8a460e4c0c18d150c82346a30cc3a317b115f67cf8e1e8713296431c8a56830714a40c141f58c3207d2198c64125a907f644c8a2683eb1bd4375950d113216fca75418386a60c8c022839b0a461c6c4ed8113021e0cc41d1821d1b0e4a842be876113f207d40fe8839108601c40c188710f561d4457583892a764df2198ca3f14f213745b08a8b066218240e68a908663137436d9387107208cc16590a1080611042df833120062a425b0c60f205e50b253fc57129c1296e52d8c0494fb29d431c8a76946f16fc2204a2787360e5c37d8cf09433148c503839b072e4fa451e8a370c0a073451c4a078736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8e12787e2904318143fac6390c8a2cc22ccc6390c8637621eacb83173d0ca6a008a8e80d314a40a180690496099419486050c222b72194cbd70c1206366cc863f15c101a6294836f02a2050c2fe85572a2a0e7413285250b821a8434c8469286e1b3c354815907aa1fd40158069180e06343048d831b4252bc6bf418d9d6a39cc2cc92b080d3050c2fe855704c20dbc0a895150d321aa40ac856310420634063806905220ca49bf43d58bfa11a4033804f05220f540ba4c078c0a18446b492411b2d2fe6128824100552fc62fe846897bb17042e1812697af3ab431f8b32979b02dc06284d2932f16fc4cb481d903a36325e1c261018d2b766c8863f15b92ece1068174975304946a94b8f980a49e25c2c1590bfa0fee19583fa970718f400742ff83c60bfa5bfc41724f12dbe234841719892db62b98e8c96cf15ec94f4b6182b217f45afd51b0846232493c85c317392d6e05c80c3043d035e2bd84db01ae3c647918109027e3f522afc55f0df12bde2bd940495532aa4a008af688c7118c72e4b55816a526a5a3cedb109d25562019272827725546eb41278276049a59ac6b10aee501243bc60f10ed17460f580c68287050c3078d890a521742596c63b1c3d065607b81948c03183c6c445d18286180430582650da6001c726860b0c0248ec41c82cb0ba214cc70d45d18ba249ca2f5c63b1ca5049e093802a8287099436980070a6e050a2f2cf2b1ba116f631c8e108287050c28acb2d1d0d050e59a8f2f0b7a2f7c3698265000e3a742de81430a52391a0a1c6b30db220dc3f888390f3226644cd834d19ba40649bd803d0a66384c26d810f2a7a136c35985eb0b7616e428a85110bca07549358142968b049401545bd8c0a1b4c13280071d4219cc2948e4287e700f491d883905961ad426d810f24e618e441783f3044a16f259ec6391d4d2ce61d19240966b1b4c132800716722cbc59a4b398c72455259ac53315212cbe3b89446965b18e47424b2b8c72336a339c67328b12c9e1da80c6867f136c089833f09f52c1e1268364960b19145834aeb8c8a2cba56dc64513992a465448e1328022f7a541c645164d223e1be888e93f715bc4fd4a61a51e003a4dfc3ab2a4e15dc0be89be94b7066c9564a578a0e15dc2bf8d7494a30e6c527c0950ade06f251fc3ab247a4ce494c85712b0605dc8a64a3583364d72057c70b042a02ba518c113256d223e385888e934f159c1f348778c82368208dc11b1816046c4d38c768237046c1cf8877184928be1be83e28f6704cc3d94a29861e0c5c0634a27816e4952512c233143d288e7d6928f046628860848a1f9e56504c4a249e78736279a50ec1e328d1018618d8060913f527444f880c943318ec3208d98913f1ad444f4a0d89b61afc2da8658940f044caae4a05900e12b24fdc0951e563f94a678c07037d27e61e3829306023db24fbc12b1e5527c61c9831509fe05a41f549e993d219043248ae093d32b6c6c549e7812a0b6a4f1c39307d5036e06d831c93bf0df40d5420581a60812091c13502450ec62db932884370ddc1c8870b04360f92104c25505b9080e09c83b10d46354a04fc209013e080a4eec4db0cb115862b08ed893b701d403891369387106c6a9495d873e46c4919494587363bc249fc39f0791233609c83991aa61a8c1a247b39e121ecc466832f127e529a4a0cb2b0c96374a49fcf090d4623446e8493186fa3202496d0a9244a489a486c2d3243523361c8813306ee4aa445848c9884615ac81e41a586660692463ca6f14c215fc54148bfa71a0b52459c6ed0dea0faa443c2b521c521be01d82dc90bf3fe421848459b261fe631c8d908fef18e46cd47adaa82044c19f42e98f5a477417491b48f5b0b8417291cc8f3b01bc03a90d48ce31d54338840e8f131ad45ee43e9a46e0fa23c3cea90eef18e47524761a71a0b62278c6e50d4a13be27884ee8e3708442b4878e89df13bc01547118d3e27ea33fcf99152519f602688ab088118c6a0e88552921166e35c88088b1f1884a08421989362112074c069043203a22a4ccfd1b3e36845c693b5191d151e7438e470af63aaa27fc397110d12ae069805505ca12c4966448981a63ca44184485816a030c26a4463a8723a221d7c5770ae635ea1c7d239247e4efa0c6c18d0b1e3c021c5cb35167a17fc5964389806203447184387903e458a1a9c07305c21c5a173c0e709a90b4e7678e2e859301cc03790e884771a8c27284e7294e0ec20fec7872601068e04a93e6833f2ce4a52415fa4e6557c227411787362a641cd8bf8808b05dc1d7403b8a560e6c01d8045153200ec295839b17f20116292803b008a14ac0cf81fd0346335c08b8e6502fa044ca9987970f3a4ce439d815e8347068c01d852b008a089e9e48e788347067c0fd9069034607f40d3c1131215068e0cf81fb0076011429585231c0632d40be803b0a56067c65a81fd2b6a38a20cfc1fd00761494022839b07261bdc0cf8c7f1a5a28946a1817d0a42344c2939533022613743cb879d0ff21cec39f884d135213fc231807f0806128c486419f808a0e4c1cd81fd0076067c69b8a2318fa148468881a31a5e0a7450f41a3833e01141c9839b007634dc2908d1118fa288c0fe886f26e1067e01d83930346356c1c9803b033e068e0d183930a4228c41c981a30a42346a0d1c1fd0076) (ReplayFast.packedGroup 6 0xcb40978f9d2ae517360a1841b0b330de40ac8dd1288e0e5c1238f0d09fe1a8c350832d065e4e34097802b05b610443a784008a3f36fc31e8e768837106c252c5370285106e2e685d30c0a106c0a18a910a3e12942cc4a918a3e050ca2985cd8ba62d642e986050b9a18e457b45cd9522174c3058143273e1732548c5d30c0a2a442cc4af79c3250045464a919ba21bee0e68aec8ba7050c20d86fb0ba62a44252c41f0bfa15ac2528461209a4d32548c6fb0286174c20f88c9885a050a2e9c6fb028617f42e988c9246a2b32464c7f90ba71bec0a188c9273e41342e94919a4e629a2464c069119240342be81130cfd2326616863d18d51bee0a185330df5208626d8a688ba701a43fa86051521106e2e98143123217f4566939f083601a457b88c9021220845c4900d24692bde2e98143123217f4566939f083601a4410923515233bdc51cca390c7e274a51ccf4f0c7e044c8068abc9233106c576475d981630da2e9d4470837050c3ae85d308351d760a1875d123124f61c98315111d246620d81430a3e174e7bf871325c5147e28f85330285147e28f85290285147e28f91690c16173631c85f68a3f01a45488ba90a3e2f545de8af717e9147e03485d28837050c48c852d028624f48268919127a106c30586790c723a146a38bc9150d106e03481430a3e2ea420d856b22d24b2c03486d9107221043cc8745254e28e431d85cd256631aa51cce87204a2a2249ec93d1233050c51c8918981b52dc27c4c0ba80228025d4c6b50d6e310a598c64f1d4128e682686fa927b050c6e8841f1efd24660a18dd108ae3dfa47ecdb30c7a394a3aec4c71ba11bee03486d322d21bec67885d38ba618ec9b98c6a8c134f94231460191fa24622fbce1128022a1a210d415283e5004a0743998d3e2ea4602423f8bee15dc71d4135a6e62dd2091c135049a08fc091413587321ffc1a5813529e9048e1cc812329ea0d12163c37d1279050e36981590bfa18040a18007058e303435b8c1d2a1a4b9492786a10b82100c3ba8109024e4ccc60542c78c021b4c003814300d205642fe86110c123194608950d25ca493c35085c108061dd491c8109024e20e48048e1a828718042fe814316623624163824b0eba11a2163cb310319050e30085fd183a2cc46c481431816092c2348403186628e460f8301062a31443028cfd0c02362412585fd08d2100c6198a39181a1adc163900d03de0424795842098a318044224c1f8736307a619c601181a30961908b8296631804308860916622f9a5c1c11310e52cc60348c6516622e0c75a4c1f928a0b740479518983b0634608c6090c021fd251cca390c0a28f2606c069183e18146114c0b9ad618146b743298652386a4ccc245246d139e273924c85eb31844cc899b05660bd47554aad801e2ab45be829b16c924ae127892a9813093cabb4c07943e37425f8d23910821d148124b838d6e1b6441b87a106422e0a5ebc0dd05b126464c88ffd21452b7e849844b23f1265e73785731c91180630081cd132e06360c686390c8a2b7a4cbc9970c2208cc3008069246a4dcc5c4cc6b0c7e2af24cbc9970c012e168508bca91e3044c47842f5874a0e3c17a92b085370a6c1ee487786421adc91c940126e63dbc4218a89046604243a88a1f229d180643b8d890c0201a43088c61247220dc3d08b8485eb198417a4b8580d231843588cdd064e2e0e1d5834e85eb48e44218751071e12cc9ec94b303960bd259cc4071ba521de43b8d8f0c223aaa598cce50c12323a57cc39b161d2b762d88f850dee086416d47b581720c722bec7b50c8615f23fccba1001d1fd63fa8bd686ab0d54148475d8846108626186090c0a1082261c5991bb63ab21eacb6517ea2ce45be4143828618145c44143971a18245f3406980d2050c1ea860515ba0f54308860500d2050c3ae814307aa184430284c30ff12b7620f8f7f04ca1fd23aec42304ca190c6b044c38bfa1d72216cf7f15d9108656e8d9887ab01a429983d487f7139c5fc43d587aa0fec3048da11b3219746bc806928b214c46c143fb84ca01a40a18ead07f6108c6ed43fb84ca050c5f8824b17ad0f56291806982862e140348b59028601a41328af90c120fec216814300d2108420e83d502b217f412784c2885b050c034826515f218241fd8f7f085a01a400784658c7e2ab2216c1590bfa093c583842d023e11921fdc1590bfa0fec5c64af982b217f41fd8be6898710b42ab811f18090b163228af880d301a413286050b320b143028143209a1fd221ac6391c950b1630286110ff1035e2b4843480d3099403481430bfa035c1628e1b0c1235bc598857c858b0b1475a86090a6e3682162c4c30a6e0b12598c41d098e01ac23042c58c1235e41628d9895bb18f46b242c5828617f431f82c515c1130e72681430bfa2f5c162c24b058a11a221ac70b2501035e132806901ae38247138e1f26922b7206bc2650286035c75a8ebb0c12368459d863d209a37a206bc36f00d20994a62814302b217f45988b8300d610d45768921029a035c972839d2a29035e2618e5301ae3a3a261c65d248110d603594c5028605642fe8acd083a50dc21a8921046649e40a6869f0d26548413084610986078ca1d8106970718246c18d791b321974a2c4b3180d2050c2fe8e4d1d162f5c12584690806334256ed4591be5)) (q (ReplayFast.packedGroup 6 0x136c1ee862f25650fee08c83fb174218e431e857d2802291a1fdcaed0736050c35b813502721b5c421875110721eac1258187a806061a16fca4d14aa10dc51941198a6204640a186b7026a04e436b88410e8a20e43af8ba10ad6108c16f863913de2f545de929f0ae62f2c271856102120a6a16fcba108460e9c09682df206e23441fd429ba53e311c96d41198a621adc09a81390dae20e43cc928f0212050c9968233206e046409c86b70dae21043a286390c7a291c8128dc882331adc09a81390dae20e43cc928f0212050c9968233206e13d42e581990232061e31c8b5282334cb435b86d710721e64947803d064220dc3d087ab05360e7c4dd83dd06a203c41118239030e04620a1c4e7085218ec31c81430841139e8b486b7026a04e436b88430ea220e43cc932d251e08cc0848c07288d10a6298944722d204d409c842924c62fc493644298d6e1b5c41c879910861d44511914e88274ab4201810909ce110209acc91026a4bda1a2c11f0a02100c4a64135868a04d435b81390daa20e421482cb0c72346c95681090825139e3508774885304cc214444388461582214c1db0c7e2b3c44583b188462dfc46884e721c9076e221897104aa076c3ba919d085253d21a2c1390d6e04d41a286d5181220fc38e8d8925960ec443b8b4e8c3704cc209c37909fd0d1694b81350272186c1a2892713310d1635b86d710720b2c648897104aa0d143ba86a1065e104a1a2c109023e4ab41a2461ba52e04d466b8c90826b186c09a8139252e13f435b86d5107e1c7445b8b6b16fa2f7432281cd153d22de35b86d510721e649478fad021208cc81b8b888a1b21043a2883f0e32167c286844e8c3704d409c853309fb4bcc35b86d710721e6431c8a2d2a96346a09ad297125604d2150c41729e904d609a929702720a8429b84fd192208447958b8889fb1adc36a883f0e3a20e41658799021204a408e928f16e222dc5b584db180a13f42018c7724f2186c5bc42a18a624caa09ac1350d6e04e436a88390f324a5c4908d131a46136c63f8c750b6e34f4150892b16e9248609c8135265618e45c48d2909b64f346484413865a104c220434592462482093c127068904d694b812d16e62e242119037040608cc09a4b7382721adc36a88410e8a04b45c48423206e080c2b0823326e62dcc5b885730b3d337e0078109204130a631d8c2899af095420f81da998b090c2204b5786422d5a65bc233021240da09bd0371c6e049609b8125180932ae7f294f929c932862db8c74959f18fc56742a185423eb2649c6451601302e7138c0b1c352ea65d493bf17e9324631c863f15b12d5e1938b569913112484b4c81a5c2384263bc6b718ed2b3631c8fa48c47188c1278acc85df0bbc1334c7d94d231e63208a6298ef16dc2f9c4370be52e2631c8b8898b718f46814c51957619146354b458ada1104a7194710b8204dc5a24c33961640cc65f4c1d8c8a3a8a606c6431ac5302631d8d2497bb2dc45bc83b116f92dfe71b83a717ba40da4e3c645138d2d3e31d8d4483b70e5c7bb894d08821a840ed41278d46049a4ccc6231331265601089948f670e443d942038a2e080a423c563108d287e3848b4e8cf71ba433d49c38b822dfa3cec0710f39234627288d093671bac3c7494f80b2253a157c035055d26be18089b2932b006c4d7495181aa25424c9c0d32635110e4b88442929b25c44a643b18d7e0ec211dcf450c8208ea3d9c37518121eca4aac2cb12a921de2e98877054f091c18a938d054d21de2e983791e1a0c7c3b881cd10ee232635886b729861904631487782721b5441b87a10c0a3d7c96592751e8918164218751106e48f430247c3811a49ba3c7c2dd0c160b6a340c9e7128a182e18782b08c0b190479f86390cea24443818ea68867013c21945d387fe511a2e6c24d009e0d2a093c32d024e1f0ca7a459987464c2a252c37929ea30ca20dc70d2955094e129856f11910fce096856d0f1d050e7518d491c2621dc5ef4139828617f425286050d0204e4252860b00d208ee31c8c5e8273287c252860b0272106c2cc86b70db218e44208dd1288e45a474287450b460e6c04a9477201904e62e6815902860fcc09c8a1f0476270c6e845cd8b32287c2e64599828614b41f94253872a0df4107825287e7166450f84a50c1616f450f84a50c0a182c0a186391ea626544c9832126e640341f985291c8916662e98a1f0b31174e2e98a1f894a18140a185fd0d01232610783952a2e05d404d80fd12621bbca4246818d024e7c7fc824b15d91a06261904d0fe9129603484a51e8a01a42528c6b028618f431f8c2d209a2af2252c4a50d02511c4679169288e374404a86b70db24dcca1e8843046604243a89319143e4b2a340c143094a1adc2fe8681159a08cc9b992348d03050c0ac8921004e14cc464857d0d021b642018839059614a46064a91862a2bb2252c4a5183a2a42619d573004a52d260fc391288e091c18a88be983b17f40ac81431332106a608c6f105a92e2631e8d0c9333093c5c48379068e047c49042038272080c6a982591331302e32e838e975349640074b898d420cb4197841329252bde92d8e1e8ba7174c0a14a1794022a4c4e98a2d2066285a2e9cdd1098e174a2ccc1430b32174a548c41b0b9b050c2e685d380d60de40ac85fd1ba2511c1cb8f0d09fe) (q (ReplayFast.packedGroup 6 0xe7c9198ef9078d0d4635b81390dae20dc3d0832124ee2a5a101c0f303b6003c0dc824504b20c8435b8139040628aa12cc3210d6e04e495b8cb726e50916079800f064206e435b813925a64adc122925102263202122d2510a621adc09c86d710821d1412290251d0909163208244840728c468c41db81e61adc09c82030dae20e442187ab0ea2076c1cb8dd104aa500c64f80f30d6e080c09c86d71072076c6e887ab072e210c3a8825528060d420edc6b702721b5c41c879901e6003c12c838f01e606e412c86b702721b5c41c879903b6003a12cc53104b10e3eaa5857c83b7076c3218a9284b3080c07981b90d6e04e436b88410e8a096452290251b8d09663218a93048b2fc474741db948a552c6d241b981e61adc09c839b03b61b5c41c88430f321eac3a883dd037215bc04a8a23037e003c0bb834913764c5a0dcc0f3048a06e40ed86b702721b5c41c879907ba1c6c3d581771376327a122c1db0d6e04e436b88390f5606e4079879907ba1c6c0bb89bb06a106e607981db0d6e04e436b883910861d4416587ab07361b4c1228dd104b206e4007932d0466500c64f41b98a4636941cd825503720e3c6de4259919e190c07981db0d6e04e436b883910861d443d5839b001e4cb4119940319d109166e8825903b603cc35b81390dae20e4421875105961eac1cd8245001e4cb41199403197a136c2109272848b1adc09c86d710861d4441c82cb0f560954122940319790f76084812b14c109660ed80f31ba215f435b81390dae210c3a88837247a20e43d5839b026a003c9968233280609641a8c64319d109666e38de5288236c20edc0f30d6e04e40ed821104b2080e0798d0b0c8635520edc0f3027235540ed85231a3234fc35b86d50c86342c1cd809517fe19046a384dd07f634ca0edc0f30d6e04e469381db1a7e084410182598286337c795420381e6349c0ed8d3f0272342c2988d191ab220ec41c82cb0f8e14dc67d41db81e6355449b839b0d6e04e436a86431a1615bc04a80ef1a3204b40858187a06e108c192811984ae0fa2085d2d301e7046429280f302161adc12c81390dae210c3a888390f5618fc31c8a171596071459140f38232148c08582590a163d3c31c81990d6e04e436b88370f4220e431f80f31595042e0c381190076080c1ee86390272046412c82030a460d4435b86d7106e48f4085850b03b607345d441db8d6e1b5c4218751106e1e8491e88390f324a3caa5810f10f22a6c1d294b317b24efc76186610851042e35b86d7106e48f428581db0c721adc36b88430ea220dc3d0923d10721e644b38e2717620e94a598bd9277e3b0c330810b0853197c82f4421a566100c45a43518406046401d818706a2104e095834886a309640c381190406148c1a8852507f700ec2b786e5161e1b4c38643518d6e04e436b88430ea220e43cc8a23106e48f4165835104223cac08483fb176a522c5d843fb87f6522c4858bce87f7242c5e543518d6e1b5c421875110721e6451192ff0c722f549e78bca84071adc12c81390dae20dc91e88390f5618ec31c8f5f07f633720e2c1fb127d03ce3d5839f13764f740e287ab0d6e0c9c4dd820306a203cc26e86e287f748cc31593be84b3324408c818704b200ec94b83dd92e20d24097811f129a105c252434984aa0d241ee86a128fd0d16084812f06890f7612a8971069220443509306871f242c85081090806252212ccc91023204e429184fd0232061c09c8259012a15bc01d8211037a05dc87a81090d6e1b5c41c87ab16ae4adc5018b8084b31b4c08c8187252e148c09c932b071e18e412c438f8ade00ec372832f8e1a2c3a12ccd41279e34d20c3caed171248e4421875110721eac08c803b04b2453c12a818684b32e8409c8119171200ec91c88430ea220e43d5932d0466061a0dcc255007604ac1a4869d0d5215940dc41db94b2522c52e4143842227da09ac13303b5046608c825902861adc09a81390dae20e416587ab0c7e18e47a78b0b13a64ab479e8aca85eb3cf495641198286046409a82f50d6e04e419742f5826a18ec31c82f4865f1b5c421875110720b2c3d5839704aa500c31c8cb3197e091612a824484071adc1014259823224ac12c4329865e0cb42208417084e00aa12cc119119e511a122c41324e5080e1ee862f18e9050e29881190266050c1018b7f074e15ac211824504b20fa2101c1350232050c101813303b618fc31e8ae7138a4f7c56142038266076ca0382028287046430d9446823304642328143065204640e681390a6e18e41fd4119871e050c1948119026a04e49968233084214dc7a79311280210a2210c421280214dc0e684298c721adc36b883f0e3a29a451e8c77151d10860e6863918150e3e1948135084218e40cc859d0d6e04e436b88430ea220dc91e88d5177a235c5fa838f22ca197c33093d92966160406a87a887f71adc36b883f0e3a2ef45c68c7717cd0ca609a813907f60ca421444658c721192214c6390d6e1b5c420874513de40945ea432987f604640a1813502720ca431c8a3886531adc36b88370c72073419485b7284610a4a008820885329645f88e0887f70fec08c8139084210a431c8aac885318e45ea8bbd1762136c9e6442187f6046435b813502721b5c421875110721e6451186b702721b5c41c87ab0c7218fc7a78c331596) (ReplayFast.packedGroup 6 0x3c3434e8dd1054e1c341f3824d076e129419682472aee13fc08483b91b12183c079853d000e126c3c74007865a1a8435182470d96100431380071219100635086a3048e1dec20084931e691b2e7e282db09261002273c64109cd183e48888f50c5e183c20585010e7e210446486d48c37018c3968665046e088c91891ca8813102430d8e148c5f21aca6e83a3074a2fea126c24d1eb118161d7820324310bbe10d8604852b0bbc148401f852a211c00f95728c5b18b47b9461b880e102c6ea44098812102c6d44605a5a217e615380f28bab03cc96845d386f6118a2afc6e50abd160622491828a2f03143da45079d2215ec72a4295908e158c14a802a854f0a9cab58b2e854f0a9c09788b11332511a281c61f02b513f69c18e6e847f08fc15044e79c4a31c454c8e7d143633ba267c64d16610f7e37783df2b15118e23186450c86190457444639282191c3248aee847f118c11f85ff27ca265a11fc23f1cea15cc7284463899e17fc23144cf847e3a32246ce3512662ebc2b98e5a87232ce4709412f825e1dc409783910fc6511a1a5c627071d04be097834b048e0dd6127944686970dd41c8834b091a0c4c267412f825e091c2e9412f825e1b2c1ba8391069621fc351816909ce13f4189827526a6056a27ec1ab04c607ac1e044e782ba146a267c87f065a099a246c37510fe0cb46618169035511ce21583771b1110a6906909d08924842210c0270861049e28b8127119910562058cd086871214266802708ee562423992c9277104be3d9812e84070d0c1014413809e10c21fdc48d099d0f7606580d121b90d8631a909084b347448e784492111086e1bd9446825f096429c821b127a04bc1b08ddd065a330c43b92d0878f14047a742098536121457184d4825f093c60f4099869604bc35681c504120b5404c80b7045d0ebe52b8507075e3612000c031005e00021a1cd6906850ec64c8892c8733395c73e857f1d7d0e3e56f9204836b06d4607809686ef47e47f89092824f141420a812686a3481c900863523790ae628791fe85430a8415c43498d4210021a2c61713050d0e9a78da085eb001c313920a84b3096429e42b99c7a3a5c2bf85d48543527c2fc85d48537031499a4277a5a207146f3425986f60ddc38489f1288d0916601848d0801080e5c38d9c83b74d9c84041478dca15945874135874e108c1cc4049809240da08fccf528423422024c3a7084615ac8ce93e700920fa4192809701720374652927e8233211ca78410b928a279c176822e81e7042c079811f1856051c09a811918a1051e079810b028627fc0a3800f0a62500461a41b9982e3bcc0d6414781e6042c62b8c19028627fc0fd8139028d050e079810b037231ac0ed82030286516a101c0f3021606e46358531186a076c108800f28b6502479541db821603cca9641b981e6042c635945b026a042c07981b91882047c615803b0826042c079811f1856315c0dc8c410a4630d460c8139001e1b6c9e6939310861a140848751144a4e1a0dcc0f30216315c09c86b50daa047c6158c6b026a516c1cd8095037203bc61a411f81e654ac085c1db021504661bc81c48217042c101813501e604e4a2e8397159a0d243c4811f025e1b5c4a68839080618e41658c3724e6310a085c0f30406042c31c8a01186e310c9628b5082170464085820301e6084409c863928ba3cac0848c3718e64c7462142038a6204620edc525023104861d390371c6e04840988c04838b0e5c1a4897104aa3ef41a1812f0541046607981390216046409a945d048a0e5c1a48109023e04bc4a684030db620e431c82cb0a0230da08cc0f31ee2076c079863916a204e4079810b023218e460d875d0db6210c3a888390f3230dc0e28b5083b703cca2e41c5a79a4e4c3428109144a0cea08cc0f3021604d41d384230ad604e431f81c5169a2ae41928119021204840989445180a09da0e2c0f3026a18e4a2e813901e61b6c420874510721d7c08583a70846148c2b583250372071408c8109024204c40ed8c05169254fc71b41198232538a0edc6b5074e15ac08481210262140c6028e3704664d144ec81fb0536227c5a541c581e6306a0dcc4230ad604b4a678fe5233a1584a30413581e608ea085cacd01e703cc08581350372076c12c81c504060ae412285250d6e04e436b883905961eac3228f4f152633a417a8e528573091435b81390dae210c3a8883905961eac4e88afb15920e7c4dd83c902ee05f40cd8b17255a542458441c582162bb20dcc10b01e6080c35b813904b21b5c41c88430f561d440e28cd303722c820e2c6b702721b5c4218751038a191454981fb27ba33a20e2cac9038a2742122c3a70489096608580f315ad091609983b08407076c495813483b703cc085800f027204d42e58ad703b62b243228ce883b71adc36b88390f323eb442187510f5625741c741b9873e48cc15c83c6826b511c085c0f30d6e04e40ed81b9072e042c12a81350692042408f812f129a100c10186d71072210c3d582cb0ea2500c2808cb0840704d409c8d1920020d12085c6b701e606e41cb810b02721b5c30288430ea220e43d58ce9048e500a0dcc1db037203cc35b8139001e0c84122825904061b5c95b8837108648f43a883510226388c70f93bf0cea52ca1c7c6b70dae210c3a888390f564cb419092b7007a)))) (q (q (ReplayFast.packedGroup 6 0x30c1dc82650f4a002413992eb0139094e1be8252876f008477a437984de3cd21bac2bd14210d8e35d88ba859f191c4314213a10611248d141b3876205cc9024147872a33fa08fc6fb011f0b3c08f83750da61c340478aed073621840a385051689051e2b6839b1006051c23f801126c628741de408f8da60b3c1ba8139000e047c3868aed0736051c36d8839059621841b187f90afa4e4c1bc810908061104047869f0d321a842e1821315f206cc3c743798afa0f1c8508758859f14c408f8aed07360d8c10888e3059e11a4047836f023a05349c4408f8736023a167c5250b0a04e436b88390596100c221408f8882170c602808f0f1d047e1bc811f083e10b208fc493000e0dd409c8379059e0edc2318ddf0db6210c3a888410e8a20dc91e883f0e3a20e43d58799023d0ede369870d0db620dc91e8aed098600eca5583b708c737a431c8de4876f0edc31c865d1b923fa46df43b79b8e358c6f093231b790b3e24981390db621043a283790a46190c31e82cf11fa506c74742cf8c860eda08fc467023e118c23e82cf182a06e452142cf99320b3c5b144679a1629146e38865193d118e2338a4103722e4a08fc63d023e118a249c53106f3001c09c837888fb2e5c5b389e088cf325431e8cbc88c7316c693445d89c254f21bcc57d0ff20dec1bc867e88b7083c1f541258d3e04946a944438afa49cc47e86430c7236c2214c44108ba155a208c653152d102607c867c86eb2a441ba440182ea054429e43ff8d52155c34c86f886eb2bb41c988be84ef0dd413b43e7862a00221e3c57d2142147a1dbc63d1d750e5e5c28bb086f7044c47692530da90de631c864314890dd6322864315650d9608994a32a950d8e0798aed06933bbc0e69230868f4ad4aa543438eda1ee2103c2e3078a081a19bc45b0a790cb670d8df3086e35ba195c16720c5070637c81c104221c32194d3551c450c7e385855e85df517462842db8cc61d6a153ce5b14d633044df8c4484ef2af43258c2c849f1a84388424d8212012210dc21b188a1afc633421b8d821b0c7274049888601220ecc64315c9068e2b781a2809f012c3c74007809e001c3b8821a833f131493040fbaa0e368a027c0070ee2013a07ac3fd0945013e027819f06f2013c13b4081936e21f448d88a912be02044bf404f854e013c3b880f2812f1904716404f90ee511c12782a70bf20d8c3f1832b1d621ffc37b8aed009e1104a92869f0d26170404b8261048e0d7c07a83651809013ea23824f15da2dfc2fc83631d62013c20b81d906c60544505825d01f50766201810900d2161436a883905960f1a04bd3e7008e076404b849d01724eea07dc6cf054e2c1c3cf815112d2544407d851a848f4f4ca888508848b1ad43598e42838b091432281c4848b2b643208ad4846f19043bb41c58c923522003c379000d050e631864118e504ae3fb8d9e823750dc14a4007854e001c1cb811b0a761752093cb1d0c921904591411b823614e4093411b800e0e5c1ba80070dee046c4ac812b068e1a8419481c482672d6c9c5412b825604cc0a181c5800e0e5ca234161a7e2128a0a1c37b0a7904ae2958127854e001c1cb85d48237001c1cb85d3054e001c1cb811a8247055c0ba411b81e62bc2067d07b0b024602003c11b0246001c2b4812b019e08440dd80fd04da05d2091c5250237001c08d812308ce15bc0b0411b8052001c08d8143024e270ca2341278236001c0148143024e188ca234127800e046c0148143024e086c0e2407f80fe4d249ac4143848e1a02093c1270286001c0ad8f0e82870a9c003811b0286187447a83ff0c3e362438683b9046e0fdc0088fc2846f187c30e85c5119a08dca4a853c846f187c2b7834304f610a20f6c6a3069107164958626832b18749ad4161876e18b2093c7630236001c0b0837b0cce18743628127038a17340ca800702361d8c0b086670c3a1b140e285cd04be0dec0138411103a32aca2341c58cce15bca92849d024612e42e2946a832b14ec2184161854e0ee43b18011000e046c3868fc28237001c467892b08c50266433894707562ff463d407f9c4e4cbc71140398c8a2bca00fcc931c4d001e1778007049a091c0e284011e1a0cb434b869d0d46182c04c400785de3c34003807f0cce09346e883b7094a13fc19682470a72007c0ca95770f8614ec18f869d054e0ee4295816902d60574336829503da1b7c1f380390c0a0c7c01c86670d421a8c1dc811b07ee125424d84c108f9046e122842880ff09341778dd109fe3c341968247000e14e400f82a70a760ee430e852b271a05ac33682db00fe056c40e811b02c20ebc8f341618772484c15092150c1a18246318a8b1a9a33847448e6f02fa559208dc38f023500e6488862f023618042da864105424c9ca5b8794800f0bbc1239577000e3c3434e8039134e09340b084a5054e211c079878711ea149411b430f8bea0a4211bc6410732139a01cc0070a6e0bbc27f8109048e55dc15383b90856362430780f308123c3419684ff048e093419b849323560acc18795b70562441c8e28039044608dc332872d0f7209cc84d449385ba20944a58428880356e416a4007849a0bbc6e883b7094a3c3419686a10d3a1a8c12382b3054e0ee419b870d07ce001c222806b082203cc36588f50a060b4c8d6920f213e010430d400785de) (ReplayFast.packedGroup 6 0x41dc84c80f10c6a0a7a031c20f0136153492b918500c6463204dc1eb0f9226743804063841e41ec0cb839507ca0f7c3c59181006a0fc422f80632306462c39587e102f50196068933f0f99006600c837d04e6424a00cc003041e0df40cc83150786016c058809b076201943988687014607fc0e4809f23c614641ad8018813f0df410780b107620194398868707860664051809f0b3a07fc05681c90e561d4c3f0809b062a04a41fa83d90a16164429f89ed0c7a11c2094c05b06fa146400c835b23c100660ab87d90032094a051c37d041e461a04dc0b100b6000c107837d062a0c6c0ba81290302028c06880cb232e438403b809b00c2120c25f919323360fd41d487cf193a11bc31a94ff22f90ea60bd827523310606107837d230e0194398868703320f0c473837d228902c6001820f06fa06641e181c303d607940f483b100ca1cc434381ff22fe0f0c03287310d0e07fc89d83c300ca1cc434381ff0e5602c496b872f230646148a580510aba0ea40c043b181a2461a001c275041e0df403e84bb00c21db402d839503ca07ac1f2854d07be1d3c18a831b00060ec403e84bb00c207940f5831506fa083c2a6839507ca1bbc4c5831b07be000c3a7876d00b606ec08e8b8f08c236223b6c20f072a01f425d806103ca0df40f583e50dde06ec0b5820f06fa01f425d806103d607942a6839507ca0f7c3a790928e0301e405f808b09a515462a88aae8a9315243b681391b3d192e16083ca8a9336846c4854919fa04bc5c6876d1b3e20ec41c87990c9608cc380464b8a9233f40978b8d0c9628f41ca876d1b3e20ec41c87ab023e15bc64793b10212083c79581bb15c205dcacb8d988a931db46cf883b10721e646c48007171a1524380d37b191d15261e1876d1b3e20ec42187510c9628f4119811f191e15249be8293056a279c570464b8e021db46cf8775079e3594323864b1b16092c57047758eda367c3bb8d6f06f61db46cf877700d21dd461147778eda367c09c81991432362c3b68d9f00920424a22823302411dd66b781130eda40346cf4771873a287a3b6c76d0ee20e7429582570eea33f40978709135614d45c68a3d1ade044caae8c8e8eeb36843b883a3191d1dc62958da10a72360c1b182568edb36846118c8f07560c9c29582571b4214e46c1857b069d1a5e3628696869f1af41a794d525311d76aab8c148e03001c5c6467185961e6420f425797a635da0dcc7510e921d340dc424384ae090c015460984e25452000c0011c6103661d5836280b3036440d405180b201d42548716809f014402744fda12242542a19076891b123428184fd0c123922288c75d088e113483f443989b61ae42bd8b630c161c04427885110aa0b2c3b28745255a14442d0803f050a10e4338476380760b9c16e44fd8c1213f23aed18f089641f23adc707134d108600c842088f30ff423c473f80aa0164847471b896612c48fd4711806612aa109c2132341023e822808e8df7023c371c42308d11b3e81b808e8d97009400c825a8d8701a492143af8b22199c10183af24111a8e642937f05b11a5e30b83e0888715dc221468b8036095c049868a8d03170c662467d8aee4a54485459b8dca158c97343ff8cfa3b820a9c24b0076054c3c78093180a51fc015432f84ba14ac33f824b00760ffc04a856f13660cba1ffc52b27d6092c12e803b07fe11a413a826105620b521ffc52b0cfe09740e6824b0d5218b420b84271a7200ac00494e90bb600ec38682d307fe158c2cd86391d7a3abc99d85f48b373afc73e8eb31e5a166a33fceef04ba0984158467d8f36242a2fcc6b919cd0cce19985f887770eec9b045b78e0e163a07dc2d31d7e368c5fb8e5b1d6e38a46798ebd01f63a7c30384db064616dc328466d8d7650a44299420894b044c64384a48ccb048408f46638aee17d62cf8f2126c104962ed812482a70064013815309da17d4461465999222b5a30fca8b0c3e2f8a316c417084e53c2311c6531d4d187e0898e168c372a540898e208aa32bfc08989d482c30584266415582aa077c2a88ec88b13162423a8a048c1f2fcc2ff8be881230e5410780908c172d1c5b1460589b61afc32c40fb81f63ada283c5071d79066e0cd93848c034d1c00745f989da292a2faca0b077a5444a6b405380ce014a2eac017004610c4a9240e9898a031c514808d01d110960a78bb28263172c32092ca80a7024c098842500a50b5e03d82d68ba71e643d584d68b9b140c07945c582de05ac79544ffa12e0d0c88144e7862a139c27f4581a5de0f922bec31508b5157e06990928a07118c107846309862cdc04a856f2b16140c42483151ed9140e27f8b3684034ecc0a2820129c913fe18a89de89cf21247b640918252024222dc39506fa116a26bc1ad20d65522261c5cb1ba112960be8f6a88c7118c079449d8c822f2a231c13908c5124e11a8321067d118e231847f8b9619047af447d8b96190496a94011c3d119e4e8837b15f5118e31d8007166e20ec41c87990b96003c92384630476552c97086410d623a3c291831506fa394c2bd93e109ae0e74a2b4463927a2cda163c31507260b541639230888715ec52f442d9072210c3cc87ab0ea206e220fc1130682175c95142318c8a2a9a0d4c23103510f3e08f8dd0859f0b3c5ef864317310f1e1cd89fa876f006c1db4009879e)) (q (ReplayFast.packedGroup 6 0x2df45fa83d51b0e18641d1865f0cc218ac0fb81f1071a296c2c1422b84962a8a109c53104262f5409c86b50daa21043a2941b17e908860348b508437003c8b480f708c9084e2918bbc841b0e4c107856f012a139c0de41178ade0e6c04a811713cd081e034883b10861d449f686c2803b00a400e825a80c73f64031420582fa4d72100c3a30d8507d61d28fc683d3159c1e741a3839a36220cbc53f1949020e992808283033cec79c86f8819f185c067415f8d52492209fc667241504dea288a1f0cce0f9a08bc1bf05264f4207dc3230db622749c38181108503ae125811e81d303a4179820081d325141158f6c81c3270c5fc8b6e819f1b2435393690b7e109c316943709e10236125808d08d2073482680e100761aa400480cf08064b9434985b30dc603dc003948f01d204e4079836f0db647f441c82cb01d6152419680fb14d210dc54740fba4e655045de40eb8db620fc38e8839059603ac93980fb195e386468b85991c3903ee21b947881d716cc0758a6714ca193435985f081d70b2cad3954116b103a601d84030252045c09580e9040e100c9d484370c0e057a074ccef1c4a2fcc72b83230c090386125808d08d21aa400486f90936094a067c393062a0382046c08d01d6092c09080cf0c42001c0e68129011a176c2d985fd209a002424182b30d52172c1698667027e158c37c803b025603eca5e80e90e0621443b485ef086e04da074c8f506de4e34074413f8c4207340468667019e0b4c003824b024204a42ed85c10bfa413415985cb027e1bdc01d93e701f60b44166812b026e10dc90f91af05d2473402082a30cda0dd41cc413f8496033c04685c300121aa437c8f6710c21e3c24c904d0c42073412581210cce0b4c29e813f11ea0ee490b413f86de0cba09bd2f91ca9033e04685c30496033c01d886101d603cc1b7815281d7170c77782f7145d033e1258121039a413404685db0c4217f412580f7000e120c15985cb0a7a159c49e952501e60d341b786db271a20fc333871901d2080c03f827504f609841bc837704b2084c04985a50b5e131460280cf038610940a780eb01aa4abc09f871b026d04fe019840d08a904de13a827b04b20b941bc8377091e092c10981371f6a08144ed413784960acc2e5827504f60de48448377210a084c170848f06c20a8a074d1f5238646a48ff822300820fbc11c87810e1e103c13d899e811b188412580090d524c1c71b8441082e09d416b80e10726065c0d1813f01e6097401580e1072603cc24b808d059a00ec16b833703d209ec0a6836f0b3a0b5c159817504c220f407c80e906ba070c09b41e9841a2f0a09fc24b0882068c24b808d0d52002413a80e11c6e065c0e6803b05ae188409f833702e2083406382fd05a6481a09fc6a90012092c220827501c218840e681a3059a38dc82680f7000e04fc1478117025200ec201816b0256081c21b91d12372468c89382e1007a0dd40cf413f8d520024125844104ea038431081cd0252068c24b8e37209a001c09f816d022e00ec201812b040e10dc8fc413f8d520024125844104ea03843108117039a04a40d18497011a12441668e37209a065c01d86f705ae100c00380f703ea0cdc56e85710442090c0ba813f03d2031c130821b045e1fcc289820684871bdc01d8221022e04a4003836f043604ac11787f32556081a117c2cb09f2388461c8ca11969088626c84810995081e1038df483eb0cdc40f8add03ea162c2a7881502ea1a941b786d0840f33042368bbe8347092c79a419786f2092c220849709221aa4004827501c20b3471b80c3039a00ec1c986f70c4203dc19b85890cce065a0cfd30317e5065e07b80c325e21674062824b056613042d383bd04f209ec09b91e50392073c8a54137826e4224845820720f504de8de807323f2481c8d2871123a5038637c849b05b9002634c86e50dd6073412592e50cce1104004801101c20b74146828b013900261f3800881ef1aa404a81a301ee492c34c867b25e903dea6381970dce068c795839b149e03dc03c80950d5204dc12184171b86533c1fe93ab1e6d04de0d18f2b0736293c07b8221128a0bb41cd81a3149e01e479580f716de04dc0cb86e7012a1aa40c482b1045e1a042748553033e188419b419783460e6c52780790d2a531c125894505da097c0c4819708ea28a20cbc56f29ca065c235425fa98e0e6c0d18a4f1e5603dc110d2c9016a030c9d594e50b5a0882129d50d0f1d068e0d1809507365434125878e834708442b788db04a6068c13a8944834702542b7839b0bba090ca1f81a284a7105c2e092f484435394a67841d09a906061198751144101160228109035a1e5c3cc93390f7a27e43e240458ade02541cd8f2b037e07bc022417b874602540bd87bd0f321eac0d693bd2a9105eea17937d03de0c04527894502ee3c72094ceaf0c723aca083d20905724522078c639181902c62bd8673286102b62bd877f16c5028e003800e813f12dc2e8409b8d3e1a84083408b88ca003a031c60f17c100665fa80070c822f8a001c27306260c6c1be820f0006111400c8275071d006625b809b0a9a0b9a001c003041e0df41ca8199062a0c6c18983c30032065c25b809b0a9a0f9492b84d307be01ac048808b00ee07a40e185290b225364277822104be208c2aa806300ca422c83a90852122) (q (ReplayFast.packedGroup 6 0x11b20c4c4310e460e6c0c4938105b10626037843100e643bc05a90ed0e463c0c08590e7031205fc23280f71342190423841df82164eb40ef8c85083a02d4085843100e201d403790d921b6434c0bf86ff0a42250c48e898112d60e7c42688f710021d34868800d06ce237a0efc10b275505fe37f846d131e15cc4c040b5821610c41cd807100de05fc05a81e503be1e740de85910a4e0fec86b417f821610c4206817f24ca1a9c03a806f1e2a1e7479b854f0d4a105c2958592882f01bc03a807321d6031425f85c7222a44344d285ed222609e487e440d8b2e12ec25b885a8317105c4e0418980de01cc87790ed0dfe439a085c42501ee11d41cd8425086203dc23c81890d4601b403a806f01d24fd4085910909024452085c42501ee4fd4206839b086211e488d855308ee01b4074839b01ee11e40c486a300de042c885864f27e5042e03686e501d20e6c07b847903161a9c03784710c9e445c2bd846d0d8e08f408544798aca01c403780730f3a433c0a0950f21b6434c23a86ff0dfa11e4240c64f08e311c449d447980e201cc4899377126911d64d0863b137111c64e083a3122d11b649289750746241a232c1e10d4e1b1c814851b08f2030c89044398c822682218c095084b1094321863d136110964ad863912ad10362068988883b4eac9eb92c8881f220435e937687ab0f541fec53907b10f9e7a38f6487ab0f541f383d9000e0ff4462852b12da2604a0e87b1001a24221fec5350a760e04295870907fa20043a6840f001a1072207c3fd0ffa1d943f488c1117222f42708573285a3f4c20788ca883b0ff43fe87650fd2240c48388ff09ba15cca168fd3121e103e34b89a487fb01c403a884d0a8a258a1f3c3d5131a25dc295896f09c201c403a80070a96094c400874d001a0c221eac3d9000e0f9c1ea86450c8622142cd890087ab0f9c38486a7081e051c1ea82530a560ff21eac07100de00343d8873b13520f5220bc6391371103e1f386390a6a2592206c639130d0f56322864307a90ff646f88c1028e08dc42e43e78e121a9c48b800707ce0fc629a896687cf01c403788d7001a051c3d88ac710f10f7e295897287b326f431c89b487ab21b42cd885887a7190415c43c987662c9a0b0c09502c23f921dec8390f320eda1ddc7d505b90ede1a083b196b20ae21d7d1d123c20f148c143ada43a379c07b92d086f3142c463857b06f102de05b9396875310c402582dc87433a0c3208e8a87332ef43228aa4872f17fc3018548871b03c42a443798ae629e21b6d37b061108de32180cf8c7208dc067857b0c8239a4664954c846f1904067836d016208dc31c8f251a8e166ca2343758c8234ba067c0cf0a760db4067939f088a172c05881290ca6524442788550f560b2c3a2837506f10e1631c8e7886f302c429993a8819f0db41b183a3075602c42bd863103ee02b42cf880b0f321fecaa680cf025e0de40cc800f2a6606b49bd810904660124abd8e1886f31e640079533035a4b447108109030d033e6ab89371a9e34cc0678c1886db3c941bc836d03ee342a1b6d45106d90de605881f71bc50dd62bd84db087213ec51a85a086db18c40fb8dd88337066ca4e436186da02721aec13725cd0cde1d5947c865f13842bf83bb25550c9e2b48af883f314440fc41dd880e33420aac1dd02a900de0188036811f4c440474187874e061a17bc3a716bd0bce01283b68573022c5f941b5a6d61d2c34e83d30dd622543c786912a41011e02381b4848f181c91742438702090a0a9c6390a9104fe6c4825f057204fc9b8818c827f16dc29a86210b1e50dc66a86f10dde0dc417993110aae4e34101869f027e05640c682610f1e0b540259519180a054c1d7814d048e1822179c24b03190ae62a4829f02560bcc2a4863914760ae464642f381d60632174c0690db50b469bd81ad059b08cc08493110d9d0ae609c8e71276208cc08481130c724c443678d6c8547152414fc6391b390a4e125808d023d097e2a48639184109661bd8e0684af559c777421d843a0c22129cb5917a9090e384890484732d6404541878ad6061a117cebf0746356a115c36f202d088622f862684373bb401fd047089240e201bc037007e41ba0fcd1952322112484041f78c9e02b20f9ce37023d046698c870c81330ee412b8099023107c63548d1c82334854908844b213904367ab9440815705f494f81fb127221342ba857907920f2c1d082c30155022e0458bf5021a07c420181f2821b2fd409c883b106e48f40868bcb1fd2515408c8bd483e32fd409c883b10720b2c007916904262ec4086860111322e341cb8407173e03dc31481f083e7043410992a10e4a0e5a075c0f701d507c65fa86b116ca04345e58213176227bc0be884d0ffa20043f3874d0dae4d7411041198a4a2ef2086d169021a08ac08f410d96ca04345a883270272003c5fa883b075620e461d9242821b2fd40f88bd5001e2d9409c86db1072086c4f7846510861d444208745106e1fc4165916911b221945be868b023207dc1ce83ad021a3b14a438bbc821b1ac41a682131762235c0fc81f3290e2ef426d92ad0af6516408685132af2177a0fbc1390db620dc91e800f0dca45a41c293ef177a13a479941f1801e084c5b281390db620e410d89ef08ca0b2c3d5856322d21b9429f86a91762235446b859d1f16) (ReplayFast.packedGroup 6 0x27a4322957b046606340038aa0831b20ac33a87b682a7068c09fc84501e30634078838d025503c6248813f02a6063410187990256152431c80f11b12097c51d93712a96108c6b64203909e152431c813f054630848168cfa827f0d3409f849083eb001c5ac4153831a17a40a98667040604ac1cd81f51e820dc46c480f7091f133490341f586e240720a9c2a30d7206342f481531842001c007812b0a92080c0fa8cfb071b095c6c441f5905607d41198301128a03c212ad4cb0372215a095c12b091e06342488d89071a0f5412a4491800e054c007425584aa03ca166d32d059a408a247c18d1b1204ac00385490c72123c61082e910721e6407880f7147611b46b68523030e04241db823307e5123e003800f02724cb481180f10466042407b9037147611b46b644818c3207bc1d184d6864f1c2c00483268593075428782c888f319042de44758bee003a238c00708da04e4003837b011511b6a008b5888cf094c12c8a7a8473001c11c44658c822cb2006c0070019116e65689f480e301c455143d988b619141ec445b959618e45644443800e08c221cc5bb0b72005634d80148533159c2ea84c70531042e0858e7c886b001c045407590f601d444390f0886316f470943f99512022c1bd8e12875350ac1d440f587f203d2167c233059d000e001845a883b140c167c2cf26e61072212c139079e08cc996841d9852317a20bc233000e0bba207c63f2899103623384098c72274a177c6d307624dcc17743fd965633721bcc379118e110c53643fb85d252e21b6c36d04a50fce090853c81570ba4421875110821d1441c87fb05961e643af80a929ce0fcc1298b8116d227cc46e80ab21410fce9bd8a4887e310d472643e78df604940f943df873a135a156c4e505590f6631f8ce887ab159c004905a87a71aa4204400b801612aa1e6c00b12a1032600580c886cf002c7da42ff801620a217cc00b0e2d0b6e0058782802b002c00a42c980164cf213bc00b0ef109561a6813e849b47cc64491fc83cb083c1f941e191e2552a0efca770317500470041899bf6500453841858c7639da0bfca75280237fa0a5c6d710721e640bf8341049a052a0bfc6d710721e649bd8a0f280232a20a5c1390dae20e43cc937b199618f464b41358c82045e31c8e688217191458d40e98c8a2ada06dcab71392408c089853315e902d6125808e815339fc31c8e7a814f092c33240a5823e51ec09a81f280eb21ec4d782bb233d01ce09c921c80e34dcc13b406f812a20b2036c109022d003636983d28017003400586db0272002a016c007076100360168917000e20e43d5800d0116002a016c0070c72003c41c87ab001a244a005c3d5001600b4053400b80da00b400583fd113625ec3a38813204901b6322800711ae0ff44c4800b07b225ec3b5928300da0d0408983f080db002c4bd873b0f8207ec325402d805a062a005c00b27ee21d2016c06d136201b41ea802d00e201cc48b8ed5127500b6036807500e61ebc39c863b0c6e269401688d700de245a016c3d9005a266a037c99b07b201c4039957b04664a42036c00b00da01bc31c887480df01c4039806f12f61d9c99c86391daa244a037c3d5014901b631c83d507b2002c1f3807100de01cc43a8913126a261c76a87b10e76190c4ab875b001e26a42978964805b0954abd400b87b20f5429c806d005a002c03a807306e24db48dd406d805a002c03a806f00e60ee405a806d110a247447083a5238e442448b830523b60bb406d406d8016042c005802d016a01c40398ed50e9a215c0368bed01521914479406d80e201cc76a874d10ae1ec43a180750ae201b44778c8b182a23aca7988e880db15c403880731daa1d3442b87b10e8601d4036889b1916510444b94f3112101b6322806c816b01c403a88fb128624bc47283ab26ba1ec43a6874310ae322c94c8bef125215c4a798924815301c4039840f110900b6005936d0152446c01640a980e602d4054800b029603a48e481850771052e03980b50152052c47d8185077223841d291c8829702a403980b500e2052c35d937702fe06161b891be82ff01cc1dc88e5075647220a5c00b0152052c03880731112221445693770d7614ac44840a9801602a44528639114102a600580a90016042c2bd814b8c8a0f7a085c8ad0c8a2702074c8ad0c8a11c205ac00b26d900b603880730e46002c01691568153226c31f8986814f2224322893a814b18e449a406d8c7e26c2005c0e9086201b43ce806f00ea01cc875800b221253dc1e6400b80ea01b40378431031244540c2810b0f3a078486680b52222002c05480a5014e05fc37f850b128624744b0839f0296190c31e82da83130614085843100da1e740f080b500ea01bc0c486c70a36149c27692c9292e443a0c4c43100de01d4036879d05fe442408581e1219a02d40ef9110830b03a403a806d00de10c4085879d03c2433405a911100e643ac1cd856f01ee1284a67950f2212061488a82f9104606240efc46d0a1e44320c4c6c500ea01bc78a86a70a4240a422b8f4d0ec506161cd843100ea01bc036807321d615bca87910908e203dc05a91110dfe10e2074c10b086201b43ce807500de01cc87580c501860612036c0b5021610c40ef81890e4601bc039806d05fe439c074807300de1c8c0f090c921da3c0c23282c90a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x17430a85cd0c25017638a87351555011e7dd826b201d0106078844b208100fe772800b8016008635386a900e5002e0108017001600fc222845708be010481c8eed1ff6411caad872b0fc2011c285843f0fb617a425784b120c21f2c8334047807e111422f8eed0042115c02080171ff63f04aad872b0fc2002c02385a50efa0bec419809f01ba01ac15f8f1e808f117c823845720720fbc2229061095e10ec2878f5b02ce405a01fc05f00ba15c401f80470042005c03082791f4e3e1c7f1901b006603440e582e50e360d9a030c0171ff63f047cd829120ce059c17284b304ee3d6a02fc05d0016008400b84b90f4a0c3c2b886890d4e1aac347832b06de005c37a888f07710176005805f00ba0bec005405f8042005cad9835480bb011c02e805f04f2418202fc1eb06fa0efa02ec0171166404c0f583be808f058c02f400b801600fe77682791dad002e01f85e9002e011c005844508ae117c823868d20723fec17e83ef01a6201439587330fc21c7c21e9587095e4144830807d106605047cd400b8016011c0108017052205c400b8ffb20560b8c7cd83c50582264a005c047007e0084005805d00be09e40ba405f8d4e1aac2ac85af21be14f202ec169002e03c40b6830f00ba1124803405d802e017c7f7805d2061017e00b805f1fce3e0c7ff8f4909620bac13b405f80aa5644395805d203e3e3481d84b10799017635486ab0d5a10ac210849711560664ac8872d264a00cc14b8f0b00ba3bea005c0f1008e00cc01f8021002e059c0b1830f00be401c224901f1fd640ec7c681c90015017e37a801700421aa4355842b092e0b74a2340478042005c35486ab1f463f047d5845f05c603c47d984491f5e10ac24584971f6e3bfc25480471e86058c6ca81c91ef9011e00b8fa305c6074c6ca403f8042017c0718eed1f8200cc81585af1f36411c023803e80bf017c0108061099a2f342228823180601ea030c021002e1aa437a86a700c20b7424b808101e2189c10d408180be199c010844508be01ee00b8eed1ff63f04815906120ce034c01982e303ae12cc17f405f8042005c37986a90dea1a9c355868f096e017c05980bb017a548c16b888d0532238c1e7808080bf12dc2b88021002e01ec02080e320723bb47fd8fc12056034c171814501ca15642d484d3088a120c02f872b0e5a1cbc3f08753264a021c78f874f20a2411c02882af2b0e27b40e981cf0d7e13220a2c0e31dda00847e0902b00f6010401f8f9a8283005c7fd902b22ba0a947ee82b326d900fe0e480171ff60b8c0699047007e017c17f8733096212a438f906720a245741ac8fdc81c71aa435382208083051476e80411d9901ee35486a700f61164313407b8042005c7768ffb1f8240ac82380d30066011c2ac88330b5211145e6805f0906125c3968f1f264a021a023ceed0066005c7fd82e30de61aa437a86ed0d563e6c0e480470952414444983f709163c7c21980c10301011e77680171ff6034c1b3402184d6008476b900504de405c803844b08ae03c201ac2b30685008601080171fc63b5c80d826f202e20c439587e10622401a010c4b904de0bf40108047006a19aa023d5890a6e1d3a010c2fd045209bc00b8021008e0c647f18ed7202e3c1c7e482b705c219e42444047802e1bd40a082d88043008413380358bd2405c00b8fe31dae401c80580350cad008620186f309461aa43538265202e3c1c80584871b9d005e00b827304e23b5a00bc2750042005c07886a90d5600fc2158483008e416424b83431e3d011e35486ab002e10ac241802101e2112c820849706863c4201fc05b00f600fa010c01701e21aa435586ad0566008400e827f28560a04071402185660084023829e828b00d40198fae808f09cc00b80f104ea011c3c580e3843601ee03d90431dbd01ee223844b1db9011e78f8f1108963b02010c021056601ec07185fd002e03c40239031089a09cc76f40e380f6411c03d828b200d01ee00b80f100f6112c2248275008e40e203dc07b01c63bb4144901680f7005c07884470bfa011c1398edc808f0bb400b86ab132a0aaa010c01701e20084023844b04e63b4415d8ecc808f011c15d8fdd05163f22023cfc105163e9a010cfb305763f4200bc6f5008e0564138801704be218200bc271008e01ec03b801700421aa4356825b1f923c1c7d382bb114e18e44514047808e0a2c0d140e385160a3476b406b8de61bd43768eed1f363c7c80b876f02da06840c0406599e633bc3278cea808f011c03280f3027208aa032c6a90d4e4872030c6a9288d011e03584450dea1bb41be806500c2082c1f283b50a6e011a032c53706fa405c353806504ca01a409490070bda199c80d40658186405c18d831305461bcc354868f00ca403c98680e308d608fc809406581860a8c379868f0d1a051425f875708d60e3482a404786fa0c6c18a831307860a8c37986f50dda1a3c03081c304160f9411687dd03c605d4284838d1f2e3ba47ba80650fa206640238f1a871b1aa4353848c854709c413a901704e63b5c803844b0a5203c214fc271201d097e14090168407120c81f41a388be403a095c12b0cba193475541539d36133c74e413f88222a4a095c6231d4503c6078884504ca04ac09f94510a92054c31c8cfa82a715240a9829e831b1e8c93b415384be04fc09581530a92) (ReplayFast.packedGroup 6 0xfc0208d30807f00cc01080731a6a0734031403380fa01ec0198395007e14d429582431c0e37b41ce8363015100fe02f807b0a5600fc3218e32807f00cc1ca807b04860e04295805f00c203c420384f500fa120c384803f0f8e1fac16587191016025c12384cd011610ac93886971346397c8a2859f0a1e47e204bc07d00be018407880a903ba398a045c07d00be120c03084cd23dd017e02f803300f615bc1ae8b1681030ddc078406b8e120e540af86911ef5017e03d8dbf0c8236e412b806a807f01ec02f945119aa00fc73386411ce500fe005807b00be33543848033011639ac01f813724960202045c07b0a56017c03d8cd5012e02a4318864100f6017c66a85391cb9017e03d806101e200841328d311a6a181c0458d21086e0dd41b8862123f90086003802101162edc03d805f169614e4129810d0151022e295807a80bf001c045805f00422f145e5807b0c420dc41328bc70cce193490580610119022e01080a28103172c0c140618a7601ea02fc02100c100fe324803e8043008403d808100be02a401985390116043473186430c8a36dc07b8b10811701ec2958081006638cc3228643160603dc6d640818152017c03d807d1cba14ac0868e2c80bf017c0458c4f0066191455b80f70101023630380f08117017c62540818c86309a02fc07b00be16dc02f8081162639a4054942700660e6c2b4817b198d017e02f8e6b00be00cc0408b1901ee147a02fc081022e017c01980f70eb1017e03d852b162202a4581863100bd02061598b1680fb14e403dc22700662c5c0758073826a2eea01fc641163100ce01980730a7200fc0854073807e00cc0398707044d01ce01f807317ca00fc73e8643011a3702039c5390065011e20580f0807f29f40238471007d0186003849c80bb210c3a888390f5650bc9be88af29bd011e2988032807f4edc6ff40338066001c039803f1a6a2f2c53b8ccd03f6011c73e94011c02017411983cf00c239ac23182e9085a02a2030c1392b2640da02ec32326f61c843a4839f10860ba46274047800e2f2c66680331a6a29dc0fd80a9135a044c030403f80660174054803f000e27945ae80730c822f140fd83a303fa2f1c0e68230807f01cc0238641015207ec322807b007e333ca0080b11952148c65c403f8c8618e41d1842d135a01f40408bd9163600fc6e04081827239e203ec0331cda0ba4079407b83f618e43218ccb0eba0c8c1d18255135a1c84089823300f614ac716407baaf637f40908dba80e7398c3c8800704a600cc1848d2d14de02a4731807318920c8c12a842d1cbe0ba4732957b26d214d411984030f5a381a039c0a90372215ca458e6080c7191456840618a6a380202fc2651629017631c8d32808f18e453a4033962e018402380630066017c02e4061830a011e02e800700c20f540198643172900ce023822700ba0f541e7823301521ac4019806902950186320805d000e2f1402fc53100bd0176a3a806100ba16741508033008e089c03494310151018e0238435044d018602e8047044e001c045852300ba011c0ef822680bf011c0c4822680bb011c113805d006601a405480731ce208cc1e793b10212018431c864100c640dc02f407380c2011c11380a9016232e2031c04702fe089a030c05d008e089c31c852302fd01760168047800e14e4295804713ca2d741298bb7179608dc05440478a6a14ec0788061008e172c02e40478a72018429580471c663334aae811314ed018629c852b0c82011c0308a6f0612281c7154061815214e4019852b0c82011c31c806110161e6403185f500e629cc7718a7080e70b2c3cc81132a664ab465c406386f215eca998cb880c314e42958f910b3d011e29a80471c0d01766668a771c020a74735403f8212044c0c38e02806700fc019838500ba00fc003806113ca11b45d3406180ba00fc31c817e80bb018402e803f0272018c0c381090c7207d48118c4c80c70f3c11980070c862e549968c2680c300fc030806301e218442218645156e27241a38af480c704e4031406b8c8a0762031c4430c8a036a030c05d007e001c09c80e9059a08c202ec03f08c6017202fc0b11c5901760038bc5015206242918e2d016214c472e403f806600fc73e84631cd500fe0198e7d007e313c53b8139059a062a01fc007179500ce29c853b01e2001c29a83810a5600cc01f8ba7176e2f2c02e8bc5068a01045e3405d882a02a201fc0330a5600fc023805d1c66313c0f08a7680bb00cc01f852b0152017471681f71cd1017605480330a560e041a2825700ba1914581405d8c62191458a40478a560e0429a8dfb1bda0d147008dfd008318c4054403f8a6a52a429d80f10816190453b8b830642313a019c5350a56001c1298a6f1892381c0f08e2a804318ec9e14017800e2f8a005c0170016008480b400b84f6002a00bc173001700cc00580170d521a9c3568ff5007e4164031813900be011c0208235056a3aa47eb830524620da46a54041802e002c019803f20b2017c13586f50082017416a405f8016403a02ec36f2461010635486a702720e2a019c00b0066416401fc279201d00ce00b803300163fd2019c5e9001600fc020867720ba002c2fe9041089603c423080172b5e011c0198805104e1cb48259325097a224c78b808709062cfa020c5e9007e002c0208265088a)) (q (ReplayFast.packedGroup 6 0x23c0314145a72608e203dc0b500f504c653181131bdd046616883b08207246452c40f982721032071c53300e102fe0068a87001a3844a0080a2814b029408f904f10d20f9a01bc2e9107e1c7403485f2801b003426140238c4e0932006c00d0b9a0ba441c87ab0f322cdc31d802300da4c52011c0230b960cc2011c63b001a173417488390046148c33892e0804718ec98480230b9a0ba441c800d0f561e6459b85cb0c764c5403683308047173417488390596008c078931f001a1e64320863b1c3e00dc08480be806f003431d86410b9a0ba441c8799006e02fe0d68ce8806f1734034800d08fe0ba441c80370ac2100c40b85cf0c76008c07886410d6a20dc4218b370672179c67481b902620e4c074850d1d1d00de00685cd05d220e43cc88370042137c9bd80bf0b9e00da05fc0bf0c82148c2f540bf8b9a0ba441c80210596008c078944908c902ae2b5952507d1008e31d80230a6611f400640238b9a2cdc369856f073602540118f2b037e083c0da80e280472cdc299800d0b9a0ba441c80950736210c3a882cb0b961b4c0848ff7046625141808023028a02f429b8118804707bc108820f00460f2c07a92ad10e1016607c8020809b11ac01040378d6a1172013c3a5069d008e0af826502b2009c0af80070a460ba4420874510721e640f78023004200dc119836d1dc202aa01bc02702be05641b7816700760f3c3e18155043d008e0ac8027144e534c5ad802302ce00ec0af80070a4601a401b83cf0f86158c50a4037834a55840a8836f069a013411e826d04d209bc2948847228e44ac84b916700b207442158037106a1e12013c15f04ba059c0138249062a0f3c049886e804f085c0af836b004605440ac80bf004e13b446183c902d20ccc081858d1d9502fe0af80230da600ac275836b0a5209840788ecb02de20cc1a5402382ce00ec0af852300d205643698023017e25f418a85290c4e4e2c1d481b301e1059e003852302be0ba441c875f02b207bc0b385711f1200840b8816d02e615dc1298e0714f6044c0d44173922a2f8a0b8c2e910720b2c32481710aee275c55881a7160105c632482e910720b2c3cc82531c0e107c4e5416783de05640af852302cd05b655489cc82cf01a4637825304b255a4233415982b2057e294804082b3057c797821104a60c242918e0702b20ba441c82cb0f561e64034820f03de05b4324864702e2059c850806d2b1e34142408dcc82e31e642eb836c82db08440af81ef041e052a0afc1ef02bd0566107821103de00ec0ac864902be059e592821d15a5057eaa982e882b30ba442087450b46052e69d821d1d11051e20380f0828b1ba43c7889503790506373857c80df0c9c0378dd0827f4db47e5413b923e06b40bb87970e52142209ac113123d04be0039168813f159c04f412598da33ac1d58ebc822f0ba4031410ba3e247b42a1915e8137026c60240f59a5218e4693406da6f606b4119806c8017002c07a40f98016051a074c00b063d038e00581c081b7002c0f340d780161b32069c00b2af902f6005924a8177002c3e940b380161952057c00b01f102a600585aa813f002c7c5409780160f6a045c00b0df1022600586a480fb503461f407b8496018a038c04100e201ec02485230da6001c031823302121e245b083bd0da901c602080630466001c125807080f701040758aed0082018c119800701ee0bba031c041023e018c03d81f30dc60e9c092407b8082047c031856f01ee04e400386d30db620e47a7807b28120ec203dc7ab01e60e5436983b105de2cec1ec820f0376174c0bb83ab1582517415e8aba80c70104332804102724c44031807b00fa386461a8e232ade32c203ec04102724c44031863900f70fec41f871d1c3e386c5c58e2680c70104988947302721b5441b923d000e018c007837b13fe2a5c546813f20460cdc7c94063800e010409c93110c7251cc36a883f0e3a1b4c15c837b15262a3c5c58a9a80c3158c0104041808203ca02fc00b01ad0106a23812f00820f3c119841c808304bc031805f0a0604e402083f880bf140c03085150ad6017c03d8b35004101ee2b5805f0a0601ec11d405f81e2018c281805f18c62a2c35b83210db23dbc9b988391082042411987fb0e8a148c98c8e490336008427185611d5610bcab887a680f74a8441b8a3f0a464cc4722807381623372031c20d0a0604ec09c8061099a03c4281883b10821d140318e870b3e151c291842b07220df48f74063862a0acc0cc83c3041e0df40d5918723a60e7406a884b2486072c32d81ff0f260c1a030c0610272018c0378569042a1c2c039810901120c54057839d0536212c2b884d10b6101ce09c806300be140c9d883fc80df002c10a870b072601bc925809514a222549a5827d0f1d018e2818eab0a062cf2030c05f0a0604bc09c806118c60c8435b92b70a62187a030c00b02720e4c02f8503025e018418f802100c620ec81188390f321eac102853108b5018e005805f00c20e4c031831f0042159c7c58f470a0604e4600817d06163de41478f6880c7140c21240618272140c4fe8a87064220ec41c8837247a002c3d586b107260c7c50980211ec62fb41d58c830c66150202fc12f0a064702020c63908e900fe992820280671b241f040218066008403d803f0a7234b201fc07b0a5600cc0108d351a42) (q (ReplayFast.packedGroup 6 0x820a8c4ad004104e623b802081df161c01040eb89d20082074c4af0591038e17d83c0809f006c02740cf88320ab205fc0f7006d029631c801481471b848c1406583f203c202ec3350b92022200ac0cf00a6019400a805d017e147401d841a80bb008c077801501d6017435d80e3014a0e8c38288570372028a071c50b02a614c403240cf80ba008403280cf0a3a02fc29680f101c603a4197812881d3014c0e68036819f019400a80eb00ba033c07480ef03f6148c05f875d014903a602e813900a600dc032801501ee15b429185910e1a2be434c9057202a0f44266828308510196029801501d6017401b802300ca0e8c052406581c603a402e806525061fa4003800f02a24a8c19e834108061a0c1198469146e17f42fc812880cb01744289301039a04a2006c00d00c905b600682a682cf0034117415f801a15420acc00d033d04a6006812882ab00344074153801a141a0a8c00d0c35052e0068f2c828b0034169413b801a3b3a09cc00d267504b60068e56825700346604125801a38fa08fc00d1ab504660068c2e822f00346da40fb801a372a07cc00d153103be0068a9481d700346ab40e9801a3882071c00d1d71033e0068e90817f003472a40b5801a2d02059c00d1d2902c60068ebe815700346f540a9801a33ca053c00d1d3102960068cea811f00346514073801a33ba038c00d18e101b60068a9c80d30034586405d801a3af200bc00d1c4900560068053002a3a44006804107aa487200ac00d00462a5475c8ceb002a3af42ce8237002e395200ac00d00a60e4c75e89b719d601747108023152a001c007861b1d72379c321921d01d2211c2b1868b002a13a4476813b073a0494031d4f1290d017600683ad001a33ac6f3800d152a120c29185310029014e00692d0808300346f34037801a4872011c00d0759005e0068e9100423af454a8007001e12946344015801a3ae475e8e91019e3952006c01500ba01c40068023002a199400b4023802e0054211947105d220e43cc80070da608cc12880ab02120eda006c00d15d9005ea23800d801a0f3c1258dd0801b005429880e30a66148c011824b046603c4132800d048a001c17488390f320db44208745002e4dec19d8cbb19b21a0c01b4017802e003403180070e4e168a011c01500a60054071807300820acc12e80230156023c139827500d9008e00a80e306de01a429980f10da61414011408f802a038c12e804106de14cc03982e9107e1c6403480f10da602ac20186270522016c22a402382d6008a039c01504ca038a036c01501c601a429980f10906018c1b7838f0e2613fa031c08f0c7e01cc031801500ba01c417488390f561e6400b8007001a02940538b7700da2b52053c073014a511c02e808f00c600540388069000e03ec31c8212814b023c039800d2661023e00b8073001a018c00a805d00e201a40038d47001e023c59480fb19b5023e039800d183901ee095815280e7005403180a504a20904211812d0155018e6e880eb15d901762998014802f017417488390f32005c00a80070da60f6408c9446802f005c02ec0e30029005e1c98315002e08cc45f4017927a010417488390f3200542918007001a0db402e937b1772005c058821280bb010400a8523001a32ec0398ce08083029c00ac05d0da60054149807b008219fc292870c8083017400a8063027208e41bd80eb27260104534863914cd010602e8015039a161412580b50526045c41c82cb00c608e403d836f0de21b9c36984db24e6100c97a85b3105e14f4054833923490056031805d04720034047839b00820ba441c87990f5602cc0a28109002a0254795806d03de083c0ac814b01de32ea00ac01517a202fa00ac041016600541748dc50a5221043a2859f0af6566c059804105d221043a2800d0a8e167a05fc00d1d550056059808f0da600540ac853c802b018c02080b301e202fc0a2810905d220fc38c883706de01a400686d30802016c0798407002a1ac46eb40f388aa03c200ac00d080e326c11c8115021e0174159800d080a101c27b89532a7a089400a40bf85d220e416587990472003419d937b0d0a13e42038c9a8167023c02082e910721e6402e8239042202cc1a081090bc902ce047804106de018c02e8069056608cc05980bf090602544a2827509fd02fe1b7853700d21b4c21580bf297e47ca05fc2e910721e6429b80f100ba0e6c2b4806f0f5601a411c800d080e375c6838481193502ce047805d0b8a3742020c0f30082023c02e8007001a083416782c6811f02fc09c8007001a18e41fc406380ba018c03d867f06520174031807b039a023c03f86c2811f21c41d18cb30c7232c2031c00d0861017609c806305d220e402e82330f3208e49bd83d880bb2ceca23805d0da6023c05984410d3e1a8407c836f1a720e7453f884a81f3511c08f808f00ba1b4c1f940b3a88e023c08f805d0da60fcca23811f00ba023c7a78403204e00842b182e910720b2c27c84d92a4618b42138b3b0da602cc60294e10ae24d0c0d24063a88e105c031405d967604e4a23823900ba018c1198e7107b101761ec805d06d22cec09c883b10721e647a7823926f654cc11981e901f21eac3cc8395042a0f7c2a6405d967604e441d88390f3208e432c83d9074608049da832326f6081c315805c81f308e420780f880c7) (ReplayFast.packedGroup 6 0x3f3c384828d13c63354a234045801a1c24789808f288d010e00b81508037001c016801b004a04f2014c2351666567c55e4003841e000a00ec6b90d760fc2007c6210019000e001806300e6133400683950e120fac007806304fe0a04020400f801a0e5438483eb062a00340018709072a0f941f582f1001e010c06f816b036e02841468079018e3f3c14d400f801a018c0169451001e188466a8295132a0bca007c063000601cc266802d08e5000e006853b001a01b42b783950e120fac1f28007005a14e4048800300d60274061848503c628740b5800f00520a0412d801d0bc60112014c00d0e12000c1ca83e5013a078c2b7800f143a05ac29c848501860164a2883eb005a09d46618029132a01160cb8044813b00343848059072a160202cc00d0e120e541f5856f1f9e0a3404e8f04801f003438480588013003429d800900a6001c0078b930c862ef2007c00d000e0024a28802d001e027c5cf8b9103862e6a04fc00d000e14e4129800f28a200b43218bb117ce1afc0bd92870af62fd2007c00d28a2001c29c8253005a003c0528147175a027c5d840a5800e094c0048b9f03ee2e8a004c007001e18e400680070012003c035935e80db003438481410179002600480638a760032011d451001900260069451001a014c003806d014a008c031800907aa4b9c129806101522f0433183f08153001c0538beb03ee003a031c02300da018c029800717722f6c5f18631127a094a011c063000e2f7c00680a500da014c003800907aa2ef44f78be717ea4b9c12986bf0af6018401187f30eca0b2c3fd880d03364ab2053c5730d7e05ec7dc40a580da018c0298007005a2e945d58bad07aa2ec4129809f8c622ed2036c053000e00b40368ba5175a2ec45da863100e6094a036c06d0806018c029800700e6094c0478bb917be2f6c3188be2811f00347bd862127f901b6003807300da094a039c539001901b60368053000e2f045fa81c317d501b6029800700da182c1cc406d800e1802031c00d0a7619040068007070214e4129802d1762011c036861d001a001c1c0802d1762011c0298bbd09b613e43f5871900c62f9c038c17b031501b6006802d000e2ec40298bbd0e12260c1f08bf517ce1abc034c57b0349018e00680070bfa0e5c0b9898317cd014e295800c8093505c5444045835a0114024817f02be41e2024d2210a8645ba022d0a702fe488a00bc017021501060de91f880770184973402d8a6a0032010c4850266048a00bc4fd030a06fa00ac61d001b00b4020800d00a606d400b8523002a18e40104037815a19d45e44021804204b2006c0170a62005c291803b006e0034092812d02da012432280bf00d100360068017006e0114053946f02ee05f405a81e500d90116006803b008a0294059404581b201c40fb8014801b005c2918309025602a400680ac806f014c01d8155009200dc00b80f7030e0c9402281391739012600b852301f6023c0248643016204b406c80708093005c29181170156036408c4045802e15ac29989590092033c5ce403b84ca0df400b8667028a14cc01d82f5002e0bdc13781208077005c299802d028a199c1be848e805b14c400b402382f61efa00bc041002e00da010c0730166047c022814b0eb9005e01680a500c6008c07c8017004201cc0be8167026900860ac805300760024052806300460184587807301d603e400b81670e1a04d4077802080c7014c05280b10012027c05980070762008c07c801702aa056400a834900e61a2ca9984a50f2e0184075923d01ae04a409d94291eaa15c41ce804d0272018a06bc0eb0b7e06e406b862d027207b20acc0a500e60294011812d014a005c00383b102b255720e1d2732abe07060bd808d0315013e21585d50842187436283e10bf61bc40279122837f47ec8b0854323ed060e137817986e614e47e7853528221bc40bc909723fa06140de91f3099a120c24b9103006a47540c191a7037e47540c191a7049613fc1308a09093d06fe24b800728561d8400e4035899a120c17380e7018a00d20c1d103057e13fa0bcc37302f206f41b991f882f314e41b98fcf099a120c0bc908f02fe47ac24b90fb037e031405c8183006b00d418e41bf899a05fc8f5849721f6120c1738183a3a20b0c1a141798a72133424183730a561214a8081810306423484a8497091641b4848826503820fc40df850f13da41d40bc815d02c61cf4838903f20f507062f6909905fa208a0dfc3f10afe2db20ded2050306424a037c06f224906e607581f0836b029405841b3a3be06148f041ada2ea48ac2a19228835341cc8998183225d057e8528543214d023e0af808e81f703ec32180b2834b05ec943400b801608f20c9c1a5240101160398167000e047c02282b882bf190c03940b5816a1914058413fa3ea06148ff406fa0e2061489340138a72004a02fc0471419004e2988013000e24f40af864502b1004e084882d00de1c2c2b48215035216c41ca81bb00be05dc0c992dd0022078c9b783b30ab604fc9ab801283531c2c00141a7a1fe474c15f91a4834b480c2a1916283471b9c7f9419f87e20e5c723402182ee0082078c45101e1062e22780f08313114c0784185889203c20c1c44b01e1060622380f082ff1134078417b886e03c20b9c60d01e105c629f84f282a714fc97840218a12)))) (q (q (ReplayFast.packedGroup 6 0xc703801103de14ac00b8009186e37cc7138f27075632ca004c00d04ae01cc01680031c0e14ac00d4003801a000c2958009003e095c31c94988013003400f8f7b0d261884014801103de00ec0068003003e095c310801102d201cc0118013008a01aa001c00d003e3dec34986210022000c01481ef0a56005c0398009007200ecab68c590642506419f403b8af61684405895524f100e60068f7b0d2618842e58017000600245348c43064201a4201805c803f0034295801f007217ac7234039803e00a400881ef0006002426d80390af6168440582cb24e64c840238a888073005c03980230012004c7438c591d1613ecacf87e4803f007c3208038803f003429580732b3a0034014852b00460fc43298049003a00440f7801f0c8220243218137007636ba024c00d005200440b4816f03de14ac0398003001200b40a38047007238e46d7813100b20c341ff803a80730034014801103de01cc01180491d0600e43b88f268093003426d80290a56008c00e86310ca6004c03684fb1106287a014c00d002205a40b7852b005a01cc00180070092018403885950386100c0a380471d12187c6eb8029014e0c3401d4071804619047504061801a01242958017004600246398eb51d56396419086c1008e16d44ee4049801a005c00180090c423dec349808f0806012454d806118e50126006852b0046023c20182570c4200440b48073003e004c7468e41008b02340bd9130803f003400881ef0a5600246b980448023003429580110806007c023804900d3000c00b8009011e2a2463081e11c8d01260068011003e011c20180490e123c4c2958029011e01665828039804618c45414029811e2baa00fc00d00921c24789852b005a00a400dc01f005a006c01c4029801a00b400884030e123c4c57e8649011e384a008c00d005200b400887091e262bf431f8e1e8053003401687091e2600442958039001a0124008802d0e123c4c00f801b805a008c31882c48023003402487091e2614ac01180030022006c4bc86af005201145478a6900d22a6a022c003138e008c00181c30c8a273a014c00d0092004400d89790d5e1c24789852b002e008c00495410f5a0b2c190880b005219142cf8ab50af62afa014cc7318ca01a4621401b801a14ac00b8023001217f4310801b02261eb440c8683064217646318c3f18ba18c4630401b801a18842fe852b005a008c001801b151e00a4081401b801a188401180030c822a14545863114c5004600687091e2614ac01680230006001c00d80110bfa18844f5802924e631e408140298fd61c640388c7c802308cc00b8023005a011414a8011132a020200dc2330012044c022802900b2006a014c00d0012044c43986852a821fbc3a4954b0fca1c24789852b002e008c310807d0052070c3208c5c805300a4630401b802e008c001817500360a5202cc15d02ca0162024c00d0e123c4c03686210026005c01180030092016400d8295046601e4201808e80f3003400180732ada00b470380130a56005c01180090a021eb43f583210e3230f462a81c118b101b6039812680b300440d44049801a14ac00680730e123c4c0248621024d0126006805b0e123c4c039802300f21fac0368719009238f4745805902f6100c078407980e600b470380130a0213ec201804709b6016471c406d80e600b470380230fd61c64035808d01e60624201804702f6023c71c406b8c8a2c7a030c32100bb50643d64059801a4ff44bc4049802e01cc0018009005a381cab68c591d0e38f42498b22808b004400680030e123c4c9a6816502d60f0c8949187228a43fc0e381a1019a07fc0418772802f0034001870907860d347e786250022016402e8049002e461c0228165051a0a1c9a6914521fe069c39b4045a30e424c0ba878d070d005e00680170e12189400880448093003400b87090c4a0044789804582de020200bc00d0e12189400890110006005c1c992e71e260c54498821902de060c16e4017801a1c2431280110a56008c8fc802d00ba004c0018049002e0b7c3228044802f003402e801319aa008c00180090c82044c00b8a850c622a2a024c00d0e121894008852b004647e402e8cd500060024016832d0226012202ec00d00b21c2431280112251016600687090c4a004466a8003000e00b45a18413001a14ec0b58080808b2bf45798b01046e2b1200bc00d001200b429581308027004c0018009005a381c089956c80230034022816f00220d8466a8017288d0046006804501ca16bc26a84b5018a05bc266870904120f8c0089447001a5144310808f11f2125404b4017801a01142d780e50006156426a84cd090a12d4973849500c2054c00b404580e600340018709099a12140228495091601642c082090dd606ac23d82e7100e0314a28815100ba25e4349806b0cd2155a035c02d0bc6099a02ec00d28a2001c01686dd0c42034c21085e300ba14ac0b84059801a1334022849512b2125c24280030d923f3c02c836125ce01e417381ab00d6176c316808906ae01b4082818e80d706ac001802d0842178c0c782a900d501e60068003099a011424a805906c24b9c7e786c90916125c24280c5096e1554403827500db000c003802d00d617742ed807507a6067420489d080d7000c003802d0842178c45587ed033a01d4ad04059801a) (ReplayFast.packedGroup 6 0x534003805b0122003c01b802d002601bc1c4872b0e5a1d4c992903f013a120c002805b030a43e4ac4849923da010c04589ed03620642004c4a70e36135406e9104800f018c0038b5524ae005a003c667000e09b4003800300c60032003c00300c6001c13982750121001e0318007001242648eb816502d605bc8a4912d231a03b406a827b2416000c8a49209069a47fc08380e900ba0c0c0cf4009800e000c1a68009212a422425982e50016058c1ad907b211603540e5873f078a0b6c0d783d6801700b403190750016007c846400b83aa015c17284b300060d34215908f0a1e052492e8fb105f241b424b855e80134e340048003182209ec0194009a88e001e001806900c6003c03e80912aea0594033816b04c2155c1af807100da026a001c00b02ca01cc00a80110016014c0ae816301fa000c1cd81bb0ade3742001c00b00a605740168063002a005c00182090842001c32080790141001e00a8007001200640238039002a001c1298e3d1502044426d83648033009c743401580160594008824b2622003c08d401180e6004400794468023014c005808302ca058c0318011002a00ac1738040802b002c0ab80ff0202005400c809701b601aa00cc00b02ae0094031826701c602dc3fa83af02f6022200ac0630016001c0b2801102ae1b2c00b80b700460a42008c4850081002e00a800b00224c4404385bf0dde1b9c032807304c609b400b84cd090a236c03b806b015e54bc0ba40158016004400785bf24f2115c00b401180c6002c0078073002e50dc05b8266801701cc005801500c6014c00883f100ba00647238c3f0ca60e9400b80b70412208c8f440198c8217aa008c073002a00640058053003a018c00380110042094c1d081110642136c0bd805f02220c847438985014602343298645022a043c41584390ca10086008857b004218c40bd92872a8e011c3a08c6110aa5102010c03b021a3172008c0110042011401dc04719a100862bd863102f6008402c401180c20144008803c8043011c9434019802a00b40398e070016014cad6809f0c622bda00ac0150032014c724401980a6190472c4015805a050cad58019064201cc031801502f600ec0e18017041200848f0403b80be3aaa00cc007003100560058f508023136c00385b5008e1904939804928461f92005c0631ba200b4008807300ca005401f86ef12b2005c24280b7288e002c18b88d3009e0582005c09500ca005401f86f10dde1b9c00389450776092401d8f2b023a0cd4005403b80ca05a4a9783c702b602ea011c0e7009500460088007004600b401d8053004e00240238039807233445de8a69184a310a01cca9b00722fd49898e58807701cc0088017011e121402995010c82020401d9139230646242878b04807707ec56d4027814a0162011c07300ca005401f80530dde005c2429501016e00ec4ac80110de204bc9ab938d004e01fc03d869f017212d40268807005a008c02784a30126093c084867d167901ee1738bd709a900ee0978641004f0044029807b014a00ec54d8a0114d215ec1908026814b2a246308e470bc23aaa01dc05304763d7c31d85e11ca500460398063005a0444029800704a6381c00883210076190428a403b80763a1c71e80471db60632051cc53272238e2050c1b32115027ead48e0e813b47fc00f91ea809b1214a8084d5096a013204cc5730afe004203bc00f01c1008603b804700f1000e0018020801b060c0064035800600d204bc1a3001902460bc800c809f013c006403380660032047c003026502260018098810f1a5c006408380061962040c003038901fe0ca800c80fb163c006407b80064b2a03cc003122101de001862e80e31f5c006406d80064f4a035d375001901a6364800c80cb1b140064061800634f202ec00301e901660018d4880a3000c69d404b80060c72024c00316f901160018d44807f0f84006403d8006304a01dc0031a8100e60018d5c806f1b7c00640319c9215dc71c402b8006145a004c00914b100a61c1800c804700245294017801a14ec00b826d04de010200bc02304f6005c902802b001a09ec362826500ce14d4808800701a6217a00bc00d0006008c13991d302de461c06a8165228a071c0b5912901da015c13d9205234a00a41a6941104c20a14377875524ba4c9482490ff006248048fc84a900a203241a982e3240e46f48f2866f27aa005a018c00d0a6a3bac015d1ef030247e2014c00d01aa469401e92050a6a48c48de91f904460b840c0894f23de48044ca8eeb198643fc06091e4804700348d285352126010413a861d0c42474cac8872b0e5a1d4c99291f90102108421585e30906021c87f8077009610bc015920107da12a423780230cce48c41a8402384c20ac43338350803f01ec023807e8037003406880310c4238c4215803f0e59005e0c981508027003403285fd0dc2028c0ed81852301004674b86391d25002600685390652000c4388e0703f600243ae80371965002600188710012014c618800704ca37cc5d283f11bee09546534009801200440298df6802300440398e068023000c43894330f7648f4a4580531be100260298df2800700341bf800d0a7600b40018011001211e2008c00d001200b403980031c0e00440f7852b0e1237cc7138e131e4e19241ce83e315f900260068073005a)) (q (ReplayFast.packedGroup 3 0x15402d8035005e032c3dc872b0e5a1cbc96b9325010a06640478013001a450c8fd91d103aa0322006c003069a06148f891410a1e2dea005d0f9030a43ea004c063099a00b42f184970916002c86590fb00061214a80910103aa0d34004850f1fb61f7a005c063099a125c24180b700b6000c01a8343001a0acc15580748003000c031800700b60244007802d029e05740b18017099a02dca8084831046002c24b848b07ba000439587530022002401a8343001a0acc9b68074801313342418009220243f41fa89ed08de026431d80308023449c8c1801b21f5002e00b800300c602dc41184cd0906053ca80816302ba) (q (ReplayFast.packedGroup 1 0xa000c053002e00040018063000e016c048800f006e001426680b7090a54044118009027e003400595890932010c04581b1100d003638d84cd0906) (ReplayFast.packedGroup 0 0xa4039800104ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35082 : (runProg 6 (evenMask 217) (s35082,get4 s35082 0) p35082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h64 h76 h83 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u19 := (R u83 Z917 83)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have good : Claims4 f s35082 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,Z6532,(R u1 Z4 1)⟩,⟨(R Z780 u12 12),(R Z4963 u120 120),(R (R Z7754 u28 28) u40 40),(R Z780 u12 12)⟩,⟨(R Z1706 u99 99),(R Z5425 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2668,(R Z5765 u120 120),Z2668,Z2668⟩⟩,⟨⟨Z267,Z4195,Z6791,Z267⟩,⟨(R u84 Z1009 84),(R Z5039 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1923 u117 117),(R Z5515 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z5837 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4379 u93 93),(R Z6998 u28 28),(R u65 Z428 65)⟩,⟨Z1182,(R Z5276 u127 127),Z1182,Z1182⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5598,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6048,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z4647 u127 127),(R Z7445 u28 28),Z620⟩,⟨(R u76 Z1439 76),(R Z5351 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2420,(R Z5686 u127 127),Z2420,Z2420⟩,⟨Z3496,Z6304,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,Z6572,(R u65 Z29 65)⟩,⟨Z811,Z4981,(R Z7803 u40 40),Z811⟩,⟨Z1754,(R Z5450 u117 117),Z1754,Z1754⟩,⟨(R u84 Z2707 84),(R Z5784 u117 117),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4239 u117 117),(R Z6858 u40 40),(R u7 Z305 7)⟩,⟨Z1044,Z5196,Z1044,Z1044⟩,⟨(R Z1974 u118 118),(R (R Z5539 u93 93) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2962 121),(R Z5856 u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4424,Z7073,(R u76 Z470 76)⟩,⟨(R u57 Z1239 57),(R Z5294 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2271 108),Z5617,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3333,Z6100,Z3333,Z3333⟩⟩,⟨⟨Z663,(R Z4691 u127 127),(R Z7523 u28 28),Z663⟩,⟨Z1555,Z5371,Z1555,Z1555⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5706 u120 120) u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3572,Z6356,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R (R Z6634 u40 40) u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z5003,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,(R Z5477 u117 117),Z1790,Z1790⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z5801 u127 127),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4279,(R Z6896 u40 40),(R u71 Z330 71)⟩,⟨(R u54 Z1089 54),(R Z5222 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2024 u99 99),(R Z5557 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3033 57),Z5954,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z509,Z4464,(R Z7249 u28 28),Z509⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5312 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2308,(R Z5635 u120 120),Z2308,Z2308⟩,⟨Z3384,Z6176,Z3384,Z3384⟩⟩,⟨⟨Z704,(R (R Z4727 u120 120) u127 127),(R Z7650 u28 28),Z704⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5389 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z5730,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z6394,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4064,Z6702,(R Z164 u20 20)⟩,⟨(R u84 (R u83 Z948 83) 84),Z5022,(R u84 (R u83 Z948 83) 84),(R u84 (R u83 Z948 83) 84)⟩,⟨(R Z1867 u99 99),(R Z5496 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2840,(R Z5819 u117 117),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z367 71),(R Z4315 u93 93),(R Z6941 u40 40),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z5255 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R (R Z5576 u93 93) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3117 108),(R Z6004 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4551 u127 127),(R (R Z7355 u28 28) u99 99),(R u76 Z578 76)⟩,⟨Z1421,(R Z5334 u93 93),Z1421,Z1421⟩,⟨(R u126 Z2380 126),Z5658,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z6236,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4941,(R (R Z7734 u28 28) u99 99),(R u71 Z742 71)⟩,⟨Z1653,Z5406,Z1653,Z1653⟩,⟨(R Z2608 u118 118),(R (R Z5747 u117 117) u120 120),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3666,Z6492,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R (R Z6544 u28 28) u99 99),(R u1 Z11 1)⟩,⟨(R Z784 u12 12),(R Z4967 u93 93),(R Z7767 u28 28),(R Z784 u12 12)⟩,⟨Z1724,(R Z5429 u93 93),Z1724,Z1724⟩,⟨Z2674,(R Z5771 u120 120),Z2674,Z2674⟩⟩,⟨⟨Z287,Z4203,(R Z6829 u28 28),Z287⟩,⟨(R u84 Z1013 84),(R Z5044 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u54 Z1934 54),(R Z5519 u93 93),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2949 121),(R Z5842 u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R Z4391 u93 93),Z7003,Z440⟩,⟨(R Z1205 u20 20),(R Z5281 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2187,Z5603,Z2187,Z2187⟩,⟨(R u126 Z3303 126),(R Z6064 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z629,(R Z4663 u120 120),(R Z7450 u28 28),Z629⟩,⟨(R (R Z1469 u30 30) u61 61),Z5358,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2429,(R Z5694 u117 117),Z2429,Z2429⟩,⟨Z3522,(R Z6312 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,Z6592,(R u65 Z33 65)⟩,⟨(R u83 (R u65 Z840 65) 83),Z4986,(R Z7835 u40 40),(R u83 (R u65 Z840 65) 83)⟩,⟨Z1758,Z5458,Z1758,Z1758⟩,⟨(R u54 Z2722 54),(R Z5788 u127 127),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R Z6876 u40 40),(R u7 Z310 7)⟩,⟨(R Z1070 u93 93),Z5202,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),(R Z5543 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5860 u120 120),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4439,(R (R Z7132 u28 28) u40 40),(R u76 Z477 76)⟩,⟨(R u57 Z1254 57),(R Z5299 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5622 u120 120),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3341,Z6116,Z3341,Z3341⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4699 u120 120),(R Z7530 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1564,Z5375,Z1564,Z1564⟩,⟨Z2489,Z5715,Z2489,Z2489⟩,⟨Z3589,(R Z6364 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z6652 u99 99),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z5010,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1822,Z5481,Z1822,Z1822⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5806 u127 127),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z334,Z4288,Z6905,Z334⟩,⟨Z1105,(R (R Z5231 u93 93) u117 117),Z1105,Z1105⟩,⟨Z2069,(R Z5561 u93 93),Z2069,Z2069⟩,⟨(R u121 Z3048 121),Z5968,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4488,(R Z7256 u28 28),(R Z518 u12 12)⟩,⟨Z1339,Z5318,Z1339,Z1339⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5640 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,Z6190,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),Z4929,Z7657,(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5393 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z5735 u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,(R Z6454 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4072,Z6712,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 (R u83 Z997 83) 84),(R Z5026 u120 120),(R u84 (R u83 Z997 83) 84),(R u84 (R u83 Z997 83) 84)⟩,⟨Z1885,(R Z5502 u127 127),Z1885,Z1885⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5824 u117 117),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z386,Z4335,(R Z6975 u99 99),Z386⟩,⟨(R u7 Z1145 7),Z5262,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3198 126),Z6018,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4584,(R Z7361 u28 28),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u84 Z1425 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2390 126),Z5666,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,(R Z6256 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),Z4946,(R Z7740 u28 28),(R u71 Z749 71)⟩,⟨Z1657,Z5410,Z1657,Z1657⟩,⟨Z2613,(R (R Z5751 u120 120) u127 127),Z2613,Z2613⟩,⟨Z3710,Z6500,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R (R Z6552 u28 28) u40 40),(R u1 Z16 1)⟩,⟨(R u76 Z797 76),(R Z4972 u93 93),(R (R Z7777 u40 40) u99 99),(R u76 Z797 76)⟩,⟨Z1739,Z5435,Z1739,Z1739⟩,⟨Z2683,(R Z5775 u117 117),Z2683,Z2683⟩⟩,⟨⟨Z291,Z4219,(R Z6842 u28 28),Z291⟩,⟨(R u84 Z1022 84),(R Z5050 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1957,(R (R Z5531 u93 93) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2954 121),(R Z5848 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z458,(R Z4404 u93 93),Z7024,Z458⟩,⟨Z1210,Z5285,Z1210,Z1210⟩,⟨(R Z2210 u44 44),Z5609,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R Z6074 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z647,(R Z4672 u127 127),Z7466,Z647⟩,⟨(R u126 Z1539 126),Z5363,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2448 u127 127),(R Z5698 u117 117),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3547,(R Z6324 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3839,(R Z6602 u99 99),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4990 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z5464,Z1762,Z1762⟩,⟨(R u54 Z2729 54),(R Z5792 u117 117),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z317 7),Z4256,Z6887,(R u7 Z317 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5207 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R (R Z5865 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4444,(R Z7156 u99 99),(R u76 Z481 76)⟩,⟨(R u121 Z1276 121),(R Z5303 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5627,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3355,(R Z6144 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z686,(R (R Z4711 u117 117) u120 120),(R Z7633 u28 28),Z686⟩,⟨Z1578,(R Z5379 u120 120),Z1578,Z1578⟩,⟨Z2504,(R Z5721 u117 117),Z2504,Z2504⟩,⟨Z3595,Z6372,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z6666,(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z5014,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5487 u127 127),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2828,(R Z5810 u127 127),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z339 7),(R Z4299 u117 117),(R Z6922 u28 28),(R u7 Z339 7)⟩,⟨Z1116,Z5239,Z1116,Z1116⟩,⟨(R Z2079 u120 120),(R (R Z5565 u93 93) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3069 u127 127),Z5982,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4512 u127 127),(R Z7310 u28 28),(R u76 Z529 76)⟩,⟨(R Z1364 u28 28),(R Z5324 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z5644 u120 120),Z2336,Z2336⟩,⟨Z3417,Z6204,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),(R Z4933 u117 117),(R (R Z7690 u28 28) u99 99),(R u7 Z720 7)⟩,⟨Z1637,Z5397,Z1637,Z1637⟩,⟨(R u54 Z2572 54),(R Z5739 u117 117),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3645,(R Z6466 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4089,(R Z6738 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R u83 Z1001 83) 84),Z5030,(R u84 (R u83 Z1001 83) 84),(R u84 (R u83 Z1001 83) 84)⟩,⟨Z1897,(R Z5506 u120 120),Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5828 u117 117),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4356 u117 117),(R Z6982 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5266,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z6028,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4608 u117 117),(R Z7382 u99 99),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 Z1429 84),Z5343,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R Z5671 u127 127),Z2401,Z2401⟩,⟨Z3469,Z6272,Z3469,Z3469⟩⟩,⟨⟨Z761,Z4950,(R Z7745 u28 28),Z761⟩,⟨(R u1 Z1666 1),(R (R Z5414 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u19 19),(R Z5757 u117 117),(R Z2635 u19 19),(R Z2635 u19 19)⟩,⟨Z3716,(R Z6508 u99 99),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R Z6564 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z802 76),(R Z4977 u93 93),Z7795,(R u76 Z802 76)⟩,⟨Z1746,(R Z5439 u117 117),Z1746,Z1746⟩,⟨Z2695,(R Z5779 u117 117),Z2695,Z2695⟩⟩,⟨⟨Z295,Z4224,(R Z6847 u28 28),Z295⟩,⟨Z1028,(R Z5054 u120 120),Z1028,Z1028⟩,⟨Z1965,(R Z5535 u93 93),Z1965,Z1965⟩,⟨(R u121 Z2958 121),(R Z5852 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4412 u93 93) u120 120),(R Z7058 u28 28),(R Z462 u12 12)⟩,⟨Z1222,(R Z5289 u120 120),Z1222,Z1222⟩,⟨(R u108 Z2222 108),(R Z5613 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3323,(R Z6084 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z652,(R Z4681 u120 120),(R Z7481 u40 40),Z652⟩,⟨(R u126 Z1545 126),Z5367,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2452 u127 127),(R (R Z5702 u117 117) u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3564,Z6340,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z6622,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z4997,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1779,Z5471,Z1779,Z1779⟩,⟨(R u62 (R u54 Z2774 54) 62),Z5796,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4267,Z6892,(R u71 Z322 71)⟩,⟨(R u54 Z1080 54),Z5215,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2013 71),(R Z5551 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),(R (R Z5869 u117 117) u120 120),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z485,(R Z4457 u120 120),(R Z7192 u28 28),Z485⟩,⟨Z1296,(R Z5308 u117 117),Z1296,Z1296⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5631 u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3373,Z6162,Z3373,Z3373⟩⟩,⟨⟨Z700,(R (R Z4719 u117 117) u127 127),(R (R Z7645 u28 28) u99 99),Z700⟩,⟨(R (R Z1601 u93 93) u127 127),Z5384,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2521 57),Z5726,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z6380,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R Z6682 u40 40),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R Z5018 u120 120),Z910,Z910⟩,⟨Z1856,(R Z5491 u120 120),Z1856,Z1856⟩,⟨Z2833,(R (R Z5815 u120 120) u127 127),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z362 71),(R Z4304 u120 120),Z6929,(R u71 Z362 71)⟩,⟨(R Z1126 u118 118),(R Z5244 u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,(R Z5572 u93 93),Z2083,Z2083⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5992 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4540 u117 117),Z7342,(R u76 Z573 76)⟩,⟨(R u83 Z1375 83),(R Z5329 u93 93),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2345,(R (R Z5649 u117 117) u127 127),Z2345,Z2345⟩,⟨Z3427,Z6224,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4937,(R Z7698 u99 99),(R u71 Z733 71)⟩,⟨Z1642,(R Z5402 u127 127),Z1642,Z1642⟩,⟨(R Z2584 u58 58),(R Z5743 u117 117),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3656,(R Z6476 u40 40),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4111 u120 120),(R Z6774 u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 (R u83 Z1005 83) 84),(R Z5035 u127 127),(R u84 (R u83 Z1005 83) 84),(R u84 (R u83 Z1005 83) 84)⟩,⟨Z1919,(R Z5511 u93 93),Z1919,Z1919⟩,⟨(R u54 Z2891 54),(R Z5833 u117 117),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4368 u127 127),(R Z6993 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5272,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5591,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6040,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z605,Z4624,(R Z7401 u28 28),Z605⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5347,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2405,(R Z5677 u120 120),Z2405,Z2405⟩,⟨Z3489,Z6288,Z3489,Z3489⟩⟩,⟨⟨Z773,Z4956,(R (R (R Z7749 u28 28) u40 40) u99 99),Z773⟩,⟨(R u65 Z1694 65),(R Z5419 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u83 Z2657 83),Z5761,(R u83 Z2657 83),(R u83 Z2657 83)⟩,⟨Z3733,Z6524,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R Z6536 u28 28),(R u1 Z5 1)⟩,⟨(R Z781 u12 12),Z4964,(R (R Z7760 u28 28) u40 40),(R Z781 u12 12)⟩,⟨Z1712,(R Z5426 u93 93),Z1712,Z1712⟩,⟨Z2669,Z5766,Z2669,Z2669⟩⟩,⟨⟨Z268,Z4196,(R Z6796 u28 28),Z268⟩,⟨(R u84 Z1010 84),(R Z5041 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R Z5516 u93 93),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z5838,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4383 u93 93),(R Z6999 u28 28),(R u65 Z430 65)⟩,⟨Z1191,Z5277,Z1191,Z1191⟩,⟨(R u108 Z2166 108),Z5599,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6056,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R Z4648 u127 127),(R (R Z7446 u28 28) u99 99),Z621⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5355,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2423,(R Z5690 u120 120),Z2423,Z2423⟩,⟨Z3517,Z6306,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R Z6576 u99 99),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z4983,(R Z7809 u40 40),(R u1 Z817 1)⟩,⟨Z1755,(R Z5451 u120 120),Z1755,Z1755⟩,⟨(R u84 Z2708 84),(R (R Z5785 u117 117) u127 127),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4240 u117 117),(R (R Z6864 u40 40) u99 99),(R u7 Z306 7)⟩,⟨Z1046,Z5197,Z1046,Z1046⟩,⟨(R Z1975 u118 118),(R Z5540 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),(R (R Z5857 u117 117) u120 120),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z472,Z4432,(R Z7128 u28 28),Z472⟩,⟨(R u57 Z1242 57),(R Z5295 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5618,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3335,Z6104,Z3335,Z3335⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4692 u127 127),(R (R Z7524 u28 28) u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨Z1557,(R Z5372 u127 127),Z1557,Z1557⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5707 u127 127),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3574,Z6358,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R (R Z6636 u40 40) u99 99),(R u65 Z62 65)⟩,⟨Z897,Z5005,Z897,Z897⟩,⟨Z1791,(R Z5478 u120 120),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2786 54) 62),Z5802,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4280,Z6898,(R u71 Z331 71)⟩,⟨(R u54 Z1092 54),(R Z5224 u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2057,(R (R Z5558 u93 93) u127 127),Z2057,Z2057⟩,⟨(R u57 Z3034 57),Z5956,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4467 u127 127),(R (R Z7250 u28 28) u99 99),(R Z514 u12 12)⟩,⟨Z1336,(R Z5313 u93 93),Z1336,Z1336⟩,⟨Z2310,Z5636,Z2310,Z2310⟩,⟨Z3385,Z6178,Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R Z4728 u120 120) u127 127),(R Z7651 u28 28),Z705⟩,⟨Z1606,Z5390,Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z5731 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z6396,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4065 u93 93),Z6704,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 (R u83 Z950 83) 84),Z5023,(R u84 (R u83 Z950 83) 84),(R u84 (R u83 Z950 83) 84)⟩,⟨Z1871,(R Z5498 u127 127),Z1871,Z1871⟩,⟨Z2849,(R Z5820 u120 120),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z368 71),(R Z4316 u93 93),(R Z6949 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z5256,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R (R Z5577 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3119,Z6008,Z3119,Z3119⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4555,(R (R Z7357 u28 28) u40 40),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u84 Z1422 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2382 126),(R Z5659 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z6240,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4942,(R Z7735 u28 28),(R u71 Z745 71)⟩,⟨Z1654,(R Z5407 u127 127),Z1654,Z1654⟩,⟨Z2610,(R Z5748 u117 117),Z2610,Z2610⟩,⟨Z3670,(R Z6494 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z6546 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),(R Z4968 u93 93),(R Z7768 u28 28),(R u76 Z790 76)⟩,⟨Z1726,Z5431,Z1726,Z1726⟩,⟨Z2677,Z5772,Z2677,Z2677⟩⟩,⟨⟨Z288,Z4204,(R Z6839 u28 28),Z288⟩,⟨(R u84 Z1014 84),(R Z5046 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1951,(R (R Z5520 u93 93) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2950 121),(R Z5844 u120 120),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z446,(R Z4392 u93 93),Z7008,Z446⟩,⟨Z1206,(R Z5282 u120 120),Z1206,Z1206⟩,⟨Z2189,(R Z5604 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3306 126),Z6066,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,(R Z4664 u120 120),(R Z7451 u28 28),Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5359 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2431,(R Z5695 u120 120),Z2431,Z2431⟩,⟨Z3524,Z6316,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3830,Z6594,(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z843 65),(R Z4987 u117 117),(R Z7846 u40 40),(R u65 Z843 65)⟩,⟨Z1759,(R Z5460 u117 117),Z1759,Z1759⟩,⟨(R u54 Z2723 54),Z5789,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4249 u127 127),Z6884,(R u7 Z314 7)⟩,⟨(R Z1072 u117 117),(R Z5204 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5544 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z5861 u120 120) u127 127),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4440,(R Z7135 u28 28),(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),(R Z5300 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5624 u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3351,Z6124,Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z4700 u120 120),Z7531,Z679⟩,⟨Z1566,Z5376,Z1566,Z1566⟩,⟨(R u108 Z2491 108),(R Z5716 u127 127),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3591,Z6366,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R Z6654 u40 40),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),(R Z5011 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1828,Z5482,Z1828,Z1828⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5807 u117 117),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4291,(R Z6907 u28 28),(R u7 Z335 7)⟩,⟨Z1108,(R (R Z5232 u93 93) u120 120),Z1108,Z1108⟩,⟨Z2071,(R (R Z5562 u93 93) u117 117),Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z5972,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,Z4496,(R Z7297 u28 28),Z519⟩,⟨Z1340,Z5319,Z1340,Z1340⟩,⟨(R (R Z2320 u46 46) u61 61),Z5641,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3412,Z6192,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),Z4930,Z7659,(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5394 u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z5736,Z2560,Z2560⟩,⟨Z3641,(R Z6456 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4076,Z6713,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 (R u83 Z998 83) 84),Z5027,(R u84 (R u83 Z998 83) 84),(R u84 (R u83 Z998 83) 84)⟩,⟨Z1888,(R (R Z5503 u117 117) u120 120),Z1888,Z1888⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z5825 u120 120),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z387,Z4339,Z6976,Z387⟩,⟨(R u7 Z1149 7),Z5263,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),Z6020,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4587 u127 127),Z7367,(R u108 (R u76 Z587 76) 108)⟩,⟨(R u76 Z1426 76),Z5340,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2391 126),Z5667,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z6260,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),Z4947,(R (R Z7741 u28 28) u99 99),(R u71 Z751 71)⟩,⟨Z1658,(R Z5411 u127 127),Z1658,Z1658⟩,⟨Z2616,(R Z5752 u127 127),Z2616,Z2616⟩,⟨Z3712,Z6502,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3764,(R Z6558 u28 28),(R u1 Z17 1)⟩,⟨Z798,(R Z4973 u93 93),(R Z7788 u40 40),Z798⟩,⟨Z1741,Z5436,Z1741,Z1741⟩,⟨(R Z2689 u20 20),(R Z5776 u120 120),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z292,Z4220,(R (R Z6843 u28 28) u40 40),Z292⟩,⟨Z1023,(R (R Z5051 u117 117) u120 120),Z1023,Z1023⟩,⟨Z1959,(R Z5532 u93 93),Z1959,Z1959⟩,⟨(R u121 Z2955 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,(R (R Z4407 u93 93) u117 117),Z7025,Z459⟩,⟨(R u84 Z1213 84),Z5286,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2212 u44 44),Z5610,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R Z6076 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z649 u93 93),(R Z4677 u117 117),(R (R Z7469 u40 40) u99 99),(R Z649 u93 93)⟩,⟨(R u126 Z1541 126),Z5364,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2449,(R Z5699 u120 120),Z2449,Z2449⟩,⟨Z3548,Z6328,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,(R Z6604 u99 99),(R u1 Z38 1)⟩,⟨Z864,Z4992,Z864,Z864⟩,⟨Z1763,Z5466,Z1763,Z1763⟩,⟨Z2732,(R Z5793 u120 120),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z318 71),(R Z4260 u93 93),Z6889,(R u71 Z318 71)⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5548 u93 93) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z5866 u120 120),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4452,(R Z7165 u40 40),(R u76 Z482 76)⟩,⟨(R u121 Z1277 121),(R Z5304 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5628 u117 117),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3357,Z6148,Z3357,Z3357⟩⟩,⟨⟨Z687,(R (R Z4712 u117 117) u120 120),Z7634,Z687⟩,⟨Z1584,Z5380,Z1584,Z1584⟩,⟨Z2507,(R Z5722 u120 120),Z2507,Z2507⟩,⟨Z3596,(R Z6374 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z6672,Z87⟩,⟨Z907,Z5015,Z907,Z907⟩,⟨(R (R Z1843 u40 40) u44 44),Z5488,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2830,(R (R Z5811 u117 117) u120 120),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z340 7),(R Z4300 u117 117),Z6923,(R u7 Z340 7)⟩,⟨Z1119,Z5240,Z1119,Z1119⟩,⟨(R Z2080 u120 120),(R (R Z5568 u93 93) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,Z5984,Z3071,Z3071⟩⟩,⟨⟨Z535,Z4529,(R Z7333 u28 28),Z535⟩,⟨(R (R Z1365 u19 19) u28 28),Z5325,(R (R Z1365 u19 19) u28 28),(R (R Z1365 u19 19) u28 28)⟩,⟨Z2339,(R Z5646 u127 127),Z2339,Z2339⟩,⟨Z3422,(R Z6208 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4934 u120 120),(R (R Z7692 u28 28) u40 40),(R u7 Z722 7)⟩,⟨Z1638,(R Z5399 u117 117),Z1638,Z1638⟩,⟨(R u54 Z2573 54),(R Z5740 u120 120),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3647,(R Z6468 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4092,(R Z6743 u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 (R u83 Z1002 83) 84),Z5031,(R u84 (R u83 Z1002 83) 84),(R u84 (R u83 Z1002 83) 84)⟩,⟨Z1898,(R (R Z5507 u120 120) u127 127),Z1898,Z1898⟩,⟨(R u54 Z2879 54),(R Z5829 u120 120),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4359 u120 120),Z6983,(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5268,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2131,(R (R Z5586 u93 93) u127 127),Z2131,Z2131⟩,⟨(R u126 Z3205 126),Z6030,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4611 u120 120),Z7387,(R u108 (R u76 Z592 76) 108)⟩,⟨(R u76 Z1430 76),Z5344,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2402,Z5672,Z2402,Z2402⟩,⟨Z3470,(R Z6276 u40 40),Z3470,Z3470⟩⟩,⟨⟨Z762,(R Z4951 u127 127),(R Z7746 u28 28),Z762⟩,⟨(R u1 Z1669 1),(R Z5415 u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2637 u19 19),(R Z5758 u120 120),(R Z2637 u19 19),(R Z2637 u19 19)⟩,⟨Z3718,Z6512,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R Z6566 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z803 76),(R (R Z4978 u93 93) u127 127),Z7796,(R u76 Z803 76)⟩,⟨Z1749,(R Z5440 u120 120),Z1749,Z1749⟩,⟨(R u84 Z2696 84),(R Z5780 u120 120),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z296,Z4227,Z6848,Z296⟩,⟨Z1032,(R (R Z5055 u120 120) u127 127),Z1032,Z1032⟩,⟨Z1968,(R Z5536 u93 93),Z1968,Z1968⟩,⟨(R u121 Z2959 121),(R Z5853 u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4416 u93 93),Z7059,(R Z464 u12 12)⟩,⟨(R u84 Z1225 84),Z5290,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2241 u99 99),(R Z5614 u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3324,Z6090,Z3324,Z3324⟩⟩,⟨⟨Z653,(R Z4683 u120 120),(R Z7482 u40 40),Z653⟩,⟨(R u126 Z1546 126),Z5368,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2453 u127 127),(R Z5703 u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3566,Z6342,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z6626,(R u1 Z42 1)⟩,⟨(R Z890 u20 20),(R Z4998 u117 117),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1787,(R Z5472 u127 127),Z1787,Z1787⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5797,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4268,Z6893,(R u71 Z324 71)⟩,⟨Z1082,(R Z5218 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z5553 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z486,(R Z4459 u120 120),(R Z7197 u40 40),Z486⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5309 u117 117) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5632,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3375,Z6164,Z3375,Z3375⟩⟩,⟨⟨Z701,(R (R Z4720 u117 117) u127 127),(R Z7646 u28 28),Z701⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5386 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2522 57),Z5727,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,(R Z6382 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z4056,(R Z6684 u40 40),Z141⟩,⟨Z915,Z5019,Z915,Z915⟩,⟨(R u108 Z1858 108),Z5492,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2834,(R Z5816 u127 127),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z363 71),Z4308,Z6931,(R u71 Z363 71)⟩,⟨(R Z1127 u118 118),Z5252,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z5573 u93 93) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z5996,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4543 u120 120),Z7344,(R u76 Z575 76)⟩,⟨(R u83 Z1384 83),(R Z5330 u93 93),(R u83 Z1384 83),(R u83 Z1384 83)⟩,⟨Z2346,(R Z5650 u120 120),Z2346,Z2346⟩,⟨Z3428,Z6226,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R Z4938 u93 93),Z7699,(R u71 Z736 71)⟩,⟨Z1646,Z5403,Z1646,Z1646⟩,⟨Z2589,(R Z5744 u120 120),Z2589,Z2589⟩,⟨Z3661,Z6484,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4112 u120 120),(R Z6783 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 (R u83 Z1006 83) 84),Z5036,(R u84 (R u83 Z1006 83) 84),(R u84 (R u83 Z1006 83) 84)⟩,⟨(R Z1920 u117 117),(R Z5512 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2903 u40 40) u64 64),(R (R Z5834 u117 117) u127 127),(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4371 u93 93),(R (R Z6994 u28 28) u99 99),(R u65 Z422 65)⟩,⟨(R u83 (R u71 Z1172 71) 83),(R Z5273 u117 117),(R u83 (R u71 Z1172 71) 83),(R u83 (R u71 Z1172 71) 83)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5594 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3228,Z6042,Z3228,Z3228⟩⟩,⟨⟨Z606,(R Z4636 u117 117),(R Z7424 u28 28),Z606⟩,⟨(R u84 Z1435 84),(R Z5348 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,(R Z5679 u127 127),Z2407,Z2407⟩,⟨Z3491,Z6292,Z3491,Z3491⟩⟩,⟨⟨Z774,Z4959,(R (R Z7751 u28 28) u99 99),Z774⟩,⟨(R u65 Z1695 65),(R Z5421 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u99 99),Z5762,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3735,Z6526,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R Z6538 u28 28),(R u1 Z6 1)⟩,⟨Z782,(R Z4965 u127 127),(R (R Z7761 u28 28) u40 40),Z782⟩,⟨Z1714,(R (R Z5427 u93 93) u117 117),Z1714,Z1714⟩,⟨Z2671,(R Z5767 u127 127),Z2671,Z2671⟩⟩,⟨⟨Z269,(R Z4199 u93 93),(R Z6819 u28 28),Z269⟩,⟨(R u84 Z1011 84),Z5042,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u54 Z1930 54),(R (R Z5517 u93 93) u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z2947 57),(R Z5839 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4384 u93 93),(R Z7000 u28 28),(R u65 Z431 65)⟩,⟨Z1197,Z5278,Z1197,Z1197⟩,⟨(R u108 Z2177 108),Z5601,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6060,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z623,Z4649,(R Z7447 u28 28),Z623⟩,⟨Z1458,Z5356,Z1458,Z1458⟩,⟨Z2427,(R Z5692 u127 127),Z2427,Z2427⟩,⟨Z3519,Z6308,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z6580,(R u65 Z31 65)⟩,⟨(R u1 Z821 1),Z4984,(R Z7810 u40 40),(R u1 Z821 1)⟩,⟨Z1756,(R Z5453 u127 127),Z1756,Z1756⟩,⟨(R u84 Z2712 84),(R Z5786 u120 120),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4243 u120 120),(R Z6869 u40 40),(R u7 Z308 7)⟩,⟨Z1047,Z5199,Z1047,Z1047⟩,⟨(R Z1976 u118 118),(R (R Z5541 u93 93) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2964 121),(R Z5858 u117 117),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z473,Z4435,(R Z7129 u28 28),Z473⟩,⟨(R u57 Z1245 57),(R Z5297 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5619,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3337,Z6108,Z3337,Z3337⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4695 u117 117),(R (R Z7526 u28 28) u40 40),(R (R Z676 u30 30) u46 46)⟩,⟨Z1560,Z5373,Z1560,Z1560⟩,⟨(R u108 Z2485 108),(R Z5713 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3575,Z6360,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z6644 u99 99),(R u65 Z65 65)⟩,⟨Z899,(R Z5008 u117 117),Z899,Z899⟩,⟨Z1818,Z5479,Z1818,Z1818⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z5803 u117 117),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4283,Z6899,(R u71 Z332 71)⟩,⟨(R u54 Z1095 54),(R Z5225 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2058,(R Z5559 u93 93),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z5960,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4468 u127 127),(R (R Z7252 u28 28) u40 40),(R Z515 u12 12)⟩,⟨Z1337,Z5314,Z1337,Z1337⟩,⟨(R (R Z2316 u46 46) u61 61),Z5638,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,Z6180,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z4926,Z7652,(R u7 Z707 7)⟩,⟨Z1614,Z5391,Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z5732,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z6400,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4067 u93 93),Z6708,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 (R u83 Z952 83) 84),Z5024,(R u84 (R u83 Z952 83) 84),(R u84 (R u83 Z952 83) 84)⟩,⟨Z1876,(R Z5500 u120 120),Z1876,Z1876⟩,⟨Z2850,Z5821,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z369 71),Z4319,(R Z6972 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),Z5260,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R (R Z5578 u93 93) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6010 u40 40),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4575 u117 117),(R Z7359 u28 28),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u76 Z1423 76),(R (R Z5337 u93 93) u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2384 126),(R Z5660 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z6248,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4944,(R (R Z7736 u28 28) u40 40),(R u71 Z746 71)⟩,⟨Z1655,(R Z5408 u117 117),Z1655,Z1655⟩,⟨(R Z2611 u118 118),(R (R Z5749 u117 117) u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3707,(R Z6496 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R Z6548 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z791 76),(R Z4969 u93 93),(R Z7771 u40 40),(R u76 Z791 76)⟩,⟨Z1727,Z5433,Z1727,Z1727⟩,⟨Z2678,(R Z5773 u127 127),Z2678,Z2678⟩⟩,⟨⟨Z289,Z4212,(R Z6840 u28 28),Z289⟩,⟨(R u84 Z1015 84),(R Z5047 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1952,(R (R Z5528 u93 93) u117 117),Z1952,Z1952⟩,⟨(R u121 Z2951 121),(R Z5846 u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z447,(R Z4396 u93 93),(R Z7016 u99 99),Z447⟩,⟨(R Z1207 u20 20),Z5283,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2200,(R Z5605 u120 120),Z2200,Z2200⟩,⟨(R (R Z3315 u120 120) u127 127),Z6068,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z638,Z4667,(R Z7452 u28 28),Z638⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5360 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2438,Z5696,Z2438,Z2438⟩,⟨Z3545,Z6318,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z6596,Z35⟩,⟨(R u83 (R u65 Z849 65) 83),(R Z4988 u120 120),Z7852,(R u83 (R u65 Z849 65) 83)⟩,⟨Z1760,(R Z5461 u120 120),Z1760,Z1760⟩,⟨(R u54 Z2725 54),Z5790,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4251 u127 127),Z6885,(R u7 Z315 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5205 u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5545 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z5863 u117 117) u120 120),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4441,(R Z7136 u28 28),(R u76 Z479 76)⟩,⟨(R u121 Z1270 121),Z5301,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2279 108),Z5625,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3352,Z6136,Z3352,Z3352⟩⟩,⟨⟨Z680,Z4704,Z7538,Z680⟩,⟨Z1568,Z5377,Z1568,Z1568⟩,⟨(R u108 Z2497 108),Z5717,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3593,Z6368,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z6656 u40 40),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z5012,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,(R Z5484 u117 117),Z1834,Z1834⟩,⟨Z2826,(R Z5808 u120 120),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),Z4296,Z6911,(R u7 Z336 7)⟩,⟨Z1110,(R (R Z5234 u93 93) u127 127),Z1110,Z1110⟩,⟨(R Z2077 u120 120),(R (R Z5563 u93 93) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3059 121),Z5974,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4504 u120 120),Z7298,(R u76 Z522 76)⟩,⟨Z1341,Z5320,Z1341,Z1341⟩,⟨Z2330,(R Z5642 u127 127),Z2330,Z2330⟩,⟨Z3413,(R Z6196 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z4931,(R Z7672 u99 99),(R u7 Z716 7)⟩,⟨Z1634,Z5395,Z1634,Z1634⟩,⟨(R u54 Z2561 54),(R Z5737 u127 127),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3642,Z6460,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z4079,(R Z6721 u28 28),Z194⟩,⟨(R u84 (R u83 Z999 83) 84),(R Z5028 u127 127),(R u84 (R u83 Z999 83) 84),(R u84 (R u83 Z999 83) 84)⟩,⟨Z1893,(R Z5504 u117 117),Z1893,Z1893⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z5826,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,Z6979,(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5264 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),Z6022,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4591,Z7369,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1427,Z5341,Z1427,Z1427⟩,⟨(R u126 Z2393 126),(R Z5668 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z6264,Z3456,Z3456⟩⟩,⟨⟨Z754,(R Z4948 u117 117),(R Z7742 u28 28),Z754⟩,⟨Z1659,(R (R Z5412 u117 117) u120 120),Z1659,Z1659⟩,⟨Z2619,Z5753,Z2619,Z2619⟩,⟨Z3713,Z6504,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z6560 u28 28),(R u1 Z18 1)⟩,⟨Z800,(R (R Z4975 u93 93) u117 117),(R Z7789 u40 40),Z800⟩,⟨Z1743,Z5437,Z1743,Z1743⟩,⟨(R Z2691 u20 20),Z5777,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z293,Z4221,(R Z6845 u28 28),Z293⟩,⟨Z1025,(R Z5052 u117 117),Z1025,Z1025⟩,⟨Z1961,(R Z5533 u93 93),Z1961,Z1961⟩,⟨(R u121 Z2956 121),(R Z5850 u120 120),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,(R (R Z4408 u93 93) u117 117),Z7026,Z460⟩,⟨(R u84 Z1219 84),Z5287,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2213 u44 44),Z5611,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3320,Z6080,Z3320,Z3320⟩⟩,⟨⟨(R Z650 u93 93),(R Z4679 u117 117),(R Z7472 u99 99),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),Z5365,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2450 u127 127),Z5700,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3550,(R Z6332 u40 40),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z6612 u40 40),(R u1 Z39 1)⟩,⟨Z882,Z4995,Z882,Z882⟩,⟨Z1764,(R Z5469 u117 117),Z1764,Z1764⟩,⟨Z2735,Z5794,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),Z4263,Z6890,(R u71 Z320 71)⟩,⟨Z1077,Z5213,Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5549 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R (R Z5867 u120 120) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z483,(R Z4455 u117 117),(R Z7178 u28 28),Z483⟩,⟨(R Z1282 u93 93),Z5305,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5629 u120 120),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3359,(R Z6152 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z689,(R Z4715 u117 117),(R Z7636 u99 99),Z689⟩,⟨Z1585,(R Z5381 u127 127),Z1585,Z1585⟩,⟨(R u57 Z2509 57),Z5723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z6376 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R Z6678 u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,Z5016,Z908,Z908⟩,⟨(R (R Z1844 u40 40) u44 44),Z5489,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2831,(R Z5812 u117 117),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z342 7),(R Z4301 u120 120),Z6926,(R u7 Z342 7)⟩,⟨(R Z1124 u118 118),Z5241,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2081 u120 120),(R (R Z5569 u93 93) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z5988,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z538,Z4536,Z7337,Z538⟩,⟨(R u83 Z1372 83),(R Z5326 u127 127),(R u83 Z1372 83),(R u83 Z1372 83)⟩,⟨Z2342,(R (R Z5647 u117 117) u120 120),Z2342,Z2342⟩,⟨Z3424,Z6212,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4935,(R Z7695 u28 28),(R u7 Z723 7)⟩,⟨Z1640,(R Z5400 u120 120),Z1640,Z1640⟩,⟨Z2576,Z5741,Z2576,Z2576⟩,⟨Z3651,Z6472,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4107 u117 117),(R Z6754 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R u83 Z1003 83) 84),(R Z5032 u117 117),(R u84 (R u83 Z1003 83) 84),(R u84 (R u83 Z1003 83) 84)⟩,⟨Z1899,(R Z5508 u127 127),Z1899,Z1899⟩,⟨(R u54 Z2882 54),(R Z5831 u127 127),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u65 Z415 65),Z4364,(R Z6987 u40 40),(R u65 Z415 65)⟩,⟨(R u83 (R u71 Z1167 71) 83),Z5269,(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨Z2136,Z5587,Z2136,Z2136⟩,⟨(R u126 Z3206 126),Z6032,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4619 u127 127),(R Z7390 u40 40),(R u76 Z593 76)⟩,⟨(R u84 Z1431 84),Z5345,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2403,Z5673,Z2403,Z2403⟩,⟨Z3471,Z6282,Z3471,Z3471⟩⟩,⟨⟨Z768,(R Z4952 u93 93),(R Z7747 u28 28),Z768⟩,⟨(R u1 Z1672 1),(R (R Z5416 u120 120) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u83 Z2646 83),Z5759,(R u83 Z2646 83),(R u83 Z2646 83)⟩,⟨Z3719,(R Z6514 u40 40),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R Z6568 u28 28),(R u65 Z23 65)⟩,⟨Z804,Z4979,(R (R Z7798 u40 40) u99 99),Z804⟩,⟨Z1750,Z5441,Z1750,Z1750⟩,⟨(R u84 Z2701 84),(R Z5782 u127 127),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z297,Z4228,(R Z6851 u40 40),Z297⟩,⟨Z1034,(R Z5056 u127 127),Z1034,Z1034⟩,⟨(R Z1971 u118 118),(R Z5537 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2960 121),(R Z5854 u120 120),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4419 u93 93) u127 127),Z7067,(R u76 Z467 76)⟩,⟨(R Z1232 u120 120),Z5292,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2269 108),Z5615,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3325,Z6092,Z3325,Z3325⟩⟩,⟨⟨Z654,(R Z4684 u120 120),(R Z7502 u28 28),Z654⟩,⟨Z1553,(R Z5369 u117 117),Z1553,Z1553⟩,⟨Z2454,(R (R Z5704 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3569,Z6344,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z6628,(R u1 Z43 1)⟩,⟨(R u84 Z891 84),(R Z4999 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5799 u120 120),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4275,(R Z6894 u99 99),(R u71 Z325 71)⟩,⟨(R u54 Z1083 54),(R Z5219 u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2019 71),(R (R Z5555 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z491,(R Z4460 u120 120),Z7239,Z491⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5310 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2289 108),Z5633,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3380,Z6168,Z3380,Z3380⟩⟩,⟨⟨Z702,(R Z4723 u120 120),(R (R Z7647 u28 28) u40 40),Z702⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5387 u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2530,(R Z5728 u117 117),Z2530,Z2530⟩,⟨Z3615,(R Z6384 u40 40),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4059,(R Z6686 u40 40),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 (R u83 Z945 83) 84),(R Z5020 u127 127),(R u84 (R u83 Z945 83) 84),(R u84 (R u83 Z945 83) 84)⟩,⟨Z1860,Z5494,Z1860,Z1860⟩,⟨Z2836,Z5817,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z364 71),(R Z4309 u127 127),(R Z6936 u28 28),(R u71 Z364 71)⟩,⟨(R Z1128 u118 118),Z5253,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z5574 u93 93) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u108 Z3105 108),Z5998,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4544 u120 120),(R Z7353 u28 28),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u83 Z1385 83),(R Z5332 u93 93),(R u83 Z1385 83),(R u83 Z1385 83)⟩,⟨Z2347,(R (R Z5651 u120 120) u127 127),Z2347,Z2347⟩,⟨Z3430,Z6228,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),Z4939,(R Z7717 u99 99),(R u71 Z739 71)⟩,⟨Z1649,(R Z5404 u117 117),Z1649,Z1649⟩,⟨Z2602,Z5745,Z2602,Z2602⟩,⟨Z3663,Z6486,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4116,Z6785,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),Z5037,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1921 u117 117),(R Z5513 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),(R Z5835 u120 120),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4372 u93 93),(R Z6995 u28 28),(R u65 Z424 65)⟩,⟨(R u83 (R u71 Z1174 71) 83),(R Z5274 u120 120),(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5595 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3229,Z6044,Z3229,Z3229⟩⟩,⟨⟨Z609,(R Z4640 u120 120),(R Z7429 u40 40),Z609⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5349 u120 120),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2409,Z5680,Z2409,Z2409⟩,⟨Z3493,Z6294,Z3493,Z3493⟩⟩,⟨⟨Z778,Z4960,(R (R Z7752 u28 28) u99 99),Z778⟩,⟨(R u65 Z1703 65),(R Z5422 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z5763,Z2666,Z2666⟩,⟨Z3737,Z6528,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R (R Z6542 u28 28) u99 99),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),(R Z4966 u93 93),(R (R Z7762 u28 28) u40 40),(R Z783 u12 12)⟩,⟨Z1723,(R (R Z5428 u93 93) u120 120),Z1723,Z1723⟩,⟨Z2672,(R Z5770 u117 117),Z2672,Z2672⟩⟩,⟨⟨Z270,(R Z4200 u93 93),Z6828,Z270⟩,⟨(R u84 Z1012 84),(R Z5043 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1931,(R (R Z5518 u93 93) u120 120),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5840 u120 120),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,(R Z4387 u93 93),Z7001,Z436⟩,⟨(R Z1203 u20 20),Z5279,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2180,Z5602,Z2180,Z2180⟩,⟨(R u126 Z3302 126),(R Z6062 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,(R Z4659 u117 117),(R (R Z7448 u28 28) u40 40),Z625⟩,⟨Z1461,Z5357,Z1461,Z1461⟩,⟨Z2428,Z5693,Z2428,Z2428⟩,⟨Z3521,(R Z6310 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R Z6584 u40 40),(R u65 Z32 65)⟩,⟨(R u1 Z830 1),Z4985,(R (R Z7825 u40 40) u99 99),(R u1 Z830 1)⟩,⟨Z1757,Z5456,Z1757,Z1757⟩,⟨(R Z2713 u120 120),(R (R Z5787 u120 120) u127 127),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4244 u120 120),(R Z6875 u40 40),(R u7 Z309 7)⟩,⟨Z1049,Z5200,Z1049,Z1049⟩,⟨Z1977,(R Z5542 u93 93),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z5859 u117 117) u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z476,Z4436,(R (R Z7130 u28 28) u99 99),Z476⟩,⟨(R u57 Z1248 57),Z5298,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2276 108),(R Z5621 u117 117),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3339,Z6112,Z3339,Z3339⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4696 u117 117),(R Z7529 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1563,Z5374,Z1563,Z1563⟩,⟨(R u108 Z2487 108),(R Z5714 u120 120),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,(R Z6362 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z6646 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R Z5009 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1821,(R Z5480 u127 127),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5804 u120 120),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4284,Z6900,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1103,(R Z5227 u93 93),Z1103,Z1103⟩,⟨Z2067,(R Z5560 u93 93),Z2067,Z2067⟩,⟨(R u121 Z3047 121),Z5964,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4476,(R Z7255 u28 28),(R Z517 u12 12)⟩,⟨Z1338,Z5317,Z1338,Z1338⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5639 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,Z6188,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z4928,Z7654,(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5392,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5734 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z6452,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4068 u93 93),Z6710,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u83 (R Z969 u67 67) 83),(R Z5025 u117 117),(R u83 (R Z969 u67 67) 83),(R u83 (R Z969 u67 67) 83)⟩,⟨Z1879,Z5501,Z1879,Z1879⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z5823,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4320,Z6973,(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R (R Z5580 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),(R Z6012 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4579 u120 120),(R Z7360 u28 28),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1424,(R Z5338 u93 93),Z1424,Z1424⟩,⟨(R u126 Z2388 126),Z5665,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z6252,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),Z4945,(R Z7738 u28 28),(R u71 Z748 71)⟩,⟨Z1656,(R Z5409 u120 120),Z1656,Z1656⟩,⟨(R Z2612 u118 118),(R Z5750 u120 120),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3708,Z6498,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z6550 u28 28) u40 40),(R u1 Z15 1)⟩,⟨(R u76 Z796 76),(R Z4971 u93 93),Z7775,(R u76 Z796 76)⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨Z2680,Z5774,Z2680,Z2680⟩⟩,⟨⟨Z290,Z4216,(R (R Z6841 u28 28) u99 99),Z290⟩,⟨(R u84 Z1016 84),(R Z5048 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1954,(R (R Z5529 u93 93) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R (R Z5847 u117 117) u120 120),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,(R Z4399 u93 93),(R Z7022 u40 40),Z450⟩,⟨(R u84 Z1209 84),(R Z5284 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,Z5606,Z2207,Z2207⟩,⟨Z3317,Z6072,Z3317,Z3317⟩⟩,⟨⟨(R Z646 u93 93),(R Z4671 u127 127),(R Z7461 u99 99),(R Z646 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2440,(R Z5697 u127 127),Z2440,Z2440⟩,⟨Z3546,Z6320,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,Z6600,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4989,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z5462,Z1761,Z1761⟩,⟨(R u54 Z2726 54),Z5791,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4252 u127 127),Z6886,(R u7 Z316 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5206,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5546 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z5864 u117 117),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z480 76),Z4443,(R (R Z7153 u40 40) u99 99),(R u76 Z480 76)⟩,⟨(R u121 Z1271 121),(R Z5302 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2280 108),Z5626,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3353,Z6140,Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4708 u127 127),(R Z7551 u99 99),Z683⟩,⟨Z1577,(R Z5378 u117 117),Z1577,Z1577⟩,⟨(R u108 Z2498 108),Z5719,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3594,Z6370,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z6664,(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z5013,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5485 u120 120),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2827,Z5809,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),(R Z4297 u117 117),Z6920,(R u7 Z337 7)⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨Z2078,(R Z5564 u93 93),Z2078,Z2078⟩,⟨(R u121 Z3060 121),Z5976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4508,Z7306,(R u76 Z525 76)⟩,⟨(R (R Z1363 u19 19) u28 28),(R Z5323 u117 117),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,⟨Z2334,(R Z5643 u117 117),Z2334,Z2334⟩,⟨Z3415,Z6200,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),Z4932,(R Z7689 u28 28),(R u7 Z719 7)⟩,⟨Z1635,(R Z5396 u127 127),Z1635,Z1635⟩,⟨(R u54 Z2567 54),Z5738,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3644,Z6464,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4084,Z6723,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R u83 Z1000 83) 84),Z5029,(R u84 (R u83 Z1000 83) 84),(R u84 (R u83 Z1000 83) 84)⟩,⟨Z1894,(R (R Z5505 u117 117) u127 127),Z1894,Z1894⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z5827 u127 127),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4343,Z6981,(R u1 Z392 1)⟩,⟨(R u83 (R u71 Z1161 71) 83),(R Z5265 u120 120),(R u83 (R u71 Z1161 71) 83),(R u83 (R u71 Z1161 71) 83)⟩,⟨(R u121 Z2126 121),(R (R Z5584 u93 93) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),Z6024,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4595,(R Z7372 u40 40),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5342,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2394 126),(R Z5669 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R Z6268 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z758,(R Z4949 u120 120),(R (R Z7743 u28 28) u40 40),Z758⟩,⟨(R u1 Z1663 1),(R Z5413 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z5755,Z2634,Z2634⟩,⟨Z3715,(R Z6506 u99 99),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z6562 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z801 76),(R (R Z4976 u93 93) u120 120),(R Z7790 u40 40),(R u76 Z801 76)⟩,⟨Z1744,Z5438,Z1744,Z1744⟩,⟨Z2694,(R Z5778 u127 127),Z2694,Z2694⟩⟩,⟨⟨Z294,Z4223,(R Z6846 u28 28),Z294⟩,⟨Z1027,(R (R Z5053 u117 117) u127 127),Z1027,Z1027⟩,⟨Z1963,(R Z5534 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R (R Z5851 u120 120) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4411 u93 93) u120 120),Z7035,(R Z461 u12 12)⟩,⟨(R u84 Z1220 84),(R Z5288 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2219 108),Z5612,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3322,(R Z6082 u40 40),Z3322,Z3322⟩⟩,⟨⟨(R Z651 u93 93),(R Z4680 u117 117),(R Z7474 u40 40),(R Z651 u93 93)⟩,⟨(R u126 Z1544 126),Z5366,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2451 u127 127),(R Z5701 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3563,Z6338,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z6620,(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z4996,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,(R Z5470 u120 120),Z1773,Z1773⟩,⟨(R Z2745 u61 61),(R Z5795 u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4264,(R Z6891 u28 28),(R u71 Z321 71)⟩,⟨Z1079,Z5214,Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R (R Z5550 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z5868 u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,(R Z4456 u117 117),Z7182,Z484⟩,⟨Z1288,(R (R Z5307 u117 117) u120 120),Z1288,Z1288⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5630,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3372,Z6160,Z3372,Z3372⟩⟩,⟨⟨Z699,(R Z4716 u117 117),(R Z7643 u28 28),Z699⟩,⟨(R Z1600 u93 93),Z5382,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2518 57),Z5725,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z6378,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R Z6680 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R Z5017 u117 117),Z909,Z909⟩,⟨(R u108 Z1855 108),(R Z5490 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2832,(R Z5814 u120 120),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),(R Z4303 u120 120),(R Z6927 u40 40),(R u71 Z361 71)⟩,⟨(R Z1125 u118 118),(R Z5243 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2082 u120 120),(R Z5570 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5990 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4539 u117 117),(R Z7338 u40 40),(R Z545 u67 67)⟩,⟨Z1373,(R Z5327 u93 93),Z1373,Z1373⟩,⟨Z2344,(R Z5648 u117 117),Z2344,Z2344⟩,⟨Z3425,(R Z6216 u40 40),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4936 u127 127),(R Z7696 u28 28),(R u7 Z725 7)⟩,⟨Z1641,Z5401,Z1641,Z1641⟩,⟨(R u54 Z2579 54),(R Z5742 u127 127),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3653,(R Z6474 u40 40),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4108 u117 117),(R Z6769 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 (R u83 Z1004 83) 84),(R Z5033 u120 120),(R u84 (R u83 Z1004 83) 84),(R u84 (R u83 Z1004 83) 84)⟩,⟨Z1902,(R Z5509 u93 93),Z1902,Z1902⟩,⟨Z2885,(R (R Z5832 u117 117) u120 120),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),(R Z4367 u127 127),(R Z6992 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5271,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z5590,Z2145,Z2145⟩,⟨(R u126 Z3209 126),Z6036,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,Z4623,Z7396,Z599⟩,⟨(R u76 Z1432 76),Z5346,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2404,(R Z5676 u117 117),Z2404,Z2404⟩,⟨Z3472,Z6284,Z3472,Z3472⟩⟩,⟨⟨Z772,Z4953,(R (R Z7748 u28 28) u99 99),Z772⟩,⟨(R u65 Z1692 65),(R Z5417 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u83 Z2652 83),(R Z5760 u127 127),(R u83 Z2652 83),(R u83 Z2652 83)⟩,⟨Z3722,(R Z6516 u40 40),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,Z6570,(R u65 Z28 65)⟩,⟨Z808,Z4980,(R Z7802 u99 99),Z808⟩,⟨Z1752,Z5449,Z1752,Z1752⟩,⟨(R u84 Z2702 84),(R (R Z5783 u117 117) u120 120),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z304 7),Z4236,Z6855,(R u7 Z304 7)⟩,⟨Z1038,Z5195,Z1038,Z1038⟩,⟨Z1972,(R (R Z5538 u93 93) u117 117),Z1972,Z1972⟩,⟨(R u121 Z2961 121),Z5855,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4420 u93 93) u127 127),(R Z7072 u28 28),(R u76 Z469 76)⟩,⟨Z1235,Z5293,Z1235,Z1235⟩,⟨(R u108 Z2270 108),(R Z5616 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3326,Z6094,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4688,(R Z7512 u28 28),Z657⟩,⟨Z1554,(R Z5370 u120 120),Z1554,Z1554⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5705 u120 120),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3570,Z6348,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R Z6632 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R Z5001 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨(R u62 (R u54 Z2781 54) 62),Z5800,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4276,Z6895,(R u71 Z326 71)⟩,⟨Z1088,(R Z5221 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z5556 u93 93) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R (R Z5872 u120 120) u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4461,(R Z7248 u28 28),Z493⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5311 u120 120) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R Z5634 u117 117),Z2295,Z2295⟩,⟨Z3382,Z6172,Z3382,Z3382⟩⟩,⟨⟨Z703,(R Z4724 u120 120),(R Z7649 u28 28),Z703⟩,⟨(R Z1604 u127 127),Z5388,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),(R Z5729 u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z6392,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4060,(R Z6688 u40 40),(R Z163 u12 12)⟩,⟨(R u84 (R u83 Z947 83) 84),Z5021,(R u84 (R u83 Z947 83) 84),(R u84 (R u83 Z947 83) 84)⟩,⟨(R u108 Z1861 108),(R Z5495 u117 117),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2839,Z5818,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z366 71),(R Z4311 u127 127),Z6937,(R u71 Z366 71)⟩,⟨Z1129,(R Z5254 u117 117),Z1129,Z1129⟩,⟨(R u57 Z2093 57),(R Z5575 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u108 Z3114 108),(R Z6002 u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u76 Z577 76),Z4548,(R Z7354 u28 28),(R u76 Z577 76)⟩,⟨Z1390,(R Z5333 u93 93),Z1390,Z1390⟩,⟨(R u126 Z2377 126),(R Z5652 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,Z6232,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),Z4940,(R Z7733 u28 28),(R u71 Z740 71)⟩,⟨Z1652,(R Z5405 u120 120),Z1652,Z1652⟩,⟨(R Z2607 u118 118),(R Z5746 u127 127),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3665,Z6488,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z247,(R Z4120 u127 127),(R Z6786 u99 99),Z247⟩,⟨(R u84 Z1008 84),(R Z5038 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1922 u117 117),(R Z5514 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2941 57),(R (R Z5836 u120 120) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4375 u93 93),(R (R Z6996 u28 28) u40 40),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5597 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z6046,Z3231,Z3231⟩⟩,⟨⟨Z618,Z4644,(R Z7444 u28 28),Z618⟩,⟨(R u84 Z1438 84),Z5350,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2413,(R Z5684 u120 120),Z2413,Z2413⟩,⟨Z3495,Z6296,Z3495,Z3495⟩⟩,⟨⟨(R Z779 u12 12),(R Z4962 u117 117),(R (R Z7753 u28 28) u99 99),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5423 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,(R Z5764 u117 117),Z2667,Z2667⟩,⟨Z3739,Z6530,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35082 ok35082)
