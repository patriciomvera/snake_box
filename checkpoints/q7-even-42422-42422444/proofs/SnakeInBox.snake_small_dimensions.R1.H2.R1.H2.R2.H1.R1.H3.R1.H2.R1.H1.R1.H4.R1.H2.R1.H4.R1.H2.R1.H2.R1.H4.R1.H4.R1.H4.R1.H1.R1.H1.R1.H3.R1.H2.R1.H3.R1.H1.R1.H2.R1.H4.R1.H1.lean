import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s32367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119853881704459) (lf 90117) (lf 90117)) (node (lf 101166882259080) (lf 9371927876426256826426) (lf 101166882259080) (lf 101166882259080)) (node (lf 936859236700815496) (lf 1103478676064174106) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023543) (lf 130854232637544) (lf 2023543) (lf 2023543))) (node (node (lf 13691617421) (lf 8486511163792654336024) (lf 13691617421) (lf 13691617421)) (node (lf 12550840499) (lf 9150593976835685220424) (lf 12550840499) (lf 12550840499)) (node (lf 123159329734856) (lf 1130517866820010022) (lf 123159329734856) (lf 123159329734856)) (lf 3195139)) (node (node (lf 1677910037) (lf 9150404814656219037748) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 9371954915616207143002) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913153249393756520526) (lf 1130534361507938372) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3359031)) (node (node (lf 15101075617) (lf 8412634131997808754742) (lf 15101075617) (lf 15101075617)) (node (lf 15235375299) (lf 138001058463756) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 1071957875780075532) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424627))) (node (node (node (lf 1597587) (lf 6862999526919656341528) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9150485886046581620800) (lf 1417261) (lf 1417261)) (node (lf 119860459299010) (lf 1103473178908606496) (lf 119860459299010) (lf 119860459299010)) (lf 16577781975)) (node (node (lf 5436088337) (lf 100067101294636) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 8412679180088710447180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 134701583761450) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 101715094446217) (lf 112162266251316) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956087) (lf 1103458883646619656) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338081) (lf 1130534362313244752) (lf 6510338081) (lf 6510338081)) (lf 3522881)) (node (node (lf 15235113123) (lf 9150566945342316298294) (lf 15235113123) (lf 15235113123)) (node (lf 918844288368394372) (lf 1103469879568367636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876621) (lf 882806691967041556) (lf 876621) (lf 876621)) (lf 3539327))) (node (node (node (lf 10000375941) (lf 8043645190834743672856) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123788) (lf 9371927879724791709760) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793849485) (lf 1130525562998865952) (lf 121509793849485) (lf 121509793849485)) (lf 2056413)) (node (node (lf 3556941843) (lf 864785693569187884) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 125358956118106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120770585) (lf 1130534360165761072) (lf 8120770585) (lf 8120770585)) (lf 3244315)) (node (node (lf 120409073868947) (lf 8486511179185817124916) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 1130500272620437512) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 7305793433487435923464) (lf 15504023779) (lf 15504023779)) (lf 3260753)) (node (node (lf 15369412773) (lf 8043645209526441345082) (lf 15369412773) (lf 15369412773)) (node (lf 117661167575234) (lf 1130517865612050452) (lf 117661167575234) (lf 117661167575234)) (node (lf 16040730801) (lf 101165808025632) (lf 16040730801) (lf 16040730801)) (lf 1144013269854748683))) (node (node (node (lf 10268778629) (lf 125354526933016) (lf 10268778629) (lf 10268778629)) (node (lf 11215908654132681342992) (lf 119860189937736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 1130517866685792292) (lf 7449731147) (lf 7449731147)) (lf 9445881521099734106334)) (node (node (lf 10256777044238889312262) (lf 11543593004) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 16643981418) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 1130511271360757822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 1564827) (lf 837769593363054646) (lf 1564827) (lf 1564827)) (node (lf 9445602263833815416992) (lf 137997836943368) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 1103486372377247766) (lf 5436416069) (lf 5436416069)) (node (lf 2007251) (lf 1071957877524906022) (lf 2007251) (lf 2007251)) (lf 13422362631)))) (node (node (node (node (lf 286727) (lf 1144039658134208523) (lf 286727) (lf 286727)) (node (lf 58827831877675) (lf 1026922976736215098) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1103486372645683226) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 8781650082664010203198) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 9150611964845915668504) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 1035937872572366920) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 1130534359494672422) (lf 14698602707) (lf 14698602707)) (lf 3293443)) (node (node (lf 18143619751945) (lf 8264979113515059462196) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559227) (lf 1117012562409242714) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195735) (lf 1130525565549002822) (lf 123710025195735) (lf 123710025195735)) (lf 3391803)) (node (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 1103490769752735756) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 828750302298767380) (lf 66527500755017) (lf 66527500755017)) (lf 3408249))) (node (node (node (lf 872488965) (lf 6863008534118911098904) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 117660629778496) (lf 26941055082509) (lf 26941055082509)) (node (lf 14631395522) (lf 1130500274231050272) (lf 14631395522) (lf 14631395522)) (lf 2039929)) (node (node (lf 1812111379) (lf 9371765739143089799212) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1026932872340865100) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 138001058758704) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244303)) (node (node (lf 828750302635278484) (lf 119858847760436) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823216672815) (lf 1103464381204840456) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 138004682096744) (lf 123710025113761) (lf 123710025113761)) (lf 3260741)) (node (node (lf 55528894341157) (lf 1026920777712959542) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 1130494775867523092) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 630829) (lf 7674755343157132083220) (lf 630829) (lf 630829)) (lf 810742494416699403))) (node (node (node (lf 13221666949) (lf 9371810764144247308312) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 9150593972437638709312) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 1130494776941264932) (lf 121509793800333) (lf 121509793800333)) (lf 2105533)) (node (node (lf 99516071190661) (lf 8486403088396713525292) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 125359358771296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 134703463465030) (lf 1794139) (lf 1794139)) (lf 3473693)) (node (node (lf 1812111373) (lf 9371972909123995729972) (lf 1812111373) (lf 1812111373)) (node (lf 35738356162593) (lf 1130507969201946632) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 891787499989942280) (lf 15504007331) (lf 15504007331)) (lf 3342681)) (node (node (lf 125906229436549) (lf 9371810782835944980538) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200121538) (lf 1130534358286712852) (lf 126458200121538) (lf 126458200121538)) (node (lf 140753461969072) (lf 765702103586127908) (lf 140753461969072) (lf 140753461969072)) (lf 1026920777309929483))) (node (node (node (lf 109961364447364) (lf 139648178307096) (lf 109961364447364) (lf 109961364447364)) (node (lf 1369129474381430800) (lf 13422641224) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1712209) (lf 1130496976098770982) (lf 1712209) (lf 1712209)) (lf 17249067257)) (node (node (lf 118207768879251) (lf 9150566939844758159404) (lf 118207768879251) (lf 118207768879251)) (node (lf 9150449853405433594008) (lf 8486484176279750525014) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14832853197) (lf 1103503967247908926) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 1827007) (lf 105565330604086) (lf 1827007) (lf 1827007)) (node (lf 5033746499) (lf 1130484879725854732) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 666609717644263436) (lf 61029808136231) (lf 61029808136231)) (lf 3309929)) (node (node (lf 11208532105) (lf 12483117114) (lf 11208532105) (lf 11208532105)) (node (lf 4899512329) (lf 1130512368188047382) (lf 4899512329) (lf 4899512329)) (node (lf 2023635) (lf 1071957877793341482) (lf 2023635) (lf 2023635)) (lf 1026932871938015243)))) (node (node (node (node (lf 286739) (lf 7527046284777389129752) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 9371981919621785370682) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 1130512368456482842) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 936857581124190278) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 9372062965723380514840) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 1144024264971468872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1130507971483648042) (lf 14698569875) (lf 14698569875)) (lf 3383707)) (node (node (lf 88520954929301) (lf 8265006135112823734324) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559213) (lf 9371972933313251541088) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 1130534361642156102) (lf 17114603743) (lf 17114603743)) (lf 3522875)) (node (node (lf 11208532131) (lf 136351656640566) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 1130517865075179532) (lf 112713432342723) (lf 112713432342723)) (node (lf 1621361843598295112) (lf 6272631656766815633428) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3539321))) (node (node (node (lf 2483134469) (lf 819738702179123224) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 126456722931776) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1130507970812559392) (lf 42336231399437) (lf 42336231399437)) (lf 1153058410315284664)) (node (node (lf 10403094675) (lf 8043618180232095678508) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 119861129461846) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120967255) (lf 1130511270421233712) (lf 8120967255) (lf 8120967255)) (lf 3162391)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 1130491476527284232) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714698912) (lf 828750301493461000) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260743)) (node (node (lf 12148056227) (lf 9371981917422762115126) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 1130500273425743892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324303) (lf 828750302701420570) (lf 69826438324303) (lf 69826438324303)) (lf 1144008871808172043))) (node (node (node (lf 319495) (lf 8412616101106624823320) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 1116998268758081600) (lf 4228243499) (lf 4228243499)) (node (lf 990904631520952460) (lf 138001058660388) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153058959936684220)) (node (node (lf 810731505810817156) (lf 8412634126500250615852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 139653010145376) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224209946) (lf 138002669437008) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211553)) (node (node (lf 156132798840844) (lf 7084387493895012302902) (lf 156132798840844) (lf 156132798840844)) (node (lf 175926222913568) (lf 1130512367248523272) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047258181) (lf 5903624713299868942348) (lf 7047258181) (lf 7047258181)) (lf 3162463)) (node (node (lf 10846928735012479320070) (lf 900822187169611834) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 1103472078725873686) (lf 57729259987013) (lf 57729259987013)) (node (lf 974899) (lf 828759099599880230) (lf 974899) (lf 974899)) (lf 12482723851))) (node (node (node (lf 614411) (lf 963853890255241240) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 8265105225299742343240) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 138001058676774) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105593)) (node (node (lf 12282159251) (lf 9150611975841031946284) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629402) (lf 1008923971389489238) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1130534361105285182) (lf 53332690034775) (lf 53332690034775)) (lf 3244337)) (node (node (lf 6509830169) (lf 864791191127326774) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 1103469879031496716) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 828750301761896460) (lf 127008828350631) (lf 127008828350631)) (lf 3506539)) (node (node (lf 12416589989) (lf 8265105217603160948794) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 134700241584150) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056371) (lf 891817192172601406) (lf 2056371) (lf 2056371)) (lf 15301640203)))) (node (node (node (node (lf 1204357) (lf 8486276976612030644248) (lf 1204357) (lf 1204357)) (node (lf 11544125602) (lf 109964048269376) (lf 11544125602) (lf 11544125602)) (node (lf 99740291179273090748661770) (lf 137999044902938) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130743)) (node (node (lf 2214731785) (lf 6863008545114027376684) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 125358016593996) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839052823) (lf 1130512369530224682) (lf 5839052823) (lf 5839052823)) (lf 3260681)) (node (node (lf 101715631349911) (lf 7896107282434980642868) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356244535) (lf 9372063005305799114848) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587351) (lf 1130534361910591562) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 11476983971) (lf 9371909859828724056118) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 1130534357749841932) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181262891) (lf 6494019607249497178132) (lf 7181262891) (lf 7181262891)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 102264782405656) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 8043744292016778559552) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1103492970118201376) (lf 114912724082885) (lf 114912724082885)) (lf 2089211)) (node (node (lf 12013723795) (lf 7379562415175108132908) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 14362165334) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120885273) (lf 1103503966308384816) (lf 8120885273) (lf 8120885273)) (lf 3293463)) (node (node (lf 10404369013426299748362) (lf 8412697181293080428596) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200686117047) (lf 1130494775062216712) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214430625952) (lf 936849886690279432) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195211)) (node (node (lf 12148121765) (lf 7379562422871689527354) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497987) (lf 1130507970007253012) (lf 118210990497987) (lf 118210990497987)) (node (lf 17114718439) (lf 101165405372442) (lf 17114718439) (lf 17114718439)) (lf 900818886352863243))) (node (node (node (lf 79791760533807327459983364) (lf 9150503878454858579992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 8043699260418551283784) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 1103490771363348516) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640382)) (node (node (lf 47832446984211) (lf 119858310889516) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 139653278580836) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 16845832296) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 1319063) (lf 8043618185729653817398) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545776) (lf 1130517864806744072) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134155788370116) (lf 6493920523659648335884) (lf 134155788370116) (lf 134155788370116)) (lf 3408225)) (node (node (lf 88859811120685952352403462) (lf 8043699252721969889338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1103478675795738646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1666396739890462770) (lf 909828290939273254) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12885426187))) (node (node (node (lf 112711552835717) (lf 8412697165899917639704) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187619) (lf 9150566955237920948296) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 1130511269750145062) (lf 123709085556937) (lf 123709085556937)) (lf 2105537)) (node (node (lf 963870386017198226) (lf 9372062976718496792620) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103916399648939) (lf 9371972927815693402198) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909938767) (lf 1130517868833275972) (lf 52232909938767) (lf 52232909938767)) (lf 3391797)) (node (node (lf 53330676293649) (lf 900819988146356278) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 1130494775330652172) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 828753600296828940) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309935)) (node (node (lf 101166882275492) (lf 8265123232001670463546) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455614601) (lf 1130491477735243802) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224480056518695862450) (lf 936857586492899398) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 17046683659))))) (node (node (node (node (node (lf 155653) (lf 123152416636939) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 8412724206189379584058) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 1130500273828397082) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523817079) (lf 7305793463174249873470) (lf 8523817079) (lf 8523817079))) (node (node (lf 112161729912964) (lf 1008889886529028120) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170915) (lf 9371954905720602493000) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1130525563401519142) (lf 1728595) (lf 1728595)) (lf 3227907)) (node (node (lf 18143619768329) (lf 7084387492795500675124) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150619963546) (lf 9150612001129799385178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357932669026382) (lf 1130514570432561222) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3408183)) (node (node (lf 123708011454617) (lf 9371864823832450269238) (lf 123708011454617) (lf 123708011454617)) (node (lf 8338874188302428700867) (lf 1130507969470382092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 909804097522712588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539315))) (node (node (node (lf 1597603) (lf 7379508360984463310872) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 112163071557696) (lf 26941055131685) (lf 26941055131685)) (node (lf 13691871426) (lf 1130494776672829472) (lf 13691871426) (lf 13691871426)) (lf 16577781943)) (node (node (lf 5436219409) (lf 8043600165833586163756) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 9371927886321861476428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 138000118644778) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 101715631349897) (lf 8043699249423435006004) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576148527) (lf 1130480481410842632) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 134705073422430) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 9371927874227233570870) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1130491477332590612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876589) (lf 936849887495585812) (lf 876589) (lf 876589)) (lf 774702701744422923))) (node (node (node (lf 11074117765) (lf 8412580072309605793816) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 8412724209487914467392) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 134700912672800) (lf 121510062301381) (lf 121510062301381)) (lf 2056381)) (node (node (lf 3556974613) (lf 9371810775139363586092) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 14630600794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145536024) (lf 134702926594110) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3375389)) (node (node (lf 119859250946194) (lf 1008905279691817012) (lf 119859250946194) (lf 119859250946194)) (node (lf 17114325175) (lf 134702523547656) (lf 17114325175) (lf 17114325175)) (node (lf 15369789635) (lf 7674728314962298044424) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 15369281669) (lf 8412580091001303466042) (lf 15369281669) (lf 15369281669)) (node (lf 126457260597442) (lf 1130525562193559572) (lf 126457260597442) (lf 126457260597442)) (node (lf 17181819088) (lf 8191210140623480274976) (lf 17181819088) (lf 17181819088)) (lf 837769590141796363))) (node (node (node (lf 110511187370117) (lf 126454038577176) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369129474381430828) (lf 123158724870216) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6375989319) (lf 1130525563267301412) (lf 6375989319) (lf 6375989319)) (lf 9445881521099734106302)) (node (node (lf 10256777044238822162438) (lf 136350985551916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526425) (lf 17046683754) (lf 12953526425) (lf 12953526425)) (node (lf 9224362949183415074970) (lf 1130512370872401982) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326247)) (node (node (lf 1826971) (lf 9150422830154240180278) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 1103512759717183496) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 7453151215494289850380) (lf 61029942616135) (lf 61029942616135)) (lf 3424615)) (node (node (lf 126456052375714) (lf 123157785346106) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729796874309) (lf 1130507970141470742) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007219) (lf 8191210143922015158310) (lf 2007219) (lf 2007219)) (lf 1008916274136809479)))) (node (node (node (node (lf 155659) (lf 139646433312779) (lf 155659) (lf 155659)) (node (lf 58827831861283) (lf 9150611983537613340730) (lf 58827831861283) (lf 58827831861283)) (node (lf 50033081294923) (lf 1130507970409906202) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523800679) (lf 7674737355146901635140) (lf 8523800679) (lf 8523800679))) (node (node (lf 385031) (lf 9371972893730832941080) (lf 385031) (lf 385031)) (node (lf 12282388627) (lf 9150620998433449492552) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1130500274902138922) (lf 14430134467) (lf 14430134467)) (lf 3318163)) (node (node (lf 2214797333) (lf 837768493851426868) (lf 2214797333) (lf 2214797333)) (node (lf 12685107381) (lf 1144034160576118874) (lf 12685107381) (lf 12685107381)) (node (lf 15101321435) (lf 134703462809670) (lf 15101321435) (lf 15101321435)) (lf 3440955)) (node (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (node (lf 11953832472922519257092) (lf 1130512367516958732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738633) (lf 7010483405318030360596) (lf 66527500738633) (lf 66527500738633)) (lf 3424633))) (node (node (node (lf 1409359877) (lf 7084369463003828371480) (lf 1409359877) (lf 1409359877)) (node (lf 3288703013) (lf 119859653066816) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 134702523744288) (lf 1679437) (lf 1679437)) (lf 8121147497)) (node (node (lf 5570207763) (lf 7084387488397454164012) (lf 5570207763) (lf 5570207763)) (node (lf 34638307680279) (lf 9150611993433217990732) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568553853078) (lf 1103486374122078256) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260687)) (node (node (lf 828746454143238280) (lf 123157382692916) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732417495893935570990) (lf 1130485978969063432) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123709890896033) (lf 5460866824533992112136) (lf 123709890896033) (lf 123709890896033)) (lf 3162439)) (node (node (lf 55528894275589) (lf 9150611981338590085174) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 1103475377126588436) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999)) (lf 819749693805658123))) (node (node (node (lf 13221798021) (lf 109961363914776) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1026926275271098432) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989769924) (lf 1130496975964553252) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007261)) (node (node (lf 810731505810817156) (lf 900814490588217388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 126458870415456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 138001998348358) (lf 52232909905947) (lf 52232909905947)) (lf 3490077)) (node (node (lf 2214764557) (lf 9371981916323250487348) (lf 2214764557) (lf 2214764557)) (node (lf 1441187619047604256) (lf 1103489669972656136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1035953273856082082) (lf 936823496263729160) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359067)) (node (node (lf 8412526040113556504708) (lf 109963645616186) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1130488178931875862) (lf 1646665) (lf 1646665)) (node (lf 17181573296) (lf 792723701350400036) (lf 17181573296) (lf 17181573296)) (lf 1144014369366392843))) (node (node (node (lf 106507) (lf 8043744270026546003992) (lf 106507) (lf 106507)) (node (lf 1369129474381414416) (lf 136352864600136) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750412361) (lf 1103478676869480486) (lf 53331750412361) (lf 53331750412361)) (lf 2105599)) (node (node (lf 12282175639) (lf 9371927868729675431980) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 981902373625217110) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 1130525565012131902) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 999903581619568790) (lf 8043645207327418089526) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5570617411) (lf 1130485979237498892) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 8781316788803793485836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342697)) (node (node (lf 12416589991) (lf 136351925076026) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 1130514567211335702) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 909820590197129258) (lf 2023603) (lf 2023603)) (lf 15033171975)))) (node (node (node (node (lf 548883) (lf 94568200896536) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 1116994970223198266) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 1130514567479771162) (lf 58829979639883) (lf 58829979639883)) (lf 17114800375)) (node (node (lf 2214731789) (lf 7379508371979579588652) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 9372062992111659581512) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1103489672254357546) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 84122774184073) (lf 8412580087702768582708) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 9371981940512506298464) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612375) (lf 1130517869235929162) (lf 140202699612375) (lf 140202699612375)) (lf 3244351)) (node (node (lf 11476967587) (lf 139650191573046) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 1130525561656688652) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960523) (lf 6493992585651732906004) (lf 7449960523) (lf 7449960523)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 9150404799263056248856) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 12885770304) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996941) (lf 1103489671583268896) (lf 5167996941) (lf 5167996941)) (lf 1153058410315284664)) (node (node (lf 12013707411) (lf 8486340038001930223660) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 123159664394326) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272537) (lf 1130512369932877872) (lf 6510272537) (lf 6510272537)) (lf 3211543)) (node (node (lf 3959644179) (lf 139650057355316) (lf 3959644179) (lf 3959644179)) (node (lf 12953575611) (lf 1103472077786349576) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564941984) (lf 828753600028393480) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293511)) (node (node (lf 15369281699) (lf 1116992771199942710) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 134702523645972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324271) (lf 7010483408616565243930) (lf 69826438324271) (lf 69826438324271)) (lf 819754091852234763))) (node (node (node (lf 581639) (lf 9150485864056349065240) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 1144019866924957760) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989720716) (lf 1130507971080994852) (lf 990906280989720716) (lf 990906280989720716)) (lf 2089087)) (node (node (lf 98966046916740) (lf 918828889097732140) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297269) (lf 126459138850916) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558295504352788506) (lf 134705074077790) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244321)) (node (node (lf 156132396138508) (lf 7527109351664846848054) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115691389105) (lf 1103492968507588616) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258149) (lf 6051198665889813790732) (lf 7047258149) (lf 7047258149)) (lf 3277151)) (node (node (lf 10847144907794593103878) (lf 9150485882748046737466) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1130493676490096662) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 855785095410728998) (lf 811091) (lf 811091)) (lf 1026922976333217803))) (node (node (node (lf 1155085) (lf 9150548914451132366872) (lf 1155085) (lf 1155085)) (node (lf 1581233) (lf 9150548940839411433544) (lf 1581233) (lf 1581233)) (node (lf 12396644407632502292496) (lf 1103486373450989606) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17249018081)) (node (node (lf 14429642899) (lf 1035922479409578028) (lf 14429642899) (lf 14429642899)) (node (lf 1414164371814563866) (lf 9150593984532266614870) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701915) (lf 1103490773510832196) (lf 69825498701915) (lf 69825498701915)) (lf 3260721)) (node (node (lf 4362346513) (lf 9150449851752004452406) (lf 4362346513) (lf 4362346513)) (node (lf 13624713411) (lf 1130491476795719692) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 7010483400919983849484) (lf 135805726941383) (lf 135805726941383)) (lf 3539307)) (node (node (lf 11879620745) (lf 8412679170193105797178) (lf 11879620745) (lf 11879620745)) (node (lf 7047028745) (lf 137998776467478) (lf 7047028745) (lf 7047028745)) (node (lf 1859795) (lf 936853188446388286) (lf 1859795) (lf 1859795)) (lf 15435874315)))) (node (node (node (node (lf 1335429) (lf 774702705905336344) (lf 1335429) (lf 1335429)) (node (lf 12483657899) (lf 7896107289032050409536) (lf 12483657899) (lf 12483657899)) (node (lf 99740291233317385855918090) (lf 1130534358689366042) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 17114783975)) (node (node (lf 3288473609) (lf 7084369473998944649260) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 13691076684) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 1130514568553513002) (lf 47834326425623) (lf 47834326425623)) (lf 3293449)) (node (node (lf 101715094462601) (lf 8043681235024925491252) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244527) (lf 1117018059967381604) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144037465621479638) (lf 1130525566220091472) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408193)) (node (node (lf 12013854883) (lf 8265123229802647207990) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 1103464382010146836) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 828755799856988180) (lf 61030076604459) (lf 61030076604459)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 837753100688637976) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 8265105220901695832128) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 1130514567882424352) (lf 121510062301387) (lf 121510062301387)) (lf 2056411)) (node (node (lf 12013756563) (lf 105564659515436) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 136353804124246) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967241) (lf 1130525564072607792) (lf 8120967241) (lf 8120967241)) (lf 3326231)) (node (node (lf 12550627475) (lf 9150566944242804670516) (lf 12550627475) (lf 12550627475)) (node (lf 17114341567) (lf 1103475376321282056) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 101164197412872) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 11611185285) (lf 7527136375461634375738) (lf 11611185285) (lf 11611185285)) (node (lf 127007083520195) (lf 1103489670777962516) (lf 127007083520195) (lf 127007083520195)) (node (lf 17047609574) (lf 828753601639006240) (lf 17047609574) (lf 17047609574)) (lf 12080021515))) (node (node (node (lf 9740205138888510980100) (lf 117657945423896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 8412634141893413404744) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1130512369127571492) (lf 7449747535) (lf 7449747535)) (lf 1720444884563509310)) (node (node (lf 10256632912558071889926) (lf 123156845821996) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136901614297241) (lf 15435907174) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 134706147819630) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 1564833) (lf 8264979114614571089974) (lf 1564833) (lf 1564833)) (node (lf 9445602264933595545760) (lf 1103503963624030216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134155788370084) (lf 828743704692031500) (lf 134155788370084) (lf 134155788370084)) (lf 3490145)) (node (node (lf 12282290339) (lf 8265060181606887161914) (lf 12282290339) (lf 12282290339)) (node (lf 7047028807) (lf 1130500273559961622) (lf 7047028807) (lf 7047028807)) (node (lf 2023669) (lf 936849888703545382) (lf 2023669) (lf 2023669)) (lf 105560230330375))) (node (node (node (lf 11543879812) (lf 981868288764755992) (lf 11543879812) (lf 11543879812)) (node (lf 3959873587) (lf 9371927884122838220872) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 1103490771497566246) (lf 14027432137) (lf 14027432137)) (lf 17248821441)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 8412724223781565628506) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 1103503967650562116) (lf 69825364451415) (lf 69825364451415)) (lf 3424565)) (node (node (lf 10625756967207516176400) (lf 9150485880549023481910) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14161600707) (lf 1130496974353940492) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 765688909446594572) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023)) (node (node (lf 96768164659336) (lf 8412697184591615311930) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455598217) (lf 1130493676758532122) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040053) (lf 108864000032838) (lf 2040053) (lf 2040053)) (lf 1008923970718318603))))) (node (node (node (node (node (lf 286725) (lf 1144037459110920203) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 1008908578226700346) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362699792520) (lf 134702523695130) (lf 114362699792520) (lf 114362699792520)) (node (lf 8121147495) (lf 882809987549134910) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 9150593950447406153752) (lf 385041) (lf 385041)) (node (lf 12148170899) (lf 1026930673317609544) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 137999850209318) (lf 6107619411) (lf 6107619411)) (lf 3252619)) (node (node (lf 2214797335) (lf 102266661453876) (lf 2214797335) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 9371972930014716657754) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357932668993614) (lf 1103496271203270726) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3424567)) (node (node (lf 123158188531864) (lf 117659958689846) (lf 123158188531864) (lf 123158188531864)) (node (lf 1613893) (lf 1103489670241091596) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 828744804740546580) (lf 66527500755045) (lf 66527500755045)) (lf 3252619))) (node (node (node (lf 106663500726404) (lf 98966247473176) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131661) (lf 8265060184905422045248) (lf 26941055131661) (lf 26941055131661)) (node (lf 14631403723) (lf 1130496975696117792) (lf 14631403723) (lf 14631403723)) (lf 16577650871)) (node (node (lf 1204243) (lf 819749697295401004) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 8412724216084984234060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 1130534359763107882) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162383)) (node (node (lf 6789122479188201341064) (lf 8265060178308352278580) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705591) (lf 1103463281693196296) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510223393) (lf 138003608305758) (lf 6510223393) (lf 6510223393)) (lf 3195205)) (node (node (lf 1351717) (lf 1008906379203444790) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1103472078591655956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827469) (lf 999900282278887444) (lf 827469) (lf 827469)) (lf 1026904284635267083))) (node (node (node (lf 13221601413) (lf 864774698452910104) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 8486511185782886891584) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 137999447556128) (lf 114912724033677) (lf 114912724033677)) (lf 2105589)) (node (node (lf 3556941829) (lf 7527172396562072010796) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925142) (lf 136354072559706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449786056728) (lf 138001461477438) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3391773)) (node (node (lf 2214813717) (lf 9150593965840568942644) (lf 2214813717) (lf 2214813717)) (node (lf 1144019871287689398) (lf 138001058430984) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15369789603) (lf 882780300735184904) (lf 15369789603) (lf 15369789603)) (lf 3178841)) (node (node (lf 125906229502117) (lf 864793390150582330) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 134700107366420) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17181819056) (lf 8191237162221244547104) (lf 17181819056) (lf 17181819056)) (lf 864791188308672523))) (node (node (node (lf 13490004101) (lf 10201415704) (lf 13490004101) (lf 13490004101)) (node (lf 1369121227842879504) (lf 125357748158536) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449731143) (lf 134701181108260) (lf 7449731143) (lf 7449731143)) (lf 9445881521099733975230)) (node (node (lf 10268893331) (lf 139649520484396) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 139654620758136) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956382669815962) (lf 1130514569895690302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411)) (node (node (lf 1564823) (lf 9371783759039157452854) (lf 1564823) (lf 1564823)) (node (lf 4765294659) (lf 1130534357481406472) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 7674512144379207122956) (lf 61029942616103) (lf 61029942616103)) (lf 3457383)) (node (node (lf 11879637157) (lf 125356808634426) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 1103489670912180246) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056439) (lf 792726999885283370) (lf 2056439) (lf 2056439)) (lf 1026930672914726923)))) (node (node (node (node (lf 286731) (lf 6715389545532692463640) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 9371972912422530613306) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829174317131) (lf 1103489671180615706) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523800663) (lf 891820485338775620) (lf 8523800663) (lf 8523800663))) (node (node (lf 647215) (lf 1116976278525526040) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 9371981927318366765128) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 138001058709546) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 1677893641) (lf 105565196386356) (lf 1677893641) (lf 1677893641)) (node (lf 12685107373) (lf 9372063002007264231514) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862871) (lf 138001997692998) (lf 140202833862871) (lf 140202833862871)) (lf 3473723)) (node (node (lf 2886000675) (lf 126456051843126) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 1130514566540247052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 8191075026037589147668) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 123158187999296) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 138001058627616) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161192)) (node (node (lf 1812127763) (lf 7379535393577343860780) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1035940071595622476) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1130507971886301232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293455)) (node (node (lf 828750302635278472) (lf 125356405981236) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11732696719620923932718) (lf 1130488177992351752) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 141302345375905) (lf 828743704423596040) (lf 141302345375905) (lf 141302345375905)) (lf 3211591)) (node (node (lf 10773348923200854310916) (lf 9371972910223507357750) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 1130496974890811412) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 828753600967917590) (lf 69826438324327) (lf 69826438324327)) (lf 837764092583575559))) (node (node (node (lf 73735) (lf 7896107267041817853976) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 9150611986836148224064) (lf 7449485359) (lf 7449485359)) (node (lf 936861435992506508) (lf 1130500274499485732) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007229)) (node (node (lf 83572884127876) (lf 9150485875051465343020) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115288719541) (lf 15033253984) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 138002266783818) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)) (node (node (lf 1279039888104259596) (lf 1144013269855191092) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 175926223028272) (lf 1130511267736879112) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 1368103) (lf 7896107285733515526202) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1103469879702585366) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 101166076461092) (lf 974947) (lf 974947)) (lf 864793387331960843))) (node (node (node (lf 221195) (lf 8265105198911463276568) (lf 221195) (lf 221195)) (node (lf 12953460909) (lf 139651399532616) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502292552) (lf 1130500274633703462) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 17249067233)) (node (node (lf 14429659287) (lf 8486529189186280128556) (lf 14429659287) (lf 14429659287)) (node (lf 34638576050203) (lf 9371927891819419615318) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160135155916) (lf 134702925938750) (lf 123160135155916) (lf 123160135155916)) (lf 3178801)) (node (node (lf 1318945) (lf 8412580088802280210486) (lf 1318945) (lf 1318945)) (node (lf 5570650179) (lf 1103466580496564236) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526599) (lf 828747003226963980) (lf 131407143526599) (lf 131407143526599)) (lf 3441003)) (node (node (lf 11879637129) (lf 139650460008506) (lf 11879637129) (lf 11879637129)) (node (lf 7047094345) (lf 1130517865746268182) (lf 7047094345) (lf 7047094345)) (node (lf 2056419) (lf 101166881767472) (lf 2056419) (lf 2056419)) (lf 15033171979)))) (node (node (node (node (lf 548899) (lf 7895981166252251250712) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 1144016568390074426) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979607107) (lf 1130517866014703642) (lf 58829979607107) (lf 58829979607107)) (lf 16712130791)) (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856932) (lf 117661435084876) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376054855) (lf 1130511270018580522) (lf 6376054855) (lf 6376054855)) (lf 3211529)) (node (node (lf 101715094462613) (lf 864790091615698996) (lf 101715094462613) (lf 101715094462613)) (node (lf 864795044787683500) (lf 1117015860944126048) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14967070935) (lf 1130525565817438282) (lf 14967070935) (lf 14967070935)) (lf 3277119)) (node (node (lf 12013838499) (lf 8043744286519220420662) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 134699570495500) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960491) (lf 828752501322055700) (lf 7449960491) (lf 7449960491)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 9371765728147973521432) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1130511269347491872) (lf 44535388872717) (lf 44535388872717)) (lf 136905708437688)) (node (node (lf 14161191059) (lf 837764095804915756) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 125358687682646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120885321) (lf 1130514568956166192) (lf 8120885321) (lf 8120885321)) (lf 3227927)) (node (node (lf 6107127827) (lf 8043744285419708792884) (lf 6107127827) (lf 6107127827)) (node (lf 140200686117051) (lf 1130493675550572552) (lf 140200686117051) (lf 140200686117051)) (node (lf 9445746397716005126304) (lf 855785093397463048) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342663)) (node (node (lf 125905692565667) (lf 1144014369366818870) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 138001058529300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 8191075029336124031002) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 837768490630152203))) (node (node (node (lf 1122313) (lf 112160387203096) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 9372062987713613070400) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 1103489671851704356) (lf 5436465227) (lf 5436465227)) (lf 69826438225983)) (node (node (lf 98966248267908) (lf 9150503889449974857772) (lf 98966248267908) (lf 98966248267908)) (node (lf 12953526455) (lf 15301689444) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350219) (lf 138003608961118) (lf 122610379350219) (lf 122610379350219)) (lf 3277089)) (node (node (lf 156132798791692) (lf 102266795671606) (lf 156132798791692) (lf 156132798791692)) (node (lf 106115288670369) (lf 1130514566271811592) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 6124985642184786214924) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 10847144912192639614982) (lf 9371846811632964010042) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416071) (lf 1130494776001740822) (lf 5436416071) (lf 5436416071)) (node (lf 811059) (lf 882806693175001126) (lf 811059) (lf 811059)) (lf 102261695397895))) (node (node (node (lf 5167751181) (lf 9371909843336049639448) (lf 5167751181) (lf 5167751181)) (node (lf 3691421747) (lf 9371909869724328706120) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 1130507971215212582) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249018049)) (node (node (lf 118209782145171) (lf 1116987273641803820) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 9371954913417183887446) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 1130512371275055172) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 6510092321) (lf 109963377180726) (lf 6510092321) (lf 6510092321)) (node (lf 14161584323) (lf 1103472078054785036) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 8191075021639542636556) (lf 135805726941351) (lf 135805726941351)) (lf 3211631)) (node (node (lf 12416491657) (lf 963872581952913466) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 1130534358420930582) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859763) (lf 104465953521726) (lf 1859763) (lf 1859763)) (lf 868363)))) (node (node (node (node (lf 1597573) (lf 9150359763266782461976) (lf 1597573) (lf 1597573)) (node (lf 102266125508770) (lf 8265042170506912530496) (lf 102266125508770) (lf 102266125508770)) (node (lf 99740291233317385788735498) (lf 1103472079396962336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17114783959)) (node (node (lf 5435957257) (lf 7379517379178834346028) (lf 5435957257) (lf 5435957257)) (node (lf 103915996881045) (lf 136353133035596) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 1130517867088445482) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 88520954912905) (lf 8412616116499787612212) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956091) (lf 1144039658134257764) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 134704133898320) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 15235080355) (lf 8486484158687564480566) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1130485979774369812) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164155175485482) (lf 828759098391920660) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408255))) (node (node (node (lf 11074084997) (lf 9371783742546483036184) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123812) (lf 8265123235300205346880) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082829) (lf 1130517866417356832) (lf 114912724082829) (lf 114912724082829)) (lf 2056379)) (node (node (lf 7748434236364146507923) (lf 8043645201829859950636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 139652339056726) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510157849) (lf 134701986414640) (lf 6510157849) (lf 6510157849)) (lf 3162395)) (node (node (lf 14698111123) (lf 9371927873127721943092) (lf 14698111123) (lf 14698111123)) (node (lf 12819325111) (lf 1130496974085505032) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 7231979435594699227144) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 15369347237) (lf 105565599039546) (lf 15369347237) (lf 15369347237)) (node (lf 127008023060679) (lf 1130512368053829652) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248936145) (lf 855785095008075808) (lf 17248936145) (lf 17248936145)) (lf 963869282075574283))) (node (node (node (lf 9740205143286557491204) (lf 119856968712216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416622125) (lf 918844282260521032) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 1103492970386636836) (lf 5302214727) (lf 5302214727)) (lf 1720444884026638398)) (node (node (lf 10256777027746147745798) (lf 125355869110316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953526453) (lf 136354877866086) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675210) (lf 138004682702958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 1826977) (lf 8412553067204515938358) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595480224) (lf 1130525561388253192) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099004218327990436) (lf 7010429357724455305228) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3514795)) (node (node (lf 15503515811) (lf 918836585679126586) (lf 15503515811) (lf 15503515811)) (node (lf 4899528713) (lf 134702523662358) (lf 4899528713) (lf 4899528713)) (node (lf 2056437) (lf 999900283486847014) (lf 2056437) (lf 2056437)) (lf 105560230330379))) (node (node (node (lf 13691363460) (lf 9371927857734559154200) (lf 13691363460) (lf 13691363460)) (node (lf 3959840787) (lf 8486511190180933402696) (lf 3959840787) (lf 3959840787)) (node (lf 15101206733) (lf 1130512369261789222) (lf 15101206733) (lf 15101206733)) (lf 3162371)) (node (node (lf 18143619768341) (lf 8043600170231632674868) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911211163) (lf 8486511200076538052698) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1130525565414785092) (lf 69825364451407) (lf 69825364451407)) (lf 3506485)) (node (node (lf 12953329817) (lf 112162400469046) (lf 12953329817) (lf 12953329817)) (node (lf 15235342531) (lf 1130500272888872972) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 792710507210866700) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359091)) (node (node (lf 101166211170440) (lf 8486484160886587736122) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362699792580) (lf 1130494776270176282) (lf 114362699792580) (lf 114362699792580)) (node (lf 2007269) (lf 1071965575314260038) (lf 2007269) (lf 2007269)) (lf 1008926169741606919))))) (node (node (node (node (node (lf 548869) (lf 125351439925259) (lf 548869) (lf 548869)) (node (lf 58827026571307) (lf 9371954898024021098554) (lf 58827026571307) (lf 58827026571307)) (node (lf 114362699776136) (lf 138001058578458) (lf 114362699776136) (lf 114362699776136)) (node (lf 8121147479) (lf 8191246185913173721150) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 9371954879332323426328) (lf 647185) (lf 647185)) (node (lf 12550856883) (lf 9150611991234194735176) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1103512761730449446) (lf 6107586627) (lf 6107586627)) (lf 3260675)) (node (node (lf 1677910025) (lf 8043618184630142189620) (lf 1677910025) (lf 1677910025)) (node (lf 9224227823600260169882) (lf 9371981937213971415130) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357382577635406) (lf 1130517868967493702) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3359035)) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 1130511268005314572) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273498697) (lf 7010456383720266088468) (lf 57731273498697) (lf 57731273498697)) (lf 3375481))) (node (node (node (lf 1089541) (lf 810731502924365848) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 9371864829330008408128) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860459299010) (lf 1103478676466827296) (lf 119860459299010) (lf 119860459299010)) (lf 9372063017957162926262)) (node (node (lf 1543675923) (lf 9150404810258172526636) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 8486511192379956658252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 134702523875376) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211535)) (node (node (lf 720660063086346376) (lf 117659824472116) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705583) (lf 1130484879457419272) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457250336) (lf 1130534363252768862) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227973)) (node (node (lf 55528894275619) (lf 9371954895824997842998) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 1130493676355878932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827437) (lf 101165002719252) (lf 827437) (lf 827437)) (lf 83569997447179))) (node (node (node (lf 11074183301) (lf 9150449835259330035736) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1008911876761583680) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 1130534359092019232) (lf 121510062301325) (lf 121510062301325)) (lf 2105565)) (node (node (lf 99516071190675) (lf 109962706092076) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 139652607492186) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549304248956157976) (lf 134703329247300) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 3440925)) (node (node (lf 2214813709) (lf 9371954894725486215220) (lf 2214813709) (lf 2214813709)) (node (lf 1581121) (lf 1103486371437723656) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 7674737322161552801800) (lf 15504007363) (lf 15504007363)) (lf 3277145)) (node (node (lf 125905692565637) (lf 9150449853951027707962) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200129735) (lf 137998642249748) (lf 126458200129735) (lf 126458200129735)) (node (lf 15973613744) (lf 828753601907441700) (lf 15973613744) (lf 15973613744)) (lf 1008906378532012043))) (node (node (node (lf 13490135177) (lf 136349643374616) (lf 13490135177) (lf 13490135177)) (node (lf 11215908654132681342992) (lf 126457259802696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 1130534359360454692) (lf 7449862223) (lf 7449862223)) (lf 9445881521099197104318)) (node (node (lf 100615582834835) (lf 8412697176895033917484) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622809) (lf 8412697199984778100822) (lf 16711622809) (lf 16711622809)) (node (lf 15101305051) (lf 1130517868430622782) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 1826967) (lf 7527136373262611120182) (lf 1826967) (lf 1826967)) (node (lf 5033730115) (lf 1103463281961631756) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 8191020978444014092300) (lf 57731273252903) (lf 57731273252903)) (lf 3228009)) (node (node (lf 12416508069) (lf 126456320278586) (lf 12416508069) (lf 12416508069)) (node (lf 7047028805) (lf 1130511268676403222) (lf 7047028805) (lf 7047028805)) (node (lf 2023651) (lf 101166479114282) (lf 2023651) (lf 2023651)) (lf 109958276907015)))) (node (node (node (node (lf 548875) (lf 7084324427007554584600) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 1035930175990972474) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50032947060803) (lf 1130511268944838682) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800631) (lf 936856481612562500) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961593105863934033926) (lf 1143997876692402200) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12550824083) (lf 1117002666804592712) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1103486373719425066) (lf 14698569923) (lf 14698569923)) (lf 3449251)) (node (node (lf 2214797321) (lf 8043645206227906461748) (lf 2214797321) (lf 2214797321)) (node (lf 12953559221) (lf 9150612004428334268512) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1103512763877933126) (lf 15101321431) (lf 15101321431)) (lf 3506491)) (node (node (lf 3422871587) (lf 12214681654) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 1103496267310956556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621361843598311496) (lf 720657311219318804) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3473785))) (node (node (node (lf 4630585349) (lf 8043600154838469885976) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511147) (lf 125357211287616) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 1103486373048336416) (lf 44535388921869) (lf 44535388921869)) (lf 140754200477940)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1117004865827848268) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272585) (lf 1103489672657010736) (lf 6510272585) (lf 6510272585)) (lf 3326223)) (node (node (lf 828750302635262088) (lf 12080463924) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11732696719620923899950) (lf 1103469878763061256) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1153045214564942032) (lf 828744803935240200) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227975)) (node (node (lf 11611185315) (lf 1035927976967716918) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 1103478675661520916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833871) (lf 855785094336987158) (lf 61030076833871) (lf 61030076833871)) (lf 1008900880973791243))) (node (node (node (lf 188423) (lf 8265042148516679974936) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 9371972915721065496640) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769868) (lf 134702523777060) (lf 990906280989769868) (lf 990906280989769868)) (lf 1810621)) (node (node (lf 98966248267922) (lf 112161729380396) (lf 98966248267922) (lf 98966248267922)) (node (lf 12416639157) (lf 136354475212896) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 134704134553680) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785)) (node (node (lf 156132798840852) (lf 9372062981116543303732) (lf 156132798840852) (lf 156132798840852)) (node (lf 175926223028256) (lf 1103490769484300296) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806309) (lf 5682263784414951669772) (lf 6778806309) (lf 6778806309)) (lf 3490139)) (node (node (lf 56628540203047) (lf 8412616119798322495546) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 1130491477466808342) (lf 4899528773) (lf 4899528773)) (node (lf 974931) (lf 828755801064947750) (lf 974931) (lf 974931)) (lf 918836583665713163))) (node (node (node (lf 352267) (lf 8412679151501408124952) (lf 352267) (lf 352267)) (node (lf 1450157) (lf 8043744296414825070664) (lf 1450157) (lf 1450157)) (node (lf 101553310987325458780586000) (lf 134702523793446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249067201)) (node (node (lf 118209782161559) (lf 1026915280154820652) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814629418) (lf 8412724221582542372950) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 138001460822078) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 4362346521) (lf 8486367065097252634678) (lf 4362346521) (lf 4362346521)) (node (lf 6644392003) (lf 1130488178260787212) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526567) (lf 7010456379322219577356) (lf 131407143526567) (lf 131407143526567)) (lf 3457387)) (node (node (lf 12416508041) (lf 8043744288718243676218) (lf 12416508041) (lf 12416508041)) (node (lf 5436416009) (lf 1130525562327777302) (lf 5436416009) (lf 5436416009)) (node (lf 2056403) (lf 1071957878195994672) (lf 2056403) (lf 2056403)) (lf 15301640199)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043555118842196099096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 9372062984415078187066) (lf 102266125508770) (lf 102266125508770)) (node (lf 99739700883462732043010058) (lf 1130525562596212762) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712130775)) (node (node (lf 5435957261) (lf 8043591158634331406380) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 123158993305676) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376054807) (lf 1103490771766001706) (lf 6376054807) (lf 6376054807)) (lf 3227913)) (node (node (lf 88520954929289) (lf 109963242962996) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 1144037459111002208) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 138002266128458) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 15235063971) (lf 8265105215404137693238) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 137998105378828) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459499) (lf 828753600833699860) (lf 7181459499) (lf 7181459499)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 7084387477402337886232) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 139650862661696) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448781) (lf 1130512368859136032) (lf 5436448781) (lf 5436448781)) (lf 140754200461496)) (node (node (lf 10403111059) (lf 9371783753541599313964) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 126458199326806) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839069209) (lf 1130517867491098672) (lf 5839069209) (lf 5839069209)) (lf 3277079)) (node (node (lf 6107389979) (lf 8412679166894570913844) (lf 6107389979) (lf 6107389979)) (node (lf 12953575607) (lf 1103473177297993736) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564843680) (lf 891813890416492552) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162443)) (node (node (lf 125906229436579) (lf 9372062982216054931510) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1103486372243030036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538181550126) (lf 828753601236353050) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 864790088797028363))) (node (node (node (lf 9739988966106397196292) (lf 8412634115505134338072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 112163608428616) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 1130511269615927332) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640414)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 136354743648356) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 16443179112) (lf 122610245066955) (lf 122610245066955)) (lf 3227941)) (node (node (lf 1319067) (lf 7896044233139708969014) (lf 1319067) (lf 1319067)) (node (lf 7121298999747529801888) (lf 1103496267042521096) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13134550210374361710628) (lf 6272559594774731063308) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342687)) (node (node (lf 10847144912193109417990) (lf 112162668904506) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874311) (lf 1130496975025029142) (lf 57729796874311) (lf 57729796874311)) (node (lf 679987) (lf 891813892429758502) (lf 679987) (lf 679987)) (lf 102261695397899))) (node (node (node (lf 81000834017446539126980612) (lf 8265123213309972791320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 8265123239698251857992) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 1103489671985922086) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2105569)) (node (node (lf 14429905047) (lf 1144008871808679980) (lf 14429905047) (lf 14429905047)) (node (lf 105016045559979) (lf 8486529212276024311894) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701903) (lf 1103496271069052996) (lf 69825498701903) (lf 69825498701903)) (lf 3375413)) (node (node (lf 53330676293657) (lf 8265042165009354391606) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 1130493675819008012) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 738667311682322444) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 12416589961) (lf 9371909862027747311674) (lf 12416589961) (lf 12416589961)) (node (lf 110514274869385) (lf 1103469879971020826) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 107764488405060) (lf 1728691) (lf 1728691)) (lf 16643981323)))) (node (node (node (node (lf 1335443) (lf 9371720692151699734552) (lf 1335443) (lf 1335443)) (node (lf 12483649698) (lf 900825485704495168) (lf 12483649698) (lf 12483649698)) (node (lf 120410282221763) (lf 1130493677161185312) (lf 120410282221763) (lf 120410282221763)) (lf 17114783927)) (node (node (lf 3288604689) (lf 7527091331768779194412) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1130525563669954602) (lf 118211661586583) (lf 118211661586583)) (lf 3178765)) (node (node (lf 101715631349909) (lf 9150485879449511854132) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356211759) (lf 1144050653250650218) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338129) (lf 138002668781648) (lf 6510338129) (lf 6510338129)) (lf 3506497)) (node (node (lf 12013887651) (lf 981884781439172662) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878649893058) (lf 1130488178797658132) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 876645) (lf 855785094202769428) (lf 876645) (lf 876645)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 105563317338136) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 981890278997311552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1103503965234642976) (lf 112713566560397) (lf 112713566560397)) (lf 2105595)) (node (node (lf 1220629) (lf 8412580083304722071596) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967193) (lf 138000521297968) (lf 8120967193) (lf 8120967193)) (lf 3195163)) (node (node (lf 14698373275) (lf 8412724202890844700724) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866551) (lf 1103478674856214536) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181492323) (lf 7305766411889671651336) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 12148056197) (lf 7896071256936496496698) (lf 12148056197) (lf 12148056197)) (node (lf 127008023044291) (lf 1130514567077117972) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248936113) (lf 891813892027105312) (lf 17248936113) (lf 17248936113)) (lf 981883680853491723))) (node (node (node (lf 9740205143287027277830) (lf 123155503644696) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737416605713) (lf 117661166649416) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 1130514568150859812) (lf 6375989323) (lf 6375989323)) (lf 140204310388959)) (node (node (lf 10256777044238889312274) (lf 126455380754476) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12416622745) (lf 139653412798566) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 1103489673596534846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 1269911) (lf 8486340043499488362550) (lf 1269911) (lf 1269911)) (node (lf 9445602264933327044768) (lf 134699302060040) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134155788124324) (lf 7231790286609372577804) (lf 134155788124324) (lf 134155788124324)) (lf 3539297)) (node (node (lf 15503646887) (lf 117660227125306) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 138001058545686) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 101166210678822) (lf 2007267) (lf 2007267)) (lf 1144019866924613643))) (node (node (node (lf 112161729912964) (lf 8412724187497681911832) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282405043) (lf 1008916274808094792) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 1130514568285077542) (lf 15101206729) (lf 15101206729)) (lf 3187075)) (node (node (lf 13745439023113) (lf 819754095341912116) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 1008926170412744794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418639) (lf 134703328591940) (lf 69825364418639) (lf 69825364418639)) (lf 3522869)) (node (node (lf 15100813465) (lf 8043699250522946633782) (lf 15100813465) (lf 15100813465)) (node (lf 14161633475) (lf 134702523580428) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 101164465848332) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391859)) (node (node (lf 101166882275464) (lf 981886980462428218) (lf 101166882275464) (lf 101166882275464)) (node (lf 936859236700815496) (lf 1130496975293464602) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007221) (lf 111063023288394) (lf 2007221) (lf 2007221)) (lf 1026940568519524363))))))
set_option maxRecDepth 524288 in
private def p32367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15847288f1a9ecb096c7624f5584ee3d527a0cf651e822dea7b6c63b1caa3d345f480291ed7040c02b4f698c76326c72a8c989ecf1e1436e4f65845208946254f638f0a1a5a7a7c06d1e9d3d8631d846108ca3d7e63f8e5518f93d76027808f1df6038a7adc0ad1e9d3d660478f578d4a19fe33f86ed04d13d5614a8e7b05e13d4e3cd87069ea315942b48d0c9e9f05845fe4f4d8c7639542128b8b087a341a7a5c09f01362cc27a4c63d0c720b8c16b83449e8f0a547a2ce970c593d0e24b8aea9e83088c5bb4e478076391a74cce990c593cfe04f8f0c9e7b31fc2b48d028d431e543504f3b8c762ff460985691caa304279ccc7d0ac6321279bc09f02ba308a79ac6a5011d1a4634887990cb53cce0378051031a3c6c10786db1e631e543734f2f80720fe40344ef99df21b72796c0511e351a7e35287930d3d3cae01c807a9e5311842328d028d1b1cd4047868d0d5d3c9e354808e8d0b023c35286a90cfe1a14349872f0dcb1b9402d4f25811e0ec43548f238f0a1cba790c68b04c93c7e028805318f93c760c3821e9e3706340e94f198c763b0278bc6430c7e18f431c85f10bca0b1c1b083449e2b0da424e83b69e2715a41d84f118c7611842328cb51caa32ca787c59b06d2133420e4f0d811e1a9433f86ed04c900260378225012a0022785ce551a113c2635a80da9e0f02b40b08bfe9e0b304472a8c129e07015c00180da9e03166c6664eff9df6023a77bcef7011d3bf63c286b49df71ad477cc7850d513bde3558e4301b51a2e34586f48dcb001c1d84009849a18ec1308eb30dda002402780530cfe2f5c5f486e51caa083c2cd8bea9deb01b40378bfe9de731441118c8c9de31e4c3584ba7828a01ec0208ba69ddb013c016809902063bae02b8eb1811e3ac43494ec58c7e171262bcc57166a0f4c62d4eaf8c7a3bb2753c6430c7a3abc7538ec51dd63bbe11e8eed8332087a775cec51dc63372774c18b00de111421e8d011a3200dc1b380169dcf15841db4ee38c7a18e41a982bd857a0d12762cc891dce33047748eaf1dc608c4652824f00de014431e863902d2349c755808f0d521a1436e8eb505523b12774cee71982056c623863d0c7202645b281651dd23b1676283449dd317c42f281f7058d3b9e7538c6719120624757822102c2306c0368ee91dce027c0ad8c469dd33aac0b48d269dcf0924028863d0c72023c75986a9068e1a141a286dd05520742753cee31d5e088431e8639046a08e46528cc100de091c0b4816502b6349c5fa8c471d56013c04f808f0d521a1436e8ea719123acc75a834705520d12753cee31d5e08d4652806f0472330412381691a4e3aac0b28bf5009e056c623809f011e1a9433f86ed0442098431e8639068e3a9c1a24ecb9d961b6275bceb31d563ada772c7930db13b8e5cc815b188e05840a38c1a9dc3190c31e8edf84823b761228edb8326087a76cc7930e553b5e33f869300ad3b56021807a9da70744768c6b70eee1b7a767c0db00ae3b363588ecb8f261a4a764c3f909453b1e13983609d8b0d4c66e4ec38c7a086a760c43d08493afe34586e09d5f05840ad8eae9d7b39542564ebb8dc23ae6047868b0d593ade0ae8d269d6b06340e84eb384c2023c3768eb18f261a92757cc1b188e2f260a2814717922e64756c04100f53aae31d846308be3aa66888e551a3138563018e149d4f0af466e4ea58c7216ea751c5bb0b893a8633585b90cc539ee73d87069d3f09cc33c85ca8baf0bc42eb84ce9d3b03bc163414f826e053a74dc6030cb539c673887069d330a5c74bc7890df31e5c37c4e958bfe3a52347c78b0d1e1c741a64e9584fe0a82749c6711d23186473746318bf619c43184e8f8bf619c43174e8d832e0092745c6910e313a26307865a9d0f1a4438c834e9d0b0d3c15b8e838e321c063cd87009d0317ec17386329cff05d41a746fb8df60d3c347871c9cfb1e6473dc79b0ded39e613a82969cef019c20247818f0217623a5c74b0f361b0a73ac6390c26198a739c79b0e9539c63cd87869cdf17ec3174e6d8d1e1c1415b4e6b8c7a0c04181828d043139a63638e678f1a1bea732c01f0042152a731c1a1043139862fe85589cbf183c19082b49cbb006401083a09cb7393c72cc1930431395e19a830088430de42104e5586f210a2729c5ff05ba0c3c14f46378ce618da725ce4b1a960f6c6a34e5184ca1b643c986ec860b18f418683049c9f18f41824e4d8c7219bc18886509c970fb41ea8d489c930f0c31083c09c8f04740344e458e62390e3bb86b69c830c2c140829e832f06540cb85f8894b18841e184a49c7f13ac2274e3d8bce17cc25346758cea18da31ac6150c6938ee22a84729c730574714475188b211cc282873b0f261d4271bc1111c6b02bc0664e3389d6114a718c5fb0c6d38be2fd86130c6538b631c863d142938ae3c9873a93eb179425389f4895712ac2f484a49c532d542668b5c9c4f17fc0e0855e93eb18f44fa4e1d86e63872712c3f51c470dc41e14e2187f20f0a70fc3fb00d1387621c842083930fe41e041b7839206dc01242178332085a3b0c7970ec1386e27586509c3317dc2f482d703be0b1a70bc5771475385631686590f0e38263cd87989c0f09ec18c82ee9bc7382470385691bc528ee0cc81e29437286c25884b51439286e50d84bb1475384e25884b512ed) (ReplayFast.packedGroup 6 0x97e2f885e5058a097431c825f12e2294c413c3251989097e2f885e5058a097431c8cc5063a0c644da425d8c7a09bc45a420584be058412f825d040a301c0ad8bf90c7a3d240fb8165104e20ea12fc25d040a38b42ee85f10bda18f412f8c0b180e07c45fd855b141206a44858e53059e2714418c32112c1097e71685f10bca18f40af825f058a2584139888f1389097e0af8e2d0be2179431e81eb0596258412f82731389097e1108ec30642324463a824f163909761028e2d0bba17c42f685e50c7a20c443d815f11fe0974656825f138a0c844b082cb059e079c4858c4d0ab606a4504425f8c8618fc7cb425d8c7a190c31f825d1f2e271212ec8ff02be38b42f885e50c7218fc31e825d0642258416581df1d45097612f825d04423b0c0af863d0fae1f545f18c911f1a088c63a8c53031a07d47c5821316922ee43748f8901fe1e1434b805691ff057c71686430be2179431f863d06b20b144e28961111f0c84662487b980e300c10288311816092c31e82050fae1f54716822104362ffc1118f9317f62cb40f3809b17fa063410986e90dce1e143ca86dd0dde3ad419082689063088431e8ec302c22ffc6038f4902b605947c9883b17f2209e5e581031659081647f8161040a301a13ec60d09ea196a102c8ff04423b0c48a827d0e0e1e6c37b863b0c723d240ad816502c205a45fc8bcb17fe3bd460b82051f262cb4081888f106221ec16784fd104e3bb47c748ff922a23fc605815f17c608847618c91040a3e2c5dc80a71f093e3e13b8294922b23fc110891502c23b0c648820516393e360f381eb18a6088c6564b1d82c208847618c9100de057c5f18cc5163a088c1138cad03ee2d240b1815719d630c4776845f08c611647a68ce49f0733942308cf0963b3314110863d18a607c46568f8d17060894648894d8326087248ac27b055223fc13e87070f361bdc11086390c7a302c761834517fe05940ad8bcb17f2301c7a482dd06a63e4c6018b2d0446040c14a882691ff088431c863d1f2a23fc192831914a63e8c31c8317044217c431e8f9f1ca6253410d85dd0bda18e458e8c4a91ff3e5413e87070f361bdc110863d11fe3e0c18e8915043632327c1cf95062e3e3c0af8fa4922b17742f68f8305aa0b3c48a8295034a156c7d44f838bba17b44b88f83052a06947cc48ff9f2a0c5c2f885e511fd09f62f885e504fa0c5c7ca82f504f623fe13b8fa502be3e3c18e88ff1f3a079c7c182cb12e123fe2f885e51f563e0c72982c511fd3eae32185dd0be224544b882cf053d3e96110863d1f47086c5ff4f95840a3e547d28fa3063a3eac6038f9303ce07c45968bfd1806013404d8eb50cff19fc36c4fab97f6301c2ee85ed0ab63ea44b889a903523e0a7d4c2d5059e24540d48a4a9f470c5c2ee85ed0c7226d47c78fa917f63eac1678fa29f57190c2ee85f10bda18e414f8fa29f53301c31c81f105aa300c52983491f4f05645fc4fa59f2a0c5c32186390c7e0c9418c8a531f4a301c0f381f117fa0d74157815917953e962ee85f10bda18e45fd8e531f47253458ec1a90ab62c727cac3170c8618e431f8f95064a0c6452981571f4309cc1ae4f9f8c8618fc7cd86430c7e07c47cb4f9582be0c5c32185f10bca18fc7c7831d1f2a3e740f381f105963e5c4b84f9d82be190c2f885e50c7e3e727cac15f0c8617c42f2863f1f2a3e7616289711f3709cc1ac4f959f2a263a7ccc1a90ab626a27cbc15706b93e562ee85ed05aa156c2d38a4a9f1f17742f885ed0bca18e44da82c50596079c2ad85a7163909f617882f304fa09ec1028f859f0a3e3c0b08b2d180e3e4e0fb81f51806088c5fd4f918142023a7c7c22116923e3c7958b829f1f089c1128c5303e632b27c2cf8518163e3c0ab8c309f1f057c5f1809902063e24026822100ae1a4c3c986d91d6a31d47c68b83044e089462981e519593e3631d863d0286006403d4f8b8c7618f47c34f898c7618f40158bb91f0f02c40a14f85809a01bc0b0816502d2056c5e58c1717f2026408180db0d621adc3c987770d261aac047846308be11647b68c129f070b5416e88fe9f0309ec19282f09eff111403f47998f361e6474d4f7d84ee0bc4383879b0f0e18b27b2cbff0b36304a714ce291659028e051825b0c8618e431f863d1efa3d941a24f7d81463dbc2f885e502ca0b1a7bdc5ed0bca18e47bcc57f0b753dde123824918d13dd678f8c691932075c2b38ca29edf096c76286430c7e09ac7b2c15b06c109ae31c863d068a077c75240a39d86096c31c863f0c7a028c762815b02ca05840b485bb1dea172c2348f6503de077c2bb8f4b068a0d1c13586f10f0a1a5c7ba8bd716562f3c5f78247009a3dbc7864f759e96013c7b88c25188230dc12384631e193dc60278f73048e3c347b78d0916ba3dc46924f73809e2cf46518c991ee3040c1ef805e9edf118c22f8b511eda340a7b2c63b0bda17945ea8c691846320c2bf804f048e027c72a8f0d08be31fa7afc46308be3d7a5cfcf65173e2da40a28b6e973f052c0a38b9e9ecb2e8c5fc814916e5028e7a480a29e5f027c5b940a39ee23d940ad81cd1d8617b42f286391ede0254051809f0b762dcc61e8f2f0afd3dc67b2815b1d863d2c7b7c249039a01442f685e50c7205a42dd81610afe3bd41d58f6f1e1a3da422f8c9e9edf092402886390b76)) (q (ReplayFast.packedGroup 6 0x1aa43c987850d261cbc7da82a91f9e2fac2cd86e517e93f3e026863b1caa10a45f4802306c60dcc0f18be70ac23eee1e983b09f6b057c0b18bef1f6e05845f1897717aa3abc5eb825102ae2f3c04c804d00de023c35587770e2a1aa43c2872f0d4a1e4c34986e517ea1954197834917be07ac5ed46e5809a18e42dd85770ac22fa45f983df0dc93e1e291847492ef055c0b1816102be01347da8977179e2f8c5f7809904aa3edc7c38fbb011e1aa43c286dd1e3b18f475a81d11e3a2f5a7c3c15f02c225dc5f1825502ae2f3c04c8fb50be217940e682cb009a190c31f835d17b60d243e28fc092ef055c02a89771f0e02647a58c289f0f3ed40ab815f0c7618f47e782551d9e3a1c0818f8717453f4e31e8eb503a23f2678e8c249d9f013478187550dc2074400880051d9d25de7da815702c6013431e8fcf04aa3f244bb8c4102063c0c3aa86e11d6a07447e8cf1d193d3c0e026869b0d723c0a7e4cfcf04aa3ed40ab804d013202445b98f8b1f3e2e8c61280ff014e3ad476880da92ef3f3c12a8fb5009a18e44bb87770d561b7c0e881d7001a158404785bb132f119c75549779f9e3ed40af81610be217940e682cb026208140ab8fd11f9225dc13789969df33be40eb49978c7218f44b28ec31152082461249779f6a057c0b085f10bca0734165815702c619042f686390c7e195427d84f3188e16ec2e08c450afe30f429a83f1132e0ef44bb4fd19f9e3ed40af81610be217940e682cb0c763f34139896a9f9f3ed40b08157009a18ec31e8f89186202640818fbd80ae1a4c3c986b11f793f3631d86390c7a268c18e89589f9730ec72a8c369f931adc7e14fc7811e0cbc35587770e293f166128f93183d3f0e026863b0c7a040c7dec0db014a050a7dacfb502ae05840af804d0c8618e431f863d179e2f8c04c82551f7a0d747d783491f821f3419287de9f83057c0ab8bcf02c22f8c1a4816317de3edc7ac4fbf97da17045fa4ed79dae1a927dec15f02c62fbc7db816117c609540ab8bcf013201347dd808f0d4a1e4c3498f8b173a00ac08480569f7701bc0358bd71f733e7c5b54fb78c76117c2318beb1caa2fa27dac15702c2013431d863d055e3e2461880990206015c34987930d4a1ac47d8824f19223ece10f801f02853ec60b081571862040c04c816319d6013431d8f8b1772029c06e849d19c63954672807108be023a7d7ccad055e2f6a375c6ad041a1d543754fad82ca0b0a7d5c63d189a3b6c6454fa99f52306a7c9c1931f253ea61768ca49f4f10a465a47278f0a1c9a7d2c6af076a1cd638b87349f3f18f4118821a8d3f1a7c0474e2b811e11d471586a49f3b02640ab8c229f33322c1768cac857b18e431e82bc9f2b051c7298b809f2718f4116821c9d0f03fc7434f8d9ec61a8a7c2c0ad01b53dbe2788b109e7f0c741a64f33888a346a752c79d0e131e5c3844e8b9dfa1b4a743c109179d394e11c8ed4963b1e2c38e4a53925e26d6061886493531bac00b87550d11269600c814292e325c45e7810f165525c6083810516610446321863f022a04441ad490b8c7218f41a98344904f180c316474d8f2e1d32383ce870e0d1e2e3c6878a90371ab4047425f9816057c5f1425d84ee0a5a102c63b0c7a081412e881b104e057c12f8cad17c6013c0ab8c31013e058c675890b1922087c757802318ea10a41248ce500e2117c786490b813e18e40378247121633c42dd85611e1a3ccc2318c750aee338a485c467121524562148ce49217091c0378f3e911f079c662487b843e324212fc15f0c8618fc12f887b1f2e23da43dc6430be2179416582c51d5e079c16a823d111d097e32185f10bca0d1c447883105960b14757825e90630d1c31e887b106238b247bc63d1229223e31c863d116a23dc18e88c0904f206c605825d040a190c31f888f17fa209c1ac835d05aa242a447cc0b0c8618e431f863d1d5e223c4b888b511ee0c7446082d506b125c63218970911f302c321888f12e308f40f38c06922b21ec4e2488f8c7218f444788b4921718ec31c815902ba06045e58c17055e26d44cf84f3134923fe028863d1d6a074478e8bfe904f206c47f88271f4d23fe5fe8c0b0be2179431e8bcb05960abc43d8960904f2ff4028825d1806206c605824b040a18ec2f885e50c7218f41a4809f138a1f7451f8a5310f63acc16584fd02ce305a40dc25d040a18e431e8ec502c2300c40d8bfd00a2092441383451d4a0aa40ad856117f2075c04f8e50904f097410281611806206c7628347104d229636e81d0904f2ff412480510c76056c0b48bf91ef6305c04f8e55182601c422f8eb29037028c3218eaf1ede097e0f3823c84bb081412e8161040a097431c863d04be0d141a98c0684bf09cc102825d02b62fe42f885e502ca2f2c12f82c71e9207dc596810304de206a12fc169182e05945e5815b17f207940f6826b1d5e2fec5968ea717fe3bd423382531dd90976137825f1816097431c88f7063a09cc460425f84ba17c42f2863902be097c0f582cb104e21ec136888f91ee0c94452487b8c7221ec18c832514a521ee31c89b5063a25c2413c5ed0bba097c0f8855b02be17c42f281eb0596314c677887b104e154c4d4482784ba096c13d882705e121ee139826f1181209e1a68e8b0e0d097e0af825d0be2179431c82c504be09b447b88271149) (ReplayFast.packedGroup 6 0x3640a38bfc8cfb03641578c0b00da21ec04c80d7009a3c2433e8ce71e06009c014802d005e2e0c6298ce100f601f47298221087e3ebc672824908aa3aca103c1030132035c06c804d0c7218f41a3820705520d143fd82af181601b4784887b0cfa339c7818027005200b40178b8318a6338403e8e53087e3ebc672824908aa3ac402f4f0381b2302c056816d01ae05ac0818099009a190431d86390c7e016434987930d62037424985390a3519f678480d9181602b403681030132013431d8f7100b21a4c3c9867d002e0d8c2148f0319c93dc60138029005e2e0c76b8ce09e070364605806d0132013402c86930f2619f400b83671e06338243dc63d030e063443d4f0987de339c78483e919c13c2606c8c0b1e0705140a38bb91706010476bc44500f93a1e1b883c098f3026457ac04d00bd2756249851d0a351fee1a3863d0c72081c154834518ea0c6419080d917fa05b432086390c7e18f40a2814702ea2ea45bc8a07008201f429c844508f231e41f489d4840f040c04c80d701b201340ea8bfd00da3e1435886b70f261ddc34986ab040e023c3fd8c49117300b402b47fb8132013402b802700522de4729807b18da08d47bb42078c7617c42f685e50c723d847af8c89190616ec0b482cb18ea3f34418841318fe39542bf41d58206026406c8977040e300c0ea8bfb1f261fec5ff41d58206026406c804d0c7206247678f0304ae1d5460d86e103a9081e4bb8207020602640268f850d621e4c34988b916fa00a402b4977820602641248ece917301340818f850d6e1ddc36f86b10f261a4c04c863911723b3c02b8257000a00b44bb81d583aa27c62b085ba92ef32947c98c669173040c04c87fb849e3b3a193c5bb1981081e0268103040e3e1435887930d261adc3bb86df0206026402686391d9e015c124824f04ae00140168fab03aa3e7c2b085bb1949081e081809901b23b3c124824f18063e7c5ff40d98c7618f40b1897701b23e7464140d99f6a055c0b1816102be190c31d86390c7e3abc103832701b2117c233845908c63aac7b485bb0aee343461b8ce31a0e340c2e084251e9a3c6421c835d048232cc23d8cf5069208941f588b8864f190431d85e50c7e17bc037806b00e230945bd8c9b1ed2395478c849d095a14d464e85230ff503661038eaf01b23ed40ab816302c2057c0268e871922309404c8103064e023c3548ed70f0a000c78443279d5e309432085e50c7218fc31e85ef04b2092c6528c8b0b7617042bb8535193a12b464c8523093a2bd419389f09daf3ed40ab8eaf184a040c04c8ed69d0f3ed40ab815f1ee23a1c0818fc29ee33dc406c8fb502c201347de80031f12036c1288efe9f7b3dc406c8fb5009a18ec31e8fbc9ee3055c02a80991e9602447b88c289fcf01347754fdb84a2091c6564ed7809a3b5a7e1cf8b17453dc6098820502ae026404e8c3d16e63c647b88c3a840f3abc06c8fb502ae058c0b0804d19d6310464f809900de0944103808f0d521e1435a8fc2840f058c31d863d1fca3f6c68a40d99f6a25dc0ab816302c2013431d82a9040e320c6758c411d5e02640818c9f19aa01bc12881e718c600b40c58eed00ae1a4c3c9872b0cfa3f9468a8e5508523424011836306e6078c00b8cfd0ac203641e983b29fcb18e422e84611a12349c7efc5770b753f3e6938fb38b363452103c9770c7618f41038f9d9f3a3ecc6344fb184963aca7cec9771f623d7c7da81571846040c0b08c751f3a013403782511dd53ec60158f8b17513dae026802f07d601627afc63b1ebd081e31d86390c7a081c22f846708c63aac2dd85771fb6340a103cfb502ae05840268fcf0e561e4c3498207005a3ec47b58c309f63081c0168fcf0e561e4c3498eaf1f6a055c0268fb1184a3dae04c8f6a9fbb09646524fb19f9e1cbc3c286a902ae013402a806f04a23f9c04780991e9607ac6144f718b36170462342079f9e1cbc3c286a902ae0584026820703ce3f746298c1f00de09447f242079f9e1cbc3c286a91d5e055c0b08c8d040e01bc7f38c52840f05847da8eaf191a3f3c39887770d6e1cbc3c286a90e561e4c34982a9026208140ab816302be015431f819103c607947ef8ccd00e2166c7eb85770b9611a47f38c311f6232b404c82071ee13f9e0268251185a3f9604c808e9fc73abc31f85c50aee32646598c3719c6094404d8fe1869209a27efc63b0c7a3f6e214802102853f3e1548fb5009a18ec7e78fdb18ae06440f381e3199a158472a842919b2332c1b183df0761315e02680550c76317c72a842918b60d8c1b9849d18ae0eba7eeceaf191a079c6254fdb9f6a01340b082a91f9e3b9c757863b1fba326c7b48429093a328c1b18fda9dcf18ec6728e550852338c0118363093a3b9c0f14fdd80de3f3c7da8157009a18ec1288eed187639542148c45186e0d8c24e8fdb87be0eba7ecc49d13ed3f3e7578fb5026208140ab816100e23f3c2cd8c91184a096464681e71fab3bb46254fcf85523ed40268fcf1faa158478a8fd70aee316c0f38cca9faf319c0f38cdc9fab18e40f185bb0322319a7e7c0711d5e3ed40ab81610c723f542dd80711d5e01342b08f150aee338c61b8fcf19313f566788c47194a3f3e1288eec9f6b25dc098820502ae058c0b0815f009a2f545e78be317de3abc04c8fb717ae01bc128808f0d4a))) (q (q (ReplayFast.packedGroup 6 0x16a1b6c35305da3eac1b68355026e1ac21b6cc8d1f2631421a9c63b0c7a1bcc4ac400981b20d4c60581d51862081c43d80d70566242c156804d12063314004836d19e222f47d7809b06dd22f631c85bb0c7617b42f2863d0afe395467284cd138228fc137821b117a0824648436d81b2302c036887b01ae013431d825708ce25dc7d7836d03a61b843aa86ad0e66023c65b809119ca2e0c2668f9f147e166c648497784ae013404d8f5880130364605806d10f6013431e83551f5e026c124836f19e2119c759822104363244004822317063b54629436f849218e42dd85610cfe074a1a9c1d5055a081c06c815b17f225dc1a98249049e30a461282711d850d4e02686390c7a30b41a98c2901360dbc62385bb0ac209a437887850dba074c78d8fc88da7087c612436f8b563b12156c1d501b21b4c15982ad1816056c5fc42b382ba05a461842ad81ae0754369890b068e081c31e897712060ab4124824f13923eba156c87b015a01b4026863b0c720ab4673809d08b2023c35286a70d521e4c3ca87850d261a0439c86dd03a615842dd8cf10ad2338c72a8ce5099a0acc1b1800706970f0c1e5805a8567013400b8417004e00a4215807d17050ab648182b3055a21ec056804d06de074c37087550e6632dc672845f069532de31d8e550852338c1b1849d08c60eda1b7c6390ac216ec678836d8aca33ba1a5c06d009a1ab4344808f01363dc41a580170e360db41b7877f8f2e1dfc2ec490390f6013465b81d10dc21d544814cb78c7a3126124824f195a272664889bf84de086a4bbc20703aa18e431e815b068a0aa43fd8249049e30a4612897184de3b0a3fdc04d01ae01543fd490b99d6056c62046d3840e075406b80d90be2179418b82af05963f3441886d30f9622e4485496b8c7625ac0eb86e10eaa1ab404784130b6234546938e551ef525ae31c896a92170abc12a804d0c7218f409b896512161d5437081d712d715842d685bb1a4d242e02689038d72041c7c248b9855e095406b804d00aa05743fdc9710ff63e12452c22104191fee35b87770dbe3f4a3e5cc1702ba2fe2369c831055e3f3412a80d70bca18f42f784ef0ff61f2c18e86d28f97036402686390f96229424e84f9182222e404786a90f0a1b7447f48a58c721f2c27780d701b2013431d85e50bde26642568e551826117c45c808f1eba1aa40088785114922e631d8e5501b2026c048809d18062dbc60a8f9f1eca170460d47fb9f9a04dc379c4ef01ae179431c863d0bde2594369c4fb094e255a103c1d501ae036431d85f10bca18e431e85ef17fa308c0ad815d059631d464182070da2133463f8e55085231f42568023093a087c63482ed12ae0c844fb46d18c7618e431e8fcd06320c84500420783aa308c0ae8c831ebe035c0ad8c750be2179416580d917fa01b4026863b0c7a081c634821f0436008c110842918fe1334358827118da026c7d846b18c7618e431e896b14820c944e0420783aa308c0ae8c8301ae056c63a80d917fa18ec2f286390c7a17bc17682071392270426684fb18fe3af44df420783aa308c0ad8c7504a205746418f5f040e31b414dc35518e1081e06c8bfd00da013404d8eb3044208941118b791daa31220eac2070536075436886b10552242c63846b18da2081c14d81d502d2320c7af8f4f01b22ff40818099009a3e1435886b7028e1e4c3bb8b790d9e1aac7cf817b011e31a429182531902170464446d1853605a410381d519063d6c081809902da035c0268f17190a19f41f9805e8cfb1a4c34b87930f0a1ac436980dd0da205ea0eac16902060264026867d1172075436986d50f0a1ddc34b86b50dba1bcc02b8103009a000c06e849302060264026805f07961fec7d58cbb049e3c6c24e8561078e32ca3fdc0991205075633e816902060264026817b03aa1ac43c986930dda015c0138029005e240c65d85230ff5240e12482688ff72df46588ed7196d075604c810302f622e431f863d0c72075415483450c8605b433e836102d20364026890300da02b40a387fb01ba1bc437a86d10f0a1d5465d8b9318c61a5c3568249008601f402b805f011e00bc2358f3319f9240e2908c16917318fc31e863903aa0aa41a2864302da19f41b081030132036402682b10d261a5c3c987850d621b4c378817b0ff6300c12482610442088c7d147fb82d202b40a2814701ba1b4465d8b931786092413082211d591b4631d863909e213d47a4887c8cfb075415481690206026406c804d1216301c66a80ad0cfa314415886930f261ac424b80dc8cfb03647ca8c068563013445c429b8206026406c804d05360ac44bb867d181632b47c286b1028e1e4c7848b830d260164729802d18a519f614d82b10206026412a8ece85630a6c06c8207020602640268bfd18ea3e143fd86b516f205143c28ba90e263ab47c48c6904a20aae176832a853705b406b80d902d613bc10381030132013433e8bfd18ea01b405682b105561fec5bc814517523ab41108f8918d20944176829b1ca63124016818b041a1ba437387850f2a1a5c35a86d100b20374257817a853703645fe8c7518d20bb41288221175231c4036804d0c8618fc31e8c6d06ba08f414d8903052e1bfc39187a10c7a18e44e48eb31ec2195a7c4c221009a3e7c11a8c6d1892092c016826100ae3dde7b186f08ff7) (ReplayFast.packedGroup 6 0x59402686430c7618e431f8467117a0d7419787df00da023c35487850e5e1bcc4b58c2318ea31fc636865512ed25ae4b5863f0c8605940ac835d0c7618e431e8187031221ec10f8fab0caa309464d897786921334520496b88ce0134036808f0d521e1436e86a50f261bb431f864302ca05641ae81d10552272432a897712d630ec26686d0939318f46488cad0436088413249778caa25ac1a489030da125ae03684670c7618e452089771207133465a47df8c7e190c156816502b20d7423380d90c722ff46058bf9180619541a487df12ed0cbe156816502b222f423380d900de0cbc5fe8c0b17f2300c1a48976917b119c27f80d9009a18ec45e820517fa240c77a8bff1eca023c2cd8e5508521aa479d8c1106c60dcc3c28c0f0e5e3eea481c0d9009a18f410f8f9f0046061c5b7806b0052023c1b686a50ac215a43c98c1106971a4c1a548bd88ce13fc156815902ca013431e806d011e1a9435486ab0f261e143bb86930e5e1b743a9832f0de622f46118c31187630947e28655099a087c1588507003e3f4c07d8493055203e245ec46709fe0134036808f0d521e14397832f0de61aac3bb8753055a05944818655117a133464d8f9f028e2e32481cc911f3e051c5c148bd8a42140a45cc57b078d1fee31d86391922326c32a84cd160d1bce026863b0c7a1024214802306c60dcc10f8c9518d21fec7b4432f88ce13fc026806d011e1aa43c286dd0e5e1a9c3ca87390dce0ab40ac81650c760cbc72a842906c61bcc1b98f19117223dc45e8147171523de0a38b78917b01342b48f1a917301346118c37186a1fee2b48fba8de718ec156816502b2119c026806d011e1a9c3ca86e70e720cbc21483631caa1aa43c2872f0de6308c61e8c3707b23c4a379c1d5055a056431f86410a6a18ec0b28467009a01b404786a70f2a1b9c39c86ab0eee1c5419784250856395435287930e7618e431e86f30caa0bb41968175140d1bce6738ce30a460f64237432f80da119c3798c7510f63394266859b065d1bce31c863d0caa0bb42ca8a14865718ec31e832b186116be2cd89fe89ff0ab40ac816503aa036431d863d0132026c048809d17f230c46208c4718522dcc61e8f9f1e323094195cc3b05da166c26689fe855b075400480d9009a18f45e58bd517de01b41958fb7055a2f5c10f802309fe2fd412b85af06da026c0488fb917b516be2f285ef0ac215a45f484a7079113fe00480d9179607545f7863d055a2f5c5ea821b1f6e0cac036804d0c7216ec2b0835306da09241378bda86db3aec0e942ad801207545f78fb717aa0cac06c8bcb00da013431c824f055a2fd42dd856103a61b843aa86ad011e0d4e04d809d17b617045f642ad80122f5412781d517de3edc19580d9179601b4026863b0c720ab45f584cd0b362c2c32a8be302b62f3c04c808f0d4e1e543738739065f083c2d4841a855b0cac06c8bcb00da013431d8e5508522fa4010801d06c60dcc2b48be7005e0f4c1d8872d0e5e1e543c286810d52005c04780a901322e745e78bdf023e03320eac00902ce2f5419580d9179601b40b48be304aa05745e780990be21794165804d0c7617b431c81d5069220c43688bdb055a2fd42dd85610b82074c2bf8bed0dc239543aa8beb0d5a115404742ad865603645e5806d04aa026402682ad0dc21d54356869b011e104c22d84651eda2faa156c25503a615945f941d58012059c5ea832b01b22f2c036816917c609540ae8bcf013217c42f282cb009a18ec31c81d503a6158419785bb17b62fd42b48be91caa2fac230808f0d4e1e5437382ad17ae0bb42cd8212865f0cac06c8bcb00da2f3c04c8be3009a190c31f825b06ba23dc1b78bf50b5e25da195c63d030e063410f8bd683ab0134004816702d22f8c06c8bcb17aa05745e7809903aa095436c87930dda0cac1348fae8657059c004815d179e026406c8bcb00da2f540b48be304aa013437087550d5a023c36e87850e261ba431d85ed0bca18e41568bd7031a0bb419682130b622fd42dd85c10afe2fb472a845517d50ab606c8167179605745e78f9f040f051c5b541d580da095431d863d1e3a1b8436c86dd0eaa1e4c3c286ad0dda1c4c047832b05da2f5c10f821b00460884214826117d62f6c23084551f7d00262f885e501ae075410382ad00120c5c15782cb0de61fec1b6809111720abc18b80d701b205ac45e80ad055e0954026863d06a60bb40c081d1030e062410f8fab1896394c5bd41818c761b8436e87550f0a1ae438980e3065e13d427d86b10302266a1b6c2af0de602b40368255062e035c06c804d117205ac45e836d0312074437086dd0eaa1e1435686b90e26023c07184ff065d23fe31d846108ca3f2a45ec31701b218f40b58cd519760d54358813712a11fee0ea8207055a002415780d70be2179418b82cb0de60954026809b0cfe1fec45c88bd1a4d22e615788b90de522f603682550c7618e431e88bd193e0bb44ac896512d6258245ec63b0c7a087c10d8023044210a475984611a291fee0268255055e026c33f86f300da03643fd8353117a19542338fc6917b18f475b8fa90442086a33fc6390b76158433f81d68de7095406c87cb11fe1b8436c86dd0eaa1e4c3c286ad0d361bb4389832f0caa306c3798c03013609a2379c0d9009a170460a8c19013a11641f8808f0002)) (q (ReplayFast.packedGroup 6 0x247578ef50496013404786a70f2a1afc6088d0919322fa417680ad02723c3426682251e9a340a3e5c63f0b9611a40048eaf01b2190c31d863d0f9630446848c991a1a117c1768d03084a3d3478c8e1d08f608941208cf507d622b23e5c63f0b96002475780d90c8618ec31e846308ba1f2c64f8d251a2a0bb41ef84251e3211ec5c98241172d3206346824b0c7e18e476280090b9616ec2bb856103aa03647578ef50c8618ec31e8bf9184a311461b82ed07be1a1422e8c3b084a3c6423d824116e62e5e11288ac8d0b0134342468d9d8a002431c85bb0aee15840ea80d91d5e3bd402682b30d1a30946188c45186e3104123816507be118c5e7808f093a3e92346c1d505663b1400486390b7615dc2b080d91d5e3bd4026815902b62f8c1978cef19c633ac1ef849d08c61a341da48ff88c223fa379c04d0c76345472a84291a120d8c1b986f291ff18ec47f846708ca057445e4a3f9caa3452447c7df011e1aa43c2872f0c7633947738e550552338c24e8f5c8dcb00247578c9101b23bd4026863b005a062c00b820f06c6166c48a41d58c7e07542e2467d9e52344422e8d18855b33ac0b38be283ab0ab406c80091d5e3bd402686390c7e16ec2bb85cb0cfa088437282470446089451f81d502d234945c9888f1e321a4c68a87931fca3cd251fc009147e059c63181e719a9075633e86e5044a088431f80090b9618e42dd857701b23abc77a804d1902223c68681d5172e117478c8d16990319f43728225048e18fc00485cb0c7216ec0b680d91d5e3bd402686930d2e1e4c3c286a50de2023c7f18fe108ba2e0c60ccf1919c928fe0818bd303ce2f7a447c04d00be3dac02b83df19ea009c7bf8b8a8dcb002431c85bb0aee0ab47578055193e05a40b3832f19222f5c7f08f771ee519f631f80090b9618e42dd8577055a03647578ef5009a190c37282411e3219f464f8c99193605a422e832f1e1919f631f80090b96190c75786e504823c6431c85bb0aee0ab406c8ef5009a091c51f81690cfa223c1a48c11182611747594a3f801218e42dd857701b23abc77a804d1a12345422e8f0c911f091c31f80090b96190c75786e504823c6431c85bb0aee0ab40b680d91dea013431d863d06ba19f41a482ed1d66099c4e089c50de21bbc20987850f2a345c68186970dce0f7c106800500b51b9600486390b760ab40b68eaf0c8618fc31e80a306ba0cbc33e83491156230c19281df113519f600486390b7615dc0268ceb19de338c0b383df17c6099408186f500be1d5434d44ff86920bb445542ad8012036431c82ad08b2119c22f846312ee3aac2dd85771a060af60a38f4c855b18fc2e280d900123abc77a804d055a0cbc04782bd0d4a1e4c3768fe1111d0cbe7ed824b19210af60478f0d0d4a1e4c3768fe11922088c62942ad801218e42dd857701b23abc77a804d055a0af41a3832f048e3d62197c009057a0d1c0b28eaf009a01545eb8f07020619f47b942ad801218e40b2816d1d5e190c31f863d06c20d1415482ad048e3232156c0d900123abc77a804d011e1a9435487930f0a1a4c39786b50dca040c7c28c0683ab3abc6518247011e1a943c986ed1fc209a46778347057a3362004c0d9009a0754156816502b213fc0048bfd184631d46418f5f00da026404786a50f261bb41978fe118d90cbe15681590012308c04c80d917fa01b427f804d03aa320c7af808f0d4a1e4c39d832f0b823214640887b8a460fc423a400989fe18e419785bb0ac20ab40ac81d501b2013431e800910f6305c620806d013230646248cbb06920dbc0c3818d147d312631c85bb0c7617b42f285c10afe346c72a84551a29306604786a90f0a1b7431e836d1e363f4251fc21f193d21ee27f8639065e16ec2b082ad02b20364026863b0c7a21ec5fc809912ee272410f8023030e10a41b680711825272677a8bff031a0db24bbc63b08be118c782487b89fe18e419785bb0ac20ab40ac804d0c7601b443d86d312d60db422f84631f9525ae04d809d1852170461e46d38c7a061c0c686d290f701b400484ff0c720cbc2dd8561009a18ec2f685e50c7a02642bf83ab1caa21ec0c38011000a063410f8f6908be133404786a50d4e1aa435587930f2a1e143bb86930d7e1b743a980570272075c19281710a0521ee1b681d308b2117c36c8d130f2617043768fe11969097e04783491ead002627f8639065e16ec2b082ad02b205940ea8009009a097c618887b19d601b404c836d0fbf18ec22f846319ca395467144ff855a059431e84ff04aa312227fc2ad02ca18f463a8251049631a44df8c6c865f0ab40b2832f06970d2c12b825918e90d2e644825519e10cbe27f82ad02b205940ea80d9009a190c31d863f0c7a0cbc6448c1b188e33c46938eab00da023c35487850dba0d2c652821f0046061c2148d19099a074415486d11f421ac21a5c0d9183601b40268eab011e1a9c3ca86e705da0634106822117910cbe27f82ad02ca075406c863b065e320c6758c170696327c17687df08c2119445ecf0b1a291f7e1a58c9f031a036460b806d009a18ec04786a70d521e543c286e70e5e084c2cd8d151caa10a4684836306e615a4379cfbb19f90d2e06c8c1700da013431d863d043e008c0c381930852318c68a802d08c20db404785610ad21a94684879306950cbe27f82ad02b2) (q (ReplayFast.packedGroup 6 0x1a1467e8d271a2a0d9c2cd821108320884215807501022e4a342c04d19f219546808d1917ea0f4c1b3849d075d009e0ae815906461bcc65182ed01b200247578ef508ca01345c3808f0d4e1e543408685004e0124025804517ce33e432a8d1917ea319c1b480ad0316005a5f3cbc302922e4a342c15d02b20c8c3798ca305da03640048eaf1dea11940268b87011e1a9c3ca87390dce1a140c382131f9e0bb45f98cf906d23202342c15d02b20c8c3798ca305da1a1406c80091d5e3bd4232804d170e023c35387950d7e0094052813917ce33e42668c818caa34625f3c3230de6328c17680d900123abc77a8465009a2e1c04786a70f2a3b5c39c86e71a4a34545c983691c391a1619186f3194603640048eaf1dea11940268b87011e1a9c3ca87390dce0eac2f685ef003a0d8c1c18be705da2fcc692868502ba320468a468585da03640048eaf1dea013404786a70f2a1ce43738ed70d0a2dcc61d8e1d8b36084403a84188d0b075434280089a4b07540048d2702ba311c76b868497e70bb41d5863b0bca18f42f784ef17e605642568cf90caa2fd468c849d099a27ba67cc5ef09de17941d584ad0c7618e431e8a0113ee133424e8bea9947002475780d918c308147b28c1a97e70c5c76b8bf3028e0cac6234bf3971a2e64266841d8b3610725f3c5ed07561bcc2f78383003a03640048eaf1dea11940268323170e023c35587770ea632945ff8c9b0a0e3b5c5e5c0091d5e309406c8bff173f051c5bd450782b205745eb8c9f093a19542668506970f09447ee46f388ca0c8c06c80091d5e3bd4026863b084a10a421c8f190de6329464a82591702023a379c01d0042119419180d900123abc77a804d04a2023c3798b811a02303c5c3865505da2e7c0a3815918692e7e27783ab0bca18e431e85ef095a3f645f34b818d4a1e4c349804d17011bce06c80091d5e3bd4232804d04a2023c35287930d261bcc0ae8cfd170300bc4e7c3d300b51bce06c80091d5e3bd4232804d04a2023c35287930d261bcc61a802f07a601645cf80fb01991bce06c86f302ce305c48ac14717251bce06c86f316d6051c5e546f381b200247578ef508ca0134128808f0d4a1e4c34981d502061a14607802f07a60162342c14703d62e02232c32307560364232846308ae19f460d8d271a423c640ae83279732051c6234323875607540048eaf01b2015432085dd0c7617b431e85c10646118c22e84571a36327460a8d1f1a2605a41ef84250852339c1b982ed0802156467c8453139e15547298c608647075431c85c10b76158400480d91d5e3bd4026863b064e0c8c6518d1f04a20f6404789150d5211c43c2842b0e5e10941d883691a2d0c8e19381d50c7217042dd856101b200247578ef5009a18ec1ef89150d0a1bcc19183b5076212741b1836908522fac0ac8c3a86473bd431d86390c7a1cbc39887850eee1aa435b808f04a230945ff8c9d02b211c45eb842b015a127421280e319360ca419184cd14011bce02680091d5e036477a86390b76158419383df122a07542e08bf302ba327c3798d1a97e71a1402680091d5e036477a86390b76158419383df122a07542e08c25187a1bce1288475011e147435787350de51a1602680091d5e036477a86390b76158419383df122a18ec5f9868508ea1474379872f0e621e143bb86a90d6e023c1288bff193e059c28d8bd70926040c67ac0ad01b91bce026863b0c720ed41d8849306d2146c379468587be0c9c0ea86390b8216ec2b080d900123abc77a868497e701340048eaf01b23bd431c85bb0ac20c9c1ef891503aa17047c38685993a094434249158c761cfc3a187850e2e1cbc35783b1011e0d8c1b482510852326a395c5231c550c9e0ea800901b20c9c6058ee3180d0c9e0ea86390b8216ec2b0872b19de347c0ad816502d20f646228bf3064e3492395c1d50c7217042dd8561009a0f7c48a890b19ea30c4673815917c602b424e83b50e561cc43c987770e761adc23a80dd0a3a03ec6628355030933d60ea80091dc6056c616490b8566242a48ac3df03aa18e42e085bb0ac2013431d891509de05a41568ce7020602b467a83b10e561cc43c987770e761adc23a89d501b933d60038f02922b0754004891519d63b8c66a491587be075431c85c10b761584026891502ca33d4193c0ad064d245631d8ce70a4611d439f87850e5e0ec41b18369122933d60b681d5001203640b58ee317bd33067b1873e864f01340818cc083ab002406c804d0c7207546018327195a056c0b281691d8a30a45ed8cbb0b761f2c08180ad0ac232fc65983df08c6330624e80dd1c8a0ed2193c00903aa0364601863f064e3c4466087cb0b9632cc231845d197632d40ae8f19196f30a40a38b7c864f002475781d51916094406c8c0305da3bd4026863b011e1a9c3ca86bf0dce1ce41938cb31caa32d434687cb198232062cd8b97842216a420c47cb8c723f7a346c25105da004c00a8139082a084a193c0d900123abc77a81d519160944026808f0d521e14397863b197e0f7c19383b106c60da47d343278c7215842b18326876f127432a89f683ab03640048eaf1dea013431d86390c7e075476285bb0ac215dc2e584690d1a092c640815902ba1f2c04786a90f0a1cbc5cb8cb71a4a2fcc78a849d1a2e0edc1b18428996f0f7c3424b9781b2) (ReplayFast.packedGroup 6 0x27fc72a86551f650cb66238cf117920bb4110813900220832088c63b0c72324461288a5193e329432a850302ea05c4520811110f90c8e00481d5004e1adc06c8eaf1dea013419187150e86059438b81350d5e023a03ac02703aa03640048eaf1dea013431d807502b60574156813502661adc04786a70f2a1afc3738739065a102c72a841905da1bcc68a86550b2a38b2379c2ed0d2f166c3468b968b672fbc2668bea8833349c2668464881707ac665432d81b200247578ef5004e01d40ad8135009a07540ae86b7011e1a943c9873b0c761f2c2e08d0d1a12341c1f884cd08e2273c681421197ea11845f54135826a09441298ce30f9633c209aceaf192232643e58b8680eb0cb40b3813700ea023402f813511fe311a09ac0091d5e009c159808d026a04dc0ea80d91dea01340a281470422116c2308f4d17d62efc5c68d030206394c7568c5f044200b40c5820d0dd21e1434186970d6a005c02c850706c60f2c11cc493078108460a3808d026a04dc31e846517922e6422a84130816088411c8d2113ba08446338ee90dd21e1434142b39ed21184652405f804e075406c80091d5e3bd402687cb0b82343461b8be91932341c1f881030d0a1ba43c2805e80eb0cb40b3816900123abc2d9807501032e1c4474075865a05a40b385b3026e009c0ea80d900123abc77a804d0c76023c35286a70d521e4c3ca87850d261b3c35f86e70e721ad443d86851caa1bcc62382b318761a342cd8419042210ac03a822101022dca379c135026e059c0b4802703aa03640048eaf1dea013431d8639028a051c37981030a0e3e1424982a90a3614740bd890b0b2a040c06c80091d5e3bd4026821310620014784805892170aa467884650b3220c2379cb9d16d6394c3794685986e05140a38bbd1716394c756868518b521ee06c80091d5e3bd40ea8c2517ae2f2c7298fd48b67009c0ea80d900123abc77a87cb186e2fa464c8ce3028e09445c58e531dda316a196c0d900123abc77a81d5004e1adc0268133065a05ac38a8ea704a6023c35387950dce18ec09b887b0b66342243dc13701b200247578ef503aa009c35b804d02660cb40b587151d4e094c04786a90f0a1ad439786a70f2a1b9c31d84cd10f6395461d8beb028a051c5df8b8d1ca63ab41108bf290f7133409a81370c8218e431f863d186e2fa46818507028e3d3427884fb08d214d4503471583aa002406c816b1dc6009c3e58cca80bf1a5c02f432d80120754013832d0d6f18ec35b89971a123f9451f46b78f96170468484591a0d0cb60048eaf004e04cc0b282ad04a20bb406c8ef5009a18ec04786a50d4e1aac3c987950eee1cec373871506460cb46848d270b67310472a8145028e34545e18b930b363ab41108210865b0ab412882ed0c7613342328655065a16cc61b8e55065516ce32086390c7e18f40ba8533140d119631d8ea88647009c0ea80090f9617046848c371a1a21ec68342ad8c76338c6758e55099a3392099cf69099a327a013c0d900123abc77a804d064611940138c1b17fe2ddc129808e804f009c19180091d5e18ec31e81330d6e27fc1568169192233c42d986e58b363392156c63b121604cc31e86b713fe18e450082ad06460eac06c85ed0bca05ac75385ad0af227f235bc90b055a119419181350dca05a435b8c4a92170ab4013832307560024757863b0bca17bc0b6815b02ba242c6488cf10b662f8c256849d19ca166c2668aea911f32441298cf08d6f002475780d9009a18ec0b58ea704a630945eb8c9f093a13342838c9b0d6e10a43bb836306e61cc41d783d319290ab60138465064603640048eaf1dea013406b8165055a32446788253011e1a9c3ca87390b663c3c67245b381b200247578ef508ca0134013832319e23244129808f0c7610a45c0837319c104ce0138323075603640048eaf1dea013431d85e50bde04dc09985b302da05640ad815d12162f8c2568c9119e212741298aeb0b36223a2d9c6e502d20c8c3728ea702ca0eac0048eaf0c76179431c85ef095a312c1298bd7193e127457585b315d9312e372816503aa0024771846501b23abc77a804d011e1aa43c286b5185a2f7c283849d19a91b9601384650646075406c80091d5e3bd40268c9119e230c41298145028e023c5dc8b830d4e394c756879518a6088434086e70dc9303e320863b00f6020400e80450852112a5f9c0d900123abc77a820d0422062c6338c630b36315a013c323004e2f9e31f85c2974f023c35287930d26016a5bbc32301b218ec651842917020dcc60749cf88561092452cc25028a2eb2379cbd716d62f4c756868583162292283c04d02060372013c0d900123abc77a8465009a0c8c5c3808f0d561ddc3a986f31946009c6528c9b0a0e30945e586a50f261a4c0ea80091d5e01340a28e53175a312c020802d1dae273c64a402786461bcc65180d900123abc77a8465009a2e1c04786a70f2a1b9c1768685041a08840134685864603640048eaf1dea11940268b87011e1a943c9869303aa00145bb83df00b5009e01383230de6328c00481d50d0a0f7c5bbc1eb19b11a1606c80091d5e3bd4232804d06462e1c04786a50f261a4c0ea81e500b600a40168c1f174e2dda013c3230de6328c17680d900123abc77a8465009a2e1c04786a90f0a1cbc35387950e721b9c0ac815d004e))))) (q (q (q (ReplayFast.packedGroup 6 0x95463449039db21a4a16dc2db191123fe1a489c0917b089445846b18da21ac2452c3490d61223e17682af12b121ee10d8c90907719542b48b068e7318ec31c863d05da195450045af8c7618f46848c9f1a4e395417685af1a291c56745817a8de718ec31c863d140227e427a89ee8dcb3be404746c184e2086a35bc63b08b2115445e46af809a023c35287930d26016c002836c8d2f31a47cf8b788d1b023c77d80dc8d0b0abc2d8c59b12c1103e35f86e70e72103a281c4690b9513fe1f2846e88cb0c5c321863f0c7a32cc0ae8c3706ba10761a489c4883711f42e5436380da0d8a207c2ed04a201b434b440d855e3b3a205c40b004e3262205c3ab08ba009c64d43b7849609546364363815a0abc7ae43538ac6283a195cc831a4e17b42f2863d1a12160c191c569141d0b6e2b38d28857b3a9c67842b3805201da156cd190bda179431c863d0b063cf450842118c7e172a088cb8d0482036611284fe80eb18f410f802300bf18ec21440278bda179431c8eaf1ef1002606c80270136024404e800918062dbc60a8f190b82328a004c027013a024404d80090c7618f402f815b02ba01d47a6811104220acc1568ceb1a2a349c17685ae855b0acc08880270122027403a8f4d00be056c31d86390c7a0af44ff8a01055a195437242ad822218f431d82bd0012009c04d809d00ea084402f815917ea0ab424b89ee857b0acc00480270136027403a8211022202447a6805f02ba056c0ac863b0bca17bc1768be319e233942cd84a71e850ace00480270136027403a82110222017c0ae815b02b23abc31d863919222f5c64f8ca50caa0ab424b8aec855b017c0ae81590bca17bc25342118f9632cc2e08d068223009c048809d00ea3d3402f815d02b6056404d80091d5e179431c863d0bde0ab4099821105da044420c82b31a2a1954253849713ed0ace03a805f02ba0024013809b0122027408884191d5e04cc0ad82ad05da056410885f10bca18f42f7859b13ea041c41d817d02fe2714502883109620b1416d8a1282231f2c0ea8d0680eb017c0ae815b02b2009c04e809100123abc31d85e50c7218f42f783ab095a044403a82b306560bb44ff89ef14020cb42cd8655057a0c8c5f7432d9a4e12745fa432b8bde17941d584ad0c7633ac5f18cf119ce2e0c24e8f190dca2baa159c5ef0bca0eac256863b0c7232445eb8c9f194a127432a8aec80eb04442f7805f02ba17940ac83ab095a056c013809d0122026c0048eaf026a084415982ed06460af4266807519750c8e191832b17263c6468d432b8c7218f41db432397323c6469042bd9a32345432a8cf880eb002475780270122027402f815d026a056c15982ed02b208440568111010a036477a8369099a349c2cd807503ca318a159cceb19ce2e0c2668c18842316cc5b58f1917d904d664f8b7b193a133478c8c9a822317bc02f815d0bca05641d584ad02b6009c04e809b00123abc31d863d06a6044409a82b30b823e641088cba856718ec31e8ce71a360bb4108c49d13dd04d60048eaf004e026c04e811100be05740ad809103aa339c176813483ab17045be8cbb1e32240a09ac05f02b2009c1a985ef02ba17941d584ad013a024402a863b0c7a346c5c88d1f099a12741ef8d13139a109421f84008223322c2e08c9c80bf009c04d8099001230a402f8ee31859017e013809901222dcc04e8c3d1e3230ec0048eaf184a017c623859b0c7618f4618811105da0d9c4ff8c35081e11144ee4111804e02640488b73013a30f478c8c3b00123abc612805f188e166c04d8c29010a036477a8c3106560bb46208167179e02b403a81e5183d01d6026802d031626a4109405f804e02644b540278012036431d802700be304472a87cb1945017e01381d501b200247578ef5009a01d402f815902b6057409a86b7011e1a9c3ca86bf0dce1ce410887cb0c76084472a82b302220d8c056813905da33942cd841d083600542d4820e82232fd40888cf0856718ec31c8c911ed2327c65286550b262c2a108cbe91932338c088c0ad05da04e202fc05f0222059c0b48075004e03640048eaf1dea013431d86390c7a0acc19182bd1caa08447c180ad05da28044ff81390b621b0462384650f0a051c22a840d0d062e6469089d91dd23f5a15ecd11186e19f422d82bc86470acc02f8009004e04440b4813502ce01d40ea80d91d5e3bd4026863b011e1a9435387930f2a1a4c35f86e70e720cb41918e5506c602b409c82ed186233947848103083a001c02c436397c62fac346841c8647338c17686848567017c0048027022205a409a81671d5e0acc43d405f8012009c0888169026a059c75787cb1932338c176805e8223002475781110646009c09a8ea704a607547718c8c82230c8c00481d5004e1adc03a80d91d5e3bd4026808f02223b8c0b28ea701b200247578ef5009a023c35387950e7201d431d840b0a0639541b18013015a10745f543638a06102c616863b1caa03640048eaf1dea013404786a90f0a1ad435387950e721a943c9869300ea2f7c283810309260d8c20e8ccc86c701341b1800707820f2c02c4503804e332a205c0091d5e3232088c6ab0eee1d4c35387950e721b9c35f8ef502d618ec088832d0816338c6188e55028a051c6728bb91706166c020841b085601f2205c63b0c7218f417686851402) (ReplayFast.packedGroup 6 0x309464f8135013e229422f82db011e0aa416586a902361e1403486dd07f23dd214dc6430c7a090414d82ed196e0d2c2668c4101b22e4a1a5c63b0c7a27044588349044a2dca195c0090c7618f459e8b41166238a417688fe864f190c120863b0c7a2df45c984cd11623d040fa82db8c8617c42f2863f05860d6435842ad841a0aae1108f2a840f18fc32085350c76322c6128c9f193a0d242668523147904ce31e81331816081c4df8c60840f2ff412a8051182601c431c863d0b8216ec60a856108aa0aac7cf821f16de061c10342ab9826170460a84550c7216ec2b08bfd055a025c1558b6e855b095402889c8826704cc16d42ab8b8216ca103c09706d904ce099800916aa07dc666413382660ab42f685e50c7a0cac0ae82071f3e087c0118327083200241558b30864f04cc5f34207865605742f885e5040e0b2c09982ad0c8617742f6868517ce0fe4193803903e601a42bd81f71c420a7c01080d302510c9e2f885e505961a14321863f0c7a0a6c17683270b3620c433e89c4865717c42f28207059604cc15683ab0bda18f40b5832b043e008c5f3834b083315ec710434b801218ec31c8b3916562d947148b5d055e2852195c34b05da2bac195434b994a31a45eb82af147d081e09982ad075618f40ac8167040e0c8c1fc8419003600e410f834a883317b42f2806901da22e21a5c29b069616bc39c83268697133448a8c40865718ec31e896112b2166c20c432380122d947148b5d16621ce459e8f9f0557051c591420782ce0564099834b055a0eac32186410c7e0aac191832b1f3e113c0fb835b13ea081a195c06d0c7a160c176832b1a4e310468d84610b36103c05087950d4e1f54047432b899a1ce419543238be2179450842ab8c7e190429a80090c7618e45b28e2916ba2d6459886550a462c02099c2ad00da17c42f286390b8216ec2b0813318fe345c028825506460b2c5f580ad055e1adc0c6869703b2345437086dd02ba1d543c28c3b0d721c4c06d816f05551ade31e89bf19351a5e15780ad04aa014431d86390c7a0bb40c6895912ca076427d8b770dc10c8e68983ab02b2059c61d8a071a2a1adc04786a50f261cec1f68f86826718f44df8132840f1ac409b832c826717c42f2832305961704099815d040e16ce1378c0e8b63014415786e4840f1904227829b05da0cb410382af11ee308a103c207179d0a6e5cf8c24826717c42f283230596170415683ab001219042f7816b053616c43588e2902662904176832d08960fdc1b884a7078116c62e08271181d0a6e32085b3089e16c4176832d14820abc14d45b18c7632746348b7b026610bc157897e864718f44df81670b82056415683ab00da242c191858305da0d4c34b8c83031a16c234bc1590c8618fc26686b10cfb07dc1ad45b180a2059c0ac86390b7615842e08c491882283c68d45838c7e190429a863b0c7218f464e8c250266327c291899b16020c944fc43538c7e190429a80090c7618f47148b5d16b22cc429189f8865b18ec31e896112b210444a9432382ce170431f864102b214d42f885e501ee0b0c0fb80091c522d7459e82ed0de50ab615682db801227f2156c5e51ef617b42c185f10c7218f416d8c7f1a323cf43608f7b1a323cf42f285ed0b0618ec31c81671a2a19541568137160d0b6e7bd834b0bca17b42c1867d1e3e01b42f8863d10760b2c16d815d0ff60c8c1018f9f043e061c19683531846051c34b4353855e2fa45e78b6b0ad2024c1b6432d865a3ce47a8832d8c7618f419643238bca17b42c1863d0b620c8c63e8c69190a0bb42cd83528ff717942f685830c7618f46448bf51a220abc6948567065b257c09b899c85b717c42f2883b05963dec31e82db0ff60cb410d483b8bca3dec32185f10c7e05640b3883b03ee0b0c1ad89ef0d611b061658beb055e257c4d882ed063a326c360896e86470abc19182ed17ad16c631e89a905da16c2342c009167a0bb4342429b85361ac23fdc7fb193d0cb61968a4113b10cb62f285ed0b0618ec1968c8918fa320c64284cd0ac62672196c5ef0bca12b431d89af133a26547a8832d1a2126be2668d271ea226ba41dc5e50bda160c004863b0c722ce45b28b511c5220ec5ae49d984da1ac22d9c641089e18ec31c863d0b662fb45b5842f13b22a8c192897e8d3f1a7c03b4b778eaa1ae40714aeb948216bc358873906aa3372520c4cd0b660abc64149fd93fa2d22191c63d055e2fa45fa89cd06451a16004863d16722cac3428b64947f18ec31c8c9f0266285632a89a2935332942f685e51932160c4d489af8b2626ba4fec1f71989223e2f885e50596002431d863d16722cac5a48e29111d0cae69386410c7e27f216dc2ed0c7218f416d859b142a195419542db8bca17b42c18d111a4e133416d49fd8a6a348431d863d05da1ce44fc8523188d0b6e31d863d05da1ce416d89fc942307dc1614a0f81420db2503cd13014230ea4fbc009166202845ac47fb994a17b42f28c990b0626a43fd490b921609441278c749217242c64849f5855200243588e2903ee33344f7c4cd19a927761068011031a04e463f84cd190527364e68bf4939f11fc2e5432f9fb60cbc64549978bca17b41d58583193e26a44cb49cd8b362f5a4d4cca50ad231a24cbc639194a31a45eb8655055e26c24b5c5f10bca078c0f582c49217)) (q (ReplayFast.packedGroup 6 0x323206fc02703da00240f58b4481030204013800901b32d240f78cc4810318fc321808106ba009c757800901b22d5461d81111d5e190c79581e9047903660408ec5004e020431f864306ba0364757832f1dea18e43e580df0b76074c0ea82ed03be07bc0f486b1047a08441098f2b040e097c614809516e5097e04f809316f9084e22e841308c908460298cca840f32dc7a08f0c83ab322c612840b1932027c029825e83a718e42dd87cb0c7e190c1ae8eaf065e3bd414d807303be1ac426681d5188234247f28349013e014c099c2ab1d65037e040821081b33abc004863b0c7a2cf45a08b31040e0bb406f83490f9627144e0821116a210444dd8b6108f611144dc83d116990206013800903a6009c0048133042603640138eaf1dea07b40404251877a12a2040ceaf010200242ee85ed0c7a2d9459e84610b360bb43ea840f0f2a1a9c3ba808f13ee059c1288b510b6a2d842b0896b1c4a06445a68559166a1554504425188c200242da856316c1084e013800903a6009c31c80d90b7615843e585c11d5e3bd431d82131936344c5038d031a2e0944029845707ae023c35286a90f261e1439d872f08ea27541da4213804e18e42dd85610f9617047578ef503da002459e89f716b22d445b0825108aa014c1b483d71e490366013800901b2074e0f68b48826707b45aa40d9804e03640f6832281b3009c75785c103da002459e82ed06a5009e06c815d01b2009c609807102663b146058211180e2ff46018c1712ee002459683b7024607d45fd81d3012a2dbc01c806907f23dea0e9c189042503660138bfd00a2304c038813318160edc60186430c7e0d745fc809f01b2306c230825e81b3027c605834917fa014410280d908262294154867e81b301c404f805104bd009e09980d919ca074c762815d004d084e0288212804f33ac2668cc500122d242ee85ed0c7a048c0fa821104c633842ae82ad004e087c1fc801b00d10ab66298cad0c8618ec648823d0446239c2aa8cee84c700fc70f41d381b204cc7628cc5195a30c404f8c75049201440048b490c7218f40fa8c53031216ec2b081d30db21e4c37682650442088c43d42138c7227c41b6420d8c720cb418e89828303088c45840d982660364762416b80a2074a09ac6430c7a3b7410d40df801218f45b28b3d1662166c176841c81b304cc06c863d043e037c0c38023076e17c42f685e50c7218fc2f7815902ba16ec1658561026a172c2bf84a7039104d60ae815900122ce47148b5d1656014436881d3015a0abc0c040df81b218f410f81870266037c09a8c7e81bf18fc09980d90c7a086c10f8193030e008c00d8221076e17b42f286390b7615840b5816701be08342e5857f07f20724034849301f607e40908213184605145d4421380a2074c37086d90eaa1e4c35c86ed04c60d2467a8bce841b002459c8b311e9601441a4836e81bf15840c3802300360edc00485ed0bca18fc5a08c6d17b63ebc02880ad03b2172c2bf86e107f207243aa806909261ae407d80de82d718fc321835d0046006c1db806d0bda17940b58213041a172c2bf83f9039203b4034420d80122d7422f820c8427008c00485ed0bca18fc5a08cbb099a172c2bf86b101ee0722106c00916722cc47a5805106923aca06cc1330be2179431c85bb0ac2036463f8c9b041a05640ae82cb17d61a5c68a420d9936063409ac051196a30ec1a4809f06dd036631c85bb026617c42f685e50c7e18f42f780d902b205741658135041a0bb444780390b9615fc1fc8e8f094e01a40be817f0d6229044b18e1312ad08360ae81590ac20edc6348c9f17ae014426680ad055e1b440c081d6826b04cc09a83270b6504d632182410be2179416580090c762cf46458c69193e2f5c26682af05b6228c0fa8f4081b318e42dd856102660edc03686430be217b42f2863f0c7a0d7409a816705961ac406c820d05da084c01c85cb0afe0fe403480fb06560ab46118f3717aa0d247f0804f138a1bd42098eb8855b0bb40368051031a3c6c36e87850dd20ab2195c3b718da2f6c7d780511e363b447c24213801218f459c8b4116622cac1a482af12a108360b3832a81b318fc321813306ba17c42f286390b7604d40b382cb0d6215841db806d0c7a090419582ed196e083461180d916f108360288f1b031a014437086dd0eaa1e1435686e90426083420982251e5e023a195c3b7191631a46128bd700a20d2404f82af0cfd081e321824100122cf42d78b40826b18fc321813306ba0cac14d820705da172c09a8419190613341a542078c7e190c099835d18d204d41034111993632d4321863d02210c9e1768133076e01b4321863b0c7a090433e8327044a025445887ad116a13342098c83011e0634375467d801218ec31e8e29117a2c8a2d9c2ed0c76057431e8cbb099a27822d7c0090c7a2cc406c8b228b071aac047413580a218fc321813306ba0edc036863d06560a6c09a82ed08320d2c2668c410692027c4e28413011e1a9c3ca86bf0dce27741118c6303ea33521a5c0390c7e190c1ae85dd0c7617c42f685e50c7a0b6c35889c105960d2408d8e1f03ea157461a8c1f0696311220cc0390bba18ec2f885ed0bca18f465d84cd05b61ac4165811b1c3e07d4658855d189a32fc1a5c55513f504d601c80730c7e190c1ae8469076e01b42f885e51916) (ReplayFast.packedGroup 6 0x9fc14d46bf8c3a19b428682fe8d7b132409c46638316083c33181ac8d6f033406a80b305351ad6292846e8d630d941d746ad80960e82355caf5198211ba354c27705dd005e06e8e43002d08ee11d86508d4f0dc41d043a380460e8a352c6490b951a7e12485651ca205aa1b7c55b06dd1a5e1b883c88d1317fc2fd82e8811f16bc047468788f6172a05cc01f01720a840e5468586e20e92341cf210d351a062ae834e8cff0ddc1ba85f88cfb015c76683568ceb19a471746678e021bda332c6711c61198e2d986e88593040c1ab42c1858217ac164466180d61a7a1b6c05106d918de3048f7c894b129425344ff813a13fa31ac4591f0d18ce1258fe086c709541b142b380d60aca1d9c63d1cad016e026805a80af013402b405d809a017202cc04d00b1074602881d080ef01ac03b420f80de083a09cc06d0271014e02983b28763014c1d843af80a60eba0ecc05103b1075e02881d681c7013c07140dd809e0372070c04f01c1105e0388416826717ec099462f8f1a1e022f2c78d0ec517763c687048bb31e5c362435b8f0a0d6a2dac7850ecd16ce3c286d68b5f1e4c79a455f8f261cda2aec7230e41156e39187108ab31c8c37f44e58e461b32271c75d0eb513863ae874e89bf1d7436544dd8ef61dba232c77b0ec90d7e3cd835e88c31c5c3b5441d8e2e1d5a20cc7170e91105638b874288271d543bc44118eaa1da2207c7770ea5102e3bb8746876f1ddc36a43598f2a0d621dac7950e490dbe3c185d886bf1df42ec40178d0e005a1adc683002d0d66340801686af02b406dc04f01b50d4e0228ed6869718e4750432f8bf618da196c5fb0c690cae2fd8674864f17f42ad42a38bfe0a8a152c5ff05490c8e31c8666860f18e433143018c7a0c02181c6390cc10bfe31c866485db18ec26f42db8c76138215ec63b09c50ab631d84dc855717f42af42a78bfa1572150c5ff05410a7e2ff82a6853717fc14f42678bf618ca12fc63d060d084e31e8302842318f417f420d8c761392103c6151d1d08162ff8e4083ab0de41e0400980122d320e9c0091681068e0048b3c83030024591413580122d22099c6170c5d024e125809f0125037e02882af1f09024e1a48266811f1cec239408186be19241ab40338f261af2013c133199a00cc0ab8026806704cc6628027010204cc06c8071026217c42f2815f058a081431f864306b21ac420980331d5e07a4197808f065e32a4616804f013e0d247798eb2811f01c40af8bcf17b607541a481d28067009c09885f10bca057c09982c5040a18fc040864306b21ac420980710c7a024c06f83b7006604d465481a3185a3b6c31e809f06923acc04789510d5208243c28bad0d6a06020d1cf8b004d04d60af8bcf17b6027c7e04133804e055c0138081026600245aa81ef18fe07d462f818919ca0edc0af8beb009e0abc0e886d90f261bb42f885e5059632d409882050c8618fc31e835d1876027c1a4895104c208241108ec3193504ce0d181ef03ea055c0af809300e218e40198c75186232b46778c530492027c0c4816319d61f7c1b685610aca16ec15e40338c7e190c1ae815f012617c42f282cb034601c40988205076e1ac42098415082207540998c23183e0abc3698fd30dc21d543448fc3014e00ca099c3b702be024c09a8f8b040e027c1a48132826b097c09a820d06923d04759420d96fa3134645822700621a7a103c09318da2ec46268faf03123b4c0c041d582be2f3c5ed8bd3013e0d24759822104463b0c5eb41a38012190c31f8b491682055c125835d0345074e75780530fb62fa43e589cc834701c40af800916823d2c5958b31009e0d247c58b27014e03f40b18b5d08be023c35286a90f261e1436786b502f6036c06e82a909e21ac20c0c0a701fa036a040c009010207ac0f68b44822300841d340338066005a040c02702ae020206fc0df17bd03660048b44810300244fe89710bba18fc013815f0be21794165808103ee060432181f3053e0d6c08881a3025203620d1c5e50bda15ec0e98131040a057c2f780b102c6034403384a7078e068c7808cdc81b3074c098820502be17942f7806907f212a4666863b0c72036423c851b0346166c66e41d38c7618f44d241a3932e326206cc6b1139a104406c82af18d2166c6444181804e057c2f885e5059602042e081f703e609bc76181118c8618fc1ad802702be17c42f282cb121633342f685f103461ac40af8093026208143208071082610542088c8d17be037c06c844f08963e2c01c8c71031a3ad437087550d5a1a2408880fb00d20e4401280a5002e06045d18033183d06067c88cd082231ab435c808f01b6029c5d180a11781037e1578c7081b308344b34093809e01445ea4081826208140af80090c7618e459c8b5516622cac028825500e20abc0408b6508c2166c59e8ec31f263e7c1108b351646024c018869f0822058c4d1865516b902060388051001218f42e08b5913ee115404786a90f0a1b7404081d9030e063410f8b3c810318e44f840278012009c0408b2d03de301a040c0270012036404080271d5e190c06f8111030207bc0f4823d199a0574176863b0c7a32a466a84cd1162088c628418182220bb406f8081004e3abc00481d30302079c5a2418180122d04321863b0c7a2cd411e818083a7002471c4111804e3abc0048b3d03de))) (q (q (ReplayFast.packedGroup 6 0x10e4155483b84de1a1a3c6c04f0f19136e389883b09b530660de82a6982b1c247034bfb837a0aaa41dc13f17f516fe2df85c710760c9a2dfc6490b7e3b72609c1bd064d302e0b8884297f7192460949619b4636242918da489b71c4c26d813109d218ec09f816117f210e423d8c0b0bb6179c328831104660a9c60c8bf318222fec60a86210c4a306c2cf8ad915a627944c58ad712c229925fdc34b0c3e306c2cf8ad313ca262c56b8a650b122fea60dc9e915aa2b84534898f0b162fea60cc617182b30542cf8ab5182f12bc5324c1594d212bc55c4c0b8c76302c609c26f1db930465178c0f8b3e28ca4b0c58912c1302e3268ba8980f17042bd4c0380ce049a5ffc01b043d2ff6258885a97f70c6431b4bf984de172a389c4db09d2107c31d8235087e10f411b80790e262fe4322813f17ea0a9c2f38ba892a325442ce4bf98c7619442fe8bf59592167c5664bed927e167c4a14713846208d40398bed055604c41018bf30b9619e45fa859f13ca1c4c5174bf593d228cc389c2770e261bd25f9c92d17df167c4974bed82822fae10a802492c316b44b040b9815e02e2003c09d000d223e028888e81bf095406f4bcf8bea2f3a03bc03100ed2dde1ee8b76922b19b448a49cf8cee273a5f4c0a10c6918ce04f863297cf0c8474443b386120eca03ac06d00e2304c037807517fd2f8e31d863d028600842148161004d2f4e3378bd2937f19ac4df4bdf8cd239d25edc2ed0bee393a5ebc06d00de1c125eac5eb04212f4e19c86e8979f0c0412f830d1cc52f2e2fa857e9793040c5a44bc39d9a01625e0c22301252efe28980d4977b19b417f4bb9808e034a5aece4b07ba2d725d8c03b015e044c0664bad8a9200925d4c1a1043d00de01b83e30aaa0e325d1c19103c52e7e1188b9d808a01ea39cc38b0e7211ba5ccc4b309722b3a351c6a30b6606b236dc6db03a11a3604f868c972f127406e4b9387d633ca5c8c4e9089d2e36137807a971718941654077845201da5c3c6770a692e0e280841d0d752e060c481d096fb17ac2564b7b87b60f9c6a04b7987de37e25bbc3e907e638325b9c18d06d92dbe1278f2c8f331e644134b6b9a920f3c6a24b658c2639ba5b0cf451cf12d761f783f31c212d6630b8b558ce639ba5a8c541064d2d362f985e709512d2612a840c968b19e44e045818df20a622bec5810bce15f25a0c66b0e5d2cf6301865696730abc12a878c93fb06244fe4b35863a3a6a598c6f905292cb637d825c965700bc02c8b27871a2c8e1da869496030b9c3324aeb8c2619a47374aa3820a34ba520c0fd1a5d03fe07f81030212361207fcd8901fe36aa071c1d91da2038a51fc3211d1228561a68a118aba1e82507c30b0ca1282619a830906b9281e2a0857e800f1a6439883d9075e001c02c49fd84920db24fdc21f043227e614389f7861a0c024fac365079e0eba4f8c18904ae05aa4f7c03900d11ba630f830686b70d6c374820e9037013c40d49dd891627661c085f893ab08c40ccc1990431273649689c9818621824e2c4cf0e9605424e0c63d061219424dfc5b91377186c18149b98c4a17e24d7c3c9080526a631284a692a7187c19c8952934b150473049978c4a128a1c9c39307360092088c0190221260e190834e92ff06e414f46cb8d96016a4bbcde71afe08946f6434b8c360d2a4b8c067025925be13985ca92d7019c1de840292cf0704193496584ea030c14b42518c4209424b0c3251c29257e3c486f91f1d254e33782fe91ef19c447b495189ba1c32473c26f048122f647388bd1b1605246b9494d9cda1e7a473c8e71b651d762ff875c922b1434299490b89120af2159c02900b23e3415946678c1209ec14b8667056d23fe304827b06323a1247bc61704cd239e6c3814b1add22f60a281471ab922e630e82fe8343067c0d085f8916b02b434648a5884610a427480d4911f0954793487b8c16196241dc22d129920c601e80688f331e643c347fb877200923efc42f085a357a3edc1071a991f5626284190d39105e26684168f5b011c068479b8aee078a3cbc0a7015a353a346c04f0d191e5602580248f27188c2fc478d9dfe03823c2ce670e391e0e172832a8f0306e414d40d589120bb2067c0d50032033a3bec3971cc11da63b487648ef717ec3bd43a986f20f0a1cfc39f003a0ea23bdc6710ca11de673785e7064d1dde18e82f28eeb1894256476f8c4a0b123b5c67904e6171233dc67b0a5d1da633b847f0ecf057429747658cee11fc29c476384ea0c8415b43758be60c9c730804b06ea0e823aec30f0ca11d6e13f82a28eaf189407782c48eab0c5c18047538c4a03bc253474f8a8a00923a4c6490b851d1e27984d08e87019c203473d8cf23b1a39cc3b50e791cde33c86508e6715142a180248e5f17f4328472588fa170a391c30d0ca11c8658e834e8e2f11f4297471385ea1c467a986c28e0b09dc17a46ff80da01ac37ac17502a11bce02887331e463afc793800d02d51bae27482bc8dcf011403e46e5884a10a41b98e328dc300bc04d83eb00b514de01c807c8a6314dc3238530832f17e40cb80250a86072a36ec2af01b51b661b884a107811b5e79086b88dab125c07146d3804202cc05a83c90ada15cc2fc46d18a1a14ba367c37d06f617e2366c4eb08951b2e765816a81bf0abc06f8ed103a11b162f382668d83) (ReplayFast.packedGroup 6 0x2aa42d38ad4996b2374659c59f11c1327e33882071cde179c73084390b76327a021c4e90c7a010a658c623058d32b60d28326832f185c7474043872e11ec73085f50bfa0e5c2298e61055617cc2f38043032d14d623e8534995317dc12f4ca588f6170a651c613060531d63028c748107010c04148d384ea0a52468cc7f0426234446949d986fe2762468cc7f11a123562d085a311a9327e33885c2993b06945a848d18426234264dc1eb0b8932660b68b869553167c2d188dc91df2344469c8ef0b4e169446948ef91de16a45544aaf91ea16a455748d18b42167c2d188d0992b010c03e4c918b42167c54c4c8d84b608f21b7c26f06dd251e1908946991716b461d4af195e22c6a555c5a10b3e2aaa644c23d048309040dd807c87030e042a54c858b422482641c20118d314dc122421398d2084c63f4c8186e6108a63fcc29084531f6248814105d90ece2f583b298eb16143164c6d867e187c17f4c6984262f5460cc59f17b7169454d4bd595322df62d08ad495e3169455749458c4215e2473c37908451a06578859f15dd08be1fe803f0809084e1098bdb08520e0411744418d021e821b7c1bd047908be1b98c18842708bc18682130882239a11dcbd505fd084e117830d042611f46368b86842718f4186877b045e2f6c11d8e5506de10a41bf837318d231b463a8945042605840b28b7d1c9d084e10882130bd6057c2564c7595862b845668a3315aa2b8c4c784f302ea0c846e285510f3131b60ab815b042531a6143833d0421319e2588ab498c7167c587423b861a18f433c8271047a0904220823b0bc60c16182816104212f6e186822f09d204fc5ed4c618cf209c42e547238c7a1c8a62fc6390c3a17e262dc17502de21fa612c3111849196e2e7865a98af0dcc2144ae789ea2b9a629c01d0851314616a82c0989b02c40654c4b826e1c12623cc4715c131262458024988f167c56b4c458b3e2c12620c59f160530f613782449877183c1908658986f18243164c359cf61aa2618c4eb0e2f19dc38b4c23863a209c73886a884fb097474b8826845f09f41178c22985b10a4614c38106e63982611c21f004610a2484c9090f3d306e2468024982f03bc25549fb9cfa19624a8c3971349251e37d8e788eeb13cc27a8ab08e6f12c425d8a5e8c1b009414785bf891a17e226dc48d01ea1dd213ec26f04f90c8e73c82fd8f0a0d4213ec22f08520dcc1c08e610c7a0c34117842909b60bf41bf8e55064608d413e85bf0c1a251a2dfc15b02b22df44fb427d846a1834214863d061a136c1b9838104fa39542df845306de11ec39b8bf30b3e2b242cf8429004200740698ac115b205d42798d751b6a05246c6473794662b34186836f0e6e0c5c5718ae115862b5453484f30b161e6239bc30d06de085431e89f713f6178c2f586510b7a15e40f18ae3131e2b0c56d84f30642378a1b7c63d06820dba191c63d061a08bc21484db05fa0dfc72a8245087a1104191873702b605644fb85eb095a251a39bc22f04fa0bf41868245087a11041918737062e0d0419e8c171822167c5648ac115b225444c54c1794662b34571898f1586254673f84f30e3238245f34737842a0c3431e89fb06de2544608859f15922b0456c8737131525465198acd15c6263c39b8ac286470c3431e8677170e19440ad832285fb09bc17e462f86a22c7431642fd845e0c3431e82fd048a25440de860d08520dcc26d859f0c5e11ec5ffcac915ae12ec5324bf38b3e28ba521c59f1485136e33884db0ef52546186863d0c1a10a41b9862f087611ec3bd8acd15c21d2e25d8a688e6f13cc0ba83211b8518be22986470b95183623e86e48b7f191c26d42fd845e10a40ab82fd02620dcc1c0827d061a18f42048073046a10f422082a706de2e1c306859f145e2b6456485bf158118361b78a3315862b3457185bf8dea1d2c3a3436f8cd60bfc2ed865084fb0c3433c827104fa0dbc26dc43b0b950dbe31e873706660c8e2f189f684fb0bf47cb42378e0a39ec7c742338cd60c8a117c4e909b6035417684830bc217a42f98c1b09d218ec204836f0c5e09f411786770ce225142df821e845f09f431d84e9083e19441178233046e308c20d8bff08f618342cf8c17159118362cf8ab484fb18ec2748737040627a45718ab914660c74354860d0ab61e8413e8659159a16ac33b847d0b9208bc328462f97e6087c0c9832686df080c33589bf0ca20bfc1818233062e16ac3178c290b3e0c9c4f2895106de2b4a614c32717e51c2e1d6856a8c5f24bc4f48ab915b609dc35486110e1618bc29e832715a92bde29f85ad0b3927ce0c982a68b7f064c1538439087e16fa4a8c9f315ee1aa429f895086df09dc354853f0c220dba612c26d0489308e2e58439054d307e1e0857e97ff114c3438bff07491cde1888736983713a417684910be6178406a863b061a194433b82150ce2107c0128713128f25044a2c59f12872ad456b84b1159125065668ae1122312c455c4713873a071c15344db8e26136a484c78b104d1c4e33b84e90e2d136e09882030e26136c60d8649027e242433c866b13c62b445168705063a1c247aa871b034a0d3412d824492132fd433c891112862424101866b0ce2251c4a2831d0c060bcc2ad87a10cb216b44a085411cc210e42df4c1b89b613a431d8bf50bfa194411782330b96)) (q (ReplayFast.packedGroup 6 0x33e405b802495e315a42b28dfa929b183c4a68e8895572aac5784ba7809a2e9a01bc42d006d3dd624b8efe93eb118c4fa4f7388ae12644fa445d88ba0da41d74f71803a108a7b2cf650e353db633582fe9ed739f412e4f6986323d827b2c7091ec309dc1784f5f82623e027adc5f50bce0b1a7acc27706bd3d5e33c82710b893d4603e8244800f115c0034f4f81fa3bfa73ac30f1ce92d0631c8b4080ef025403b418189ce0602783c30b1e0d2ce60288b389def013c77b43e587ca00bc02c48b580da22d27a6c47d08450bf617e825c9e9709bc0dc82009e93012472e80cc9e87151c1e04f41807601a23c0c3130f013cf60b485329e770694101823e9c27384c1a54f399cc2339c1c94f378626194279ac04907413cce734825c8e431c843164f2f8cda18e432847858f0a3b2a796c5bb0b85259e2a089669e53019c077812a9e4b03d41e184a89e430b140f382ca9e3f37cc7764f1d81ce0b1a78dc0ef0ea617dc3b74f19873a3452104c2090d513c5e15583270a860e8278ac5f50bce0b12789c4ef0a6520a618e88289e23189407784a88d4f2d442a081df1df2070c3534ef98c4615fa77ac0ed0259361e77c899094ab3bd452a4a418c4a361a121c21f048527ee18e89fb1f1d074e25f8a968303142406a40ff81fe34c45208d2c8147074c05181808b7f18842df4f0f82d20c02785c6490b893b0e31d8ec291330c8418e88989e130c741784ec39be626e26a4c5e91a9126e624489b88347012c73040a39d86028c11281a29e0f0a041504f0586e600924e5c9cb13c53c0e27787989e03037400585ae9dff029c06e405f80be009a77dcfad058d3be64c484bb12e91bee37d8294870717dc2fa838289971c243bf84cb05e12c7e07b82c691f32c7c47c47638c1e1d8a77aca17063226da779c4ab0e6d3b2e18e834e8d1b02b43464cf58c4637cc2fc49739d9625ca426c84d19e9272e25d89ca963f2c7c1048a169ddb18942df4ee9864e17d414d4ee785060a140124df3851237ca771c0451efd3ae60b3812c9be70a2c01249c7909612fc5314973938e0c944b9487d9be614946de47758eea21f26c5c8671b162b3a51aceb914693446312848d051617e24acc65912b2195a5c5cd1115c9146e0b4851b02ce2e2a4adc0eb024d256661d831d12b613cc4ac4edd8c4a3a7276bc0ef0581255e18e832112ad3b4e67e8a3492c730ec4b18658907b0c6441e487d956613ec55f486b90d621dc27d886c90eb21f427888749d9f26f419289689d970c844b1c31d12c5197618e82ef1d4a1972763c5dd0f3d3b1605980b50bf130d67c7831d1869257e4af88269d7b143c07b84ac9213242459e4ebb8b42215275cca29097220fa71fc6e51c7d3ade46384c110253ad653484c110c93abe260885a9d57235c25c88129d532ae425c88649d4f29a425a8ab89d43286425a8a289d2f2ac425a8a609d172aec43384b714d53a16254816709450e0e1c18aae9cf707fc41881f89ceb0b7439e4e719c5e0a6a736c3210699398e28689be8da319b43684e57942219625aac61516a932662778c989ca312fc4304bad8c4217e42a38bac9a4f1524693475589f61e243c3874d1c121d542674e4b85aa38e2720c47b1d3d38e633c8f9a9c5f06c40df80249c5b188c0ef8547077615fa715c2e30e7938a61de83fc9a4b18946924a4b8b46292a70fc8f10b462c6a70ec0670805384e0b489be91eb169c2cf88f49967169c6594df9851e33ba6f1c2e10c61371617386309b872f9c73e88d290d713cc27a886a8f0b1e1414b4db585c219d26d9c6cf0791363602080d09ae735cc52f84b31095362e25e8a6a9b0f122c2fc4d758b462b326b9c4af097a216a6b7c3931cc135262448c1e9a4315046904d29877a1012693c1dd0afd349616b8e9c9a430ef44a24d1f8c460ef42bf4d1b82ee0d4244fc5a3113d346668c85a90b42238268cca9b0b46233a68bc01b00460e823c9c5fd0a821e4a68ac1c30555344e1ca82a69a232b44684c4bb14d9341e56884bf10d133366668b089a0709d430482b499fb33f45164ce199c22b82680c931125612ec48b4cfd8976286239bcd010e6e33f2680cab3159e12d45314cfd957612bc53549b18c06182430289b099f32abc180484d897e12c425d884c99eb33d425c84c114e133d642784b510d92abe146828f00490ece1d98aae99e310a42284aaf8cde0cd417f48d591aa2aba651c62303be15042bd4a15942a1962334c669194523062d388c095cf13cc5734947818605bc4a34cef8432393a317c1750c5d33ae1f683e707b6382a577c4fb15dd339e2a281b3064d33962a281b5064d32d631085f8930316844c04c2d82ea260a021c043185a32d23aace9b02621d52671c5a711c127ce4f982188d1f1a3c3164ce18b46238a2e4c5ab04b6172266ec28704bd27ce2a289f299b309bc4e74cd580960e92668c5ad0c16195a666c5a311d1332e0118218997f169c58d4c9f8cee170a468c5db0bbe15e224ec49d1acd010e46884e9008619ac38bc13f06820bb42f482fe80872344274871700851c2e29f85ad0e15010e4688cb5193e010a45dca330427168c45d404391a213a465a821318fa010c65d8cbf198b168c5704cbf842623442748c7d008632ec2d1874b8e962b323a7c2ab064e0e743a74cbb91c632de46d84bb118d32d61098aa9996a) (q (ReplayFast.packedGroup 6 0xfe410082bb059e1b3c0658f8516da2eac6c98b669ff315dc7fc866b0b753fe62bb8fb90b753fde24c80e09feb115c29283d508e93fce02583a6856702441594ff18082034a687c04901a5330612b86ae990f02741f784751982016263dcc7b0aca159c6874c7b990e158c63d4fd9808a3f62481c90307ae0fc45a74fef86e60e927f6c17f0a6114ae2958480905705fc2994829905220aa7f5c99313da0c6451b475d8eba033a7f2c175029d3f560ef81fe942328445f34fc784de072a6c9c227044a364a7e1c26f0b893f062f585f50af108267a982088f0b09dc3c24fbd83f62d440f14bcb8bd62f2a7d0cd530aaa357a5fcc64917f13e6e23d864f0c920e5c22982ab1ca61a1a7a3c02300420a427a2c48f1f793cf618981b90479395e18e8e571d952cc618e8f651d95240e5af89031a39255e32285ca92070f64685476182b61dba2abc761166217542ab418f8312063c14a485d8c123d1446947659db21d1215cc90308b909b63258fcf122901864ab80611f8e130425f80c30bfe245c3b2892a80c3255c0308f3d1f8e09b42ff85fd139a0ae442f84bb10963f0c4318f471f3621742ed85e10a2a03dc2534f9b90d2217c2798d231f9e05a47d08c4302ea20fa7a3c6451f720c5c19c883f1cfe2c7463a42b992ae17fc2fe89cd057211f47ea426d92ae3cf42ff80610bc619347e3826d104a23ec08084bf021624ac5f88c4302b6057c35f830119da24cc192890484db255c7e385ff0bfa273403085fb018620b47cd82e91f8209b442584bb10be2d7c1f483ef19fe347423e839e8573169442a426d80c2255c2ff85fd139a3f1c06180c501823f041e582750c122d7c02e86931de218b47a38787034a06a43808813057209b40e681fa9f83193432281f703ea31940d48813048a27bc34385369f37018466b4f3d8bfe216c061892699ef169c55a49f188060d4c20243e5813a0f924abc64b0c9a33dc4f88f9b12ad27c60c18e2a92af33dc7f08f3d19ee192c2f1864d0c8a255c180817f13e1255e7e08f3d19ee176c4ab8abd0a222ef24abcea11e7a255c16b8cc3063a277a4abcea100c2255c6764fe385ae335a79eccf70c9619140bf8f3c9f8317ec55d4cf780c233dc7e04fd38c121c827e0c5fb0e6e02fc3268fcf1c56310c76985db0bc23f040768cbd094e0d240b48cec99ef018407d83cb00ce2d7c015805d0d263bc467b81591dfe2fc267bc06700c2310c05f812701da059c691852115651d9e3b385fd19ee12847f14cf78bf617f462347678ece12847e947678bfa2992250c59f0e9501863b384a119ee01847f285fd0e963fa62cf8a649f8303b47e08fcf03ee04a27f2c5fd0b163f8e25d8ac899ef33dc3b38fe18c9619147eec17f1fb7143c2994cf78ece12840308cf70bfe212c06189169fab192c3228fd18a5e057429c4cf78bfa3f42030c5fd0bf63f4c1ed83ed07e60f9c67b80611b1611f41cf8b4b13de3f3c7ea8b8499ef17f467b8b571a0a3f5e01f868480c302fc2ed85fb0bc23f040308fd71fb23f747ed84a702522f9416b81ef132231dc157816919bd3f760918cc69fb7046c6634fd98bfa1a127ebc5db0bc212a408d8cc89fab052c6194fd38bf629aa7e8c4c10b162182250c76709423f0c7e68fc69f4319343228fa09f9f176c2f0815d02b2129a7e6c5fd0eca3f2e7e485851ca339445644fc9959612fc4314fc78bf617fc7e2c9310186219a7e1c5db0bc20ef47424f2985ae3ca27e0c5db0bc203b47e184a689431d9c2ed85e1094203b425344a19f82019c05f84a11f8705740934fc18bc2176c74247678bf62aec2fe8645156a162c52f87670b9621d61378cb28ecf17f455a847b0b4a2a523b2c64b0c8a11fc3b3876490d721ac43a88869f7f188c1654c8d85ba38e21d9c15d02ae0eca60acc150e35135e18c8e07069a080c646437f86fe135c2144fbd8dd63eee0b182ac8747006c1d14f1f9e3e00927dcc61d0a320bfa787c1f903f6019c1744bdf82c63c3a334c66902d22f7a7dbc4f316793ed601c807e804f017c1b980269f630c9413d82ee9adb3ed47d88d6c8d830b3c3604fb5829635b26f8cdf10ace374a7d9c25503ad2fde3108d270a8e0092593c02f06ce10c4593809100b52dc616a81df03f12846508898296db2dc45fb814b16d92dc60a4814516e135b66b881451ad93ec60a48db08d4700c411486a300ed2a8e0878aa29f5f02b406e4fad82da1d927d5c43919013ea6112824704c127c60b185328e2b0fd4743402980520162379c27b05e111860118021052219fa06dc71501b50ec601d80d086db0de41e440158aca27c437184610b19003e37983b1001e00541b646b587aa1ad27d3c31104da08f27d2c2630b953e8e18882e31c713e7e077812c9f3b026c341805a9eff0b5c1398f7e9f3705fc3b24f998a1e129a238c45508e13e560b384a88d8b0b840e08f930536192436283269f2717d41934f8b85be3e2a7c8cee7004a031c1504c9f88fe327a7c6c30b054934a60338d2885a7186416986308a8f151c1df857e9f1707046738e27064e0a8c1bb8049018e009215cc0dd05713e262fb85eb094d3e1e40984bf11b53e1675588e29f07080c3544f7f82fa0cdc0404f77861e3dda7bec1a51ef13dee24684a89ef30c9c2a085bb0ed50b361668e949eef0b343604271862209c433c835c816f) (ReplayFast.packedGroup 6 0x357415784130cfa037c35c8e43000a3afc34c86d50ac23eca019c033010a35540438d610ace0f7c00782551aba0ac46c582bf9d9a2bd2043c413010d0ac60ad81651aa2040c6a64087810e358c038803304af02146aa82611ace0fcc57a86931ec63bc44478d5d02ca05846a684970f2e0372043c0851aaa00cc04383cb07ea357c01782571ad6075c12485c11ab1075e20980851aaa0144775806d1a9e057c0b081d684af095c365408786f202146aa826116d22d9c1d481d51c9215840438d5f005e0fac02d86931dca2dbc6ab8e55114a122409f8ba8810f10e44734033810e09846b3846308be35846b1837900660f2c1f58d5f08723d342404033810e09846b384631ac200cc349841315e909860428d5502ce05a40ae8d4d056235720ebc40d1ab9023604680851aaa159c23181d71ace059c0b48d4d02730abc6ae40339dca00cc778808d010a355409c856116de05ac0eb8d57030e00441308d4d055e35740ad81691aa236946b3426182be059c6a78d6708be358c1bc821f08520bac35e41399de2021c0428d5504c2357409c8d6702ce05746a682b197923542130c15b02ca05840b48d511a9a1e5c6b3850708be124c1b68d628273021c04680851aaa13bc22f8d6306f20db4206815f114902162db84131b56021404f809b012735445c08d2a810b356c0f781e71a56354c4e1869b0d160c7c6ae80851a9a05646a88bc10126355c1108198810b356c0f7831f1aba092c69589c30d361a2c3ed8d671ec6013415f81e71aa62dcc0198ef1010a0ac46b58d5102ae04e43cb8261172e088c6b08e171aad0c7e5b98ef1057e05940b08d8b1a9a1e5c6b0808501ba35ac24e879a827305640ab815b0cfa35346a787971aba0c7c18c80dd00da04e427c8f269b1705940b081691a9a1e5c5cb8d6696e71a4c2db89c39ad236ac04d83f315e90afe4e182be8dab015c02e809d07d60f7c6b28d5f1c4a358215fcd53057e36aa33ec15902ae35341ab8d4e857f1b54695802d0552026c02b86931de2206c6ad82bf1a9a19f41588b731a9d206e0ad816502c235447808d4c8fb705a40ae82b11aa119562098d2b170235440828d4d1ab6057c0f781f703ea353c6aa8d591aa601b402882550692027c1158eb288271f6c08781591aa10216209815b1aa2021408185b78daa34aa209c6d51a56104c0368d4f02ae354408182b0882734ac6ae82591b16040c6ad8d5103d6079c0ae8d591ad2354c6b3809b005a119c32a881b174e104c1ef83eb07e216dc6b08d5f1aca15847124d8b9a56357412c82b11aa2055c0ae8d4f1ace119c79e802d1aa607946c5809b1ab13cf60ae8d6708ce09640278eeb013636ae6d58d58810b1b540b48d6708ce05846a78d2b0132021445a4f018592353a158cd2b013235746d58d590c661bc44e18f630562354a6d5c1eb1ab5362e0368d8b1fcd0216695808504b209346ae8d5902b605940b081691aa235343cb8d67020607946a9802d00ae1a4c7788da5892e141a45ac497116912766d28577093a35826d2c49300460f2424c8d609b4715dc1e44d8b805a368a5c0c0e30dab07bc6ad40e381c635520ecc6cf0785038e0ad8d5d02b209540ae81571a9a359c15787970daa1ae475f8b811b15003602782af001a3c9c7ae8f6700220762006c00b001a038a395c4590e55368e6ad81e71aa51b7e36f8e4301c20374157879702c235726c5ca0d1aa535b639f873b1dfa3c023cac67f0f2912760b4849c9a6300440e84cc19ab22eae0fb8d5a96e7055c6a84a4f80de2dca365c5650d963302506c1f51ab51b2e000800d0d95271e26c8428881b35343ed840c9387079c6ad49ad9b16066e4e384c10976217a065c5770196066c4d683c88337270c0cb819a9387032c2bb83c3135b008c4d681e28337032c2bb819b135b0d0c2dd496188f625761cc88c380ca101a408c29b1d2a1d4602380cc833b1694408419b81963f7c33585770f36066c00f801b174605940ad8751033a07ac0f6812d019a0a8a0cec577106a1e6c0ce8ba30d0e0c9c47748b7897e2b2241ac26f1e791d460658fdf0cd615dc3cd819d00362e8c0b2815b0ea2019c09681eb0d0e0c9c03e823f11dd1d461dc8fdf0cd615dc3a881ed1c42172a3a8c79b003e006c06880cb1fbe0cec174816102d2194c2bb815b106a17041378ce705d20ee4249807b080e0e9c2158d6d1756368c6d2896101421d42455c2bb0b75226e517831d13c92126424889b0b4e22a64d68a4f0632283244dc5a7113322644b6832513852266190831d12b92126424889b11560c944614849913222a418c88b6907b20a441e8848906b2e8c1004829905220d252acd31020e36aa4b9c97314a93e16767831d06422552182c30d060936a659f8349168d2e367c388e296db03b409548bd81ee26a215dc66b1f71032e2bb85bb0cd63fe42bb83c90046078c1e385bb0c3e0bfc0b3815d0196019c16b812c81973fe42bb83c9003a0f1c0658b8d0d0e01f2065cff90aee16ec1e4802303c6187c17f815d02c6059c749801d00420aec0f381e51e42020413f80cb146a22f45b68bab9ada36225b6c3491ada367215dcff90aee16ec1e4802303c6187c17f815d02c60aea3e5c7cb1b5210c46b247cb886a10b46b142bb8aee0f2401181e3078e1a5c3e582bb0b8207b420342bb9d26007401085cb047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eec0a146bd8d9e0f02358c01b003e0332357c01f0046345c3a783a4889b114c27484290899118e2318521092a0ebc3b284c2871f155402e8b23071d105e22f84168cfb076c76e4655816a31222c1c2d70b0518d6730854319e117a67dd890a8ba31ccc0e282a68b6f010403e45b18c8e25ba0dbc491091e06da02fc5ff1dce017c2fc45838c42077c74e8ed701de17dc283c169094d141633b8e1a89f306ec61e449d9e72339c39983931a2911ae4698e7d187510861898ee705490b4613f82d101920a8a1d4c27f05a21d5a104c3a90412181457e834b0c1208244cd8343075108261d482090c0219b42888302875308241d44413877a077c2be43a98c060ea4582859f16151036324864f1fb90ea63018609134618146518b0686c709fc1688edc8413181c30286090c061744300836315da268c58383a9127a2c2c20685fd0a822d444d281a50096077c09c81b30a8e23ac0128df301ea3bb414a8f210c7a1bdc18b8209140110363018c44879b0ef450343a98c12180c4d182cf0c06181458386091346180413f81df1df50de618981b90d810d8e2dc836286cb114c62b844e86c7181457e86050c1226743038ae906861afa1a4c0c31251088e5cc8349097e2aca06dc0db1afa35dc1118d7a86932e6455d431f863e219a086c3491b0a04346974349820e0404696431f97fa217a175c5e90bee0b12166caa314a90afe31d84e9056317fc79b426185be3d2a12bc4850ea908b679f8ecb013e27f45278c3483af191c0e8c07b08a104e60de8b5081c703ec06780fe81bf20a441e8321064a20da06dc0db1bca089c6e540db845208946e4407f887a3dc403f4093861e0b32046c2811f1902262918504810f12c45144085857e0372029c2af03a100de214842309d20bb2007c21f13ee0862006c9f70332097a005c51f08b2321a002c099021e0162000c0851aaa00146b28053000200dc6958b811aa200346b3816702d2058c6a68d5d1a9e1e5c12a82af00da003c77b846b0015003e0068d6702ce353401b8d2b170204146a8400d806e34ac00083cb000a359400680fb00d200fc6af83e31ad100360028d65006e34ac5c08d510a46116402980851aaa01440068d4d02ca057c6ae8d4f04aa01b42c183b7011205ea006c0051aca116400083cb00a6003c6b080851aaa021c0b08d5d04aa0abc0068561078e0ea42498d6300e21e32043c0371a5602146aa808704923302043cd4f000a359422c8053116900de000800507de3592000c0051aca014c00084591ace00dc1308d2a806f02146aa80051aca000422c8d6702d235740b38d4d055e05746a881630f2e014c29281050017022406d4001800a359402980871aa200046ae816502c205a46a687971ace041424b80dd0d76105431a4001800a35940298037000234ac00580871aa202146aa805104aa160c1db800d1a9a059c6b38523011219540bd408986923302006c0851aaa00146b28053001609542d8400b800a359402980851aaa01b40448d4f02be05840b18d4d1aba359c24b800c8003021c6a880051aca014c0428d55011a01b4000800b1a9e057c0b08d4d1aba040c5e186dc811b021c6a880051aca014c01b80851aaa09843578d6704aa35741588af50d3a10545f44087800a35940298037010a3554071815702b634ac6a78d5d00da09543574053813a028404940378ac2003c6b080051aca02146aa80871a562e046a8808d07ee35a46af85650a4a35ac029800f1ac200146b280851aaa014401b836d0926037c2c185af081e1cec237842b0842132428a85011acd037e0078d6106f202146aa82551aba05840b488a4806f00146b280851aaa01446b187cb06ce11bc39f873b0e4e16bc01b824f0492354c6ab8d59032608b410c408d801e35840028d65010a35541e183c7075200741b8837b0926358c226806900e21f7c07d80ed1a9a2ce46ae816102d2353c1068d67099a2962043c087010a355412a81cf1aba0ac415f881a810f104c6b482570002075a029c07100da358c6a7836d02c222aa007c053001d00ce1e686b0801f00146b2800f1a9a05646a881671ace148c298803307aa125442780ed14e1014e0028d65001e35340af8d4f00da02146aa805102b2354405081651aba09540b38d6707961caa019c00f1a9a05946ae80051aca115c32a400f800a359422b80851aaa12640078d5101c6055c0ad8d2b1a9e357404e8362801f00146b280a1001e1aec20a8ff4801f04140428d551fee362c09c4005801e35640028bab1a55003e6b480051a562e046a880851aaa092404f803307960fe41fd8d611abe159c1b2800f011a118c3718d670e6a059c02984991a9900ce0028d2b1702354404f80851aaa09246b48051141a354c0198189010e098c0348fa1055600743f2885101be1bc43768f670b5e05ac04685611c42358206fcd51013e02146aa824902de09a2043c0851aaa00146958d69141a354c0c4825b03f22e046a8809f0492014407d811b1a9a021c37886331aba05840b48d4f1ace01b424b8f270dbe023422f816b1ac2358c2b083a8810f02146aa82491dfa3d9c0e8816b055e15842b38d5d1ac205841e3879709260372019cd69000a34ac019808716a238941ed8d60810f00fc1ed86851ac100ce6b483e71abd00166b480851aaa00cc04c8d5102b2055c0ad8d4d1a9e) (ReplayFast.packedGroup 6 0x4dc49e42ef8442124c511865b127e199c48e8609063209ec324864f122a0c4c38884c10b16246c4a48b3509de14cc0b68ecb11fe1c6c38e87090bba0bbc15a4949929204e44a5491b84f61e743cf87090bba0ad417782b68e2308842498a230cb624fc33381330626246c388840d1045247618986490b0a162448e89a1837a264e13786d7855633942e583530fbd199e18c827b0cce0a5c37b86f90e023d4c38d8d030de60d3c1a68249015a041404f86d701b924fe18986490c9e0c3451183110ec2245432d8993127e1034067493f96b20c4c186893f0c92193c1888761122a0d146cf840d05d1264e1908fea927f0c3451186490c9e245432d8493062608844f683210c1e24fc32c879d0f3e1e8437c85dd0aba0d3c0b6853309de2da4482493f8c9216ac49f84ef16e628fa49fc30d0c9e1924189890510560bb232dc133061a1d841898a2316b22554324864f122a264c18e8be909de2ff449f8b0b134204dc32d8aec927f0c7449f8bfd91fa175c480493f97a626440a2893e97d31924327853302da23ec5e9c987026e2cc232dc70f0ab613843d0865b099d2c761a78b1d104d071e0e38e6097930c743c2834f0e361c642ec8e091d362f0e0a7893a978321a406189329427008400e80d29417282c2cf8a12953f03d405e47618ec2189432786490a1e03dc297853313523e24255815b09160b2c54f8c9a8ec3193c324850f01ee14cc7c48760977f3eb40a74bab87862d32511c3110a1e30c451185a11465071e39981c705552e6623f852e972f166451945d7826e175a5c1c9ed1422255257ec1af03760092527ce5d1a1d208652782ed10412a7e2bb847f0785293e06189048cc310dc22a8660922b187428682ff02b62452523c16d1e2522e627788b8948702fc7944a27818621a249fcb351d4a2bb2492c3190de5220e0ba8eca82671454099487f90fe167c44149138b3e29a2414c8610b3e21923a7ca310b5a28ca099c4890c9e04cc06a815f13511b2e49f8175122514262338a4e894b16ac37643259486291a176c0c3107104ce365830d05da04cc4eb864f0c9212940cb8f9b139627aa099c3110d961424511813306221b2c17685090e9e0c9413d864f091229dc09c89250bce223c1e18b4d1052128a492cc1305d920a627780d712991d3e3278afd0c92289c2528b828a1304cc176864f15fa1b2c18c8829124a13bc284874f153e2e0e7cd819717151d3e13d874f17cd249606a813102be3d5471e8cac90531b2c1898b9717062494284882897070c4c32782ed032e19242528b82972f193c57e8313126604cc17686cb06262e5c41484ef17312e5e28e819706262e0e7cd8d0082671b2c176897d0c9e1924252864902663e6c6c344a594ee1424297847909490bb61768b819316167c4c748a98a1230c2176cbbf172e22a4189822109260bb42cf8b8109de14245f3879d0f3e1e8437c85dd0aba2da4460893e9703193c18680d517562792176c48909260c4c186864f044224bc5c089e917562e0c1764bbf862230425d5c60f0262193c53b8649064a3e042ad87a11d12196427785ab194a12925cbc64f15fa2e5c2cf8ad8972f193c5718afd8912144c57e8bbe9153192432786cb172e22a454f4b9786221b2c51186cb153225f42cf8313172e24ba5cccbe711821e7449287091ebe06025cbc49304422e044148b8389de2f9c3cf87a10bba15745b44b818642183c32486f70df2382438d8659069a16ac5b9c25b0b892da613a83210ec628fc1a78e5f052e2d9e7a7809f04921b5a2f4c4890bd121164228a4702de220a252c48901aa057c2524b0d8bd612a2585cf6b16691b2e5858bfb161a10ac244830d0c9e397464086ca967305147654b239c4a2d32586cb0b085633940de82ab073609bc03e87de9153144c5df861d02c20bfa44cc89911512c2e2d28b7c960f192409948298912193c06a882905592bf630e815f094d2bb618e8f6085df1bcc1778faf1da22dba574c5eb0be217dc5d446cb8d960af205dc0bb02852a8e6208b0893331824301899880a709540294a7b820a3fda53bc41f1e89025604a8fa894b317cc52c403388ae00ca051cee1014500a604880288a8f18842a34a6f82023dd24fac49513e929662478d488173006405c49b98c7626e252ac6251d791e5e3cb8e8a8e2f145c38b44f594de29ec27a8a76949f2e0c77f4a29861233e2506c0471d1928060908f4093fb3bf47b38d310db9270e4e183dd07aa0f3c6a149c393860fa41f08d469387382c1f78d40934713ac23c8397089521160b881751089267609e820c92df13d4460490b8b722f4a475c4070d2e1012460c175142122d61cb8742915713ac797488f872e2fea428c1df18a1213e2758722907b0b9c197483782fe14d2353c6a7134920a60af88e7095514d633b84eb0a69206e09b8b0c844b37a46c082251bdd1fee31084a88fcb167c46047df848a08fc186821e8fb70c4471c87cb82b61cf23cbc797096a3aba3cbc84b0972297a3c6cd7314c6217c25b8ab28ecb0b5c16780ce8c2f185c6e24711826e05bc18c814f0e221bca3aace8305691a4630182771f1e1bec37b85210d211d3e3ce87a10df21c242ae825d1d96051478447278bea0a2c1448d6e8ddb19c47e146e386760aea36fc39705551b564d4899701ea1fea2ebce9b0f3a1c243a685d68d97)) (q (ReplayFast.packedGroup 6 0x6f436b41539e663f920a7c3190e0e2492060c0c1029e0a5c188862907963b4a060c14f031a083c13b80c1052e04cc324825d0dee39cc7a984bb02a609f474c85cf0c02082409b82f10e0a133c269831709de166417f8b1682a704cc060818d041e053c25d825d0dee3d4c5eb86f90e36382411084930cce0a5c2c484c10c562b2c709815316161e14576831d1e7e19640b981370d52091c23387fd1e19054e4d388870b062c4a0a7c18d0182083c0a7825d0dfa137c0a981331fca192412e86f90e361bf427181751cfe220c17e8317158e096c30e82ff09de149c23486a4845b019c7cf414f82660c440a9818d041e0304515825d0dfa137c37b8f531ce604dc0a78705172e14842684153852e0c445168297041e04cc0a98137157d054e0a9829702662afa0a9c18d0182083c12e86f71ea609dc178831715da1c1437e84df1ce608b414b864902a601cc15b827b0866134445c8ad0856f2a0c30e82ff09de13442cc8a7e84f70a5c0998a970c9e0e5c31a422d852e2b2414b83110c9216941168a1d10762892116c5a5031a083c06082970c9209742ac879118ea08b4553883b14f908b60c680c1041e097437b8f530b3e0a5c099822d026e2bfa116c27715da0bc418b834b162d083e14b830d041e272c13d8a031f3608b44eb427b861a19242d2883b13b508b62d08a04841f0c3414b818d0182192410789cb02ea12fc41c822d12aa0c8c12d8687056d08b6107830d052e272c324822d13ce09ec4f2888f056f275c2d089e884f718142c2862f04b6169434389d6845b03bc186829713963864128420f861a0c444de418d86260c344828297062624ac099831312520a5c099831306220304324818d02ea24320c6c14f09ca137c3af871f121a0d3c1a8831706320634277820e831b23ec116818c841f096c2818526818b056c7dc40c1852e0c4c0608629018a340205dc0bb02c21d5a062c313052e0304062892b097e2092062ca4301890636499831d05de175a062c3130182063447d40c1852e0c44060818d017e18a40618969107e3ca476940c1831a03145c080bf0182030c06286491e5227242d2883b10a9031610780c101860312107c133052e083c0c6830d062219244c4898702ea04dc1768bd3062e3ee47f54237863a2c72062c0bf111e3ca475d89b4818302fc13d820f031a18a414b81331b0e03bc15b8abf026e03041a482ec81830adc05f827b052e0304062820f031a18a46c380ef0c4a0c5c18e831b171608dc1a4c16d05ae04a211bc22102660a5c55f87eb0fda04dc32482ff09de0d6c13b815100e608dc1a8871b0df21c243a68348846f096c32482ff09de0a5c0998abf026e0c34326864306be1c1411b870f034a138411f84cf09062ea21afc25b040608fc0d28f8f0dee39cc268859915990d6e13b86c70d86399c7398f5306933e3c26784d105ea121c2cc818b06b50ade0c68629052e361c3128133041e09dc3248221097629843f080c502ea04dc5988b8b05da0c5c18d82ff09de0d241a8835f0dea271436386c30b9e399c3c58e731ea618b47c784d105ea0adc2cc866286bf096c277813314c204dc13b807306be149c3ac86f90e123e3c79d82f486bf01cc3278469086e0d9452b434982ea1c6c38f85d90e9a138c37a84d10a4e025c33042ed9eca0d3a15bc5851c26299a13dc629052e26b2116c62505fd083e1868313052e063405f89551396241479482ec831b0c34189818d10420c44186818d137a0aa405f8297026619244f189e102ea272c0768c0302b63ee45c184f313d9063614b813306220634154862906260c343248ed3145a28ac48684bf026e20fc1078a37045a18dc18b8fb8845b0c447098a310b0a28bc1378067037a33947de420f9d9e13cc2eb418d831a0c6413d86090926088410787091c0e1bcc1168fd3069e23fc38e871f02023ebc2ee84e30d721aec15a8ebf0832124c5b785890986149c2348bf8845b0c641a4820f863209ec304820e831b0c6413d8609092608840c6820f8e061c6c15a82b7069e2d9c1a6418d8266124c277822d063209ec304864d04421c2470386f3081a0d3c47f871d0e32035c0808faf0bba3e2471e86b3056a3cc4127818d041e165c265835f0906317c563440d86320d2638481450de508b618c827b092608841168b35142228fc4a6879d013e3d3c38486b91c0e1a2c1238264845b04cc14b831305de0d2455f87ed026e13f47b4870904590d2627783190d2213cc29081a51fa623fc2a980d7158238f419342ef925613cc494422d86321c0c38d87890f3a340c7368827187609242b2822c852f04cc24983130a3a288c5ac865b127e0c6414b82ef06920bbc24986490c9e2454284840d144d142649983190a3a0d2648e87090de6182409b81450692395c508850911fd0bbe2068fc4852f196c511893f063209ec324864f061a1d8448a8b590266124c18982ef0e220a5c37b86f91c121c047a9871b1c0e1bcc5eb881b0c1e1e144b18be70ec63cfc2338253020a1a32388c94f127604dc7c0870f0ab6137c3d08bc3148e2f9a177c65b144624fc09986490c9e24545ac849306260884333871105de246c7ed816d179213bc5cc491d8c9e192438d879d069e291c59a491b863224f409b86f30e1e137c5df47118c120c647e9862d02da1e243c385330e12382427786f3166a) (ReplayFast.packedGroup 6 0x23d40f281f303e21ab448e8e61149e03ac37282c110c6056c071491d8bea179c39982c781e20b1a356c0f70d591a9e35384130cee024c440c3bf1e591a9e04982ab082618a41df851b1e2e00fc19388f5149e0dd47128a550d4e0b5c3cb46a781d63c54372815b01fe218a075c62901d61e5a1dfc623134a15040ef86a7072a0efc60f46e582fe0492356c62508fa22021dfcb510cee0efc2e58e53134a012c2a085fd0d5a3b0c372827a877f150423e83750d5a0efc52a48ff80ce0b5c10044138126104c47f891d12532fec1378173037a1b9c122491d8826024c47f8d18890f121c522491b990a24ba48cc3fb025e0564095491593be12c44f1490595a212c455e4087810e28b247fc3970efa11ec2a18bfb11f73c6403d844c8827104c0cd48f5859e09fc0e08e27064e0a8c2a18f3491030dd443784a91cc20dc4356487f8c4a3c92243c16f02ea2202209c0930c52104c24383750e6e03bc788886f07860dc473046ad9cc21ab4193448790fe121c42648639096162443148dd8bfa1ccc3ca8e60890f104c0498ce71e32121c07a88bf804a1ccc45cc3951cc1221e2dd85c690ff21fc314873690ff024c20980ef090f17f44378e61072a0e7467383c3090d21be2a18baa882718a420987369043399476247eb8c3e0d0c28882fe8267208455a409382661fac0498cd9058623742d48a9890cf2adc25c88628b3318f42cc47e588fe199e73b86970e8504ce3f5809319b20b0c09940938fca024c2c487eb0586199a049c0930fca2b4a28dc5bb0a35215e2d08856906f16942cf8aac902309fc408882b9cca34423f5c82b159220ac63388370b1220ac45b8a650fd6218241bc82b01262b4a415c82b0b0a024c7e448238b0a208c565482b8fca1fac2c2809315961614049882389622ada40dc15702591fae03382d71f3e056c0ae8f1a8fcb162c2c2809314cd1c962db824486630c241988e4a8deb19e42e08f9686930d2457d468198ce2b22315c2150479160e061816f1b1115c62f985710959146e33b8724858730c40ae87108127024c28d850f0126160c161851b1862324475a451b81260b0c209c58303350d3632385c48587024c0ef83bd08262f2c2dc82c30a1e145428d42c38fd617cc1de8996812718a41618093069a1ff443384b50de90d3604982c3104620da049c2c301263a8414982c30c521e5c43782c30c56077c31182d7103620ac18b87e50d021e842ae834f069a05b412d81f9177203ac09446818cb216ac2bd8f430af90b0e0498681058633647558cf7058612e44144871957a12e443442c385ae20ac033815b02ca04b2049c2d504e61f6c5b88fd501263dfc4184093807a0b540ef86231c5a024c16181ca90df0d0c1a548679232162c49b4837922e162c49646818d0220dc3fe8bec906f1a0425887fd125e167c49b47fd859e1fb23f2ca6d0b162b62340c7e50ffa1a0425f88710b3e21ba3fec7e5096212e443f47e5906e286c16b80671faa09bc3f287fc906f18a439b882b062e0b5c0ef80671faa07f412d81a5069a1c6c37c8299017e20da161c289066e0b0a411c2d703be188c411483782b604ba415c2d703be03ac160482384fe03ac16343938a1a0e4a410c4b910c1206e1458f1c83c3078477c47fd949622fa3f6c1df0c461f8613f8efa812709fc04987e1015e0b1a3f5c1df1a3d0b460df82d08fc338bc7bb45c99876172473647858caa32d23b0c48b17591d7e0df87599cb63c1c3abc0b101991d5654785a311991c7638e815b1ce9060e0c187108e3b0c3c64647118cee11f4275853889f7080c7d344f389ea13cc27d8a70856313ac1584703850e059c0b1800d05951c0617187da8dfb19ac288882a8def144441b468d8d1a2a1a37ac91f104612e448c46f38c260e4a35ecf470d791ba635882a48b3317fc2cc46d785020b7c3c046678cce296a35cc16f01862cb2359c9cb13a51aa62d18a8e8d4b244c53246919c7e01ec62981528d071a0c52d859f14b91a362cf8a8e8d071694333c5a11509198e30f86e9060705a41814297818e39c2104c297041119862fb8b0c8cb7030c74c463789da194231ac457075d175e18c834e8b9f19dc1584599861614122cbc16f1b1d149e3388778832315140c883268a130d0c15d450382d226ec1a244fd8c8a1712278c0bb0479138e322864b0a5d133e01f806889972d441d244878c4a12a45a685ef0bee10da241c607133110de5208f1e863f088c18f44338c7617e4206c49108191066128848b183510362478024872719b45de815b0a650a9e5dc8d0f054d0216083808486cb0c4c4bf435f892e3eba1adc09b0d061b821a4caef16210c8e27984f114e9035609e851501a90c6e25a88d685fb38045788dde85e320b44c284b913210bbe6c9800085db39147d742b7805602640848056852f124c4268a810966214a13dc4eb08fa054a0e3c1c719ca0e4a104c84d10e629cc25e8af282a7113c5ce844a829f23d470f41338b4e169446740c58c923f0a05dc29701822c1c567827b02ea03040998b0704120c3456289eb026e054c186813301822c1c433827b13d6053c16b80bb041219245988db1018a2b920a7c14f132109f63aa834e82a7030c0a9427b84f605ce137817284f70304583831104ef29342cf8a50841f04dc4924209960e0c4c0608930831b193c1b241738c92))) (q (q (ReplayFast.packedGroup 6 0x22e2016c02d071d013e0278d6c8bef006c35745b18c921d722c2c4570d690c9662d8c0b064915de0208cf08a7319dc39143bb80921ada187c30f123a0eea297c6bf0a1a05947c443bb861e14bc0dc83bb011a0a0431e83130bfe18a4163826f0a0a091403c831f0c7a03343c280af17be38f2297c30f04de0eec18781b9011a0c4c39242838f020a0c29c43bb861e0eec2978621077a349c29cc21f10690e9e33f8049074d14be18783bb0c52336418f4441871221521ddc30f062606e413788cb13de0912187c9670ffa0eec16f852f061e38e41998e7505be0c3c71c844111e914be1dd82df06de0eec16f8e13068a009c4248df487771c741dd448382b638e2220c15d137d0eee1dd8677004e110470988ef08fa13ac3148a3510e20bc429783211e05110631088ef0a1e14d40ac815704f606044528e55091612b21ddc6291ca2169c5c643498a720c7a102c75f04090b7616f8ee705b90cee02a81fc85bb3e4400f8e70857b192411e428583820a1416f82a3018e127214bc2df06160a5c7834261931212fc41642419b5e041c69a41e784923e720d7c3bd17ed03062cf8ae2810f2b9c1a440278dd2009c13780e5010e19ac41d80c106220cec12088c504e20ecc10f40c181261ba401380e5010e384c335883b022209bc2e28cd90c523f2c03381e7035e1fec06087eb0c6d079e1378f0f1476032c4f8823e822309bc1898111106903964478928810f009c3748cd90c52021c072847b1f960c7c7148621077a0e441cc8d27004a03cc7bd40e5804e1ba466c80e51f95044651d81b91101039601386e919b209bc314831f018218841de88c5191203942f085ef0be6122c10f860d00ca27c427c40e5877a18842d8408781ca021c2c28bd4810f009c3748087061a04440728cd918321a020eec13f027a0b6c2fb8bde827b04fc15e40e58dd209bc013847b0b8e16ec37480271076191c23d8087061a019c13083bb01ca06ec557830517be08d4021844e81cb009c23d80670dd209bc2e381fb0aee39da043c6e904de039404386f50dd209bc062c5bb1e15021e01386e901ca079c16e826f0dea009c3748cd90126120c0338261018a16ac09e81a5010e241448a89fb123504f637480c5004e019c13781fb03ba15dc4f887de81cb079c013806708f623ac374826f004e019c41d8649119606bc23d85c70b56191431f809303ce120c66c82dd106e01e41dd8afd01ca021c73b87430da610fc093813d02da24144ac8f8508810eee23d83ba91973bbc0fd483784de3b7a0f3c6e904de03040f386f5918a18de10f8c888b0b161441b41e78dd2009c060811104de11ec443411180ce09841378d29077a11ec70e89f10222343c27c82451232079c5fb42dd99b209bc1888f5718c21f6c33c8e4105ba0904462821f0c7a0ccc13886f502ba27dc02185f70bc6083431b48c5803606bc7a84241862209047d3413b86820c340108019027633e2460c219113b0a3c1a0813b04bd208e24885171339113623d86df072e1df43438e530a8611323fdc8230d011fae1a082ba850b17d414182851add1ba63748d188e7b05046fc46e9804e2aa42e1c47b093a0e5c01088fa8b13019c171854784e608045d181fe894317dc74243cd82d2059425543bb87220eec200436f85020c2c102836f02c2396a1b7c2810616081472c8210858f0a0c374411b8c420f32013c027023612840498173862620d40dc826f147609140fd81f905be27ba074c0e910dd046e2508547004e024c3148a6712ea09bc2c28a651342304c0b981bd0cd619e433b854306de09145368a19058e298c1e18a3b118207e40fd84ef02363bca2a3c4a1004e151c33b85890b1626845694547804e162425d8aca8943151c25085c28a8f151c250c0270b1212822e1c2c306e912863f585a315b511864bc85a31139106e10a830486eb0dd446285a111950dd62d185a914b90b1e17489ef0401009e250813909422d440e080270c5212847098b51034a269404983751d421cdc33b82c308c216ac1638a6d12ea11ac48b42c7896a0b1c18d43758afa18842508b51134a012c25d841b05860e841ba83710b63128c0b387fa8a8f151c3a5452b8b4624ba230c5c503ca1182013c0270a5615f653485478b46231a295c139094111862e187150af9009e250813909422d444d2804b0c5217f40138309168a16c4221852b074238ac39e81e70a8e1e5a013c67909422d440e082730976009c75385a30635009e25089a50b960d4c049802708371d2c206c5a311b504f6206813d0dd5009e3108b51134a012c2fe841b0742151c23081e90146009a49ec4b515692476189891c926f19dc20d491d8bfe06e436b82df106a2ba414d44a18942299425d8ad515921a0e1618c908943162c25082c30d0523d61a2817d1ce91b9626088608cdb06f433589928827033405786e48127024c336841291930b5419cc33912a609cc0ae8080910331a40fd486382e60dba3f5c8c70b12237a336c66d0fd51b961a182c48d5b3b1406646a78a82281c1b88c1e8cc719ac33143bf82ce0b2a163c5a915290b060e086c081c70e5c23c89a31caa0ff2049c0930826038c4e7847f0e4e0b0433b8f2c858312743118b5103be07c416340eb9512168c46440e38126104c33b89a10126104c33b88810126104c1df851b0d4e19dc75180930386) (ReplayFast.packedGroup 6 0x13d605d82dc879b0f0c1e644f382be059418042dd85ba223226bcf6f160912fe2b88488897b167c44444b9936218b214fc83100d200ec14f44b18d9e12a2257cc63162912867118b5c884310841f983e707da350a152cb7716f60a92244c5bf0ec20092210c42107d20f846a544219a8a0fbc70743bb9d6e238a13dc02107490826104884d04f50d960f68bca86470c8c2b285671bf90c8e6eb85631bc10c6e02483a48633008400e80cc85e31adc14f42dd8b46207215dc4f309ea0c8c541417b813205ea152cb7716d509ee13d84bd095e21ca13dc885096e2bca136c26d1a720f5469b426d87ba2de2107c59f1355076614d82a1008e38d20e9c3bd0c421284254829b054212343a841c59bfa37842b38e0082ff0eec14f40e38c2a0b8413340d58c3e3db2064caed1672097205dc0bb131e02ec2d188a101aa12e406480bb0b462282064c0d5019202ec314888f1b0d035605d8702819302ec35a892903a602ee05d80c901aa05fc13d80e2817702ec0e285a91535071605d80c911c105fe06a85f1017603244978609004e18b43c486f911a628cc470822b0c5e2b3206ac0c90176338c56a40c98176032430480e3004e28cc31687870f2238242ae80d508fa1bdc33b85c915c503563048027146618b43c8855d159a05d473f898306322b8c4f484b10fd62ae2064c0bb12521e1205dc0c90c12009c31687910aba05fc18d81c501760d942d188db115e05d42eb40bb81c60c6c064802701aa07140bf840d0176182431687910aba19b40ec816d02ea1c44304862d0f2215743c487091256278c315885c83b30d3c4c18fea838b035418d817f01c607141b282f10b4632da0e2c0e302fe0c6c06a80c9004e17f431e80bb0a0a1b5c304862d0f0e38240e2892b10ba06945a88acb0fd6322c56841c58dae182431687910aba19b40ba8983126621740d286df1a110356554831b0c120324013862d0f2215740bf80e3038a03540ec871102da0d3c2cf889881ab0714013817f06360324304862d0f0e38243c4870904da083c2cf88991fa605d45018b1101aa381a107c66b057e182431687890e12167c4f2820f158109b605d86090c5a1e442ae87890e12167c4f2831909ae3f4c0d2885d0d950716071817f063607142758fe10a7107160bf80c90c12009c31687910aba167c5fa81751cfe260c18b82bb15b103562ca8c3a8193084c071817f0636035405d8bf3038a032406385d1072a0b720e2c1c5054a09b42fa8d1284db071415284210bea1c4a06ac31b02fe038c1368bf305e2035467e436589d611f4454869084db2fcc25c8bf30c12009c136866d146e18b43c487870df238245158a2d06ca3eda136cbf302fe02ec18d84e91682009c304862d0f121e1c37c8e09146e09b41b28ecf0cb109b6274848906ca09b459e4365921a28dc3a1874e84db13bc02182ac83b314347f6847f0c3a398c35f863904da14bc0ec83cc863734644948c9082ff038c18d836502fe18a425f859f0d010d9668c80e3063610341b244bf850a1cda1b2c31b01c60d9425f45f1881a038a1b2c2df06ca17c43c0462b834a135a18dc0e30c560c6c3fd86e90cb51fee642831b8c56009c071831b0ff605fe0bf87108ff721740d287fa8637009c071862b102620dc49485a306360dd241bc85d034a2d443f248138b421ff654b84b115291fee31486df0e6d1ba625c827a8cb7249c258892a8c57167c340862b0b422a6423c84eb0cee3f42315c93d14c914d618c8925028a3f4a25fc59f0b422a942588aa084f70e3c13d842902fe142c29a44b98cee26821b2c5ff06260d940dc826f0a0a03247a8440d9f1607047c942f188f622d20cdc02304de2bf4186862a81c7038c4c780e310ca038c01384bf033628cc566816f1fa60c5c19086bf15c5066e25c8ab901c7066c416819b0c521304178826112ea167c2d0898b12fa22a407141d38b3e26020cdc19b03a6168c40941d38336182401381d30c5a1e1c70486e9081a196c2d187fb0b4213ac467440d897e10323fdceb70726239461d85ad0b56348446f46e98972168c46b465b83362aa20e9c2130337196c0cd81c516a21d720cdc19b0cb60c4c2ff8609004e1ff40e9862d0f0e1e44704855d0b3e20dc23e88ab0cee172444541d38dd2066e32d819b061e1d720cdc02717e6182431687910aba066c0b78fd313060c5c2cf81330d7e2b620cdc65b033616840e986f50ff5196e013865b108620fc41286090c5a1e442ae87890e121be4314885d1cf206942cf89cd0bfa168442a84eb0dbe1e5c05d84d70a7220e2421c65b0c520ba40c2883f004e217c0ba8dc0906f167c42b465b8c12009c41b88430c5a1e2437c865b09d616844b289208cb712e443786090c5a1e442ae865b02de0e4c4c189328cb7182432d486f8c12196c49348438c12196c4864837897e1824013892b0cb709d432d48218b3e04ca3fec59f1ca11fee25f8bf48b9f18ec27385ce8f0b2f6c56a40d599ce13ac78c827b071e009406a84288ebf208406646d188fa13ac368475d81ca05ca3a1cc9d11a51c960b68534877317ac25083b91dcd1c8e33587228e07167c4c546f583821b7a374c59f10851ad62d0889e852f0a0414b46af8a8221ba31bc33d0e0515c62f38570872718741c9408988b202222d8c6430b61161605085848c1b13a453b438f8a86)) (q (ReplayFast.packedGroup 6 0x17fc3af81d9017218fc3b7826b058d06e6321882b03a1031e09a862504fe0b3c08885ff0eb61b043f086430c9e076c13b80c70ebe0c640dc40cd826a09fc167811103820b041938f19053a190c2a18545050a0854066428382ee044428d834c837301242bb40c7818e04d20bbc1b9050605dc0a782df081a0b4471342df82ee0c140dc817705be053a182c40d029d0b7e08881c10dea3c642d441d18c9e10dc012838106ee07420dcc111059e06e43358173907605ca0dcc2df022206e40f883050cd61b4434389ac860b06e40f882df022224dc18f41b9837205dc0a7429f899e07ea0dcc1b902221bd430e83271c4e17cc7118e848373044416f86f505861e3205cc7e101710446088830501723a4c0dc40c7818e0a7a187c20514d50c166da81b9822205dc46a81b90626158a170c6b106dd044617082cf02210c062d0888c85c30b840bb88d482ff058c17f417782ee1c741bc80ba82ef0c3c0bb840d02fd0a16063836303b60a7a0bfc177050a05fc37a86290a3626b20bfc1771c4e05fc0bb840d05a30704167875b009209fc30f8412850b05dc7138177038205fc167875b05a20a140248f1685a305dc0e0817f059e1d6c02482d1058219243148f49019a02bc19385bb1e5a327c591831e85a305dc713817f0c3e05dc0e082cf0eb60b04321827f0bfe012433f82d1050a0e82168c17f04fe05dc30f81c1059e1d6c024841285370bbc6c84177861e05da121c1b106dd05de14d88ef02fe05dc1688305048617fc320864f1021090e312827f0bfe090c74a875b0602190c0df89dd0cfe0742121c3190d620c6c121821519e20df602080cc860b189423d896106fa17fc182437d82a609fc2ff807b08a60e4418086b10486315a180c5ff1d2a1d6c321882b1c5d0b4614d817f02ee0b441b181db00f6028c3ad86c1018e190c14f429b91de05fc314834d09d60c04168829a869b0c7c39b847b0ccd0a6e3f2807b05350c16320864f0ebe3a52051c1b10bfe0ea41b180ef03ca07a40ad80a3024a20ac14f430190423aa214fc62504fe17fc16883a901de05a421b8655004a0df4256427793720e042f442438c1a152c4dc4215803202d407a887f0daa08460b4876e841f1814304898c82ef1c7416780ba826b05dc09a89670422090c0b941778e3a02e417081350176259c0bb851b11a905de05c82e10e3a02ec46a80b905c204d416f86f5135904d638e8135042202e4170829e826b05dc38e8211068a02e416f82e10bfe05fc18281b9062609bc1228cd913de04d42828aaa82ef1c7405c82e1042202ec4b982df04ee05dc58c8301040620d447c41778e3a02e417080bb095e09dc38e80b905c2084405d897305be0d341828835040602ec10a8177069e1c6c3848fb1041d0d3638e80b905c2084405d8a0a84ef1c7405c82e104ed0c0650b8891136e05dc3838e06842b20cc60a8882842308441a6875d069a06e4046830b04de0914020821504220a0431e80b905be0b842ff83190eae03342a583011d8a189c2dd838907990d36140830b060a339c1b7421181720b8418582df04220d340dc826f19b20854046824500820c7c185828109e618841de865517be12b21c4c5c708f616da1a6c967060b1c7405d80b905c2053a108c63d01720b7c2ff8305042206e413782150fbe02344f7804103f615d42b786ac84231c741858281042202ec05c82e11cb22d440a7430581720b7c185828109e618f417085ff060a06e41378215011a0d34122853913de01040fd8bdf097e0822182c0b905c21c7405d83050b3223521b7c21904210c1605c82df05c226b2121c1c10dbe0c4c5fd8ce5073601f41214215842a0a041824277817609da108c21102c2393a107c20f13650a8e72a86cc853711f47198fef02a502e633280b9081a15c205cc0b905360a760e083270bea0a8a14dc6650ae1038e0718d3d07be380a071c3eb07a234fa05cc0e30172193c324829d077201242e4836f090e0c9c67380cd053602bc1fb8389169a0c7a243c0b907720c4c32485c901c61c7418583450c9e1da442484f504c60fdc2e581ed1bea061443e8df1090e36f227ac71d01720c2c18985c906de193c3b48849030a0d1427a8d35021e36f22e4c6650172038c14e83b9009215c42d4cce700d20a6a18dc319063515c638e80b90626074a1dcc0b9053a0aac189871d0cca074a071c0b90c92038c38e831312ce074a1c4c2631fa10dbe3248e3085e3167c58442c783ca1712120cceb058e383c1ea8e0c817302e412086d706dd0b1e1f083cf1c2109061418240853f02ec4b94205840a2b5a120c2410d8a2aa214dc1e303f909060bf8ce0840b0e2454e41d38176053a05cc0b905021e0410240b9853e074c1978cd90172070477440b9817215c40bfc71d017502e60e9829f02fe070414f81d302fe06fc38e8345017202ec4b9824103e6273a0bfc47f02fe230c1784037806e08320e9c665053606fc0dc81d305021d620e9c1d3053606e438e8345038221246fa8b8d1f96168c65f41d3853606e40df81c1053e02e40e9831e81f305c40b78a488173076405c83b901f10a6e14f829b058e05fc17880650bea17ac10081fd03c616a46f1831e8b530ef44a285c1080115c644485a71039158e1378c828a1b22140ba8846853f0a7c7a5850c8a5f19cc133450d8cca1c7405d8cc50775) (q (ReplayFast.packedGroup 6 0x2340ff82b305a23f1a159c0070796040402a811308560acc11081cb12a226ba048c33b011a2ee2001c003063235e2023c0af011a3fc2001cddf00062ec408980071a6637546ec8367079604040488431165615546e380471c6e36ec0a3815f1b6d0c660208003015e034a001cdd90226375400383cb1bbe000c020803b008e35e46998dc70aaa2c9a001cdad009e001c0018493092e12646ee8dd707f20c640ae812c86330c6418f832d0791000e6d68dd90752040400383cb009e0fe46eb845d0e62390c7d78db7022637543ab811d1b7629ec06e82a900060e2421584310a6e35e21c4c00707961174398840b0e5a0ed40898dd506ce04041c6817d098a058c1c443a99b5a044c6ea800707960404699802f06521a4c7788faf1b6e206c3ab43299a66040402e4113809e001c1e5810107f60fd46998dd7022636b424c8fab1bb20ae4176c3531af1013e6ed804f0a4a36ec1948436809f0ca46ee815d000e0bb402740139db23bc41d7801301b9013e6ed8dbb065237740278dd50092001c1e58d33083a35e475c83a8883b028408085b7081f10ac21f8dd908aa1aaa194cddb0a3e13bc0278dd50092001c08083291b7638dc6d68497083a103c69983f7023a12ac436440f87960404207441d82023bc41af844c881f02743498af48653001c194842702da25c21d4c75707510ca60278dd5022702bc27a404f9bb6001c1e581010226377428f8459083a36ec0278dad176234cc044c3e50d3a105407484fe809f028422c851f0202125c2078089009e36dc1af86bb082a1322027c10101d211bc0b0873f009e374c77e832901c1103e050840f0e821326074846e883b11340898ddd1bb605646d6849708b2147c080835f00661aec6eb841d0a0213242668e551bb1044e089840782ba36ea089c385000e044c6d68bb1080d044e0038113086b34cc176c067084d044e06b816d00aa04b4213403385da00ca074c42b086a13ca003c0071baa044c69983e90d4a001c28d89ad0e6e31c41558e611a2a339c2fa85e701d22372089c51b135a1cdc00381130ab61abc730455b8d4a001c2accdd50a5f0f9c6ef451b91ee02ca281c5210faa0012059cb010f19001e27a80b31bae040405780b11cba36b46db842b0a06124c7d786bb1c8610540038d331c8e36ec2c28ddb088a144e0a38d78800f1a6408083dd000e00a46ed84451af1140e0578dad0166375c24c810b14bd02ce0248c6f18e21a1427a80b31c4615042df8ec50c2a1cda27ac08d1a1d13ce2db8d7889af149428f84371b75133e0898262897f0f7415cc2b9005112be24c84951b5a10360b38ddc82170f6c6ef4101821636b407d808d02021032085c10b094305646dd448d87c6377a243cdbb02930524226448582ae36ea226c1571b6d10de0ae8ddc881b033c6cb410b881a10dc0858d96886f043c69980fb007638d2213c08d019d104e0a28db6881b04146d640d3811a034a200c58d066e163a1e6c4551bb10ee628f8ddc8753051c6db439b87da377a1c8c3f31bbd0e262908ddc86f32f1c5e2865086ef0234496436f81261e62144c6190bf618ec4d289510a820e7414485f90866064452c43658af20d942e089c282ab030c4b2817102a90d8e4e6817d1f890d362508420817b17cc2fa80bc86970b5c0be429b811a2fba121c24305350cde049817c866b1e6c0118da28637328c05d42b58c1e0ad47638e8886270b943ed40c98aba15642ad80c8859f18b44138605151909b6092826d059d098613089908617341c5724305955e097a177ca8b152616b454742d19cc2150c211408785a2021c57c42df83520b7a170c6bd07810b7e046890085a3021c26b427b803209ea167ca2110a6160c48f42c78b8219a2062c2d506720312160c01f0032072a153c0931c2909ae6f98025086e2f8c145826a8543186429740c5866e031214ecce71e3222fa14bc623134a077c353404b9cc20c9c025843685130e541ce8df2850b3c1422741559cd20552121c00105de08a46cc40c584e6090c0628e3885072764213428183aa3a1c228419b8336009213fc1df196109de144867c84d7123454f424381020564428420f92222b320bec0bb004e02342cf8ce3125e090c0be8ae3066a083c3c486f9131e39e47d189b4848705f4571820f04861e22107c62d1c26083a121cce3125e1be4384898f1cf221744da89e9034a3e8c1218fa682fb167c046892f1966209c3c486f9131e39e418889b502fa38aa12ac69500b9090e18b8f82845b1e243c886f90e1215740644215983205cc5ea41db983205cc5be41d985ae08b20dcc2af0371074632785b08383023478741bf81421caa074c54101d106e612a89fc805b0fac01641b1866a0ecc1384177890a3d620b9c9291a31046e0ef811a826b3b1415341118bfa0c9c2f68650819b144c4a940c79386100435240b98e6610ca051c66b08990236046830b0502028c1bc82430d81028e05c8134811b028c04680b90fda04d205cce130119028e04682cf026a1c741a5866b0b72140a046c08d1d2602346da8134811b0234051837906161b040d8828106dd023608881350cd605cc051830b050202341b782e100460a5a046c2810616090c04640a3822217fc0bb813506f20b3c13f8283019a031c0d881bf03720a8405c8ead014502e609a827f059e0a840df86250e3a) (ReplayFast.packedGroup 6 0x375401c83f91bbe19941f3802714d500e60038dbb02b200e2023c42b085e1b9c6bc40399b5a375c24c80031b2e002c6ec81011dfe1aec39a810b08b9001e0278d79008e3754003842b0dcd001e01c80070066376c29184ef02da0154298839b0fc5015601980391bb6148c050800b1bb2117c038808f009e35e40238dd5008a001c01984ef18de31c402a8dad00ae01f402f8de1049a094c6e88b9f1b9d01f601c8ddb1bae0f540058dd906d23c8c01c8ddb095e18d202fc3711c460f04310856d02ca127c02f85f9117a03cc2658aaf032a0a4202bc0390066376c29180a10016376439f8e3a80ab000c6cb80390066376c29180a10016376422f84730e7e3bf45374047807200cc6ed85230016376422f80031b2e0d9c216848d006a028439c4007806600e46ed85230142002c6ec845f0006365c1e580071baa00d41b3842d0e71001e0038dd70072013c6bc80331bb6148c15986e6800f0f2c01c804f1af200cc6ed85230142002c6ec8369008e375424a86351e461cfc0034047801637641b480330072376c29180a108be10b4237873f095e3c8c31a4039808e002c6ec80571baa00cc22f80710006365c01c8d33028a36dc02a800b1bb201c402b8dd50066117c02380391a660d9c08083cb07f2118c6eb405582be0152023c03309de002c6ec807d0926011c699808b095e375c1e083c706f60154196815f1b6e08342668e971589022e1fc8096808f00cc023808a812f12546eb408b8006365c53780131b5901f603e8dad012e37442e08de104b2022a04bc24b011705946e9407d8116002c6ec80571baa0d9c0018d97006a01c408080a71e9e005c0238d33009e35e403e8dd1048e373c0fc82351e5501f60c381f31b8e062c6e782310431011e7218699008d015e0018d9702960bb202ac0031b2e05b409489ef00a900ce0198ddc80ab052c6bc4007800e1b9a01cc04d07d2026475880048017015c6bc800b0072025c6ee80551b6e000c6cb810100fa10f421f8ddb1baa0f8428f80b10986125c05240b18006365c3a28ef114de02960a284a11b59002e04b8ddd00ae35e4204800b1bb610f410a40978006365c02a8db7028a101a048c07d1af1015602a80571af210240488ddb0016147c22c80031b2e14dc215843f1baa0f8404b846f0e7e3bf4537815f1b59025e0488ddb01421212005cd33013a002a048c0571af2102421e80911bba14dc699800b01321212048c4d91d81015e02b804f1b75015e00181491b2d002e6ec80031b2e34cc015810100ae002c6ed40138006365c0ac815f0025015e0018d971a6600ac0808057012e12041e5809100b1025e0018d97087a35e40a5848680af11f40018d971a6600ac080805701231a4c76c8fab1baa27d44738dd680ab058c6ee404f8006052c6cb404780060adc6cb403b9bbe00fc28e8ddb074a0e842a6842b08da1cfc2da80270b2100ce0018d9702ba058c009c4131b75000e00180131b5a00cc0ac81670a6100ce0198dd7002636b40578c6f18e2011c18c83c11c92127c5d8803a808f11fc001403b941a07f2009c0331bae004c6ea8003020200ec01080b11b6e011c02a8d33005e013c6ed83290d263bc47d7835f0472377423c85290b6e144c6dd404f80aa34cc01d80b11b6e00cc6eb80131baa04046378c71009e0f9422d86931bc23bc436984931f5d015601d842700aa019c0198dd70006004c058802101220f046bc8181054616da02ac003007602d401080d70066375c1fc81c91c923e62023c0130ab100ee0098dd50a5e035c0238db7012e015401d8d3280ab36ec02a812d028e0df46bc4097886e011c6db810106be390c34c80971a660474213409780263754001810118e20f940148ddb1af214b475685b705623fc2023c15702c6377424b80131baa000c28e81011b7600ec699802f000a140c34986991de20edc070817b05520d1c05d403b8076034a002c02f000900ce04b8d790066011c6d64033842a000c0098dd5079e0eac0808499014a297c23c8ddb07fe00cc2138db7023a058c29840a581ae0eac1c48002812f08540098dd5079e0eac00180971bb611e41c680131baa0f3c0808bb11a6600a43498ed913ea103204bc0131baa0f3c001851d08ae03a404b804f08de34cc39f8bb11e463dcc6d64013820202946eb80131bb60d4c6bc82d11bb20cec69984af097d0cee19d80a51bae004c6ed800307f6133c1c6cdad0932297c1c4c50f09550cee052810b1bad0b460098fab1bb5004e0528dd70202115c1ea833b0e7e1cec7b182d11bb20e246bc80291a662ec46d6849900250e2621f85b6867702946eb831907aa115c23480030a3a0cec699809d08de10ac2028f34867702946eb8319084e04746dd85850856019c79a4319811a284a168c3d51e4612bc22e40a589ea0dc402480030a3a02946bc8ead0b6e0d4c6ed82b3074a04e41e142b382020f2c1fb8d33013a103a052c0af1b5a02c46db8371020202441e583f71a6600a434981471de236ec1af8436812302bc6d680b11b6e0294080823901ba390c34c81471b76391c6998391005102262a085be809f000c28e81010111001e215843f079a11ba001c003009e001c21e85b6800f001c04884348227019c18f4091800e0f2c6bc810100521a4c77880550006044c048801f0032008405780b11b5a36dc7d784930676))))) (q (q (q (ReplayFast.packedGroup 6 0xaac78c808b17f602f40f881e51ca63d6c228815f0c9e396a05ec1d71d4502e67308a64816b3a4c05980b5134a0aac0d280bd0172233205ec027059e1e2437c8f8f13a2168c45640b5816a069474980b3007629b406980b9004e257c2d189d081733a4c35440b599ce3a4c059821d00760a4c5a88f79062a0dd453680b504b602e42228443022216f405e82d701a6036c112809305dd034e65b88cc817b3a4c4d640b996a2221a05aca190d6603ac305831d045a285405382ee8167339c10f886281632994230809d014202ec4bd40a78126209a052c5931f6d028e2528c3a805b1d2401685ca814319e44d0409d837a149a04bcb5f1a160f4c67f4091804e2b7202fc05f114d023e21581da811700d4214407d8cde282202bc33102f9013e2e0847f0a6e01a4418801b0fbd011e23f851107261bcc3cb403b858605ca01cc1a3064d00de18a872e806b00dc274864903ba023401a80370c92011c14e86710cf2107c01d80430036271c01c8cee808f007c39e404186460bf201dc0370c92010c20f89c702d233e201cc28703a500de03e804f006e00d431d84e9008200ec00e89c71cb2011c5a2805700720cf466e404f806a00ec01b863b09d2010400e804e80fb00dc01a863b09d2010401d801d0086013e0a9847b19aa3b54228403b89d200ec63e829c807700d401b81b304320e3c01b81c3155e0a740a0804e806f00d427480370bfa0c9c78c85f50bce151410c80b90282013c63e4037806e13a401d807d027e32a409e407d89d205a409f82da80bf0b7c4d5403b806e18ec2748041083e010c26c80570076006c0b4830480af010c2f5804f82d2097a01dc4e9006e18ec020804309b2011c5a2841f006a00ec0ae850b02d2059c28a863704be0c1405d85f5051e013c02b805f0732343c01f8c1f078207ac318826c80bf145402b80bb02ce13a42298f2b1d5a25742fa8c1f078207ac1b28631024a03fc429405788f60f042e08fc0809f02ec343804f1d02053a027ce6f0411011e32685e31c9d00ee1c0863b09d20104021837f006a2d142fc8287007339bc0e9403789d200e401d8036808317fc507403b8c760bec26c86510bfe010a01bc039083e13a401b85170a1600d401c84e9083e00dc1bf8219033e006c0cc863b00763cb40b48bdf02ce28a43268fbf034202ec30a814e807700e4274841f006e11ec01d40378c7600dc02185e1141d00ee28a80b30e6d00e6274863b0072194417c82f705f61bac24780411722114423d803b074901062748035007218ec32882fb05ee0be403d803b8036003a01cc4e90bc204f201ac4e9061a077401a830d09d218ec01d80390ca100ee18685e317bd00e61378039083e2bf41868245057a01e45f54039806a0c341478bde806b00d4274830d03b900d6046804280670104626401d804600740e5402d84b616ac50a402b805a00cc01c8035005a0b9c6ba88db0056099a01ac347006a0234495885f030a033c0618596807319c40164035807200d4516802d00763a4c4c4403b80760234495802d08d606942a98527159100ee0168d75094a236a016cacf005a00ec0be8ac8807700ec5678027011a24ac016898910ba06947bc80ba80772b3c01689890c1235d446d808d1256011c56485fd0076278c027802710ba2d8431681a50f121c2429a8a2d1c9a13a455f813700ab13ec382404f808e05cc5644047959e00b40be403b805a2b3c6ba88db036202ea016c02d00732b446ba88db0cda2fd2016c02d13c635d446d8acd159e024c30188270f1e1e1c5fa85a108ca382454b8039159614fc2d68cd1054e15ac2778317075627e401d84db053900ee6ba88db15661dd43858141038e298a01cc5fd0126209c1438d7511b60c3431e862316a226942a08793036a1e5402584911566095c55f402d805a00d45168acd159e024c01d8ad11846165401c403b8cc600d45168acf0b5600e45688acd17ea168454b80a314c612d42848ab280730c7415340358cf235d446d89a117e900ce3c18a2c805b0234495402b8bce304c5fa401386422852005c03315e20712003c163017a0092001c00b1bb200e400380131baa0fd46ed8047020200cc69980070796000c6cb802b0072004c6ea83f51bb6027402c869d082a002c2388dd88027001c1e580031b2e00cc699802b020209540018d97020200cc699800b1bb20d9c003802b0796377c0168dc7076a0e2c2158431192a35e2003c0331a66004c6ea83e9000e0404001884b00662db2003c0071b7600ec01a84368077004c2ac40358006365c0198d330056040402e800b1bb200d40098dd506ce001c6dd86930abe105c226403580720f0400e80131baa002c6ec842b08620242009c03906e208e40198d331bbe00d46ed80131b5a0d4c6bc83f30006365c05380331a66040401486931de2037201acddf0006365c0198d33005600e40058dd90202115404e83f100b21a7420a80351b5a1b641dc8474806b04040198d331bbe0fc40018d970056027402c86931de23bfa019c04f1bb6377c1f68039006a0fdc1b8800b1bb2013c6ed8455007600cc01c803507ee013c6ed851f14c500d60278ddb001637640018d970202375401a836707c210b41c587290816377c01384d7098d013e01c83f9000e36ec6378c71009e1c54712803f04c6045c34286af19ce12240ae8f88809f) (ReplayFast.packedGroup 6 0x1b60198041068e02ec04080830fe601b4038806f011614ec2e685d30baa00b43c486f90e121d343f885fd16a201d40d28039071e134c67a82f5052a025401a81b70f69025604687be811700cc02083470176020404187f300e201bc2ce85ab0fe200cc02083470635020e019804100e201bc3028af7005a20243c4803b0bb21bfc4024081806601041a3807f8176015e28480dc808300cc0208057004e01fc0408c370f9101fe01980410fb205f42cf80a71016242c03f408180660104053809300ae1f64404890b0101015e01980270fb23a7c33c89a1011601ac0378057010639646bd40578fb2339c33c89a100ae01c4037838f085208646f5408b806601c4035802702e60aac21c8ee31b05020631686050fe501fe63a87f280af00cc0208057014e02043fc40578fb2015c33c807100d601bc4d08e9f19ce022c10c8d7b00fe37aa045c0270065015e019817d0082015a040c0330fb2033406e40578f921824013862d006501063ec87890082023438487f100ae1f445eb87ba80af015c01940778b421fa2020c0410cf2268403b404389aa010a03bc1730cf217f44e0803300ee0204013807100d6360c22489f2810300cc013807100de37aa03bcc29011501063e8808d0f121c245eb85d900da01ac037815105e605b418b82710f52168c4978bd70fad00ce06c8077010200cc04687a88067020403b87f7008201ac14980f90f5e05d404a87a3030a030c0aa87ab05b201b40358d711b6200cc6c4409580ee020407c87af0dfe137c38f81750fee0b9c04a87ab130619d43d840f9810201dc3fb80f9107a1e8a07cc08100ee1fdc036806b02de030c0a686c71cce259474987aa81031fdc58080810b461e9a040c081011a1fdc0b780f900561bfc74984df0f661c7c4c18aeb0f8103e60b780810fee01b403580c3029a1b1c26f8e670e3e259414c80f90456346a07cce930f8d02063fb80f90b4e20f404040f981f21fdc036806b02de030c2d3814d0d8e399c4b28e9300761f2207cc08d0fee20f44128b590f7a013c25b87b8812b3a4c3fb407781f21fe407f802b00da01c403581010ee61dc427284e10fea00ec03b84d109de167c0a885a10e4a1fa203bc09500ed04063fb87f500e201bc57b8b550fe503fe3fc80950fee01b403880d90dfe1b0c73987471002167c04e87fe812b02543fc80f995d61fda06cc0410fb1025611087f7008201b403780d9012a1f5c3ee831d0eee1c3c26f86ff100600ec27385cf0ed2201c49786b91602002204ac0d90fee0104036806f01f203fc33881010f9a1edc1798fb105a60252080c06d00de1ddc3da85a1057e1f3a07fc0f901b22f5c07f859f0fa503fe3fb80d901f22f5c02087cd00e201bc01d802b0dfe1b2426f85a109ba1c7c3e78af7185a1fcc14487c281f31fdc038806f0e1a137457b82070fe5036606c87f50fee16842cf809d0fd1036618687f700ea13a43bd40958f8a0c743e1408180761e9203acbe300e901de2cf87fe80831e0c3fb403180620c241998e38807b085c0654031808209cc03b87db065619e407d85cb04c6269401881f91cf600f423f81cb003e06bc111403180ee03ec0184077808209cc07d820103fe03643b585750ade01dc71c80810c9a05640868ec50f5901de0b2815b0599010613986790b8a01042a383390b75010613980fb012a0d1c139832b0fb6086c07c8e411f6a01dc07d8041139e1b8c18f404183d209cc33c85cb07f216ec02040f981f620c407d8273012b00c40fc407795ba009c6f68d7f1bce25dc1238095116623cc37886ef04163d9c350816b000607a46e6808f00ed03ce02381851b8203ac0be832480fb0ecc03e40eb81f2143201bc66b011a18e427680368063031401840e986c6038e5d98bb50ca100c601881ef1c7200c40f787ca806303a40f183110612085c07181ed03de02340f48783068e006c0c3819100d23cac32483630002090c6ca8d9d1b36369c01880950de216cc0d685550b960fec6d040e981c60c44184821703da02340f48b5106223cac3c18363048602945c689cf0d49038e0f681ef01c619e40e8836081c707440f7848281c313c403d40df9fe626ba06ec0db01ba037c2d282c31535037e2cf80dd81b603743418ad481bb00ec06dc20f01b61a0431487370b421ff41cb895108f61df41fe85430791036e2cf820e809f273c23f832f16aa07dc4754047811a0ba2016c0930c5900264258009008e19cc5ac8815040e20641e38587075a34346fd877b1d260b940168aeb103d00b6407880d102a1844190802d08fa0672023c4eb03390026339854d0526212c18980db073e3a4c13786ed16b2172c004864f040e0f1c15289ef09f201a2004cb590a9a0e7c42584410bf614e402380df068a3814027800901c60f1c2b982e081b709bc49b408b8116108a002c3e90009034e2a481e0817b0b5c13b40b9891612c205ac8b715ad02961e583ba811302c453280b51d2602e405e8089027206f4186826f048a11144434089817a0e741ca8755050e18f42fe803b006a022c14e8a6d014a034c044829681a7034c07389ac814b029c3c38e0901261d946ff8a6314d2029453040d38bfa024c16787871c1203ac01d860514da034c2d68a6881a7007c32b84ef057638f413540b994ca02e405ec92906e902e653280b1016a0a1c05c85410a86)) (q (ReplayFast.packedGroup 6 0x1ac04c808f01e902ae00b864b0bfa34141f183f119e602ac5a7408f808e005c076808f07ce33ca07ac0991a1603b6023805f19960f0204cc047002e02641ef83d3011e33fa04cc09901c72d7c068c1f719ad02ae1cf827b0bee00fc1424099808e0f6c00b408f808e17dc10c406b80e6011c00b805f0c9617f42ef85db0bf601ac1cf827b0502023c04c83df0bee02ac0f6803f0afe3c14013844f15ba170463d40ab9676089c599406b80e6011c00b805f0c9601ac0558281079e023a055c0470bfa17ec1878027013331941138ca0811f31641138c9680d731541138c92808f17f42fd85ff01da011c05581f7011e0264067806b1742043c59240998c96193432285ff18862d7c08480d0811f07dc1e5805f01c6310c5af80f5013231e428e869d082a023c10a847908ee3472071c5fb0072024c13986888157011c2fd80ed19ae03dc0718039012602aa071cb431856192c32686450bfe042406780e281ef335c02f85df0bb607b400180f71992159c2bf85fb10ce2b7207bc64b0c8a17ec1fc8348808f03b402385db0bc6056c0ac82c50155011e07681eb0bf60d5402385db0bc605640ad82ca81eb17ec18f40ed84e603b405d80271fc503b62fd85fd04de053a074c3e3198d02ae32585fd0c9a19142fd85ff019e03a202fc2730bfa17ec02f826f03a5017e07b805f0bb6178c2f081df0a0e3efa044c5670121017e05580890c9617f432686450bf617fc0fb80f500be05f407e80ed176203a207eccd701fa03fc0338fcc81ff17f42fd8bfe81fb176c2f08f9880bf022405581f701ea07cc2fd8add04de192c2fe85fb189e000c66b80510aca336c2e08ccf00be073c07e8bdd055e330c0b4815b19a630ac5c380ff0a46161c58740fd89262ec403840f58bb6178c58f40ab84e602ac04485fb01ea00e407e81a503fa1a2407b80890bc6176c13980ab0bf603d401c80fd034a07f434482cb0bc2141a07ec26f0bb6178c07e868903e22ccc07b8bd10596040c0ad8c1c81fb124c2fe85ff03fa0b043d6807081eb0224055827301ea17ec137864b0bfa193432285ff01fa024c02381fd05821eb407440fd98ca07c466b40f5811202ac13984930c96193432285ff034a07f4344809300c203460678378815709cc055826f0bf617f40e940c180921a12058cb37169e15a45b140ab8112178c692408983da07ac04480ab03c502262498089003e006c2ff80d100e102ae2f185e1117a03dc10840899f9e3bd200bc017040e022200bc0c114ca005c2cf8a88802f15f400b83130111005e044809d14ca0a6c05580b10afa022404e86ed14ca16ac2cf89790fce005c50f40b181622a440608fe881573a4c0444017864209d4305853d10f611ac3ce879f0f4206ac0d385530df21dfc2ee85e50aba15ac73c80ab0ec60d3c1b580fd0936005a060c09d011102c657580898252244c53280b10552023406080f50b46022444940f5811224ba058c11d14ca009c07a80bb0e3a02c446385a3125e04d67be885c8253244c0258a64823b1a340258754823701fc5758ad6822f00dc01d8613188e01dc30f80ba81eb01dc05d40378c3a0374309861d006e2b5c2cf894081bf007406f40378c36187c30e86130e6e0c7c2c485e7064e39843be80f5182606cc24e82191f562274411803681eb186c30e85e71cc21a5c73b40b78b4a1ff454e409d813a19c43bc81f11c61027633885c5040e2bac2dd404b81660116025830d17be0112025c5f51825011608b809d0bfa3394143863d0096150c2f9830d17f609bc0de8245008a066c07a89a8813b045c67280a1027202745fd886304de304c0de8a3b0be6179c2a181c1061a09141e18045095a059405b411781ca00ec04e8736821b19ac60985f50bce0434088c34105fd04361868bde80c719ac031410b805a12e2080c61f06860efc17f40f189762b1206dc8bb01e2036c76980e5182103c66078a2f1466027410940db8076304206ac16304bd03063358e9100761424060873681a718dc63640c180ea232401d861f0e4e1274078834301aa3c8428b86df006d018e181830680af12ec015402d805a015c0498827018100b602b802d0076024c4138ad8805b036c2848093005a181430088270c522e2c6838adf01de046c1de825101a6305c33085e10bde057420c8063045e256c201847b074d03662fe81348067036436d40178066005a07fc033037d03e60198ba681b300cc1ac40cd806616ba053c0331e1902562d1899e8117022c0b8816f1479022e420817510ed020e3298aeb158d0206563807f01022bac551408181022bac53c40818102020c2f386130efa2352041c0811d1e3332040c1c7027602ca03fc07f00ef1b8c06e4075867e187c31b80d480e301845d9406f8c8a19341ae868880db1584200406b9f8a024c1b14041911a00ec25e4039911a12f416e803b0602216444789ac806700cc2cf87f4806700cc0208347017600e4040880b014e1e242ec880700761bfc4014039810200cc0208347017600e43b6878b014e1fe201cc03300820d1c05d808101061fcc0368077006601041a380bb0c46009c038806b00de17f45a880750c7a0a1c01c82831bd6360c11a8e5880eb00cc013807100de3b6c63f8dea807318ec2a08039134a2d442fe803300820d1c05d8623004e01c403782870cfe10cc21181931bd5) (ReplayFast.packedGroup 6 0x1bc4319815d165d00be0088b5f000a007432285c502d2016401785fd0bb6178c32685fb02ba032c597835d1c2e36a4790809300be2932017c047003a0fd44ab4011800a011c1e5801d00b202441fa81690022337c6578be50136041c57a869b0d1605743198c3280230164023801d007a2f64083800502d232ac01783cb00ba1a4c7788ee500b631ac36e801100a5016e00e805917b219142e2800502ba058c0658c271802385c15482c8807b00bc002804702d20f2c04d805b0d361a2c3498ef101360164048806d007a092c039810717c100f601e826480e7007432285c500b20014125824717c2323c70b816305520d5c604403d803a19142e28221000a178c3268bdf007901b6345800500da31cc319815d184101b62f185db05961a2c04d802f008e0f2c12481e704d20d1c03680fb020e1a245ee406d813601b45f88b4919d901b6345809b0822011c1e5800500da01cc3198b4902ba2f32039c221008e11ec00e85fd0bfe07ec16080df092601845dc8bb680b3059c0024047808e1d9c00b807307ba0fbc02c847d1a09011e00b807307e6011c0484073802e01cc0848b4a80e702442fe839f08fa1d9a02cc0170bfa0e7c5bb4005800a005c03980910bfa016423e839f01fd01660028766809b007427e4005800a024423d85e10bfa176c251847f005317ec0584005879601cc048801d07ea00a4002804d17ca33ec6578497013602140b080ad1819013618b85db0bc2129c00e86450b8a16ac23f85fb009a348c5f88497157601fc70a8904809b17842ed84a708fe17f42fd808e800b176c2f08029094e02441fa847f000a17f42fd8097009a2f8424b894301560b5c0be8aba809b176c2f08029094e007432280910b8a0fd40028073009a2f94657809b020e02ac5a482d7066a31da026c09100e60fd401480970c8a176c17f85e1094e11fc1e5804d003a00bc0438bf1197a125c083809b0496016455e802b0d2613dc066408781220fd401480970bb61784253847f003a17f42fd808717b2125c4a183371575021e039802f01220fd401480970c8a176c17f85e1094e11ec23f83cb0c9617f42ff809b04961b841ad80f90d36088422f841100da037c1b68c5d055a155404340978bb61784253847f0bfa17ec67d8d23011f15444a14029803a02441fa807302ca00a465c8cfb1a4633a4370869b0d1618cc0ac8c3e8053024423f8645012e176c17f802902b230ba014c09108fe025c014808f02b2310a047c073003a024423f83cb000a023c0ac8c26811f00bc06b809b04961b8407c869b08be104403680990232023c61c806109260db204cc5fd0bf60c2c7e584f7159d00a61fa8159186500160398091003a00a465380991856029423f847b016e0fd466380050d3605943458633198502de2fe85db0bf6178425180b1816e250a052c017013201cc32585fd0c8a17ec29983e907ba26b46638cc9018204ba04cc1590053176c2f084a719a62f7403980910bf6026408380ab0e6e04b409583cb08f616dc5bf80290d263bc41af8157180902662fe847f08fa0e7c00b83e9198d01ce048864b0bb619142fd85e116b6026459484a7092e02ac0308b25014a1cdc0398532814b018459280ab0bfa17ec23f89431686047c597852106962bca04cc0910132007459f864d0bf617fc055849300c22c940578d8d0f5a2c841228b3304522e34052847f002d02ae2fd831f08fe1e5a04ccb4316b6192c3228119165e14cc04bc5210055024600e8956811f023c08f81151799023e5d08119173501ce08f8b4280d717f42fd8ad680bf2ccc2aa8b4a8093047c06740478c961934322801701fe3a1c0238493009201841bc40478bfa0fd4342401d80be011c00b806b003a01cc0488e87012e2d2c2e0808e812f024407b81f7199e011c02f809103ee3a1c03980e9002d0246039801d00d6011c13785c101222d3c68281f301da02aa048c01d008e01cc2e0806b002e0f5c07a8b5680e701ac071401d80d600740f681eb16850076039804700be0f1c039801d008e005c2fe85fb012231ec1378add0b1623b2048c0d1012201ac0138b5e812301cc035804700be17ec56e83c7016101ce2ef85db0af6234402f804700d6192c2fe85fb03da07945b18b5f1666009c0398281073e0c3c5a54073804e01ac02f804703aa2d4c2fe85fb1fb227545a58b3b0aaa166c58d406b80d6011c325805f01220a047ec81d5089601cc1378102812317f413788ee80d7011c00b806b07ba342a035c04707e6005a00ec047002e017c2fe85df0bb617fc110806b003a07cc66a81e5183e0f1404b406b8442017c0358099012203f438a81031696011c00b810987ce2d7a081c04700be03f438a801701ff0fcc1f48cfe81fb0244023801701fa3b8c04bc09701fe2e4c5a740ff87a20f7c5a540fd972a2e241ef8b20812307b40fb80f70bb6177c2bf85fb19ae170463d809081ef07b4023805f0bbe176c60383c6813303dc04c80f583ee333a04cc0f700d60264023801701ea2d5c68283df1a3903de03580990442011c00b80ed120603d60238fd9008e108400b40ed808e017c3258fb501da07547ec844a81db07dc66481f7008e005c1eb8cd68133011c00b805f0c9617f45c78099170a0e7c140844f17120dcc1ec83a5007e2c8204cc047002e0f8c5ca408f87d60f8c5ab406b8442))) (q (q (ReplayFast.packedGroup 6 0x8b44f24007813e0172000c59f17b632cc0038017000218f4186804d00ad00062cf800109d218ec14d817d005a1e44659807f15c627a4064804901b5000614d817d005a1e2437c8787003a00647c780010a9e017a000c17d005a1e2437c829b0032097405f80010a9a01fc061801f10d22af416b80ef004e049200fc17d005a1e24384829b0032007409b8f61062e1be412e80c319661e442a680c901b63e8c414400182fa00b43c486f90536000405f825d0033167c4f44001800e009400c806902fa0094010854d00320a2c00f82d701ce09fc2a5800101b90096012838502fa024c01687890536155c0d2859f003a1c243c88cb313d201fc57180c9026e015406d402582fa00b43c4829b0df200940d2859f1f1e27a2012c025028632cc0be82a9012600b43c486f90536001c00b89ef05ae00cc02380dd017a087a023ccb300f2038406e4033846207b40018dcd1bee369c6dc8de700a2063c0d583870152093c019402599660a6c1498c2502fa00b43c4801d0e12024c03f80db10ea08fc101859f008e308c4f4400782fa00b43c4829b000e02fc2c081a500c20094659400780c205f46598007034a009613788fe800f32cc035807900c20a6c0be802d0f121be42cf8f8f13d218f414380dd0c4a03bc02c800708360092035c06b1966191c41d406b88f632cc5fc817d012600b43c4829b08f6114c1c28557034a30f4659406199663364720829b0526033c0be8093030a167c52988451b1d017e303817680bb09340534013868e0aa456c801304b60702020c1d9004f009c0ad80ef05ae0bac0ae8752804f00fc033805d00820b8c1e5849301f6017c1de8d2912d627c40138fab1bf635fc6ff82b91a75017e2c4803e808305f4020405d82fa0d1c008898a80930c4433c804880030004135405b800236ca02cc0010171014e0008722809b0004282404980021942003c001003e34440038e3c808f24cc62589ec808b00fc01d803c808300444b6403f817600e40be86e5002d00e600b805703060852017c27506421bea00ec01d008e00e441e801d008a00e4020802f013a21e2017c5a7008a0234412801d0072010440b8cd90011007610a807f005e007401f802d158e08b4024803909d62b0400085a711b214e44f0402f807200ec017401d80720234029808d003a243c03f8ac7007205f401687870f22169c2d28e090aba225c491867708fa13ac01489071d96326459a4045808a013401c4053807624e2022c0450b4e005c01c8cd911b1011602284c11589013601d8ac0809300ec01c404580722d6425b8ab08073023401c8049009a00ac0418ac7008a23f44b781971269013601c8e930072020c026803900a6266c41784b3032e2652029c04d003a022c56380490072251c508819710d501365808038809300e400e804916022102024c01d007228f42598197147101167498039807200fe00e80da807300ac01c803f0092011456185a311b101264ff85a3016622c201fcac10b3e2b0a01cc08d007e24ec0ba8027046e00e201fc03f034a3e3c37c871b110603c4040403f807e011e5518b090b46012c474403f807e2d44013807f021608b4563403f805e00b411680398976020200ec0c5003900a6000884e803b00743c18029003a00be0be8ac080532c0c3c182f0803b00743c180a11999007603b801d0142009c09a8095114500760468783127605f449c80a10a56225a008c2a90175001613a83210c1209f429082b480030134002801103ea000401485fb0bfe00bc7e240018bf600a40178039000200742fe803f008e01240298ba50aaa273c05a40538bfe033a024c0050022192c32686450bfe0de40248bb1188604145f84047800a00442ff8bbb00922ec4619810517c900fe002801d0c8a3e92017c02f0003011c0088053003a193400082e305ae08f4101803f005216ac32585e30c8a17ec2ff89311322036c13a87670a6613bc37e8bdf15ca19744f5405383ea0012000c0051e5600140088047024200fc01480530002016460e814b16e90166014806b00a617ec2ff81a91261000600e8ba5175e08a400040538bf6238a023c0290022001400e85fb0bfe07d44f78fc500a607bc14f8046807f00a400880050bf617fc09181f51c8e01a44f7803f1f8a011e00e864d048a192c2fe86450bf60de45d28baf177600042aa822911e100a60238011000a00a4091864b0c9a191402d805f00ba280400b805906f1017e00880050052048c2fd8fcf063d017623f84e280b7001432585fd0bb6178404983370d12394437281330cf63b2400b404782ba00a603f85ab0bfe00a4277804700ba24245e0802f00b5017602d80290022001400e809302d2019c037405b808e005c02cc4b500c1011e008864b0c9a1914029802706f100a601480050bb61784023809107f2128c00285fb0225014e00285ff0242033a023c029007b015c00b40298c9619142994011802200a40028067000a00742ed85fb0bfe178418f849300e20ec405784a907f2255a017c067000900a666b801700520f6c6644029802e00a41f38cc6805300142fe8fd6802317f42fd809108fe11f400b8cd7073e331c0138204800b024400280110bb617847ca804708f611fc2fe8028802300740088b3f000a011c2ed85e30bf6273c02c816916522d1c0178b3705960abc13080fb0372) (ReplayFast.packedGroup 5 0x249c009c985128e20f442d40118022004c0008abc802332cc0018011002b004c74989848027065c0014011801a000c06d817513061c6470480a2801f3a4c001400d8f06000a005c4b30055000e00180190021000e00f804b0b8600ec0018cba800f12dc00b400582362b62001c5a3000900060008027004200dc005866b000617d42e5800d03ee07cc3188327000d00360058e13001a1fac475400380060864009834101a9000e673800b0cd6172c03a80210016384c31c82730026146402d800f003607b40fb86310006019c00b83a30481000e00a80f3030a000c0448dbe8037031c20283a2801f004c00d800b00f600d40c68341001d004e3358110801f008c00d816319f100361a68016801719ac005861f01a5002e0058e130cd6045c0f1828d068205fc006400b811a00841a0800b00a6009418687eb1c2619ac08b830705fe170428b8bdf09da0a34343844708861f7c1e381bb0705002e575800f0026008400583410fd6023431c802902ba058c32f8167179e007c06c8127063d00a6010866b006e0bfa009c34104663c2c0b18e6a801f00842e0803700c5002e1a08e13005217041638063046617ac0b1825f03ee004c00780231c42002a014c66b16ca00a40038ce711820a72014c02109020d04335802d0c9e39ac0b18029047500b624083f907f60d0438b8425005200dc17f816304be01941c1402980fa396410c828d02020702013c10d15d6007a012c04308761092000caeb000a000401085a3000e0094008400181660002010caeb0076007e00080048033001402580018b3e000456b4015800203aa009c00115b9004600088d4800f00040a7400595c20006000804b00410006002800110c2004c30180070002023406d80050042007c03f89cd0022262c0b78093005a1c8474c87890f22006418b82790bb21be42ae89f905320d4456a81310b421a8c0a6401380fe000456c4007800200147288021000a023400088610062336416a8044800b00840258005004201fc0008ad90fde00fc0098a2f002a19dc01380930c06008411082a706de1c843478467000d009e44d802917a90056002803c802700e4002c0210e02008466c802101ca0004517800500821a02002c02b00020084072898b003e01fc000802101ca2b6400281cd0642180c1e58629004e06940178fd3002a004a017c01f00fe000401080e515b200140138189034a07341908603044218a429081790f3228fc34f8012804f00bc2908dc2804300845548d19004e168c2e1874a804f2aa468c80210c5200962e18cba804300ec554401f800200761bb804b011a24bc2d188948033000456c80db125a)) (q (ReplayFast.packedGroup 2 0x4400988610b4e0022009c00d001e036c4a3898f000602743814011811a001c412400580060054008800d0006036c00e8013128e027400240138006027455a861710c100460468003002200ac5ac800d000600440158aeb01b6249c55e801700260b6400140178006004401582a1001a000c06d8aeb157a) (q (ReplayFast.packedGroup 1 0x600080031602001c0158005096621a2003c00300122bac0028493107a004400388688013000c41e800509260024008c04f000500260018005013a) (ReplayFast.packedGroup 0 0x1400780070002000c00680db005625bc580800b1059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32367 : (runProg 6 (evenMask 217) (s32367,get4 s32367 0) p32367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h42 h44 h46 h54 h64 h78 h79 h84 h106 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s32367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4635 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5565,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1867 u116 116),Z6250,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3018,(R (R Z7768 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4884,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1268 121),Z5691,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6432,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3319⟩,⟨⟨(R u44 Z550 44),Z5325,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1496,Z5822,Z1496,Z1496⟩,⟨(R Z2423 u15 15),Z6628,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3572⟩,⟨⟨(R u79 Z794 79),Z5458,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u65 Z1704 65),(R Z6064 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),(R Z7000 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4785,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5596,Z1076,Z1076⟩,⟨(R (R Z1919 u69 69) u103 103),Z6298,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z5212 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1337,Z5719,Z1337,Z1337⟩,⟨Z2233,(R Z6486 u116 116),Z2233,Z2233⟩,Z3373⟩,⟨⟨Z586,(R (R Z5363 u42 42) u106 106),Z586,Z586⟩,⟨Z1560,Z5954,Z1560,Z1560⟩,⟨(R u44 Z2461 44),Z6688,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3619⟩,⟨⟨(R u65 Z856 65),Z5486,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u106 106),Z6110,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7129 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u118 118),Z5631,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1959,Z6340,Z1959,Z1959⟩,(R u126 Z3198 126)⟩,⟨⟨(R u14 Z446 14),(R Z5243 u117 117),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1388,(R (R Z5762 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u44 Z2262 44),Z6532,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3445⟩,⟨⟨Z644,Z5398,Z644,Z644⟩,⟨(R u79 Z1595 79),Z5988,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 Z2535 121),Z6856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩,⟨⟨(R u84 Z905 84),Z5513,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6152,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u120 Z2914 120),(R (R Z7451 u28 28) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4311⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4862 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1203 u20 20),(R (R Z5664 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z6384,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3258⟩,⟨⟨(R Z518 u15 15),(R (R (R Z5273 u42 42) u106 106) u117 117),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u84 Z1435 84),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2345,Z6572,Z2345,Z2345⟩,Z3505⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5427 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1658,(R Z6024 u116 116),Z1658,Z1658⟩,⟨Z2613,Z6894,Z2613,Z2613⟩,Z3776⟩,⟨⟨Z958,(R (R Z5543 u42 42) u106 106),Z958,Z958⟩,⟨(R u44 Z1829 44),Z6198,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u121 Z2952 121),(R Z7596 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4473 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R Z5573 u117 117),Z1032,Z1032⟩,⟨Z1871,Z6258,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z7795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4892,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R Z5698 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z6448,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3325⟩,⟨⟨Z557,Z5333,Z557,Z557⟩,⟨(R u126 Z1530 126),(R Z5833 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2428,Z6644,Z2428,Z2428⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R (R Z5466 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z6074,Z1724,Z1724⟩,⟨Z2674,(R Z7072 u28 28),Z2674,Z2674⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R (R Z5608 u42 42) u106 106),Z1088,Z1088⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6308,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3071⟩,⟨⟨(R u1 Z392 1),Z5221,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5739 u117 117),Z1341,Z1341⟩,⟨(R Z2239 u108 108),(R Z6496 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3385⟩,⟨⟨(R Z595 u108 108),(R (R Z5374 u42 42) u106 106),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1571,Z5962,Z1571,Z1571⟩,⟨Z2489,(R Z6712 u116 116),Z2489,Z2489⟩,Z3637⟩,⟨⟨Z882,(R Z5495 u117 117),Z882,Z882⟩,⟨(R Z1764 u106 106),Z6120,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7158,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z5636,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,Z6352,Z1968,Z1968⟩,(R u126 Z3203 126)⟩,⟨⟨Z480,Z5253,Z480,Z480⟩,⟨Z1392,(R (R Z5768 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2295,(R Z6542 u28 28),Z2295,Z2295⟩,Z3455⟩,⟨⟨(R u14 Z657 14),Z5407,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1614,Z5996,Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6867 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3732⟩,⟨⟨Z910,Z5520,Z910,Z910⟩,⟨(R (R Z1817 u67 67) u103 103),Z6168,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7510 u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4347⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4867 u42 42) u106 106),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5668 u42 42) u106 106) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2030,Z6404,Z2030,Z2030⟩,(R u126 Z3291 126)⟩,⟨⟨Z523,Z5290,Z523,Z523⟩,⟨Z1443,Z5791,Z1443,Z1443⟩,⟨(R u126 Z2382 126),Z6590,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3521⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5433 u42 42) u106 106),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u1 Z1672 1),Z6032,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6899 u116 116),Z2632,Z2632⟩,Z3799⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5547 u42 42) u106 106) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z1833 44),Z6208,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2956 121),(R Z7651 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4773,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,Z5580,Z1047,Z1047⟩,⟨Z1879,Z6268,Z1879,Z1879⟩,⟨(R u57 Z3032 57),(R Z7825 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4903,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,(R Z5704 u117 117),Z1282,Z1282⟩,⟨(R u121 Z2128 121),Z6460,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341⟩,⟨⟨Z573,Z5345,Z573,Z573⟩,⟨(R u126 Z1541 126),Z5842,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u79 Z2437 79),Z6652,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3596⟩,⟨⟨(R u65 Z840 65),(R (R Z5471 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,Z6084,Z1739,Z1739⟩,⟨(R (R Z2692 u20 20) u56 56),Z7083,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4809 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R (R Z5612 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1931,Z6316,Z1931,Z1931⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z418 65),Z5227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,(R (R Z5753 u42 42) u106 106),Z1360,Z1360⟩,⟨(R u44 Z2248 44),Z6504,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3422⟩,⟨⟨Z599,(R (R Z5380 u42 42) u106 106),Z599,Z599⟩,⟨Z1580,Z5972,Z1580,Z1580⟩,⟨(R Z2502 u108 108),(R Z6783 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3647⟩,⟨⟨(R u84 Z892 84),Z5502,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,Z6128,Z1788,Z1788⟩,⟨Z2839,(R Z7297 u28 28),Z2839,Z2839⟩,Z4251⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4843,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5648 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u118 118),(R Z6364 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R Z490 u106 106),Z5262,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1423,(R (R Z5773 u42 42) u106 106),Z1423,Z1423⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6552 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z5418,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6004,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2572 54),Z6886,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3750⟩,⟨⟨(R Z938 u20 20),(R Z5528 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1821,Z6178,Z1821,Z1821⟩,⟨(R u57 Z2941 57),(R Z7578 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4383 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4872 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),Z5673,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2053 u56 56),(R Z6412 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u79 Z531 79),Z5301,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5798 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z6600,Z2402,Z2402⟩,Z3547⟩,⟨⟨(R u14 Z771 14),(R Z5439 u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1689 65),Z6042,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,(R Z6936 u28 28),Z2655,Z2655⟩,Z3808⟩,⟨⟨(R u84 Z1007 84),Z5552,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,(R Z6226 u116 116),Z1837,Z1837⟩,⟨(R u121 Z2960 121),(R Z7734 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4567 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4779,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5588 u42 42) u106 106),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1894,(R Z6288 u116 116),Z1894,Z1894⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z339 7),Z5208,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5711 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2198 44),Z6468,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3355⟩,⟨⟨Z578,Z5354,Z578,Z578⟩,⟨Z1554,Z5852,Z1554,Z1554⟩,⟨(R u79 Z2446 79),Z6672,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3614⟩,⟨⟨(R u65 Z849 65),Z5480,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,Z6100,Z1751,Z1751⟩,⟨(R u54 Z2729 54),Z7107,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4816 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5617,Z1114,Z1114⟩,⟨Z1951,Z6326,Z1951,Z1951⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u65 Z427 65),Z5235,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5757 u42 42) u106 106) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2252 44),Z6522,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3428⟩,⟨⟨(R Z625 u15 15),Z5391,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1586,Z5980,Z1586,Z1586⟩,⟨(R Z2506 u108 108),(R Z6843 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3663⟩,⟨⟨(R u84 Z901 84),Z5509,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1793,Z6136,Z1793,Z1793⟩,⟨(R u120 Z2856 120),(R (R Z7360 u28 28) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4267⟩⟩,⟨⟨⟨Z163,Z4857,Z163,Z163⟩,⟨(R u7 Z1149 7),Z5655,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z6374,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z509,(R (R Z5269 u42 42) u106 106),Z509,Z509⟩,⟨(R u84 Z1429 84),(R (R Z5778 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,(R (R Z6564 u28 28) u116 116),Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5423,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1654,Z6012,Z1654,Z1654⟩,⟨(R (R Z2607 u116 116) u118 118),Z6890,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3759⟩,⟨⟨Z943,Z5534,Z943,Z943⟩,⟨Z1825,Z6190,Z1825,Z1825⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7591 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4431 u42 42) u106 106)⟩⟩,⟨⟨⟨Z292,Z4877,Z292,Z292⟩,⟨(R u57 Z1244 57),Z5685,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,Z6420,Z2067,Z2067⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R Z543 u67 67),Z5312,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1478,Z5806,Z1478,Z1478⟩,⟨Z2412,Z6612,Z2412,Z2412⟩,Z3564⟩,⟨⟨Z778,(R Z5450 u117 117),Z778,Z778⟩,⟨(R u65 Z1698 65),Z6052,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),(R Z6961 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3824⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5559,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1851,Z6236,Z1851,Z1851⟩,⟨(R u121 Z2964 121),(R Z7749 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4587 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4659 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5566,Z1023,Z1023⟩,⟨(R (R Z1868 u108 108) u116 116),Z6252,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z3019 57),Z7769,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4885 u117 117),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u121 Z1270 121),Z5692,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,Z3321⟩,⟨⟨Z551,Z5327,Z551,Z551⟩,⟨Z1497,Z5826,Z1497,Z1497⟩,⟨(R Z2425 u15 15),Z6632,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3574⟩,⟨⟨Z803,Z5463,Z803,Z803⟩,⟨Z1706,Z6068,Z1706,Z1706⟩,⟨Z2665,(R Z7025 u116 116),Z2665,Z2665⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5598 u42 42) u106 106),Z1077,Z1077⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6300,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z344 7),Z5214,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1338,Z5731,Z1338,Z1338⟩,⟨(R Z2236 u108 108),(R Z6488 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375⟩,⟨⟨Z589,Z5365,Z589,Z589⟩,⟨Z1564,Z5956,Z1564,Z1564⟩,⟨Z2463,(R Z6702 u116 116),Z2463,Z2463⟩,Z3620⟩,⟨⟨Z859,Z5487,Z859,Z859⟩,⟨Z1761,Z6112,Z1761,Z1761⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7132 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),Z5632,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1961,(R Z6342 u116 116),Z1961,Z1961⟩,(R u126 Z3199 126)⟩,⟨⟨(R u14 Z452 14),Z5246,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1389,(R (R (R Z5764 u42 42) u106 106) u117 117),Z1389,Z1389⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z6534 u28 28),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,Z3451⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5399 u117 117),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u79 Z1598 79),(R Z5990 u28 28),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 Z2541 121),Z6858,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R u84 Z906 84),Z5515,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6160,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7458,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z4315⟩⟩,⟨⟨⟨Z182,(R (R Z4863 u42 42) u106 106),Z182,Z182⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5665 u42 42) u106 106),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z6392,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3259⟩,⟨⟨(R Z519 u15 15),(R (R Z5275 u42 42) u106 106),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u84 Z1437 84),(R (R (R Z5785 u42 42) u106 106) u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2346,Z6576,Z2346,Z2346⟩,Z3506⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5429,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1659,Z6026,Z1659,Z1659⟩,⟨Z2619,Z6895,Z2619,Z2619⟩,Z3787⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5544 u42 42) u106 106),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1830,Z6200,Z1830,Z1830⟩,⟨(R u121 Z2953 121),Z7602,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4719 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1041,Z5575,Z1041,Z1041⟩,⟨Z1873,Z6260,Z1873,Z1873⟩,⟨(R u57 Z3029 57),Z7798,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4893,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1277 121),Z5700,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z6452,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3326⟩,⟨⟨(R u44 Z559 44),(R Z5336 u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u126 Z1533 126),(R Z5834 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u79 Z2431 79),(R Z6646 u116 116),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3593⟩,⟨⟨(R u1 Z817 1),(R (R Z5467 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u42 42),Z6076,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2680,Z7073,Z2680,Z2680⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u54 Z1089 54),(R (R Z5609 u42 42) u106 106),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1924,(R Z6310 u28 28),Z1924,Z1924⟩,(R u44 Z3079 44)⟩,⟨⟨(R u1 Z396 1),Z5222,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1353,Z5741,Z1353,Z1353⟩,⟨(R Z2240 u108 108),Z6498,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3386⟩,⟨⟨(R Z596 u108 108),(R (R Z5375 u42 42) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1574 u15 15),Z5964,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2495,Z6713,Z2495,Z2495⟩,Z3642⟩,⟨⟨Z884,Z5497,Z884,Z884⟩,⟨Z1765,Z6122,Z1765,Z1765⟩,⟨Z2825,(R Z7192 u28 28),Z2825,Z2825⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4839 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5639 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u118 118),Z6356,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z487 u78 78),(R Z5254 u117 117),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1393,(R (R Z5769 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2308,(R Z6544 u28 28),Z2308,Z2308⟩,Z3456⟩,⟨⟨(R u14 Z663 14),Z5411,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5998,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2556 u117 117),(R Z6876 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3733⟩,⟨⟨Z915,(R (R Z5522 u42 42) u106 106),Z915,Z915⟩,⟨Z1818,Z6172,Z1818,Z1818⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7520 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4367⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5670 u42 42) u106 106),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2035,Z6406,Z2035,Z2035⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u79 Z525 79),Z5291,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1447,(R Z5792 u117 117),Z1447,Z1447⟩,⟨(R u126 Z2388 126),Z6592,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨(R u79 Z754 79),Z5435,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u1 Z1674 1),Z6036,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,Z6900,Z2634,Z2634⟩,Z3800⟩,⟨⟨(R u84 Z1001 84),(R (R Z5549 u42 42) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u121 Z2957 121),(R Z7676 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4561 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4774 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R Z5582 u117 117),Z1049,Z1049⟩,⟨Z1885,Z6272,Z1885,Z1885⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z336 7),Z5196,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,Z5707,Z1288,Z1288⟩,⟨Z2189,Z6462,Z2189,Z2189⟩,Z3351⟩,⟨⟨Z574,Z5346,Z574,Z574⟩,⟨(R u126 Z1544 126),Z5846,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2439,Z6656,Z2439,Z2439⟩,Z3609⟩,⟨⟨(R u65 Z843 65),(R (R Z5472 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,Z6092,Z1741,Z1741⟩,⟨(R u54 Z2722 54),Z7084,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R (R (R Z5613 u42 42) u106 106) u117 117),Z1107,Z1107⟩,⟨(R u54 Z1934 54),Z6318,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z421 65),Z5230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1361,(R (R Z5754 u42 42) u106 106),Z1361,Z1361⟩,⟨(R u44 Z2249 44),Z6508,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3424⟩,⟨⟨(R u14 Z605 14),(R (R Z5381 u42 42) u106 106),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u79 Z1582 79),Z5974,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2503 u108 108),(R Z6808 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3649⟩,⟨⟨(R u84 Z894 84),(R Z5504 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1789,(R Z6130 u28 28),Z1789,Z1789⟩,⟨Z2840,Z7298,Z2840,Z2840⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4847,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5649 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1976 u118 118),Z6368,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3211⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5264 u117 117),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1424,(R (R Z5774 u42 42) u106 106),Z1424,Z1424⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6558 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z5420,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1637,Z6006,Z1637,Z1637⟩,⟨(R u54 Z2573 54),Z6887,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3754⟩,⟨⟨(R Z940 u20 20),Z5530,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨(R u57 Z2945 57),(R Z7588 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4399⟩⟩,⟨⟨⟨Z247,Z4874,Z247,Z247⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5678,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2054 u56 56),Z6414,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u79 Z532 79),(R Z5303 u117 117),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5800,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2404,Z6602,Z2404,Z2404⟩,Z3548⟩,⟨⟨(R u14 Z772 14),Z5441,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u65 Z1692 65),Z6044,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6937,Z2656,Z2656⟩,Z3809⟩,⟨⟨(R u84 Z1008 84),Z5553,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 Z1838 44),(R Z6228 u116 116),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2961 121),(R Z7736 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4571 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4780 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5589,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1895,Z6292,Z1895,Z1895⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z340 7),Z5209,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,(R (R (R Z5713 u42 42) u106 106) u117 117),Z1328,Z1328⟩,⟨Z2204,Z6472,Z2204,Z2204⟩,Z3357⟩,⟨⟨Z580,Z5355,Z580,Z580⟩,⟨Z1555,(R Z5858 u117 117),Z1555,Z1555⟩,⟨(R Z2448 u103 103),Z6680,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3615⟩,⟨⟨(R u65 Z851 65),Z5481,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,Z6102,Z1754,Z1754⟩,⟨Z2735,(R Z7108 u28 28),Z2735,Z2735⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4822 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z5618,Z1119,Z1119⟩,⟨Z1952,Z6328,Z1952,Z1952⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5237 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R (R Z5759 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u44 Z2259 44),Z6524,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3430⟩,⟨⟨(R u79 Z637 79),Z5395,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1589 79),Z5982,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2507,(R (R Z6846 u28 28) u116 116),Z2507,Z2507⟩,Z3689⟩,⟨⟨(R u84 Z902 84),Z5510,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1794,Z6138,Z1794,Z1794⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z7413 u28 28),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,(R (R Z4275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4859 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1182,Z5657,Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6376,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z514 u15 15),(R (R Z5270 u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1430,(R (R (R Z5779 u42 42) u106 106) u117 117),Z1430,Z1430⟩,⟨Z2339,(R Z6566 u28 28),Z2339,Z2339⟩,Z3500⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5424,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1655,Z6018,Z1655,Z1655⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6891 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3762⟩,⟨⟨(R u84 Z945 84),Z5535,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1826 44),Z6192,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z2949 121),(R Z7592 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z4879 u117 117),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u57 Z1248 57),Z5686,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2068 120),Z6422,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u126 Z3306 126)⟩,⟨⟨Z546,(R (R Z5317 u42 42) u106 106),Z546,Z546⟩,⟨Z1481,Z5817,Z1481,Z1481⟩,⟨Z2413,Z6618,Z2413,Z2413⟩,Z3566⟩,⟨⟨(R Z783 u15 15),Z5452,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u65 Z1700 65),Z6056,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),(R Z6980 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5560,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1857,Z6240,Z1857,Z1857⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4671,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,(R Z5568 u117 117),Z1025,Z1025⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6254 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z3020 57),(R Z7774 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4887,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1271 121),(R Z5694 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6444 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3322⟩,⟨⟨(R u44 Z553 44),(R (R Z5330 u42 42) u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1498,Z5827,Z1498,Z1498⟩,⟨(R Z2426 u15 15),Z6634,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3575⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R Z5464 u42 42) u106 106),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨Z2668,(R Z7043 u28 28),Z2668,Z2668⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4789 u42 42) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1079,Z5601,Z1079,Z1079⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6304,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u121 Z3060 121)⟩,⟨⟨Z387,(R Z5218 u117 117),Z387,Z387⟩,⟨Z1339,Z5732,Z1339,Z1339⟩,⟨(R Z2237 u108 108),Z6492,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3382⟩,⟨⟨Z593,Z5366,Z593,Z593⟩,⟨Z1566,Z5958,Z1566,Z1566⟩,⟨(R u44 Z2472 44),(R Z6704 u116 116),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3633⟩,⟨⟨Z864,(R Z5490 u117 117),Z864,Z864⟩,⟨(R Z1762 u106 106),Z6114,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7134 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4834 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u118 118),Z5633,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1963,(R Z6344 u116 116),Z1963,Z1963⟩,(R u126 Z3200 126)⟩,⟨⟨(R u14 Z457 14),Z5247,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1390,(R (R Z5766 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u44 Z2267 44),(R Z6536 u28 28),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3452⟩,⟨⟨(R u14 Z653 14),Z5401,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1601 u87 87),(R Z5992 u28 28),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u121 Z2542 121),(R Z6861 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3725⟩,⟨⟨Z908,(R Z5517 u117 117),Z908,Z908⟩,⟨(R Z1815 u67 67),(R Z6162 u116 116),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7465,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4319⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4864 u42 42) u106 106) u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5666 u42 42) u106 106),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1996 7),(R Z6394 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3260⟩,⟨⟨(R u79 Z520 79),(R (R Z5276 u42 42) u106 106),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u84 Z1438 84),(R (R Z5788 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,Z3517⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5430,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1663 1),Z6028,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6896,Z2620,Z2620⟩,Z3789⟩,⟨⟨(R u84 Z997 84),(R (R Z5545 u42 42) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,Z6202,Z1831,Z1831⟩,⟨(R u121 Z2954 121),(R Z7641 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4769,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,Z5576,Z1044,Z1044⟩,⟨Z1874,Z6262,Z1874,Z1874⟩,⟨(R u57 Z3030 57),(R Z7801 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4899 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),Z5701,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z6456 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3328⟩,⟨⟨(R u44 Z561 44),(R (R Z5342 u42 42) u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u126 Z1535 126),Z5837,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2433,(R Z6648 u116 116),Z2433,Z2433⟩,Z3594⟩,⟨⟨(R u1 Z823 1),(R (R Z5468 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z6080,Z1735,Z1735⟩,⟨(R (R Z2689 u20 20) u56 56),Z7079,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4803 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5610 u42 42) u106 106),Z1103,Z1103⟩,⟨Z1925,(R Z6312 u28 28),Z1925,Z1925⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z5743 u117 117),Z1355,Z1355⟩,⟨Z2241,Z6500,Z2241,Z2241⟩,Z3388⟩,⟨⟨(R Z597 u108 108),(R (R Z5376 u42 42) u106 106),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1577 u15 15),Z5968,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2500,(R Z6738 u28 28),Z2500,Z2500⟩,Z3644⟩,⟨⟨(R Z887 u20 20),Z5498,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,Z6124,Z1773,Z1773⟩,⟨Z2836,(R Z7217 u28 28),Z2836,Z2836⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z5641,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1973 u118 118),Z6360,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5256,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1421,(R (R (R Z5770 u42 42) u106 106) u117 117),Z1421,Z1421⟩,⟨Z2310,(R Z6548 u28 28),Z2310,Z2310⟩,Z3458⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z5414 u117 117),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6000,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,Z3735⟩,⟨⟨Z917,Z5523,Z917,Z917⟩,⟨Z1819,Z6174,Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4869,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1219 84),(R (R Z5671 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2051 u56 56),Z6408,(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u79 Z526 79),Z5298,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1461,Z5795,Z1461,Z1461⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6594 u116 116),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3545⟩,⟨⟨Z758,Z5437,Z758,Z758⟩,⟨(R u1 Z1677 1),Z6038,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2651,(R Z6922 u28 28),Z2651,Z2651⟩,Z3805⟩,⟨⟨(R u84 Z1002 84),(R (R Z5550 u42 42) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z1835 44),Z6216,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2958 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4563 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5583 u117 117),Z1054,Z1054⟩,⟨Z1888,Z6276,Z1888,Z1888⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5198 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5708 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2194 44),Z6464,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3352⟩,⟨⟨Z575,(R Z5348 u117 117),Z575,Z575⟩,⟨(R Z1547 u78 78),(R Z5848 u117 117),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u79 Z2440 79),Z6664,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3610⟩,⟨⟨(R u65 Z845 65),Z5473,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z6094 u116 116),Z1744,Z1744⟩,⟨(R u54 Z2723 54),(R Z7085 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4812,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5615 u42 42) u106 106),Z1108,Z1108⟩,⟨Z1937,Z6320,Z1937,Z1937⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u65 Z422 65),(R Z5231 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5755 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2250 44),Z6512,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3425⟩,⟨⟨(R u14 Z606 14),Z5382,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1583,Z5976,Z1583,Z1583⟩,⟨Z2504,(R Z6839 u28 28),Z2504,Z2504⟩,Z3651⟩,⟨⟨Z897,(R Z5505 u117 117),Z897,Z897⟩,⟨Z1790,(R Z6132 u28 28),Z1790,Z1790⟩,⟨(R Z2848 u56 56),Z7304,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4259⟩⟩,⟨⟨⟨Z141,(R (R Z4849 u42 42) u106 106),Z141,Z141⟩,⟨(R u7 Z1146 7),Z5652,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z6370,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5266,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u84 Z1425 84),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2323,(R Z6560 u28 28),Z2323,Z2323⟩,Z3472⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R Z5421 u42 42) u106 106),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1649,Z6008,Z1649,Z1649⟩,⟨Z2576,Z6888,Z2576,Z2576⟩,Z3756⟩,⟨⟨(R Z941 u20 20),Z5531,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z1823 44),Z6184,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2946 57),(R Z7589 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4875,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 Z1239 57),Z5679,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u56 56),Z6416,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3303 126)⟩,⟨⟨Z535,(R Z5308 u117 117),Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),Z5801,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,Z6604,Z2407,Z2407⟩,Z3550⟩,⟨⟨(R u14 Z774 14),(R (R Z5444 u42 42) u106 106),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1694 65),Z6046,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6943,Z2657,Z2657⟩,Z3820⟩,⟨⟨(R u84 Z1010 84),(R Z5555 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1845,Z6232,Z1845,Z1845⟩,⟨(R u121 Z2962 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4575 u42 42) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5591,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1897,Z6294,Z1897,Z1897⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z341 7),Z5210,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1331,(R (R Z5715 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2207,Z6476,Z2207,Z2207⟩,Z3359⟩,⟨⟨Z583,Z5357,Z583,Z583⟩,⟨Z1557,(R Z5859 u117 117),Z1557,Z1557⟩,⟨Z2454,(R Z6682 u116 116),Z2454,Z2454⟩,Z3616⟩,⟨⟨(R u65 Z853 65),Z5483,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z6104,Z1757,Z1757⟩,⟨(R Z2745 u61 61),(R Z7118 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),Z5625,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1954,Z6332,Z1954,Z1954⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z436,Z5239,Z436,Z436⟩,⟨Z1372,(R (R Z5760 u42 42) u106 106),Z1372,Z1372⟩,⟨(R u44 Z2260 44),(R Z6526 u116 116),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3441⟩,⟨⟨(R u79 Z638 79),Z5396,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1591 79),Z5984,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 Z2509 57),Z6848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨(R u84 Z903 84),(R (R Z5511 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1799,Z6144,Z1799,Z1799⟩,⟨(R u120 Z2912 120),(R Z7444 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4279⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4860 u42 42) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1184,(R Z5659 u117 117),Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z6378,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z515 u15 15),(R (R Z5271 u42 42) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u84 Z1431 84),(R (R Z5781 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2342,(R Z6568 u28 28),Z2342,Z2342⟩,Z3501⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5425,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1656,Z6020,Z1656,Z1656⟩,⟨(R Z2611 u118 118),Z6892,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3763⟩,⟨⟨(R u84 Z947 84),(R Z5538 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 Z1827 44),(R Z6194 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2950 121),(R Z7594 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4882,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u57 Z1254 57),Z5688,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2070 120),Z6424,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3317⟩,⟨⟨Z547,Z5319,Z547,Z547⟩,⟨Z1487,Z5818,Z1487,Z1487⟩,⟨Z2415,Z6620,Z2415,Z2415⟩,Z3569⟩,⟨⟨(R u79 Z790 79),(R (R Z5454 u42 42) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1701 65),Z6060,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),(R Z6990 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3833⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5561,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6244,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4621⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4679 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1027,Z5571,Z1027,Z1027⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6256 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z3021 57),Z7779,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4888,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1274 121),Z5696,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6446,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323⟩,⟨⟨(R u44 Z555 44),Z5332,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1499,Z5831,Z1499,Z1499⟩,⟨(R Z2427 u15 15),Z6636,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3589⟩,⟨⟨Z811,(R (R Z5465 u42 42) u106 106),Z811,Z811⟩,⟨Z1715,Z6072,Z1715,Z1715⟩,⟨Z2669,Z7059,Z2669,Z2669⟩,Z3858⟩⟩,⟨⟨⟨Z35,(R Z4795 u117 117),Z35,Z35⟩,⟨Z1082,Z5607,Z1082,Z1082⟩,⟨(R (R Z1922 u69 69) u117 117),Z6306,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3069⟩,⟨⟨(R u1 Z389 1),Z5220,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,Z5733,Z1340,Z1340⟩,⟨(R Z2238 u108 108),(R Z6494 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3384⟩,⟨⟨(R Z594 u108 108),(R (R Z5373 u42 42) u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1568,Z5960,Z1568,Z1568⟩,⟨(R (R Z2478 u46 46) u64 64),Z6708,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3635⟩,⟨⟨Z873,Z5493,Z873,Z873⟩,⟨(R Z1763 u106 106),Z6116,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7135 u28 28) u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5634 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z6348,Z1965,Z1965⟩,(R u126 Z3202 126)⟩,⟨⟨Z469,(R (R Z5248 u42 42) u106 106),Z469,Z469⟩,⟨Z1391,(R (R Z5767 u42 42) u106 106),Z1391,Z1391⟩,⟨(R u44 (R Z2268 u42 42) 44),(R Z6538 u28 28),(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,Z3454⟩,⟨⟨(R u14 Z654 14),Z5402,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1606,Z5994,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6864,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩,⟨⟨Z909,Z5519,Z909,Z909⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z6164 u116 116),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7491 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4343⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4866 u42 42) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1206 u56 56),(R (R Z5667 u42 42) u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1997 7),Z6400,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3261⟩,⟨⟨Z522,Z5286,Z522,Z522⟩,⟨(R u84 Z1440 84),Z5790,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2377 126),Z6584,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5432,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u1 Z1666 1),Z6030,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6898,Z2623,Z2623⟩,Z3795⟩,⟨⟨(R u84 Z998 84),(R (R Z5546 u42 42) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 Z1832 44),Z6204,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2955 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4497 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4771,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z5577 u117 117),Z1046,Z1046⟩,⟨Z1876,Z6264,Z1876,Z1876⟩,⟨(R u57 Z3031 57),(R Z7810 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4900 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1280 121),(R Z5703 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6458,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3333⟩,⟨⟨(R u44 Z564 44),Z5344,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u126 Z1539 126),Z5841,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u79 Z2434 79),Z6650,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3595⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5469 u42 42) u106 106) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1736 u42 42),Z6082,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7080 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4805,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1104,(R (R Z5611 u42 42) u106 106),Z1104,Z1104⟩,⟨Z1928,Z6314,Z1928,Z1928⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u65 Z415 65),(R (R Z5225 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5748 u117 117),Z1358,Z1358⟩,⟨(R u44 Z2247 44),Z6502,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3390⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5378 u42 42) u106 106) u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1578 u15 15),Z5970,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2501 u108 108),(R Z6754 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3645⟩,⟨⟨(R u84 Z891 84),(R Z5499 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,Z6126,Z1787,Z1787⟩,⟨Z2837,(R Z7248 u28 28),Z2837,Z2837⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4842,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5642,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u118 118),(R Z6362 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z5258 u42 42) u106 106),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u84 Z1422 84),(R (R Z5772 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z5417,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6002,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2567 54),Z6885,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3739⟩,⟨⟨Z935,Z5526,Z935,Z935⟩,⟨(R u44 Z1820 44),Z6176,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2940 57),(R Z7568 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4379⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4870,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5672,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2052,(R Z6410 u28 28),Z2052,Z2052⟩,(R u126 Z3294 126)⟩,⟨⟨Z529,(R Z5299 u117 117),Z529,Z529⟩,⟨(R (R Z1469 u30 30) u61 61),Z5796,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,(R Z6596 u116 116),Z2401,Z2401⟩,Z3546⟩,⟨⟨(R u14 Z770 14),Z5438,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u1 Z1678 1),Z6040,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2652,Z6923,Z2652,Z2652⟩,Z3806⟩,⟨⟨(R u84 Z1004 84),Z5551,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z1836 44),Z6224,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2959 121),(R Z7696 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4565 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5586,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1893,Z6284,Z1893,Z1893⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z338 7),Z5200,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5710 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2196 44),Z6466,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3353⟩,⟨⟨Z577,(R (R Z5353 u42 42) u106 106),Z577,Z577⟩,⟨Z1553,(R Z5849 u117 117),Z1553,Z1553⟩,⟨(R u79 Z2443 79),(R Z6668 u116 116),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3613⟩,⟨⟨(R u65 Z847 65),Z5474,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,(R Z6096 u116 116),Z1750,Z1750⟩,⟨(R u54 Z2726 54),(R Z7097 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R (R Z5616 u42 42) u106 106),Z1110,Z1110⟩,⟨(R u54 Z1940 54),Z6324,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u65 Z424 65),Z5234,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R Z5756 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2251 44),Z6516,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3427⟩,⟨⟨(R u14 Z609 14),Z5384,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u79 Z1585 79),Z5978,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2505 u108 108),(R Z6841 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3661⟩,⟨⟨Z899,Z5508,Z899,Z899⟩,⟨Z1791,Z6134,Z1791,Z1791⟩,⟨(R Z2850 u56 56),(R Z7322 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4263⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4853,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5653 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z6372,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z493,(R (R Z5268 u42 42) u106 106),Z493,Z493⟩,⟨(R u84 Z1428 84),(R (R Z5777 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2332,(R (R Z6562 u28 28) u116 116),Z2332,Z2332⟩,Z3491⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5422,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1653,Z6010,Z1653,Z1653⟩,⟨(R Z2584 u58 58),Z6889,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3757⟩,⟨⟨(R Z942 u20 20),(R (R Z5532 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1824,Z6188,Z1824,Z1824⟩,⟨(R u57 Z2947 57),(R Z7590 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨Z270,Z4876,Z270,Z270⟩,⟨(R u57 Z1242 57),Z5680,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u56 56),Z6418,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u79 Z538 79),(R Z5309 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1475,Z5802,Z1475,Z1475⟩,⟨Z2409,Z6610,Z2409,Z2409⟩,Z3563⟩,⟨⟨Z777,Z5447,Z777,Z777⟩,⟨(R u65 Z1695 65),Z6048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R Z6957 u116 116),Z2658,Z2658⟩,Z3823⟩,⟨⟨(R u84 Z1013 84),Z5558,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1848,Z6234,Z1848,Z1848⟩,⟨(R u121 Z2963 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4583 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5594 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1902,Z6296,Z1902,Z1902⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z342 7),Z5211,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1336,(R (R Z5716 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2230,Z6484,Z2230,Z2230⟩,Z3372⟩,⟨⟨Z584,Z5361,Z584,Z584⟩,⟨Z1558,(R Z5871 u117 117),Z1558,Z1558⟩,⟨(R u44 Z2459 44),(R Z6684 u116 116),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3618⟩,⟨⟨(R u65 Z854 65),(R Z5484 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u106 106),Z6108,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7128 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4828 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1125 u118 118),(R Z5628 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1957,Z6338,Z1957,Z1957⟩,(R u126 Z3195 126)⟩,⟨⟨Z440,Z5241,Z440,Z440⟩,⟨Z1375,(R (R Z5761 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u44 Z2261 44),(R Z6528 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3443⟩,⟨⟨(R u79 Z641 79),Z5397,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1592,Z5986,Z1592,Z1592⟩,⟨(R u57 Z2518 57),Z6849,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨(R u84 Z904 84),Z5512,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1805,Z6148,Z1805,Z1805⟩,⟨(R u120 Z2913 120),(R Z7446 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4283⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4861 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1196,(R (R Z5663 u42 42) u106 106),Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z6380,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3254⟩,⟨⟨(R Z516 u15 15),(R (R Z5272 u42 42) u106 106),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R u84 Z1434 84),(R (R Z5782 u42 42) u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2344,Z6570,Z2344,Z2344⟩,Z3503⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5426,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1657,(R Z6022 u116 116),Z1657,Z1657⟩,⟨(R (R Z2612 u116 116) u118 118),Z6893,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3764⟩,⟨⟨(R u84 Z952 84),(R (R Z5542 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1828,(R Z6196 u28 28),Z1828,Z1828⟩,⟨(R u121 Z2951 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4467⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4883,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R Z5689 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 Z2073 120),Z6428,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3318⟩,⟨⟨Z548,(R Z5323 u117 117),Z548,Z548⟩,⟨Z1495,(R Z5819 u117 117),Z1495,Z1495⟩,⟨Z2418,(R Z6622 u116 116),Z2418,Z2418⟩,Z3570⟩,⟨⟨(R u79 Z791 79),Z5456,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1703 65),(R Z6062 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),(R (R Z6999 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3835⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5562 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1866 u108 108),Z6248,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4627⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32367 ok32367)
