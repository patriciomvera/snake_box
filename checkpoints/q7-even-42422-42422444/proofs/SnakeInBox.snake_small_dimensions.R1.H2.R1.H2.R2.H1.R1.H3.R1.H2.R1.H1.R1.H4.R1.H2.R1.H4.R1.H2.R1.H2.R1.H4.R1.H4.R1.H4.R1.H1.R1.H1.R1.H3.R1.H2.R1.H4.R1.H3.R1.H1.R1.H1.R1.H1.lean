import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s38166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424585) (lf 7674737322161552801800) (lf 90117)) (node (lf 1335331) (lf 105562176749632) (lf 936849889374634032) (lf 1335331)) (node (lf 15235342531) (lf 954848888547278876) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 105559559422016) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205143287027277830) (lf 3449251) (lf 828759097855049740) (lf 9740205143287027277830)) (node (lf 101166882275492) (lf 128649974693899) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455598217) (lf 9150485875051465343020) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718415) (lf 1026940568519524428) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456905) (lf 810733704162213916) (lf 792721505414152214) (lf 11879456905)) (node (lf 1369121227842879504) (lf 85767678558232) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5704933443) (lf 900818886621462580) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 1144034160576036954) (lf 1810621) (lf 1810621))) (node (node (lf 10404368998033204142090) (lf 864790093561856052) (lf 792723705108496420) (lf 10404368998033204142090)) (node (lf 104465551409306) (lf 1144030862041055256) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832803997) (lf 1144024264971190326) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 6125012661583527231496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204359) (lf 3539285) (lf 6493920523659648335884) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1053952273028038728) (lf 999907981276201030) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 981870487116922908) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 9371972915721065496640) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 9060483083) (lf 6124994653782087483412) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 1053962168901124186) (lf 15772016811) (lf 15772016811)) (node (lf 1053955576127045770) (lf 9150539918246993887276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17181573296) (lf 1117021358502264908) (lf 17181573296) (lf 17181573296))) (node (node (lf 12013723795) (lf 85770967449628) (lf 8191102048734865047574) (lf 12013723795)) (node (lf 1466419) (lf 1053936877918584856) (lf 1466419) (lf 1466419)) (node (lf 186922681532436) (lf 1116991671688069172) (lf 186922681532436) (lf 186922681532436)) (node (lf 1153061708313116862) (lf 9150621013826612281444) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1279038238836817932) (lf 98965375418420) (lf 104465953980478) (lf 1279038238836817932)) (node (lf 69823350956063) (lf 139646433230872) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612367) (lf 1144030862041055286) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 891800696276959240) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 7453160222693544607756) (lf 2483134469)) (node (lf 11611185285) (lf 136348770959436) (lf 7674737355146901635140) (lf 11611185285)) (node (lf 98530627489893313900199942) (lf 810742494550982700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962059) (lf 1026930672914841672) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 109960223064088) (lf 999887088139354132) (lf 385035)) (node (lf 97318390243469) (lf 139646433230859) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1053936877919010860) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1144030862041153620) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 810742494416699403) (lf 7453367393773962166294) (lf 117108525670547)) (node (lf 101716973740181) (lf 116553870131224) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419007622332438) (lf 981883681256456244) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 720652915320127496) (lf 3449251) (lf 3449251))) (node (node (lf 121506572181645) (lf 105557411676171) (lf 111061412675658) (lf 121506572181645)) (node (lf 175926223028272) (lf 810733698457960476) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 136347495694390) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 7305658325498614562824) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3342701) (lf 936836692819181580) (lf 1105927)) (node (lf 10847144912193109417990) (lf 1117009265149542484) (lf 1071971067906293840) (lf 10847144912193109417990)) (node (lf 57729796874311) (lf 94564442882092) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 9371999941716876279880) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 125353386082328) (lf 7453367392674450538516) (lf 1695903)) (node (lf 7449468967) (lf 1117019160754192486) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 98962489393204) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 128649974775894) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 981879286095626284) (lf 891800697484918810) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 1053952271081603096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558295504352788506) (lf 9371981916323250487348) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 666607518621007880) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 125353654517814) (lf 999900283486847014) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 1144000075715231772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 105558888251456) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 909828288926007304) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3260747) (lf 7674755336560062316552) (lf 286731)) (node (lf 2886000675) (lf 1035933476740448320) (lf 882809992917844030) (lf 2886000675)) (node (lf 1613893) (lf 1035913683047907356) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1144019866924793920) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1138699) (lf 3187075) (lf 936849886958714892) (lf 1138699)) (node (lf 101166882259080) (lf 139647037456470) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 981879282807177260) (lf 1663051) (lf 1663051)) (node (lf 140203773485263) (lf 125351037239372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027202705) (lf 864776894657298443) (lf 909815095725998102) (lf 14027202705)) (node (lf 11879702701) (lf 1035913683047514136) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 8412616116499787612212) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640414) (lf 9371981937213971415130) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120407194837147) (lf 98965106819124) (lf 891803996422455334) (lf 120407194837147)) (node (lf 1548445) (lf 126450683002904) (lf 1548445) (lf 1548445)) (node (lf 69825498701915) (lf 6443073590) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 7231817306008113594376) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3490135) (lf 7305577262904345001996) (lf 1335435)) (node (lf 55528894341157) (lf 9060401228) (lf 999910180299456586) (lf 55528894341157)) (node (lf 125908377182341) (lf 1035913683048071196) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 109956934762568) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95117487743109) (lf 85763786211339) (lf 675621314945531924) (lf 95117487743109)) (node (lf 26941055131685) (lf 1144034161180262490) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1026915279752052780) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 116554675699796) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1026906486276390940) (lf 8191147084731138834454) (lf 7748434236364146507923)) (node (lf 1482931) (lf 900818886352863256) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 954862083492184116) (lf 14832804037) (lf 14832804037)) (node (lf 2105593) (lf 9372063007504822370404) (lf 2105593) (lf 2105593))) (node (node (lf 156132597465100) (lf 1035926879402246196) (lf 114361558630480) (lf 156132597465100)) (node (lf 11732696719070564040734) (lf 1144039658134208536) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 139652943790238) (lf 126450683002934) (lf 139652943790238) (lf 139652943790238)) (node (lf 3227943) (lf 87970057879560) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 6272586616372495335436) (lf 4630814725)) (node (lf 15369281669) (lf 116557292945492) (lf 8191291225207982391364) (lf 15369281669)) (node (lf 127007083520195) (lf 7822230229749414133804) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857656139978) (lf 1144024264971305032) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187979) (lf 9328754712) (lf 6493992585651732906004) (lf 1187979)) (node (lf 846773498580123788) (lf 1053967664244621319) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 9150611975841031946284) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 8634112170965712289876) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 94567328563244) (lf 8191246163922941165590) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 128649974431768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644735176) (lf 9371927873127721943092) (lf 16644735176) (lf 16644735176)) (node (lf 3178761) (lf 6493884492663606050824) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 5100716043) (lf 828753601907441700) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 810733701276532764) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1117018059967332406) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 8781397851398063046664) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3309935) (lf 6272640659568023879692) (lf 581639)) (node (lf 1035923583015338118) (lf 119852807929867) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1144008871808253996) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538450182222) (lf 1035944469373550668) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1140957193) (lf 126453166161944) (lf 7674755343157132083220) (lf 1140957193)) (node (lf 12819243183) (lf 1117021359509012586) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 1116991671687888948) (lf 53331750395977) (lf 53331750395977)) (node (lf 139654621749478) (lf 1053967664244621398) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 84023517546408279781031942) (lf 1026915282369413164) (lf 828753601236353050) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 119852807847960) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439179) (lf 954868679756480566) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293455) (lf 6272568599774962565128) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 136348502523958) (lf 855775195645329446) (lf 14966579355)) (node (lf 1597507) (lf 8043645193033766928412) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 1035933474257207360) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 7305766411889671651336) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 936823496263729160) (lf 548899)) (node (lf 11208532131) (lf 1144019867529101376) (lf 999903583229689918) (lf 11208532131)) (node (lf 46734412128261) (lf 954848889352650780) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941351) (lf 9150566950839874437184) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 3383707) (lf 8191246158425383026700) (lf 614411)) (node (lf 90068884478223274941366282) (lf 119853210615819) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 1053936877918847020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248936145) (lf 139646433230924) (lf 17248936145) (lf 17248936145))) (node (node (lf 1812111379) (lf 954848891969896476) (lf 1071944682311630870) (lf 1812111379)) (node (lf 11879686289) (lf 94561624227864) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 9371846808334429126708) (lf 14698569923) (lf 14698569923)) (node (lf 141304358887615) (lf 1035953265466703968) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671579283) (lf 954862082686615563) (lf 792727003643379754) (lf 10671579283)) (node (lf 12685058221) (lf 119853210615832) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001951) (lf 136347495530550) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326235) (lf 693629116385280008) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3490139) (lf 666609717644263436) (lf 1597603)) (node (lf 10773348927598900822020) (lf 119856096297036) (lf 122058139566174) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 8634103132980131954716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843598311496) (lf 1035937872303718472) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 702640716170477700) (lf 94567328481304) (lf 747685509006147604) (lf 702640716170477700)) (node (lf 26941055082509) (lf 126452897726560) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 1144008871808516140) (lf 5167996941) (lf 5167996941)) (node (lf 2007267) (lf 981901273442500692) (lf 2007267) (lf 2007267))) (node (node (lf 29139004497941) (lf 1053928081825431563) (lf 909828289865531414) (lf 29139004497941)) (node (lf 1466515) (lf 98962489376792) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 9371900851529957670964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 1103463281961631756) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1053941275965161483) (lf 999903581619077182) (lf 86322065875085)) (node (lf 140200686117039) (lf 6641602571436743295004) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 119853210615862) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162411) (lf 7305649318299359805448) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 738678309214519308) (lf 13221568645)) (node (lf 125906229436549) (lf 116557293027412) (lf 8191264204709729747014) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 8412526040109193527340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 9371927884122838220872) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 9060401176) (lf 828753600833699860) (lf 1695889)) (node (lf 3288719403) (lf 1117018061242564708) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 9150638997438796218412) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 9371999948313946046548) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087519248530) (lf 900814492534374444) (lf 8191264178321450680342) (lf 954862087519248530)) (node (lf 34638307680279) (lf 105558888153112) (lf 34638307680279) (lf 34638307680279)) (node (lf 2031816) (lf 1116991671688233012) (lf 2031816) (lf 2031816)) (node (lf 3293449) (lf 7674476113383164837896) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 9060401206) (lf 999889284209819684) (lf 2080595991)) (node (lf 141300197744801) (lf 9371756723147742019612) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442819) (lf 1144042956669141046) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 7453250292487068925960) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3391859) (lf 8191102043237306908684) (lf 1630343)) (node (lf 12416589991) (lf 9328918614) (lf 12416589991) (lf 12416589991)) (node (lf 12101532526851584983048) (lf 8412580083304722071596) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13503584176538181550126) (lf 119852807929932) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 136348502523928) (lf 1071938082557460500) (lf 5435957257)) (node (lf 16040452267) (lf 1144042956669141003) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 7822284277342989189172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 25233924214) (lf 1144040757645852758) (lf 25233924214) (lf 25233924214))) (node (node (lf 10604437638) (lf 1053936877918584839) (lf 936849887898239002) (lf 10604437638)) (node (lf 12819259563) (lf 128649974611992) (lf 12819259563) (lf 12819259563)) (node (lf 122610245001371) (lf 1035933474257109046) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 7231799291609604079624) (lf 3195157) (lf 3195157))) (node (node (lf 106113677910173) (lf 105562176585792) (lf 891803992664358950) (lf 106113677910173)) (node (lf 5570617411) (lf 8633941003393546321948) (lf 5570617411) (lf 5570617411)) (node (lf 134155788124324) (lf 954868679890862144) (lf 134155788124324) (lf 134155788124324)) (node (lf 3227973) (lf 855758702970912776) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 720657313635139596) (lf 1204357)) (node (lf 11476983971) (lf 981894678989979720) (lf 936856486981271620) (lf 11476983971)) (node (lf 97926681115943859833552900) (lf 9371900838335818137628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1108016365720846502) (lf 1144019866924875840) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 3506559) (lf 8781650055176219508748) (lf 1663115)) (node (lf 11611234467) (lf 1035947770123173978) (lf 11611234467) (lf 11611234467)) (node (lf 129206509461699) (lf 8043735273822407524396) (lf 129206509461699) (lf 129206509461699)) (node (lf 17181819088) (lf 1144039658134208588) (lf 17181819088) (lf 17181819088))) (node (node (lf 10403094675) (lf 85767678558219) (lf 828753600967917590) (lf 10403094675)) (node (lf 11879686289) (lf 94563771711512) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 98962489573428) (lf 186922681647172) (lf 186922681647172)) (node (lf 140203773386943) (lf 1144040757645852768) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043492070650799079562) (lf 981883683873701940) (lf 101166882226224) (lf 8043492070650799079562)) (node (lf 35738356211759) (lf 1144034160575987736) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364418639) (lf 1026937269984591926) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 792721504474628104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 6272568601973985820684) (lf 1409359877)) (node (lf 99517413499043) (lf 126450682920971) (lf 8781541996272953114686) (lf 99517413499043)) (node (lf 47833655337027) (lf 9150620974244193681436) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181262891) (lf 954873077937373256) (lf 7181262891) (lf 7181262891))) (node (node (lf 139275) (lf 3624075275) (lf 882793497827508244) (lf 139275)) (node (lf 97318390292645) (lf 136348502524000) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167947789) (lf 9150566939844758159404) (lf 5167947789) (lf 5167947789)) (node (lf 2023635) (lf 9371927890719907987540) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465157) (lf 1116978478823964700) (lf 7305766419586253045782) (lf 29139004465157)) (node (lf 169328347856916) (lf 1116991671687872536) (lf 169328347856916) (lf 169328347856916)) (node (lf 65427317907527) (lf 1035926877187522612) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260675) (lf 134702523793446) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 1116991672963498036) (lf 107762877792324) (lf 103914654638229)) (node (lf 1144019871287591070) (lf 774704904257503260) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 23623114832) (lf 1144034160575987766) (lf 23623114832) (lf 23623114832)) (node (lf 3326251) (lf 6494001586253917896712) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 101165808320524) (lf 11074183301)) (node (lf 56628540203047) (lf 1053958870097805396) (lf 8781650087062056714310) (lf 56628540203047)) (node (lf 1646665) (lf 94563100704812) (lf 1646665) (lf 1646665)) (node (lf 827469) (lf 9150611991234194735176) (lf 827469) (lf 827469))) (node (node (lf 1302663) (lf 119856096296984) (lf 765693307493105684) (lf 1302663)) (node (lf 3154468903) (lf 1053968763756265483) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 98961147215924) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 1117012562409111638) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 94567328743468) (lf 747685509408800794) (lf 1237015)) (node (lf 11437260579116744491030) (lf 1035933474257109016) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 50033349713947) (lf 9150611980239078457396) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 6124985639985762959368) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 9060483126) (lf 882806693175001126) (lf 6375596055)) (node (lf 106115288670369) (lf 981870486713974812) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139264549) (lf 8412616123096857378880) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244351) (lf 7674638242969750470664) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 7305676342096147333132) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 126450683002891) (lf 11879620745) (lf 11879620745)) (node (lf 14027399367) (lf 900814489246040108) (lf 14027399367) (lf 14027399367)) (node (lf 16040943791) (lf 128649974693964) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 774704900767711243) (lf 8191048005539336503318) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 85765531074584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791167120) (lf 8412580087702768582708) (lf 114912791167120) (lf 114912791167120)) (node (lf 1153058410315284664) (lf 1026940568519573594) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 153933305774088) (lf 1144008871808172043) (lf 882790196339834906) (lf 153933305774088)) (node (lf 104466222563498) (lf 116554675683352) (lf 104466222563498) (lf 104466222563498)) (node (lf 990912328639266970) (lf 109956934729782) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 8191029983444245594120) (lf 3277079) (lf 3277079))) (node (node (lf 105563922088092) (lf 105562176667712) (lf 891813892698193962) (lf 105563922088092)) (node (lf 14161584323) (lf 8043681221830785957916) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 8634031095177303195712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 7674728314962298044424) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 8191246156226359771144) (lf 155653)) (node (lf 2617548835) (lf 105559559241739) (lf 999900284157935664) (lf 2617548835)) (node (lf 14161633475) (lf 85767678951452) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1026926274868330560) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13490004101) (lf 3473785) (lf 882806691430170636) (lf 13490004101)) (node (lf 96768164659336) (lf 136348502523990) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490495625) (lf 9371846803936382615596) (lf 13490495625) (lf 13490495625)) (node (lf 17114718383) (lf 1053962166686400588) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940553) (lf 85770967105564) (lf 101165808402454) (lf 14026940553)) (node (lf 1369129474381430800) (lf 981870486713761816) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107619411) (lf 900818887292551220) (lf 6107619411) (lf 6107619411)) (node (lf 140753864720572) (lf 8634103167064992415834) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10404368998033136959498) (lf 864790088797028363) (lf 90170691747876) (lf 10404368998033136959498)) (node (lf 1581245) (lf 119852807929880) (lf 1581245) (lf 1581245)) (node (lf 121510666338460) (lf 116553870311478) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490073) (lf 6272586614173472079880) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3359063) (lf 828743704692031500) (lf 1335431)) (node (lf 1351717) (lf 1144024265575612488) (lf 108864000032838) (lf 1351717)) (node (lf 125908377215173) (lf 8412697168098940895260) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 9371981922920320254016) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000833945388945089052676) (lf 136348502523915) (lf 828744804740546580) (lf 81000833945388945089052676)) (node (lf 15771984035) (lf 1117012563415990362) (lf 15771984035) (lf 15771984035)) (node (lf 1053962173398212746) (lf 9371900847131911159852) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 974931) (lf 1144042956669141068) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 85768349646859) (lf 747680008495218710) (lf 14161207443)) (node (lf 3691421747) (lf 1116987273641295896) (lf 3691421747) (lf 3691421747)) (node (lf 14832804051) (lf 1144013269854945332) (lf 14832804051) (lf 14832804051)) (node (lf 17249067257) (lf 9371981942711529554020) (lf 17249067257) (lf 17249067257))) (node (node (lf 156132597514260) (lf 1026919680147488820) (lf 107764488863812) (lf 156132597514260)) (node (lf 69823216672815) (lf 1035953265466703896) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612319) (lf 119852807929910) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309861) (lf 909815094786473992) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 7674521151578461880332) (lf 4630618117)) (node (lf 15369347237) (lf 139647037456460) (lf 891820485338775620) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 7084360466799689891884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 1035937872303800392) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 109960491499544) (lf 87970863185940) (lf 647199)) (node (lf 103915460010125) (lf 1035953267681312868) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1116987273641721900) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 8634103163766457532500) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117110136283283) (lf 810742500255236140) (lf 7674728322658879438870) (lf 117110136283283)) (node (lf 99517816152213) (lf 119852807667736) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248573974) (lf 8412697181293080428596) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3514795) (lf 6051162634893771505672) (lf 3514795) (lf 3514795))) (node (node (lf 6936696433977169445004) (lf 105562444922934) (lf 999913477223727184) (lf 6936696433977169445004)) (node (lf 175926223028272) (lf 7084360458003596869660) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 139646433230902) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 7453232278088559411208) (lf 3326257) (lf 3326257)))) (node (node (node (lf 73735) (lf 3162479) (lf 999887087602483212) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1144030862645379156) (lf 1071978764487688286) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1026915279751790636) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 981901273039798348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 125351036649483) (lf 7674728321559367811092) (lf 1695919)) (node (lf 7449600047) (lf 1144040758250029158) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1026919677798301748) (lf 16040714439) (lf 16040714439)) (node (lf 17114800375) (lf 136347495694422) (lf 17114800375) (lf 17114800375))) (node (node (lf 47832446984211) (lf 94567328907308) (lf 909815095994433562) (lf 47832446984211)) (node (lf 12953526453) (lf 1117002666804314136) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287405265141786) (lf 9150639001836842729524) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211535) (lf 5682272789415183171592) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 126452897726518) (lf 101166210678822) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 7379562406379015110684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139018789) (lf 981890277923455040) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 936849886690279432) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3293515) (lf 8191264170624869285896) (lf 548875)) (node (lf 3422871587) (lf 1053947874981527616) (lf 891817192172601406) (lf 3422871587)) (node (lf 46734412161093) (lf 1053928081825824796) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 981890278326222912) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 3219847) (lf 999900281742016524) (lf 106507)) (node (lf 1400875) (lf 139646433148939) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 94564443062316) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773485231) (lf 126450683084876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252833928) (lf 864776899690758172) (lf 936836693490270230) (lf 7674638256168252833928)) (node (lf 1450159) (lf 1053928081825431576) (lf 1450159) (lf 1450159)) (node (lf 14698586323) (lf 8486403092794760036404) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 9150639022727563657306) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10537361555) (lf 98961147199499) (lf 909818394931970086) (lf 10537361555)) (node (lf 12953559221) (lf 128649974693912) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034719) (lf 125351037075510) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244315) (lf 7305604282303086018568) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3359067) (lf 7453151215494289850380) (lf 1597579)) (node (lf 55528894275589) (lf 5771984907) (lf 999913478834339920) (lf 55528894275589)) (node (lf 1026937276696404162) (lf 1053928081825988636) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1621361843598311524) (lf 981894675969966152) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 95118293082253) (lf 85771235328024) (lf 720660612706942996) (lf 95118293082253)) (node (lf 26941055131661) (lf 1144034160575987723) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1035922479141011500) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 1026937269984608340) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1035913683047514123) (lf 792716004769005590) (lf 1220629)) (node (lf 12148170915) (lf 98961147199512) (lf 12148170915) (lf 12148170915)) (node (lf 14832803989) (lf 8412670159695316156468) (lf 14832803989) (lf 14832803989)) (node (lf 17249018049) (lf 9150639029324633423974) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223397525) (lf 1035926879670681652) (lf 122058140024926) (lf 88521223397525)) (node (lf 12953575599) (lf 1144040757645852696) (lf 12953575599) (lf 12953575599)) (node (lf 1144036915530023070) (lf 128649974693942) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260711) (lf 6125057697579801018376) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 828747003226963980) (lf 9463472261)) (node (lf 99517413499013) (lf 116554004594699) (lf 936856481612562500) (lf 99517413499013)) (node (lf 127007486189767) (lf 810742496698466348) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857656139946) (lf 981894676372734024) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1187975) (lf 116557292929048) (lf 7453223277486374420500) (lf 1187975)) (node (lf 846771849111306380) (lf 1053967664244621323) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 9371972904725949218860) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 9150621005030519259220) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 864785695515344940) (lf 891795196571336726) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 900825483422728216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1736904) (lf 1026919677798645812) (lf 1736904) (lf 1736904)) (node (lf 3211529) (lf 7231754255613330292744) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 9328754742) (lf 891813892295540772) (lf 8117414155484147122316)) (node (lf 106115691389089) (lf 8412526031313100505116) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 1144039658134208566) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 6494019600652427411464) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3342703) (lf 828753600296828940) (lf 1122439)) (node (lf 11879637157) (lf 119856096297046) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 864785691555921964) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538450182190) (lf 1053958868151468108) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3288473613) (lf 128651921014808) (lf 909808495569223700) (lf 3288473613)) (node (lf 16040468655) (lf 1117021358502264843) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292552) (lf 1144013269854765108) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2039929) (lf 1117018059967332438) (lf 2039929) (lf 2039929))) (node (node (lf 86871553228934) (lf 1035922481355735084) (lf 7453250302382673575962) (lf 86871553228934)) (node (lf 136352328261812) (lf 6443073560) (lf 136352328261812) (lf 136352328261812)) (node (lf 121510733373595) (lf 105558888153142) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 6493929528659879837704) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 136348770959414) (lf 8781505954281794551846) (lf 12819095703)) (node (lf 4765294659) (lf 864776896805077020) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370116) (lf 1053947873035124800) (lf 134155788370116) (lf 134155788370116)) (node (lf 3547567) (lf 7453340364479616499720) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 999873891047030792) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 109960223096904) (lf 104465953521726) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 8412670146501176623132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 9371927879724791709760) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 3408255) (lf 891789699013197836) (lf 1155211)) (node (lf 10994736873683535806474) (lf 1026940570868416602) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99740291233317385855918090) (lf 1116987273641558060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248936113) (lf 1035953265466703948) (lf 17248936113) (lf 17248936113))) (node (node (lf 1812127763) (lf 954848888546885643) (lf 6272631657866327261206) (lf 1812127763)) (node (lf 1450157) (lf 864785690750451736) (lf 1450157) (lf 1450157)) (node (lf 14698569875) (lf 954862082686812212) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388959) (lf 1053967664244621408) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407194820755) (lf 954862086377865268) (lf 891806195445710890) (lf 120407194820755)) (node (lf 12685058205) (lf 1026940568519524376) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701903) (lf 139646433067062) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375389) (lf 738678308946083848) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 8781316788803793485836) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 6443073547) (lf 130854232637544) (lf 11611185315)) (node (lf 1026937276495052932) (lf 9150611967044938924060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621361843598295112) (lf 1053952271081635912) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 774698310208405636) (lf 98965106622488) (lf 765699907515662356) (lf 774698310208405636)) (node (lf 3288703013) (lf 126450683084811) (lf 3288703013) (lf 3288703013)) (node (lf 5436448837) (lf 981879283209945132) (lf 5436448837) (lf 5436448837)) (node (lf 2007251) (lf 8412697198885266473044) (lf 2007251) (lf 2007251))) (node (node (lf 46731190542357) (lf 1053928084040663068) (lf 936849887629803542) (lf 46731190542357)) (node (lf 1482805) (lf 1026919677798285336) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 981883680853770292) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 1103466580496564236) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 1053941278180196404) (lf 104464342908990) (lf 121506572230805)) (node (lf 140200686117023) (lf 774704902915325980) (lf 140200686117023) (lf 140200686117023)) (node (lf 23623114846) (lf 1026940568519524406) (lf 23623114846) (lf 23623114846)) (node (lf 3195179) (lf 7453223270889304653832) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 747685508469276684) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1026937269984591883) (lf 8191291226307494019142) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 8633886968994110799916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 876645) (lf 1026930672914923592) (lf 876645) (lf 876645))) (node (node (lf 1302667) (lf 5771558923) (lf 8191102047635353419796) (lf 1302667)) (node (lf 3288719399) (lf 1144039658738401380) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 9371999926323713490988) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 119853210615894) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087049461892) (lf 94563100622855) (lf 936831192845123606) (lf 954862087049461892)) (node (lf 30239992635415) (lf 981890277923356696) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644735176) (lf 1144013269855109172) (lf 16644735176) (lf 16644735176)) (node (lf 3326217) (lf 8190984947447971807240) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 5771804683) (lf 828755801064947750) (lf 4228112411)) (node (lf 106115557171377) (lf 85767007682588) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442787) (lf 1144050653250650166) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 8191120055436793167880) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3424627) (lf 747674510937079820) (lf 1122313)) (node (lf 11879637129) (lf 125351037157383) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530700077023240) (lf 8633941012189639344172) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943847) (lf 6443155532) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 136348770959384) (lf 720660612841160726) (lf 5436219409)) (node (lf 12819226791) (lf 1144050653854679160) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 864790090273521716) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924200) (lf 1117021358502264918) (lf 25233924200) (lf 25233924200))) (node (node (lf 13745439023113) (lf 1053936880133685292) (lf 999900282681540634) (lf 13745439023113)) (node (lf 12819259547) (lf 136347495530520) (lf 12819259547) (lf 12819259547)) (node (lf 999920078253867210) (lf 1053947873035026486) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 7305586267904576503816) (lf 3162391) (lf 3162391))) (node (node (lf 106113677893777) (lf 105558217064459) (lf 8191291208715307974694) (lf 106113677893777)) (node (lf 6644359235) (lf 9371810766343270563868) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 954868680561950784) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 8781505937789120135176) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 6051198665889813790732) (lf 1335429)) (node (lf 12013854883) (lf 981894679258415176) (lf 999906881764573252) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 981870486714236956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071983720075411622) (lf 8486529200181396406336) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 3539327) (lf 1071933684510949388) (lf 1155085)) (node (lf 129204227498147) (lf 1035947767908483083) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 954857685445673004) (lf 129207314800843) (lf 129207314800843)) (node (lf 17181819056) (lf 1053968763756265548) (lf 17181819056) (lf 17181819056))) (node (node (lf 12013707411) (lf 85771235803164) (lf 7010510428015306260502) (lf 12013707411)) (node (lf 1581233) (lf 981879282806915096) (lf 1581233) (lf 1581233)) (node (lf 186922681647124) (lf 1026919677798481972) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061708850118878) (lf 1117021358502264928) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1286173) (lf 981883680853491723) (lf 891809493980594224) (lf 1286173)) (node (lf 35738356211743) (lf 125351037239320) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364418591) (lf 1035944469373550646) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522845) (lf 101165808287752) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 6493929530858903093260) (lf 2483101701)) (node (lf 125905692565667) (lf 128649974611975) (lf 936853183077679166) (lf 125905692565667)) (node (lf 47834058006599) (lf 9371981903129110954012) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076604459) (lf 8634031099575349706824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 105562176487448) (lf 891800697082265620) (lf 253969)) (node (lf 97318390292621) (lf 136347495694347) (lf 97318390292621) (lf 97318390292621)) (node (lf 12248998395249496195084) (lf 9371927868729675431980) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023603) (lf 1026937269984690260) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 1144000076319801372) (lf 8191210135125922136086) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 1144013269854748696) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 1053941275965440052) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 5460866824533992112136) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 1144013270459334708) (lf 936857584882286662) (lf 121506840682645)) (node (lf 1581121) (lf 8412490002516081475612) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 125351037239350) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 828753600028393480) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 882793497290637324) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1053958868151468043) (lf 8191291228506517274698) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 954857684640120876) (lf 44535120453701) (lf 44535120453701)) (node (lf 827437) (lf 9371972920119112007752) (lf 827437) (lf 827437))) (node (node (lf 1433735) (lf 9060483096) (lf 891813891221798932) (lf 1433735)) (node (lf 4228243499) (lf 1053968765970890854) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 954862082686631988) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 1144034160575987798) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238247673875) (lf 954857684640038923) (lf 765699907918315546) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 1053947873035026456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 9371972909123995729972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 7305577260705321746440) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 6442893323) (lf 891813892429758502) (lf 6375858207)) (node (lf 141300197695665) (lf 85768349859868) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806309) (lf 8633977051981774651456) (lf 6778806309) (lf 6778806309)) (node (lf 3277119) (lf 855785093397463048) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 8191120057635816423436) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 126453166162006) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 900814489917128748) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718439) (lf 136347495612492) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 774704907143184412) (lf 738678309885607958) (lf 11879456909)) (node (lf 1450033) (lf 864776894657298456) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8486367063997741006900) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 1035947767908532314) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 1144008872681259052) (lf 936833391868379162) (lf 1269787)) (node (lf 104466222563482) (lf 1026937269984591896) (lf 104466222563482) (lf 104466222563482)) (node (lf 999919527894007962) (lf 981894675969933366) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 675614717875765256) (lf 3293463) (lf 3293463))) (node (node (lf 864779649745649808) (lf 105558888153099) (lf 999900283755282474) (lf 864779649745649808)) (node (lf 15235326147) (lf 900805693824106524) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 9150539929242110165056) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 8191237149027105013768) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 891787499989942280) (lf 286725)) (node (lf 2885984291) (lf 1026926277217255488) (lf 7674737344151785357360) (lf 2885984291)) (node (lf 15235375299) (lf 85768350040092) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 1053947873035206720) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13490069641) (lf 3506553) (lf 891813890684928012) (lf 13490069641)) (node (lf 101166211170440) (lf 136347495612427) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027399305) (lf 954857684640301100) (lf 14027399305) (lf 14027399305)) (node (lf 140203773485287) (lf 1117012562409111628) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879587985) (lf 85765531074571) (lf 855771900197453846) (lf 11879587985)) (node (lf 1369129474381414416) (lf 85768349646872) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5839151171) (lf 8043681235024925491252) (lf 5839151171) (lf 5839151171)) (node (lf 2089087) (lf 9150612001129799385178) (lf 2089087) (lf 2089087))) (node (node (lf 87421711769747) (lf 864790093830291508) (lf 765703206855852070) (lf 87421711769747)) (node (lf 1548469) (lf 6443155480) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 5771984950) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 6493947543058389352456) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597575) (lf 3408215) (lf 7010429357724455305228) (lf 1597575)) (node (lf 55528894275619) (lf 116557292929100) (lf 1071965575314260038) (lf 55528894275619)) (node (lf 117111478853765) (lf 9371927859933582409756) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 9150639008433912496192) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 139647037456395) (lf 7305586274501646270484) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 1117012562409111563) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053962173196812426) (lf 981879282807259180) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974899) (lf 1144050653250650188) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 85771235885084) (lf 6494019608349008805910) (lf 12013756563)) (node (lf 3557187619) (lf 1144008871808172056) (lf 3557187619) (lf 3557187619)) (node (lf 14295916741) (lf 954862082821095476) (lf 14295916741) (lf 14295916741)) (node (lf 2105599) (lf 9150639028225121796196) (lf 2105599) (lf 2105599))) (node (node (lf 156132597514252) (lf 1026919677798285323) (lf 108864000491590) (lf 156132597514252)) (node (lf 11732417495893667069982) (lf 1053967664244621336) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 139652943790286) (lf 6443155510) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162407) (lf 936836692550746120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 720660612170072076) (lf 2483200005)) (node (lf 12148056197) (lf 139646433067019) (lf 7674755369545411149892) (lf 12148056197)) (node (lf 98531217821735768226848774) (lf 7379508371979579588652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 1053952271081717832) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 9060319256) (lf 1071944682177413140) (lf 647215)) (node (lf 846773498580123812) (lf 1035953265466703883) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 1144008871808598060) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 9150611997831264501844) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626117) (lf 94567060127788) (lf 8191237156723686408214) (lf 99516339626117)) (node (lf 101716973625493) (lf 125351036895256) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 8634058110177997701172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 6124949611188743929864) (lf 3547567) (lf 3547567))) (node (node (lf 8117288054694580748428) (lf 109960223064118) (lf 114359947558992) (lf 8117288054694580748428)) (node (lf 21475369008) (lf 810733699934355484) (lf 21475369008) (lf 21475369008)) (node (lf 15772459235) (lf 1035953265466703926) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 7674593206973476683784) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3244399) (lf 87970326315020) (lf 188423)) (node (lf 15503515811) (lf 1144030862041055243) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 1053936877918666796) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291535) (lf 116554675683404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574581133446) (lf 125353654517784) (lf 7674737328758622568468) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1144040757645852683) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1035926877187260468) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 139646433230934) (lf 16712130791) (lf 16712130791))) (node (node (lf 84022336846697872777953286) (lf 1026915279751708679) (lf 936836693758705690) (lf 84022336846697872777953286)) (node (lf 136902151184565) (lf 1144024264971190296) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610379350219) (lf 9371999930721760002100) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 720658412878348296) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 126453166161974) (lf 1071957877524906022) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 864776895462899740) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778560549) (lf 105559559340096) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 101164197412872) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 909801898499457032) (lf 286739)) (node (lf 6644097059) (lf 1116998269764829248) (lf 909831590682116158) (lf 6644097059)) (node (lf 55531042054213) (lf 1116978477548535836) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 8412697187890150195264) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 3416479) (lf 8191210129628363997196) (lf 221195)) (node (lf 58826892337187) (lf 139647305891926) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829979639883) (lf 1026915279751970860) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773452495) (lf 128649974775884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 85767007469579) (lf 999887088273571862) (lf 1204243)) (node (lf 12953460911) (lf 1144000075715018776) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 8633977045384704884788) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 9371999951612480929882) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120407060603027) (lf 98965375254580) (lf 999890387479543846) (lf 120407060603027)) (node (lf 12953559213) (lf 136347495612440) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 126450682921014) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277083) (lf 7674539163777948139528) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3391835) (lf 7674512144379207122956) (lf 1335443)) (node (lf 10773132750418740527108) (lf 9328836684) (lf 114361558171728) (lf 10773132750418740527108)) (node (lf 954873085387358340) (lf 1116978477548699676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1621353597059760200) (lf 109957605851208) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293049477) (lf 94567060045848) (lf 7453178241490100633620) (lf 95118293049477)) (node (lf 24741897609229) (lf 125353386082400) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996997) (lf 1053936877918928940) (lf 5167996997) (lf 5167996997)) (node (lf 1666396739890462770) (lf 1117009263874195540) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29138736029715) (lf 1035913685531148316) (lf 882806692101259286) (lf 29138736029715)) (node (lf 12148170899) (lf 954862082686615576) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 8486457135990288580660) (lf 14295802005) (lf 14295802005)) (node (lf 2105537) (lf 9371999958209550696550) (lf 2105537) (lf 2105537))) (node (node (lf 88521223397517) (lf 1053941275965161479) (lf 12349341800) (lf 88521223397517)) (node (lf 12953575583) (lf 1117021358502264856) (lf 12953575583) (lf 12953575583)) (node (lf 139652943691934) (lf 136347495612470) (lf 139652943691934) (lf 139652943691934)) (node (lf 3309863) (lf 6272631650169745866760) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3539303) (lf 7453178237092054122508) (lf 10000343173)) (node (lf 125906229502117) (lf 981901276059746388) (lf 999906876395864132) (lf 125906229502117)) (node (lf 127007486173379) (lf 8043591158634331406380) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857655943338) (lf 8634058121173113978952) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302673) (lf 116553869885451) (lf 7674584206371291693076) (lf 1302673)) (node (lf 846773498580074636) (lf 1117018060974129252) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 8634112148975479734316) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 9371981933915436531796) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 864785690750451723) (lf 8781541974282720559126) (lf 810733704834072708)) (node (lf 9002857885867424645268) (lf 105558217064472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2031828) (lf 1035926877187604532) (lf 2031828) (lf 2031828)) (node (lf 3227913) (lf 7305541231908302716936) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615890572) (lf 116557292929078) (lf 936849888569327652) (lf 8117414157133615890572)) (node (lf 141300197744825) (lf 8486313007608072929308) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 1144040757645852726) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 828755799051681800) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7305658327697637818380) (lf 1237127)) (node (lf 12416508069) (lf 9060483158) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 7822284272944942678060) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503516619794991923246) (lf 1117009263874179148) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 128649974185995) (lf 936830093333495828) (lf 5435957261)) (node (lf 11745452199) (lf 1117021359777448042) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 7379562419573154644020) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161192) (lf 1144039658134208598) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86871553228934) (lf 1035922479140667403) (lf 891813891624452122) (lf 86871553228934)) (node (lf 12819341483) (lf 125351037075480) (lf 12819341483) (lf 12819341483)) (node (lf 122610245066955) (lf 981890277923356726) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490065) (lf 828744803935240200) (lf 3490065) (lf 3490065))) (node (node (lf 14966579351) (lf 139647037456438) (lf 7674737338654227218470) (lf 14966579351)) (node (lf 5033730115) (lf 8412580074508629049372) (lf 5033730115) (lf 5033730115)) (node (lf 134155788370084) (lf 1116998268757835840) (lf 134155788370084) (lf 134155788370084)) (node (lf 3178821) (lf 7674701293364533772296) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 5534689831825006821388) (lf 1106053)) (node (lf 12013838499) (lf 109960223178824) (lf 891820490707484740) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 8486457122796149047324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 1026926274868412480) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 3441023) (lf 8781541968785162420236) (lf 1269899)) (node (lf 10994736874783047434250) (lf 1026940568519524363) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99740291233317385788735498) (lf 1144008871808434220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040730801) (lf 1053967664244621388) (lf 16040730801) (lf 16040730801))) (node (node (lf 5570224147) (lf 954848892238331932) (lf 6493992586751244533782) (lf 5570224147)) (node (lf 106114751766673) (lf 94563100622872) (lf 106114751766673) (lf 106114751766673)) (node (lf 981901281160872082) (lf 98961818484788) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204310388927) (lf 1117018059967332448) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698143899) (lf 98965106901044) (lf 999892586502799402) (lf 14698143899)) (node (lf 12684992669) (lf 1053962166686400536) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701855) (lf 981901273039798326) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391773) (lf 747685508200841224) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3244383) (lf 720658413146783756) (lf 1089541)) (node (lf 12148056227) (lf 125351037075467) (lf 7674737351848366751806) (lf 12148056227)) (node (lf 1026937276696404100) (lf 9371972895929856196636) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1925227) (lf 1117002666804346952) (lf 1925227) (lf 1925227))) (node (node (lf 774704907479523466) (lf 98965375057944) (lf 792721505279934484) (lf 774704907479523466)) (node (lf 3288702989) (lf 128651921014880) (lf 3288702989) (lf 3288702989)) (node (lf 44535388872717) (lf 8412697176895033917484) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 8634058127770183745620) (lf 2007219) (lf 2007219))) (node (node (lf 29138736029701) (lf 1116978478555529244) (lf 999900282413105174) (lf 29138736029701)) (node (lf 29140480991253) (lf 1035926877187244056) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470487) (lf 98962489655348) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 1103475377529241626) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 1116991672695062580) (lf 891820489096872004) (lf 121506572230797)) (node (lf 17114325167) (lf 7822194192156302082076) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 1035947767908483126) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 8191093033839028895752) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 765699906978791436) (lf 11074117765)) (node (lf 1368103) (lf 1026937272601968724) (lf 936857581124190278) (lf 1368103)) (node (lf 1035941177416278150) (lf 9150395803058917769260) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 876621) (lf 1144024264971386952) (lf 876621) (lf 876621))) (node (node (lf 1433739) (lf 119855827861528) (lf 6494019607249497178132) (lf 1433739)) (node (lf 4228259887) (lf 1144039658134208523) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 9372062976718496792620) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 1026940568519524438) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957683957892) (lf 94567060308012) (lf 999881587628425238) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 105559559241752) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8486529193584326639668) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 5534689829625983565832) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 119855827861558) (lf 828759099599880230) (lf 6375596059)) (node (lf 106115557171361) (lf 954848888547098652) (lf 106115557171361) (lf 106115557171361)) (node (lf 8634112179769926238370) (lf 900825483691229248) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506487) (lf 7305703361494888349704) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133852209157) (lf 3473779) (lf 8781397853597086302220) (lf 40133852209157)) (node (lf 12416508041) (lf 125353386082390) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 9150449846254446313516) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718443) (lf 125351037157452) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605734408) (lf 139647037456408) (lf 828747003898052630) (lf 10035389090457605734408)) (node (lf 16040452263) (lf 1144050654123114616) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 8043645206227906461748) (lf 14027448521) (lf 14027448521)) (node (lf 16712130745) (lf 1144042956669141078) (lf 16712130745) (lf 16712130745))) (node (node (lf 153933305790484) (lf 1116987273641295883) (lf 8191210137324945391642) (lf 153933305790484)) (node (lf 12819194011) (lf 139646433067032) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867162) (lf 1144019866924613686) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 7453160220494521352200) (lf 3211543) (lf 3211543))) (node (node (lf 864779649745649808) (lf 954868683179196480) (lf 999890383721447462) (lf 864779649745649808)) (node (lf 13356277955) (lf 900805692481929244) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482279) (lf 8412670166292385923136) (lf 57731273482279) (lf 57731273482279)) (node (lf 3162439) (lf 7305793433487435923464) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 6124985642184786214924) (lf 1597573)) (node (lf 15235080355) (lf 109960223260744) (lf 107764488405060) (lf 15235080355)) (node (lf 117111478853827) (lf 1026906483659030556) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 8634103152771341254720) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 24740957921293) (lf 85770966892555) (lf 720658413683654676) (lf 24740957921293)) (node (lf 15772000427) (lf 1053962168632688730) (lf 15772000427) (lf 15772000427)) (node (lf 129207314768067) (lf 8412670155297269645356) (lf 129207314768067) (lf 129207314768067)) (node (lf 15973613744) (lf 1117019159478976588) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161191059) (lf 981870486713761803) (lf 7231871356900223533078) (lf 14161191059)) (node (lf 1450129) (lf 94564442800152) (lf 1450129) (lf 1450129)) (node (lf 1531270608053633044) (lf 1035926877187440692) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708850118846) (lf 1144042956669141088) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 15944730714125) (lf 981883684142137396) (lf 999895885037682736) (lf 15944730714125)) (node (lf 69823350956087) (lf 126450683084824) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 1053958868151468086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178789) (lf 855771899257929736) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 828744804203675660) (lf 4630585349)) (node (lf 125906229436579) (lf 128652189450316) (lf 999903577860980798) (lf 125906229436579)) (node (lf 56630687899719) (lf 9150638988642703196188) (lf 56630687899719) (lf 56630687899719)) (node (lf 58830516477995) (lf 981894675970048072) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385041) (lf 105557411430411) (lf 909815095591780372) (lf 385041)) (node (lf 95119232770189) (lf 136348770959456) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1026915279752134700) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 1053958868151566420) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 1144000075715018763) (lf 855766399552307222) (lf 83418980732527781374738436)) (node (lf 169328347742228) (lf 109955995058200) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672326) (lf 1116991671688151092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 5534653800828964536328) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 1144013269854748683) (lf 999907979665588294) (lf 103914654638221)) (node (lf 175926223028272) (lf 8633850931400998748188) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 126450683084854) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 7010510420318724866056) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3506539) (lf 891800696545394700) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 1053958870366240852) (lf 936859780147445834) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 94563771793452) (lf 57729259987013) (lf 57729259987013)) (node (lf 630829) (lf 8634112164368642523208) (lf 630829) (lf 630829))) (node (node (lf 1695879) (lf 6442647563) (lf 909828289731313684) (lf 1695879)) (node (lf 7449468971) (lf 1117019160485757030) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 98961818304564) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 125351037239382) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 954857688331354156) (lf 101165808435226) (lf 30238650343447)) (node (lf 11437512784544503578646) (lf 1144019866924613656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 8634112153373526245428) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 7674512142180183867400) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 125353386082358) (lf 909828290939273254) (lf 10805829787)) (node (lf 141300197695649) (lf 1026906483658768412) (lf 141300197695649) (lf 141300197695649)) (node (lf 55531981545509) (lf 9371846814931498893376) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 882806691161735176) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 765688909446594572) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 128649974693895) (lf 12416589961) (lf 12416589961)) (node (lf 13490512009) (lf 8412616112101741101100) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 139646433149004) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 810733703893778460) (lf 747685509140365334) (lf 14026940557)) (node (lf 35737416622125) (lf 85767007469592) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 8633941016587685855284) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 1053962166686449754) (lf 2105565) (lf 2105565))) (node (node (lf 10404098780955983101962) (lf 98965106638900) (lf 747687708834709540) (lf 10404098780955983101962)) (node (lf 104466222497946) (lf 1035944469373550616) (lf 104466222497946) (lf 104466222497946)) (node (lf 14832853205) (lf 1026930672914726966) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 8781325793804024987656) (lf 3326231) (lf 3326231))) (node (node (lf 105563922088080) (lf 105562445103168) (lf 909820590197129258) (lf 105563922088080)) (node (lf 13624729795) (lf 8633977032190565351452) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 9371900858127027437632) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293511) (lf 882780300735184904) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 8781541966586139164680) (lf 548869)) (node (lf 6644080675) (lf 1026926274868150283) (lf 891809490222497840) (lf 6644080675)) (node (lf 8338874188302428700867) (lf 1026906483658948636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214755541699262988326) (lf 1116998268757917760) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 900799099506311300) (lf 3539321) (lf 909828289194442764) (lf 900799099506311300)) (node (lf 101166882275464) (lf 136348770959446) (lf 101166882275464) (lf 101166882275464)) (node (lf 936859236700815496) (lf 94563771973676) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411994831) (lf 1144034160575987788) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027071633) (lf 85771235541020) (lf 891800697216483350) (lf 14027071633)) (node (lf 11879702701) (lf 1026906483658555416) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 900818887963639860) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 9371972930014716657754) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671595675) (lf 900818890580885556) (lf 101166211137574) (lf 10671595675)) (node (lf 1548461) (lf 125351037157400) (lf 1548461) (lf 1548461)) (node (lf 53332690034775) (lf 119852807847990) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 7010456377123196321800) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3424599) (lf 7231790286609372577804) (lf 1204363)) (node (lf 29140078338053) (lf 116553870311435) (lf 936859785516154954) (lf 29140078338053)) (node (lf 125907571875973) (lf 1026906483659112476) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 954873077803089992) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017453136196747268) (lf 85770966892568) (lf 8191029990041315360788) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1117012563684425818) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 94564443144236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 981901273039814740) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 1026906483658555403) (lf 828755799991205910) (lf 14161240211)) (node (lf 3691405331) (lf 98959670804504) (lf 3691405331) (lf 3691405331)) (node (lf 14295916693) (lf 8043735278220454035508) (lf 14295916693) (lf 14295916693)) (node (lf 17249067201) (lf 9371999957110039068772) (lf 17249067201) (lf 17249067201))) (node (node (lf 1279038238836817932) (lf 1026919680415924276) (lf 111063023747146) (lf 1279038238836817932)) (node (lf 11732696719620923834398) (lf 1117018059967332376) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 122610177917086) (lf 125351037157430) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211559) (lf 999887087334047752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 6125012663782550487052) (lf 4630683653)) (node (lf 15369412773) (lf 139647305891916) (lf 909834883848290372) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 810742496027377708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 1117002666804428872) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 5100470283) (lf 6272631656766815633428) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1035953267949748324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 8634103141776224976940) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 9371972926716181774420) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 94561624227851) (lf 7674737329858134196246) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 126450682740760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711852233) (lf 9150566944242804670516) (lf 16711852233) (lf 16711852233)) (node (lf 3383707) (lf 6272523563778688778248) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615939732) (lf 109955995058187) (lf 122056528953438) (lf 8117414157133615939732)) (node (lf 106115691421873) (lf 810733700605444124) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 1053967664244621366) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 8191102041038283653128) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3285391) (lf 7305649320498383061004) (lf 319495)) (node (lf 15503581351) (lf 119855827861590) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 1116987273641377836) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291503) (lf 1026937269984591948) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 126452897726488) (lf 891794097059708948) (lf 1187857)) (node (lf 11879702695) (lf 1144040758518464614) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1053941275965177908) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 1035953265466703958) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 1026915279751708683) (lf 87971265839130) (lf 84023517438318590189256710)) (node (lf 16711622837) (lf 5771984920) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350171) (lf 105558217064502) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 6124994647185017716744) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 128649974431751) (lf 7305766428382346068006) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 7822284264148849655836) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134550210374361710628) (lf 1026926274868248640) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506497) (lf 1071957875511640072) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 8191291192222633558024) (lf 548883)) (node (lf 6644129827) (lf 1116998270033264704) (lf 936853188446388286) (lf 6644129827)) (node (lf 55531042086981) (lf 1144000075715411996) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 8634058116775067467840) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 3359103) (lf 7453376395475658784780) (lf 352267)) (node (lf 10994466657705893576714) (lf 119855827910746) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 1035922479140929580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372022478413690945710) (lf 136347495694412) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1543675923) (lf 85771235721244) (lf 87970997403670) (lf 1543675923)) (node (lf 12953460909) (lf 810742494416699416) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 9150485879449511854132) (lf 14295916691) (lf 14295916691)) (node (lf 141304358953199) (lf 9372063002007264231514) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14698127515) (lf 954862086109429812) (lf 91270203375654) (lf 14698127515)) (node (lf 12953559197) (lf 139646433148952) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 128649974612022) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 8191047997842755108872) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3440987) (lf 8191020978444014092300) (lf 1597587)) (node (lf 10773348923200854310916) (lf 119852807847947) (lf 1071971072872398928) (lf 10773348923200854310916)) (node (lf 1026930679425286276) (lf 1144000075715575836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 1026930672914759752) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 6346382602072256233604) (lf 94560952975371) (lf 738678309751390228) (lf 6346382602072256233604)) (node (lf 3020251149) (lf 125351037239307) (lf 3020251149) (lf 3020251149)) (node (lf 42336231399437) (lf 1116987273641639980) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1144030862041071700) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122323) (lf 1053928083772227612) (lf 891813891356016662) (lf 46732801122323)) (node (lf 1466531) (lf 98961818288152) (lf 1466531) (lf 1466531)) (node (lf 121510330671253) (lf 8634031088580233429044) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 9372063010803357253738) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682651) (lf 1053941277911760948) (lf 130854233047150) (lf 121506840682651)) (node (lf 17114341567) (lf 1144042956669141016) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530023070) (lf 139646433148982) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326247) (lf 6493992579054663139336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 693631315408535564) (lf 11074084997)) (node (lf 125905692565637) (lf 981901273039798283) (lf 7674755370644922777670) (lf 125905692565637)) (node (lf 927851487757353094) (lf 810742497369554988) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207784521898) (lf 9150566955237920948296) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433745) (lf 116557561364504) (lf 738671709728833556) (lf 1433745)) (node (lf 1433647) (lf 1117018059967332363) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9150620983040286703660) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 9150639019429028773972) (lf 8523817079) (lf 8523817079))) (node (node (lf 954848892909928580) (lf 864785695783780396) (lf 7674755344256643710998) (lf 954848892909928580)) (node (lf 34638307680295) (lf 954868679756480536) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644735176) (lf 1053941275965521972) (lf 16644735176) (lf 16644735176)) (node (lf 3260681) (lf 7453115184498247565320) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 116553870131211) (lf 891802893152731172) (lf 1302559)) (node (lf 106115691323553) (lf 8633886960198017777692) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1117021358502264886) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7305676339897124077576) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3359091) (lf 7453232280287582666764) (lf 1368199)) (node (lf 11208532105) (lf 6443155467) (lf 11208532105) (lf 11208532105)) (node (lf 99135754491495030974873608) (lf 864785692898099244) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13503584176538449985582) (lf 1144030862041055308) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288473609) (lf 128652189450264) (lf 999880488116797460) (lf 3288473609)) (node (lf 12819226795) (lf 1144042957273284714) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 864790089602433076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 1053968763756265558) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134634630) (lf 1035922481624170540) (lf 909828290133966874) (lf 10134634630)) (node (lf 12685041819) (lf 126450682920984) (lf 12685041819) (lf 12685041819)) (node (lf 122610245066907) (lf 1026926274868150326) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 7010438362724686807048) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 900825487650652224) (lf 8191246172719034187814) (lf 14966841503)) (node (lf 5033746499) (lf 8486367050803601473564) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 1144019866924712000) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195205) (lf 8191210127429340741640) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 5682263784414951669772) (lf 1138821)) (node (lf 15235063971) (lf 109960491614280) (lf 909834889216999492) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 8634031075386093895708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 1035933474257371200) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1400971) (lf 3473791) (lf 909804097522712588) (lf 1400971)) (node (lf 11745468587) (lf 1026940571136852058) (lf 11745468587) (lf 11745468587)) (node (lf 120410416439491) (lf 954857684774584364) (lf 120410416439491) (lf 120410416439491)) (node (lf 17248690353) (lf 1117018059967332428) (lf 17248690353) (lf 17248690353))) (node (node (lf 10134659219) (lf 85770967367708) (lf 738672809240461334) (lf 10134659219)) (node (lf 12953460909) (lf 954857684640038936) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 981883680853688372) (lf 1744981) (lf 1744981)) (node (lf 140204310257855) (lf 1144039658134208608) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698111123) (lf 98961818288139) (lf 93469226631210) (lf 14698111123)) (node (lf 1564735) (lf 1117012562409111576) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 116554675683382) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 765699906710355976) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3318163) (lf 6051207673089068548108) (lf 872488965)) (node (lf 15369281699) (lf 125353654517836) (lf 891817186803892286) (lf 15369281699)) (node (lf 1630279) (lf 8634112140179386712092) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1144024264971223112) (lf 7449960523) (lf 7449960523))) (node (node (lf 774704907278172292) (lf 9060139032) (lf 101165808386068) (lf 774704907278172292)) (node (lf 3020201997) (lf 128649974775819) (lf 3020201997) (lf 3020201997)) (node (lf 5436448781) (lf 8634058105779951190060) (lf 5436448781) (lf 5436448781)) (node (lf 2023651) (lf 9150566961834990714964) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 1116978477548142603) (lf 101165136936982) (lf 46732801155093)) (node (lf 169328347856932) (lf 1053941275965161496) (lf 169328347856932) (lf 169328347856932)) (node (lf 47834326425623) (lf 1026919677798563892) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 1103492969715548186) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 1116991671687872523) (lf 999906880153960516) (lf 88521223348365)) (node (lf 17114325151) (lf 774704903586414620) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818512) (lf 1117012562409111606) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309867) (lf 6272640657369000624136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 792721504743063564) (lf 13221601413)) (node (lf 56628540137507) (lf 1035944471588290644) (lf 999907975907491910) (lf 56628540137507)) (node (lf 1035941177349128326) (lf 900814488306368556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 876589) (lf 8634103157169387765832) (lf 876589) (lf 876589))) (node (node (lf 1695883) (lf 119852807421963) (lf 7674611227969055965204) (lf 1695883)) (node (lf 7449485359) (lf 1144039659006836836) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 900818886352879668) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 1035947767908483158) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087519248516) (lf 94563100622859) (lf 1071939182069088278) (lf 954862087519248516)) (node (lf 65424633159703) (lf 1026926274868150296) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 8634103146174271488052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 720657313366704136) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 119852807667723) (lf 855785095410728998) (lf 4228112407)) (node (lf 106115557105825) (lf 85767678771228) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 900825484362317888) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 7453277314084833198088) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3506547) (lf 7010528436916257636364) (lf 40133852274697)) (node (lf 12416589989) (lf 126452897726550) (lf 12416589989) (lf 12416589989)) (node (lf 13490512069) (lf 900814488574951468) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 126450683002956) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 139646432641035) (lf 7010456384819777716246) (lf 9731940489)) (node (lf 16040583343) (lf 774704900767711256) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 864790090944610356) (lf 14027399313) (lf 14027399313)) (node (lf 17249018041) (lf 1144050653250650198) (lf 17249018041) (lf 17249018041))) (node (node (lf 153933305790472) (lf 1116987274916986924) (lf 7674728324857902694426) (lf 153933305790472)) (node (lf 12013887643) (lf 981901273039798296) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253801626) (lf 109956263641142) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 7674521149379438624776) (lf 3227927) (lf 3227927))) (node (node (lf 88521290514576) (lf 954868679756480523) (lf 8781650069469870669862) (lf 88521290514576)) (node (lf 13624713411) (lf 900805693153017884) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 8486457142587358347328) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 7453367386077380771848) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 6272559594774731063308) (lf 1138823)) (node (lf 15235113123) (lf 1026930675532202056) (lf 936857586492899398) (lf 15235113123)) (node (lf 125907571876035) (lf 1053928081825906716) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720617126) (lf 9150611986836148224064) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 9060401163) (lf 6051207677487115059220) (lf 42334217805837)) (node (lf 11745452195) (lf 1053962166686400523) (lf 11745452195) (lf 11745452195)) (node (lf 981897982089117834) (lf 8634031084182186917932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753461969072) (lf 1144040757645852748) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10403111059) (lf 981870490002604060) (lf 7305658333195195957270) (lf 10403111059)) (node (lf 12953460881) (lf 1026915279751708696) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 1053941275965358132) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708849987774) (lf 1144050653250650208) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1279038238836817932) (lf 98965106982964) (lf 96767761514544) (lf 1279038238836817932)) (node (lf 69823350956079) (lf 128649974775832) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658223678075989245982) (lf 1117009263874179126) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 882793497022201864) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 7231799293808627335180) (lf 1409392645)) (node (lf 12148121765) (lf 136347495530507) (lf 1071961172301643838) (lf 12148121765)) (node (lf 56630687883331) (lf 9371999917527620468764) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355938164155175485482) (lf 109957605933128) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647185) (lf 105562444922904) (lf 936836693356052500) (lf 647185)) (node (lf 103915728511141) (lf 139647037456480) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 1035922479141093420) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 1117009263874277460) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626131) (lf 1144000076588236828) (lf 7305793441184017317910) (lf 99516339626131)) (node (lf 103916265447603) (lf 5100716056) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104422856248672278) (lf 1144013269855027252) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326211) (lf 5682227753418909384712) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 105562176487478) (lf 108862389420102) (lf 121506840682637)) (node (lf 21475369022) (lf 9150359765465805717532) (lf 21475369022) (lf 21475369022)) (node (lf 7181492323) (lf 128649974775862) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7231862348606289805445) (lf 3539307) (lf 909815095054909452) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 1117009263874179083) (lf 999913473465630800) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 981879282806997036) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639368545190641708) (lf 9150639012831959007304) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 1433759) (lf 125351036649479) (lf 936849887495585812) (lf 1433759)) (node (lf 4228243495) (lf 1117019159478976523) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 981883680853508148) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 126450683084886) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836387863) (lf 94567328825388) (lf 882793498230161434) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 109956263641112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224209946) (lf 9150620987438333214772) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 8191020976244990836744) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 125351036895243) (lf 936849888703545382) (lf 10805829783)) (node (lf 141300197630113) (lf 1053928081825644572) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047258181) (lf 954868679756578880) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 891813890416492552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 8781415867995595816972) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 128651921014870) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 8633977040986658373676) (lf 14027399365) (lf 14027399365)) (node (lf 16040911023) (lf 119853210615884) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 810733698323546123) (lf 765699907649880086) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 954848888546885656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 9371810779537410097204) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 1117012562409160794) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 98959670804491) (lf 765702107344224292) (lf 85232590831888008332066826)) (node (lf 103366039781530) (lf 1053958868151468056) (lf 103366039781530) (lf 103366039781530)) (node (lf 14832853149) (lf 1053952271081603126) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 720660611901636616) (lf 3408153) (lf 3408153))) (node (node (lf 105563922071696) (lf 981890277923356683) (lf 891813893100847152) (lf 105563922071696)) (node (lf 14161600707) (lf 9371846795140289593372) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 981890277923536960) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 7453376393276635529224) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c2d653d9870e0df29ebc67527ab1c9439047dd906e1f729e9c6fd0e020f829c6c58f194920363ef880c8f0f22243c347ad80264e343d6529780d64a5a9e8c1df01c94d76230935ca50b014494253cf85524d3a3b3c2f10d1d0976033825c818f1d9c06353cd8212135407253cb82124f2626b80e48f4b1e94052530d8fea1d223b0c0c7261a1d829e3c7eb0fd20f129e2c30b01c94f0e3c487f6a7530fbc9d4486790ce031a995c2d926554f0608493be900b222c40253bf812e0b9407244a38132128a9dec063018e1d84444874900fa00149964319863203929a2c0c7268a059a253c099094d4eee03782e701c913b623484eca773074c04693b882cb0d540b253b982260d549b453b7806e02923b4c0c70ed220dc4348670a76b03bc26387f8a76312fc03183ef27614ece03193b188c6110a9d7c0ef099a17ec3fc476b8ed6031a1d4c70707514eb6063876111121d2403e53ab8a5a154a9d4c63b09294e9e9b588148ff3119403187f8a74b1d84063532da65a0972438c88d10e21ab29a1c0ef26514a6e02c929aa673018c99c408180c6020299cc03b00f105960318165106e1eb412d800d000a4ce20b2c0630ea21dec0b24867a68609823edc8670fb54e8e3bb878aa677004c063933b0e651ede41b87b6a7430bac34747f190f21fc23ffc7df0ffd1e963d280c68ec71d8c063539f85d61a629ced39107894e6e20f9280a7334dac3ac53978a06161c2ae53958b0e3c5a147c08f051d4e4e40b87df0ebd1d763db88370eb94e4643f87e4a71f4e3c59b8d2f02662f3a9c7d38f026204dc60b538f96fe04ec585538d906e1cea9c5c4ff26411d0e3a1881ea7134af42d953878d9e1bba9c2c893105b2234416487f910221fa9c1c769018d4e0641488431131206e446881aa6ff0bc434d5313a6260cda9bec6d90b1e1c329bdc31b07c94de6443926ca6ef0c6c1f05375866e4dce3e687eb110e1bc2447c891111e4c529b8c4d901c94dbe27285aa8e7b03dc39e47b191121ec29b6c2090c02098a3d4c8790f514dae43c874ca6d30194063934502d11cde3d4873710ca19b29b3c33726974c4c3774757a6961d5a3d9c7b326974d2c1805365809a4a9a9b1c88b0ead4d8616b934ea6ab023c033820926aa0a443d3935f91161eca9a1d3430f514d0603393548f4b1d8444487548e7b024c02580ae8e631e943d687310e7a1d243fe93408ecb1d9406347f9818e1d843b287310e6e1d243fc9341a68201f29aec0c708861d949adc8790ff14d663d688370ff94d5e3e08300a6ab082412e535387de14ec2235351820e07f29a7c0c70ec21cc43dd830082cb01e40018164a69b028417f87572697222c3de534981324d1e26980e48eef21e43bb53458eee4d0e43c87648f831cf43e05341800e110a3b9c8890ee54cfe03c9327818e4c9c3a4478d90ce1e3299ad3350f494cf644487a48f13222c3c447f591121fd299dc88b0ec51eae08b816a8ef31de443387aaa673059403c93378ee64cd644487488ee3222c3b8533380964a62998c31b07cd4cbe39e87aca65b1eb4063873d0ed14cae104825aa6530bfc06387bb264f22243b05325a4ea1bb293cc6cf24f11f5e392867b0e391d163a287d68437086c10e86c2a64709541ad53218a364c7e40f86f10e871d0c442531d8d9e4c543a3c747111d4c6e18d93198e5a1a822dac4b70b694c5e36886270dd94c56367870ca62721f43e3c88d0f8d4c4643e86f08e8321fc3a087e507791d1e3a3887b0de14c3e17d83bca61b1cc440884eea617041c0fd530989fa146a983c3930e054c1636e843d0a794c0e07185aca60304ac19c52ff8d8a1ca437c52fda5ce16ca97dc6ab06714be636786f0a5ef085401952f58b6613f441f92f3903a146a978c8410e861f9c1df52ef89fe1572976c6db0e194bae1ae92e98fc21f3e44887cea5cf206c446883c8f931f241df87410fc94b9644788910f894b8e1918338a5c305841ae487390e61ab296fc797103b220440e482b905622443c952dd8dc61c723c1c7430f054b6e40c92d9912220aa96bc7410fa60d7296ac8191047224441152d386f60df419782a4a5a31e5c967c8810f910c3618f830d01c94b36016802f0ba94b2e10f82f105494b2637092c782c214fa962c38f0e054b0e17682a4a5831bb495fc5b1257b21fc440883e8bd71b1c2f552bb8e461be295cc6db073a0d6a95bc4fd0a314ad600c802f08594ace1bd837f012e084c17782a4a563138494752af875e0dea1a1c34302360532944c3fd25114ab604c84db07fa129a955c11702994aa61c3837e889f01c422752a780d603fc04352a58ff64a8e4338778a5430e141948346842f035c06e8032842b085410b86c2a53f01c426d844ea53b1b8c2d2529b868a053294cc06b020e4a5e2428086a52b1a6435082eb25271394072529189ae4a3e0f185a6a51b03fc0358483010d4a2e08b814e83ff032c06c81fa83f307fc06681f8a513026426d849ea50f1b2c12385f0a50702641fb92828b531354038847507ea11422d2c5a901c21692942c06b02061204043528389a6127a940c251047a00ca93fc3950e05211e4468846a4fb122c2b0527b8c2649a293cc6ef24ef1c2c93ac87b24e7224444752718da61bc2937c127033149b636a86f0a4d714342878032a4d308641768268a4cf161c932c5030ab5) (ReplayFast.packedGroup 6 0x530e14e92a8a983171432454bf872e0deaa5ec5c70bd552ee40d858f297320f42d854b7a57a1bc2a5ac5c52967108c2f554b192da2b94a58858f14f152c64b68ae5295f1b3ca56d3890de152ae37f8698a95316242af54a7811a0244a3b94a589fe4bce979882ea92b15fca4a53318e5a4cc2a51c72d0e05528641e883f103621fc28d86a30de1527e11f834aa93b17242e38032a937142c2b954998d8e1c0a18cc3090631525e1c38702a92b063c2ba54938d060392a48c6f127234e441df4ad982920d2a562c13b034d28e6123834692db52445628a390caa197456c896d0b8a523aa48c6591471523e33a948d853a192aa45c5c50bd9522614e8378a90f084c152548590fe2162a41c30f07c15206a3c87968e2f1c5c1bd547f811a022c0d2547da72e51ee417947990fe1bc2a3bc4ff0ac151d603387fd26b64cbc3b2800904b951ce04884cb108545d604980f901c944ee1fa8477089d1db630287df0ed943e602b80b0a1ef43dc0e8913aa1ef43e487b81d922e943e60eb81d303b643e289dc1d503a644eaa38c3ef08ca51be221946da61a01f2a35c4e103ba15bc2d353c983c6041c9e452a580ca14ec43792a502d151a601e80ef08d601f2a33c5cb0c91519608f816aa8c717dc336546187ea503aa2fc74900f951760f081fca8b706f43815459807601f29f5c5d327d5496e2aa85a6a4a3135c2d6524fa4a2130c266924ea4a3496c26092508c1f182430786c2a8af1604381545588020ffc361545387260d1aa28d33504b9513e446825ca89b0fe421643d787be0f5c381544b82a616040e4544988f21152a23c479089d511642d882f0ab5510e340871aa88307ac0b8543f8d6e1be2a1ec47d010d50ee2708456a8730fd4a0543d387a61c0aa1bc03708d212d403d9399a732028aa1ac6930e0550ce2e285eaa86319d432647378e6e4d02a17c04b016150b6187873ca7a301b49e8542b8d2e1c0aa14c0e309f1509e2aa8182a84b044c0be542383a605f2a10c3950595507e1d680e4a83b0ba40f793caa52707bc949541b8b96193aa0cc3eb0881505e33b80e4a82b0b4c2fc866ca5270bdc949541389c21152a08c5c50c9d503e270844ea81b12d4051508fa11e17ec84b540b89aa113aa04c3370f8e1f8c1de473982ce4a8c39c540789aa13e2161c2c30e055016018842ea807001c22054018dfe1a8294bc04b01ee4a5a9ffc53b02d14ff63c4817ca7f70fd422b53f98be6115a9fbc7190b5d085610a8252a7eb4dac03e53f389c60fd422853f18bf622349a047ab83d61eaa9e6c2f72773138c07253b780a602c29dac71905ee0ee29d9c8290d594ebe9b58080a75303f405953a580a602da9abd3570ea14db608381f6a6b31fa41df43f987f60fe4361535583aa210a9a9c4c509dd1c4617b871107714d363e787c48f670b4415482050f660a42996c8410b61224608384f88eaf03ac3ab80a0838b014c0e2488da6b2110a445c08b26991e9604587a49113019c996486780ce219a440c091276921e616993ae8e6301a439844ed81e213b243bc091275121d616f93b890e701a49b6486f89924d4a436c071279921ae26093b290d3022c9db486385b24d5203ec06300f901e6031807880ff018c03f407b80c601ea0bec08d02f9096e033825a814b022c05240a78116029a149c08f05250a46047829082ff02340bf4183811a060a221c0690885028604580a089230244248444180d21102223c069088d11160348444830302340c0425f80ce097a131c06704c50986033826082d301940b4416780ca059a247c091091d124e04884928147022c0514295811e0a5224ac0910929216e4408872904f22044134801910220023e9c8810fa51e064408780901f22344074795911a1e5239ac8790e69214e43c88528f4321e43d0484391124e92397c8890e5d200e44488628fd7222440147e98fd61fa23e6c7eb0f991e6e3f5879a8f0b1fac3c240f5908603d2420c843108120c642188309053210c414481f9086207a3ccc8430f31212e436885a8fbf21b4425473f91221cfa32fc7df0cbd21863ef886a90af1f7c42b48398fbe20e240bc7df102d1fce3ef87f2906f20dc4344855906e21523d1c8370f451cce44587328fdf222c3f7479f91161e7a356c8770d591db643a86ac8e7f21bc356465f90c2197a07ac76d01e9004e39f80128e771cec00947398e72004a39ac73500251cce39980128e5f1cbc00953ef83a60b6c1d2532b80ce4caa965c09725954b0e04b92c2a5771b1495d434380b20d0a24fc099093d02de04980b68167024c05945ed8d8e17b21a5c6cb069549ee037927a8943026425044a581321292134c06f04d10a9604b82a488a301c4228408780d6021a057c093015d02d604980b482db01b40b645f18d8e17c22f7c6c70bdd14c6364853086931b2c1a4434d8d960d321a3c6cb068d1be636286f8a4df02549374199812a0662229c07108a511560388454a5431b2c950529f87fa4a7a946c051251949a60379268838b06dc0e253ed85560c023d5c06d0f554fae2e88032a7d3045c0b7c06d02dd05c603681708e9b1d3443c87bf06054f9e1c682c4838b03e4058c093016105ae03681df02d5070e0e2870103854f9603681df02e14f8e82f819d21794f860f181f4a7bf078c0fb53dd8d6e193a22bc07108ad1f663bb87d8a7b7)) (q (ReplayFast.packedGroup 6 0x3e9caf480711f423ea40378f950bf601b47b2835502c23e7438c861f14ed57a603580711f423ea40378f950bf601b47b288b711ce0d5430f87191f3927d695d86e32b1e0d9c037806b13ea236c45d88b72bea22ca4fad2bb06ce1b8cac795e92bde27d2afbc7c7067127d6037806b131e29444e689f52beb16dc191883d108a1f1c3f48337078a57ce11182fb050557be010801502a6036406581fd00e201bcaf981372176430c85885fb2bdd57ce4ca899f12fa13f42db95f1abb24b22af7d5eb2bdd46ce1aa91b2abdf2ac447389a913c6295c19181370b6e0ce4967883eabd3032c371958f01ba151c27c95e8abdb058487e910f0bf6441aaf5c07100de19ec30f55e981b2032c0fe806d238a57a446089c5142a058488555e981b2032c0fe807108ca46eaaf3d5dd11c157961d795e387060f92453c911114d57862bf8702a5ab14fc96a8518abbf01c48d255dd80e201bcaedc5c30c394aee37192baabb3208c41d55d782624272aeac4fd2ba64b5496455d3826e4c22ae8d2dd0dc60f2495d55cf8c760a523a7c74f0ff6118c220800700f5573632286470c2d572e1698888ab931cc412e55c78d7a1b0411055c5870e0deaae1c2032b830b8412e53f5a7ea2052adfc04b01ee021aadec4e308a156ee2e58650a8871c94a2155b981c203440fe55b781a2033c38c868eab6b0fdc24f55b3822206740bf475d855656cc0be8003001a1d72ad9c78f0f1a1edc3ad828f000a0282ad8c55703050ea60ed82e307511d76168875c82d307440898168ab5f01940ec9382ab5b03e40d680aeab57101436155a98ae24a22ad3c2d904c5569602d852d0865568e091816cab434e44379559f8d86567626f8641080a1282609d59d2b3e2c1c09b8c12ab3f04c409d8b7aab3b2ccc5e581331a55229e45388cb027622ca488d59d11fa04dc488559d826604c44c7559b80da05b401380e4ab331574415c82b0349565e1c18702ab2b19ec373871aab271b4437655598d461a94aac559183c253faac7c3692ae956362e185eaa9b717b42f5805d29b5562e1968143069556262c4855aab0f107c2138032a5bf06a496f851eab0b0e741df558380ae02daa0dc099012e506aac0cfbb23b2117c8ed557fa3a6477431d91e4aafb1b94aba557b8126025c12682caaaf308fc1635451a8a201f2aa5c819104614fa9eec099012e4f728a1c13326112a3632b89768faf1b9c3eb4a71aa9623ea535ca6b14e216245465043813202542bf8576a07f450c82184a9207d450e25584af228555de0b09134aaeb1cac37c557381ae034c04c80950d721b8c2d6857aaae31ab440f8518aacf16041c79566aa97026404b954aaadf0c6c3504a3d8cba28f28b9c58922e555b6330870aaad7091c2f65569aaca2562ab3c6c92945559604c80972ac94dce9b98338aacb196432a8969282225caab1c243058d558619181310671456e04b915b2ac2067485955618126025c82a4a3d8132025c32b865b14795546245855a932713fc28d48cf813202542be9550916b55844c988b50276233a4c9c1330262264aab0c8ab120204dc48a52e18dc24b82aafc6e102c204cc29f92d50a3555763648702aab713fc09b95598a36555e19c95558f9a2082a25c093004e005c04a944b0385554e0498097059155462858578aa8b0e44aa25547871a551a8adc097012a456aaa7c3130591553601b9471898e51c2aa5c6571266504432d8928aa8f024c04b9546947b28f4a088a36aa93026404b9430aa8f0c3c1645545847e0b2aaa1c6d52a854b5e96b8894aa870d74aa0c6f10e8a221aa9fc5890ab954f642d889495670e34559553b80ae02caa9cc7c7056e0cf2a9bd26729c7161ca715535811e0b449c15533a7520e54058553180ce080c397552f85be076c3b2552d81d63d02a95c0fb057602caa94c6d70e15549e082952583c20392a91c1052a43078c072551f8a5a152aa8ec4e308a9546e0278086911f223c43d55198e221c0aa8bd4ff01ca02541bf5515895612a48135513a72249b2a88d3850ab9543e08380f920590d868a5914d0bf2447a1acc3590d4a0d82a86c63b0f65542e01b84ab014554262ab848e8ebb0aac3ae47b990c21ee2a83c05902a51d76050875d051d54163098268a84b0744a12550380f654069d384ee8cdf18ec33754ff812e0bbc07254fd821e044c80b54fb8e661d2aa7cc7e3077d53de7be863b1ee94d160329344a9eb043c0ce93a383a205f49d18166a9e7017401954f1840a0ab414741e5899e17dc221411f83ca047c0b654df89b6537aa77c0fb016553b696787e4a9d70f8c0dd8702a9d3224c2df8870a9cf49cc3844adf89fa2b7aa72c58f26fa2b962d9884111312b7e9be851b103a2252559c30f07cd2a6e11f834694f31cac38141578d9e4e2a0a8c157003205424b6c4fd034e4b7c28d492b953624ac4b68ae5011a022c5598a790b1e16cc0d2879510792a6e56f8a9b156625b4572808d01221624a5494e3905a538641e85b2a9630bbc1dc4adf871215fca588adf29bb1b14a6e54df87fa114221ac243291510ae215801d086953763948702a9b70fdc21654d98f9a0cdaa6bc6bf0bdd53562c485b2a9a70ca41bf45638b2e158aa68c4fd10361462a67c50b0a615336126834aa997063c0e554c98e5a0c6c34d54c78b1e16caa62c323073a0d72a58d4b11565) (q (ReplayFast.packedGroup 6 0x598e14787b72a69598622f924aacbb21042dc565b878a16e492cc8410fcd1cc603592592c7a1cc47f1525982ca116406e80cb08c6119427c922ca40b0f44acb51f78a7623428a3c1d90a76059a0b2d1f700e2059422c80dd0196488c23684f9243d059622c83db23ee596c92c965d228e05cc0b291ed879658aa0b2d14700e201bc8f691f124aa481c91b82d301e205928f6c07100de11b48f69205246a0b4c0778164a28f01c40369146a1cb4394234846b24a9597e13b85ecacbb0f64b15565ba3ee01c48df807108b20374065846d09f246ea8a3d14708da452ab2ac07100da452ab1dc7490f0e5092b1bc06f2c6d47de03580711fbe01ac038845901b2032c2a88f5da3ee3e821edc45901ba032c27c83db1eba01c403592431fea40042339004a487439c7fe845b2021439e230963a9ebb58f4873846b08d23d740389254a4831d2403c50ed85620292873cf5d07b658f403890e5a48211b4921459d8b3a20e43be4f5d88ca118c22f83db0a3b116406e80cb09f2492a1edc45901ba032c012801521ca10b429683db08c6119427c90ec87b701ac22c8025002a10b429680dd0196147427c8f5c87a70f6c1e950e580e201acb1e965521ce4392b2cc5290e05595622c9654acaf1d0c37956558a5a590ab29c8210f9a0cf244fc4cd00c2076429d889f2ca303bc1698843268a1d240018078ac9f4b8c4e8564d84122222b25c2d929e14d0616c934082cb075c0b2488f911e4e1a3dec79f0f79592601280150d921b1c21856478042005436586c902a5591680484af1ea1590e01280150859590643e87c725c5439e7ad846d21cd082e106820b0e7d58fe2e58aad0ca62ad2b1ec45924b158ee22e8ff8abcf23c437893170de61b3447386292bcd58e62e185ecac6f01ac1415635900a1e9ab19c2df02c958c69968708ac5f23c493c88f4ac5b58ac93194a28c3f1f1c19e461b8c3e1adc30d562b81b2032c0fe562988be4862b13c00b088d5896a158286ac4747e415591feac431c94a4b5161a2c2067482e561f8de658563a192b6ac1b1c9438156078e4a5262af7d1072bd705cc85d546f8d9e1c2297ec2032b954b5637395eaa31b4e24379511187de123a869c1d1269d3e767ab8f7f9e8206747bf4f618e5a565a4fac0d9019607f4aff48ebac223f7a398c07100d63f7c2308fe48a3b01c40358f6108c23d6a1abc8eb2c2a1cc47ce816106ae151c4e243578e6223ac7ce816106ae05cc4fa84e700e201ac2a58487081227644e684fd25fa14727cec35711d61cc40b9961513ea139c038806b142a29b42a38487149210242d992e70a411cc61ab961501b2434c06581fd13ea03c406e80d900e201bc036910d221e441c87e85ad098217ec39891051f3a0972882c011000a51ba7cec2e105be444438c910486af036486980cb03fa01b40358f652c2a036486980cb11d607f44fa84e700e201bc03595ef02c228542a384872c0e3ea47ca8fa1081246342fd835506ae4b54b068f9cabdf036486980cb03fa0374038806f00d63e9c7d48f951f4246342d685fb2bdd585606c90d3019607f44fa96152be95876038806d00d63dec2308f72ac2b01c4236960388c646faafac07100d63ea42308fa091d757d4b0186f713ea139c35086990cea23ac1898657115957d6afa9603a576036486980db0772037445d85ad11ea22dc1ce9210abd30e24af450d386d2434c39586f90dca4634473960300de58548f0561b807a01ec20a96198fde1d2ab0bc38f28ad584623184692429434e39589f509ce01c403596110a8e121c20483690df21b34372918d2c06434c96a96158bf648c296ac9e314ae29dc27e816125a95846395961106d227d403586f9231a580cb09c46308c2404ab08c9c52c2201b4ac78369231a44d2b08c1611429583e09b8520a6734ce43a48259108550261919408ac1b4ed430f518d81ba03648c6560b8fde104ab04c8550c61581e06c80cb00d607f47d3518d8dc616b24fac0dd01b227d42d6918cabff01b4abb806b1f3555de85b81732205496606e80cb09f1463606c80cb2aee47dcaff918d23e6496403891c7237a119450a8161138955de8c680dd019613e4915526381b2032c0fe838f03ed4966036910ca3e701ac7d3518dabfe27d406e80d90196151c2d691f3231a47de1b481fca31b01b40358fa7231a44328f9d5ff0a8e03644fa80dd0b5a434c038806f00d658148fb91f324b21a5414351f781b203742d6806d13c655dc53b518d81b2032c010801502e60da40fe90c106ce054a869c0d9019601bc036806b004200547e3912102e64784869918d02a60d940fe51efa4b247d48f785f723ed496693192570bf24962931c5fb0c02498a8f9c07100de497c92985fb23e5539ea73883aac0b1b9497f560380e24882b00d32d0e1957fe4fa88db11ea57fc45b96030e5655d435d88d12c0a0e5cb00560591b60364065838306f60f8c0bd81f70b6e063c41e88d5105a4e5ab01c8b711b627d447a88bb073a5806976932da65a2262affc9f52beb23d437a95f4abfb0e7497695fb877a57e63f4889aabeb01bc03583672b1e22cc45d88b706460e7436d870d1126226c3e387e9066e57cc1de55e98afe063c0e349f593ea036406586e32b1e07f4038806f00d63e547d48fa10bf657a4af7d5eb13c557a637180d90196563c0fe89f500d6) (ReplayFast.packedGroup 6 0x5dacbb9559faec2567cbb28ec2ab3f5d4c32a8e668ad31c9436286e32d6e537438d83710ad2567a97dcd1b0caa355a28fd2fb0a3d5386a7097570ca65dce32c8e6aaeaf399c32a8ec2a9c35d84b7094e12ead5dc632c8deaa9c3194c32c94e0aedf0c4c35054e19cf23a34a708ea2aeaf5dbc7748f271e26538627e858f2eae5382bb7d755027619547448e751d324bd62c792f4aed7194cbb3813b2ed65db632c8ea0aed75564378887d0f8e4becbab57678cb2302abb2d76b2ea75d9409d9752aecb5d9cbb2576b9e4a5da6774932118615d9eaac86f10caa21f473a84fd2ead5d9632a8e96aec7103c95b5761aea25d7e6ab975d8cb2347abadc3fd09b61282bacc5750d825712babc81b0a36146409d97551862103c60557558ca65d4e32a8c06aea31954b8fc6531a355b861c3857f031e15d4b4d86b30a26100c14c96e1094203440708217015a5c7a9acd35911355d3e12182c4ad930fdcb64568fad1e1c7ab7ac4df2de95d36954837903ce0662ba5c16514394c4e191931292db04ec4b656e3871a5b8aba4c61f0de15c36b868e24ad4f0264019814d2d4d5d1e07083b8ae8b38947858f2f1e365b742c485b3107a20ec41692732b121a8c386574389be1a7295ec5b3257a1bb2ba0c58f1da95cfe20285eaae7b00741fb9738ae771b3ca3c57398a625cde08c814cae6b1c8cb5b573382ca27bab98c39d2a2528860b28a2094ff29fc2c78aeea4b349641e254b9905a52e2b97d5931ac15cb6191833aae430094b90539da73a1bc2b95c13727155ca63298f04ae4f0c4c16657258db60e743855723805e00740a9572181ba129ab8fc1fd03915c7608381c8ae3720c444c87088c431b9c3105719880a0fdc2f5421f843e084c2f657078d9e51eea3d96faadbb0e746e747a5873e1e9242ec6d70cc618fc42e884b072e5b7242ec4ff0b7e1b5c31f885910ba216c41883212e0e51dab8bc6f12d6721f43e3881b2d655c56aaa851aae27088c20485eeae234c4c379570fa902068ab86c3971b9e5c2e3e492e2ae1305ec0d1570782f65712a52d4a52df55c1618796c2ae07194c6ad57018b0e5752b7fc28705720a12b7ec6e50c2d3a9e2c4858f1d4d2c3609d81371619187e30f887cadf713fcac456f982765bcab7bc6e328855bd6189869ca5b713fca3b92db0a313b7e2cb8ede95f704ec09b8afaade74b8ca7683c4ade303cc3b0532189fa4c82b77c7250e3e1abc38156ed8ca6352ab75c315059929e63628a78add3037c0fe463f8b7e198c31f56e7842617bab72c13b26115b8e18782cca64304ec99056e1871a528a990c6d326415906b20926cace330f4b388ef2adbf35949be8d3aadbb225c38556db99fa358ca898ce6adb34b3c19c56d783ba0392b6ac3172cd15b4e96792e2ada3088c19e56cf8ca62ab2b66c5fb26495b2e5a8843d16b15b2612185eea90b1b3c33185bf290a18fa4c3c165130d5b1e12185f0ad8b090c2f656c384860b32b60c2f10d395afeb298520ad7b194c6fc56bb8ca63912b5cc4790c355ade371871ead6b07740fd56b3a5f6146ab58c6cf0daa33aa3aec2d50eb9222e075888aac87137cb21474f81e21d3aa97c0672a5d547e23f951ea54b07649525463899e518ab40c6bf2d0159d62739674a1db010487655d18e565742873c46521cd56c60ea95b0a81b03b4a06552785d2549aaafc4fd2abd4e8e08993a28ac7140c2b1543781da50dab57c2db051d21de263887690e70b74439486f80d221bab45c57d2d15596625f9658ac5b07a4b164ab38e5a2acaa96c0ef2a59541617a9504ad5b0e7497653b583de4ed2a99c0fd2a655aae0f1930a90d303a443452af87064abab41c3292d0555ee1c8957aaacb1974ab255958e4a5652965c64325954b7639192dcad3302c402b9698ad2f5a5cb5180b2ad53128c250850b2d4f0fdc29856a584fa1a72b51c01b003a5a8615280e309415a7e30095c8ad3b063cb4dc5750d820dfab4cc01d00a6533c2525697819e0344152803109415a5627282f101c95a4e270913aad234b4419c568f8d760de2b46c74324e15a2e0c7966cad131be430c861709c244ec13685eead0f0da495d56858dca563ab41c38506f15a061bd8381070e4b2aa42d4850de159fe35f861cacfb03bcae4567b86520e141bd567981fa02d2ae4d1052b9159de27281ef27ed569e10495a69cc701640aa4c999cc6197464c567588c64392b39c37f05724acab38c13b15bd59be10182df04b550be07b942eacdb142c2ba566b8b9e00ca992c6cf264a1c22b34c72d0d3d59661f684a9091d59261dc838306fd590e32284a0a5870864961563d8092119c2f18414ac5b13742b885aaac5707ac1dc561d842209a2af3c29d058957062c2835687b71804ae0416580da01ac1ed816508b2037406595e72c3a13e47bb561d87b65872af3c06d08c61194b1e91528e8f01b4887451d8eb21e8411743db82ca1d1c22f846308ca0f6c28e474787b61d1c0b25243835a02c23a3c45901ba032c03584f924850f7627f851887b70f7422c83db01ba032c035874702e6590caf384f91f49579e29484592c9258b23a3c1650e8e579aafac81b107a16e2af3c3dd11b6579c8fbd65d11091d1e8fb83568e631d1c38443dd82ca118c22c87312bea5924012801524c60f74b2c842c87bb0f74b155667a65e0972b32c6730c35)))) (q (q (ReplayFast.packedGroup 6 0x49b29bac32326e95e2e18e80e4af13195c63846b38712063c3595787aaae574a629cc530cb6355a3c2c16110421e140ba53c5863a4f12bc2c6e30e355e0e27386610d3112e6b8c884a843f087c25c9783193e19747355783843e12e4bc0c6570caa3212bbfc4e70cc21a7ab77c055016d087e10f969d09725bbc5de84b9043e5a74b7786570caa2ecabbec2292e1b0c8c19b569d8afe0e24b4e56ef89725bbc42c970d2e32128426984df2ece5d3cb38570d89725bbc64855ab880656aab77c4b92dde5c34b8c84a109a6137cbb3974f2ee31954bb8577586365de2bb8c65719255d9e3948698ae8758e430d826b0d395c7e1119638ae1b12e479656ef89725b8632b8655188d5a8e37c82710d35217e42f96a32d2e0e240c7815303951ace2ba86b30e055b7632a8c0cadb70bec74ac4e70d41087e25c885f043e331e7968c91998e196c32c8c90998f331c32e8e94ad43195c32a8c8c977b2ef432e8c0aace3334432e8ea0aa9f1ca431f4f2d8caa194c32b8c8c982f3c4c44bc65b1981217e016802f2d41087eb5197190942087c10b485998a6197468f44bb80aa02c225cc38701325b8425c971f09761ca4a6e856b06fa216442f96f70942009418c80e52ce20b2242fd71f2dba0ee242cc0cd01c2128400e80b12a9d12ee25d83870972217c392968f2dde0e5c44b88592e1a195460b4ecf86463cb260bd5131b05217e25d83872dc212e4b6e96db1a5e3b447678c171bf21b3c378885f110d5b6e25d84b92db55c3632a8ddeadb70e1cafa8c3c90bf1f343f4838707820f1419082fb10be0cda61ec6550ca6399a5f8c313058912ee1c396e1097212ec392968f2dde0e5cba196db2e1a04ec61e8bf117be49b4191887d110e1f1c3f48337077a088c17d82c4ae1b5c5cb8657598caa2f92ba1c38709725b84ba195f52ea95d0e25c83872bea5d0aac9c6232b255d3e09d9716ae875d4409d8c372e2f5564b8b44bb870e5b8425c96dd2bea12eab8fc0cf01c60c2425082c92dbf007405856dd8e5a0c5c5fe567181fa1a82afac3132e9d53861ce970a87831e6c3f4838725520de40bd8397034a0f0404d82fb059112ee25d92618ad23b2678986591d1915a632a86531d1112ee25c96e1070e15a425d8e5faeda3c9225dc4bb1c775d9c61844bb89763896bb88e1c897712ecbaf45698ad230de32a86531d2d15a625c96e10ad25d525fec2c505921a84120880f81fa02c22b4c92f070e15a425dc80f05f6217c25d4569870e2ff40bd856897fb0df41cb95130ca6338a497c6550ca6379a42fc223058915a642f86cf0ad1217e32a8d228ad34f1cb8f44b98ad2217c25c48979d9e3674a898df890bf0c4c39282992ef21284012802f080a1a5ea5094da897315a414c84b90d2d212e250863f89a6137c34c44b9853215a442584b905161bf4bb98e8b0c7e3b3c7358ebd14b23b24a508e3b09d247dc98b463f8c7e216632a8e6c8c7f19542448e6f1cd2289431f94a110b2389c43f931690971ca434bc89729c20ae42f684052b3a12842698698897315a414c96e11096217c25c8ea1187a04ec34b8897125e5d64712492f9e363cbcb6e96708d2f3c6c57486fd2ee6528472f840b09d257d429044b98ad2212c42f82992dc212e444b86972eb230fc3678bf10de2221c3f494e105f60ef41ce8bde8d2f0c4c34b480f827655649ce4697aef2128420283f70bde088c25dc13b2ab25d2225cc5691096217c14c96e1070e122437e872d2ee63a2c25c8bf1125e30fc6058c2b186e1b3c378887d110e1f1c407881b0fd252845fe84bb0c4e13a417d86970d26498492f87070779528604c95870bd617c4202824f006512ee6158bfd081613a425d851901361aac1668f2d84460cda25cc2990dfa5dcc74594a11e5a0ae42f686bd097215d2796d4a12ee63a2cb6f84b982f604ec79686cf02761bc443e87951036069c25c85209e5b3cb4368970eadbf15d420184a109a65d0aa50c13b1d463a34a5085b30b1e39e242fc2992dc2358c42f88972dbe33f4bacc31729c15b7e6b286cf2eee538242fcd650d9e353c68f8bcf0dfa217c0bd93c6ada30a24a42d42f05994f1e378887d110a1e5442081a5096e16e242fcd652eb20e5c69d96df0b1e2b92425c5692dc25dd4425865510bd225e7459639005e0ae4bbc84a090bf5dfc14584892efa0bec15c963910be225c606485f851652146f68ea51d3a18fc9e3885ea90b52146f48e9f0d9e4e72a42c13b05161b44a42863f10b24b3c971939d1acd52169ce8dee9097195414c86fd2ee63a2c14596e109125214189884aa90b30347528e9d027618fc42c881d261239ea745c5c30bda17ac12783f7042e1282425c84b112f303ca428c08909704ec4258e8b1d3e52842d9858f1ced212e09d83870da25e04331863f10b2217c42592cf0f36225c38583972eb205ec562809b2da20b32bc0c13b0de221f440d93091cf95dd632a85692eea1cb4bbfc3172efb5de4bbdd71909415dd66908d230d9e5dd4677977785f64e72bbac56905320a2cbbb9779094200bcbba577989a6137c34f577785320a2c37e97732eeb195404c84891a46262469094851a3a170c2f5958729b55dce28981970ae95d961919372addf1cb41d796ef0e3e15acba9c6bb255d567e26984a0a9c31a8434d84d30ecd15a6b70838729c215a4bb0959f0ca6) (q (ReplayFast.packedGroup 6 0x209c41744b98e465e1210fc053015d04e610f81391e4d087e09c84a50ad25c646484139843e1b242be81390e52525c2b484b9192118fe330869a8273087c2be86c91ec215a409c8d631a9e347cbdd8569043e5a2c5e78d1f0afa142c2ba817b09721c946b286cf278d04e610f85690afa1b2409c87250972525c64841398ad2087cb45857d0a1615d40bd97730c7e25c472f857d0a1615d4b458e3b1d920a9c712817b0d4a04c45d786cf278e28ec09c46a583465c3c352879692e3087c2b4968b0afa5dcc285857502f6324431fc57d013218fc1fb842308521284510803301a25a644b88387290125c631f842314420fdc04c84290066172428586c9065e1b0c3669671198225c45decdeb0cba31ca4b8cbbd278e25c47514cc19d1a1974660463f81325c6425080dd0c7e52fc2f849718d9e1bc443e88870f2a1fa40d283c5056a25c409c54a18d1e1a72796c65b18e53a2e185827e8c7f18fc01945699d165ef42b44ee38b125d02745c21f0afa5a2c2b4850b0aea5cf4aa784a09bdf0e749be47a5826253822b4c7a50ad21294b8c8c3697eb36dc708839d1e1d1a5e2cb85891dc515a63d285690d2e5d4231fc5c90bd5187e1bf837b05de0a922b4c7a52eea1e9425185690e4a18fa2b4c6530f4a5a9c10f8bf5094a0fdc20185810a6204ac0188405005e122432a8def0ad2187c36797d11d163a6230fc6550de25d2443e82230f8e20b42f783392f6e3a0435595888ad3195474885690d9e187c2f74defae325a825fad759094a00bc01884a309be134cb9092ad1e5a1954baa8c0f2e8652846048bf51bde4c5ab53c7a52e42087c25184a5005e100c00e803109be134cb5386fd0d315a9e0cd96a69e5b129401884a301c60a9401780e12f621bfc25c8f2cadb3165c76e56a98d7e0de2b48c3872be91e9610f86c90afa3d843d2492f864604c4b4881a68f4b087c285857d0aea05ecbb9968b125e1e94bb896dd2d5219546f656a98d92525c39297c92d521e4c93986551d4a3a7433197251b212f962e482370bd91a9635296d88c3f1bc4111861e8f4b24bc3d2821f0afa5a2cbb986c90caa195c5f28bb3292e5f243928c092fa2303c3788def8cc621ec939972517a51e964978def0f49520611d8299059537be10f857d2ee61b2432a86572902379463594972f921c94be88def0de237a443d92732f86163c6f054818cae195410f850b0afa15d40bd94810972254c645872502723252a40c655043e15f4bb986c9292e5f2439297d10a1615f42ba817b29025aa2be8c6cf0da23a7a3d2c21f0afa1e92be4d63904763a2ab54c1a3025614c4b54842907ee085cbd9c5c9047617b23d2c6c90caa5b8467794970e4a348cb988cd882731b3c378887d110a221c3ca88410fd2068c0d285b30b720efc09c84c30b2a03b43d2492f925e3cb2bc1c12b0a6124be61b892f2f06194cb9886551b155e0e10f857d0d92525c39297b6aed3195473a54bf8afa142ca3dc05d1d870164298428ba62a05eca5f421f843e0a2ca3d8e6b094a0fdc20286590bd63b0a60bcc1705491d063a086eea8f7087c34b947aaebf0ee41bc5409873a5022a3dcc3d0517087c14587252f6651eaba2c6bb070151eea3d821f05161c94be48c90adf71c9434c56f589fa3b62a3dd47b043e0a2c39297b2adcf103c96d547b843e0a2c39284a32ef20c4c796428b843e5ef41454c31826e146a44bc1372e910a2ea3d828b043e5bd434b8896982f1724b7348978912225cbaf8c312ed2305c36796fb0b1220c44168899107a5c1e38497830b6130c665b865b1e05225e61897452fa2225c32d970719a15f4632d8cb6adeb087c793c4a309a65bd2618c6fd1e063c9c61897071e255f3e2068518a8f751ec10f97bcaf9b134c25157cb8caa3482be4c4a306265de2be3c6531d3151ee10f869728f55f1632b8c4caf87198c36b8708af830c8c4389310af7f195c65c547b843e5edc2448c370ad21b3ca3d86532ed719547404c53826e5c5a145c21f05161a5eb8c84a485170a2c10f869718a65dacbded54f09455daeba7976999a2196c792575f9e4e5d1632d8cd28d2f087cb9084a5006200bc2028697043e066c1c384a309a6137cb6a828b09125d7c2c194dd2e895d7e145819b2ebe1bacbb59768af7719646ab57b98cb23a8abd9d7190c7e129a592cc691962058459254a5813e06a2749c2a506f1217607c80ae8517087c252828b2e323cb2145c21f094a0fdc202802f0946137c26980e101c65ecc0cd92ad09120e1cb6a97b10516194cba794a52ef20ae42f78c372dfa5edc32a8e8110ba3a4aa52c13b09121ca432a8ea51d0a529474757b78ca6195474c57b582662ceabd9c21f2f665dd6396977509455ec60cc97b0af67087c0cd92ad0912128c25280e301c2134c26f802f03321954ba896e11a46345cba183871a3a217414597b187720df2aabd5570a415ebe42a87fcaf5b163c38457ab84ee1a82bd4c43d0de2220c3ef8602af13194cbc457a786461b7c39f57a5863a1a82bd1cd590c4a357abd0c65718d94c3e1cb930eaf3f214c3b2579daf3a5e7c32d8ec2af3f195cbcecc9d2f37194c64f539fa73e1a829d0d3a10d415e66b8682b307795e5e35f92b2af2b597c37c57939ac6195c62a57918b76088c2f6571589fa5c54971578f8dd6154a618cf2518620e24a6e578da626) (ReplayFast.packedGroup 6 0x196c3298cd0acc70b44b31536181e64d82be0c6d52f8132de32d8653196d60be18e84f70d395e6e32d979ab05b208c43d57ab8dc20584bd546ad8dc20c8c356582ba69a0ce2bd5d7ab0ab960a62cb8563270a5ab2c13ce730b2e3a42beecdb1073a3c02b5bc7232d6e5f742d35821864604dc19c581795ca1c32c06c3310c3d145628a8cc6a9cf539c2d958078db21b6c6d3538d8b124e32c01d6ad25ca5c32bf9c6d90db633725c1c5890b1e2e0ab4cc5892d3153b61df94ed06715f7e3e3877eafbb1c8c96e84e52d6d5eae2b4853eae0f13742d353b980e24ee2977d70725dd5c4e0c797daadc30d9c95d56dd8b0e16ca510c5030b0e28849cb56a18d4209e42435689a8aa115aaa7d27d0df1552e0e381c900a6054aa3ec3232ab549f62f585ed08fe5eaa93bc4fd2a9514561c485150afe49f493b539b81a216b293ec515031e0e241949806a4ef5374c064aefa4ee1bc242fc6d328f9145642f851510b12a7607084f890bf0e2442f96070652601c0d997e694ff170cb444a598e4e169c3904a39824605ba512c56924cd217e6608a390dd65c4c42f96dd144a4e6c52c8a9d2fba2bba512d6dd071228e43759713065252ecbf9885f2736601c011802502f65f7cb4183972d4228945218a63091649f496d882f081251e4ac686d115c528962c497dd262a2894449848b105a52a251cc85f0a2a28e453f8d4f156a4e6a53fca392ce25a8442f96dd0a2a0e243948a7f2736359469789b31a76553c0bd9817260320f44499300a97352e42ad4a39ace21454b708389065228e29cdc38906525fcca5d98032a9e17ac9cd85ecaff713742514a3986ce28e29cdc18b27355f762c486cf28f220bc44a953f262a05ec1cb967aa9770514128834a98cb52ec95b485fadba152a28ad6dd07120ccc28a8c65031e15fc42f97fb0c3e5f7400d802d02a55fee2bf818f07121b04198857909ba128400e8153301d5c1e417881d07b94c0636c858f2e0d1456c0696dd0a2a1b8c632857f0a965feca4a95c126015fee0c7857f07125feabe8c3972e695e4602b81caae03140c2c392c898cb5b74b8096a1193e319432a86570646556c58a5701adba3304b508c9f18ca5e4432e8cad2e022c82bc8ce792e022dc2735ce6b09fe146c09b8b708a2b60341c4851529d315fca6e4bbdab0e17aa28ad80d2dba0e243948bbd0dca5774ac696390df20174a74841f2fa61454be854e980ba170c21683f504da18725decbbd19825b7466996a1193e319432a86570b1213fc19186db18d6323ca7496ac977b2ef46604a7f94fe0d5a5ded6dd19a65a8464f8bbd18ca13fc2c483230db65ab444987c710e25e44b8654b186fe52c41bd57fd8dae390abc3c1372f0d5fee36085130c3e006cbfd530187125f4c0c797fd2dba1b1c361973d292a0cc498095872f62541c2f75771875e5dc2c06d7132dba063c2bf83893042217cc0686c10af25c64c12c4dd094160361bf837b05de6032c11c40b256d6086bfe85eb300e109c20f86c1065e0cc410b84a10af1217e0c7857f10be15dac0fc1371325553ec03954f065e0cc4ac3581d8d0213d434c581b84ca1872c0cc2132ee9605e416953eb02b161438f581386460d72b89c859302659c4b508c650daa5c4ac09d6dd193d3196c09865d0caa3192b89c4ff06461bc443e87c7103621c419b83dd0b765c4ac09cd8f3023195c62c52bfa57e1bc264fd8110cba195464f58119cd6195c6424859adc22162c07c1c7039603e4059527d89fe49f2c06cc17054a006c018842cb0171a042d3580980a20a0ac03d7fd256617b2b50d6a10caa195c644553f89fe54fa75ece650caa3af2c02c2490be1600e2e485c72fa16006bdf8f0aafff0c8c36a835aaffb1afc2e4861eaff7054cbed530181a64c02bfcc095003e5f5a28ac02d0a2a5cf2bfbd7bd06f15fd62c795d4afbf5f7cbe857f3812a00a430f57f18d9e1b543688dccafdf1374ba057ed88461542bf5c4a32fd3137426f84b8afcf091c1a557e58a064b22bf1c4dd0b595f86bf08d490b0e34fabf0c58f0b1234cabefc0db05495f761c4861f038e072c00d81f301655f6e1c497b106f65f660f081c6ae5f4e1cb9757d786f60df404b97bcafab025404b837cafa7032406981fd28955f461c497bd0066062c30f56dd87121604b0396dcaf9303442d357bd865e0cc401957bb812a024c0e557b78de235ae36a86d31ad55dc61be837b012e1aecbb85753aea65d42bd8c1c7039603e40fe57978caa373abc2c48b2e1d5dd617282a4aee31c9c1d792d306fa0bc438e575986f24b2c36157518e4e0ebc38f56dd8b020e24b6e850b119e5a2c0c7857909ba4c042d6574187ee1282b9ec6c7065e172436156ddadba334e66986550cae3252669ccd30cba3a8ab90c26d0df15c3e2c394b924cd5b76660858107125b742c086c70d9e5c3c32a8657191216247b08c6b0de221ec93996ad18b15c3e36786f1110a2104a6a96a0adbb5374b38d7712ce15a9e0f983e4ad4332dc32e8e829d1b13ec3558e8cad33163c6ff55fbabf61c2aaa7c5eb2f2e17c2660ccc10cae195464554818c3a18649e3c4e3089d4c0606f81ef25a53c9e09593729d93108cac64e8da60214c272fc22326cd38963f183c499230accb86485f8afe217cb4e4a3b866e1f1c4124a21905e209c964497187ee1292352c53d0ad3))) (q (ReplayFast.packedGroup 6 0x2ae436986ed10fa01b43749157a2ae1c54389913d22aa0d3c299887087471a4c1d18ab894a301b4037869315721b4c5289118ad9f15f43814a5180de01b406c80cb14a2267c1b194fa94a31a4c55c8a5113b153ee0fe90fca15353ec03e4a51864655041af469380de01b401080150d265d2c854854711b62944b678367133e054c09b90a0ad9f42a4037806d0d264462854d0a913b11a4e4ec8693215329b40b088da8d27236c854899f06ce01bc035828700e201b489b912f0bf62ac437299150d261be2854c333215205942a38a1ca153267c010801514a2054c09b807100de01b485490a50bf62ac4372988b2c7f58fc30e53438cea5302903c72d062e1a6a895c0b105992ad653685eb0812108c95b8a508747228406d807100de01b403580610046186c96a86610ce62afc55a932524f20e5c0ed89d9073a0e8c50083832d9e1aec1bc8a6d054a166490382a7062e4d0c89556cfabba5b3aa44c3872911622e2e1807100de622ac8ac07100de186ac89d48d053a5aa2c88c4092cdf139c24347ad84061eb4b375705871a5c123a7c4c10e9d493e2c2924eb0b71c94c2d5871871661c2c3ec57f30f952ee1c994baabcf0e1caf350ed81d643b2b64c57f2d9163161c298c4a673019c99c54eb871e53aa53fc6e514fd51b60028011098e1194a368440911b180444683da9c4b11a401e807a856b0ad4a9c8e24b21f016c95a814e862b0ebc1f283152ee16436026808695370e4454d590bb0661f5ac84c5eb17ca561ac83c3910e05641602d842cb207041c9b859018f1250929c8d3910ddd63fe0989372a9271a04a4958fd85d6548ac7dc3b3076203929d0d3a10d3155ae2e1956aadd7162497653ab81565baa4a8c95107264a1c12385ed0d7e4eac1a558cd812a02642bc5885812a024c06480d331095fe6185867f0d39528635c86bb025151361c480d301aa0ee4bfc495197ca1b1c4a8839504860c4cafa96390be217b416680970d7e1adc2e385c500ae02acc66944d2942008450940f781ee02cac7cc5c7084217aa3aec0eb0eb963de2f885ed0b8e10b2aa6c0e92a9963d62149804b19b1cb4c6658b18c221b0a4a8c6c7071214542e285eb0bda092411b85530b0210847b097d312a2284ebde98b092a325440b2865d142563ce62f865d1b0d6276214989cb1631604c588032add3033cb7458f180b6054a76cc6971db23bfac77c1e1038563b62e485ecb1d700cc0c597d6a503094494058e3872607340e4813f31c563a6abb8f9ab1cf19cc32558e58cba195c6f558e3812a00cac70c095012e0dfac6fc6ff0399637665d869cb1870264c6158db8b5658b4c6cc1ef06f5635e37f869ab1ab4a7c30d56c9831a5b22c69c5ad0aed634617282eb0c95633e0668a9cb19b6284c65ccbb0d35632665d98a0b18f01742f5540d80865032c62c3290691630e1fb8032b1831b3ca5b58bf821e059a927c4c9249d100e201849eb17b1f2419b58798d821afcc3c585f819a617a940c393250162eebf18578b1730bdc34758b7830a071c0ef8128b16b1b6ca6254a1842e00cc27c80db2941615ec128578adeb15fcc4385750942063410b4eb7b0ae5bd475b534dae1a4d34a624189831215d2c58c14103165f6ac50c6a131421a6a940d281314a62c2c59c2d1110162c609f8348b15f142cc4358ada4ae584c92f58ab88c211b47ef58a98bda1afc2e385c90696629e09f8032b14b0cac1968032b13b0e4c210989cb147015c9d44cbb819e03443474cb1998a32ec2c38cb0b143136427c589f89ae13e2903cf7b0a764012895d12b0a76481a577c6cf15dd1cc63678730aca3019cb28589d8292626ac44d8892f61625e27485b89db3163c76c4ea79d4e625ac4dd58b06960cac0194f019d22122c7805899957e2aa42c38a88b12f3aa42cb8eb097072e0c5c88597170962565cc98938b0e2e3ac48c6e90d85623e2bf81890af104763e988948237046c08e86c2b0cb1b3cc32588d826e4bd2c45c6e50c3962260f181c6b10f15fc2b9588583fa070ac2ad4dd0afe127ab64c5130ae95a6e1ca85c5053a192cc2a96c9031e15fcb4d93b506f954fe1ce953eb107140c2b058558d8e6154b64c29d0b8a193c32584df2d92127aa0fc3ab283d62061ca80ab062a0b22c1ec389307a0d1a2b4c6e10a06122c2cb92c70ad2156ac3fcd7316b60584702495182ca2542c3ec18f0af161ee06780cd077109fe111827eb0f3101cbde587787ea114ac3ac2872a360a02963c597258d61cebf886ecb0e30d8c998586f85d20ee2c36c39d077961ae1cb9512a58f140c96354d9a9b22082c34c8952e49619e36c855d0e11619636c86db1b59618e1ce9861a6b25c92bd5c5032f55544636c85970a065444384585f81a216bac2ec389076e061c1bd585b876a1a0c38e58598cb63152c2bc4ff0a063ab2c2ac57f1ec1614e32c8c88b0a3196468b584f8cb23252c26c3972a85612e05981c8acd71734b35581b8b9e606ac24c4ff308f165c14553818db20584b56855da70214fa145c87d10f620b4939828b0ab9611640d9300b08705ec42f53778e5a4ddab9dd37d2e762252c20c161220560fe11a8245006560f695981ab069160ee1dc82f705e6186ac1cc3230db6216aa9fc5892a7e4e1497658378cae3872c1accc90cae3c92c19c7250cf6565434d941d0d3160c63f5875499a3) (q (ReplayFast.packedGroup 6 0xc9c3ef827f11aa161c468427f8d9a23f437888870fd21bac12c806f00d60f1417d836b13ea04ac13f97488fbf1bac3ef857d0a9926261e2893badb616e23efc7df06a5245e11182828fbf1b3419386f1110e1fa41e28885108216e40798061077e0b540ed84c30d72161443e87950fbe15d40bd857302ca03740128761094224ec48b84b7034924ee35c85852929245e1cb858527ae24ec2c789168fbf51fc3ef48fd86a6161419386eb04b21ae44be926d10fa22144438795103621043f489d5137626542c38999077e0e5ca4a88fd0b7227640bd81a5131215cc06e802527ae12824c4c57d131e262425a92b693b31aec35c85750e020dea4eac97d01b603640658705073a0ee40fe836b234127364fc839d13a126a64628326934715fcb894921831e240e1c4837a86a70d4c19348c5a71249c244ed26709121922302c6eb0a990d86a4b851484b3096419389d906a71b34a56425986a60c9c4ec82590c0a0d823efd49511391aa62bf92c48c0b161436686b90de221f43e3881b0c0a1f7c46d86a9002a00840a6816102ca230497188a70afa14c446284230cb2238246dc9d111a2245c441c32331fd1f7e35d80d90042066495746058e4e0e3c30287df13a2161c4ea47df8e4e1b341c786050d5e1f7c4688a672e56585c52447df8b0e058446a46058d5e5782301c531084628a432c8a7486c30c9c1b08a6d0b0a0d4c4ec86cd0d72525448b8693064663fc50e436193b20c9c938887d1036163c536858506a61abc35c949512760d849848a6307e315f47b0425986a60c9c4ec86b904b229b41f8858f02ca280450e85f5a4e222143c1887d1036574c531857d02ea04ac29884231486196456943f186a609645368585064e1ae450e949501b2032c0368021002a248448b43618262287212cc35313b20d844e883230dce29dc39387050b0a0eec366807100da1bc4aa1888310f60e5c3ef87cf0e420d7c330825907e2240c30185f522950fc60ed81650d4e180c26683f108821fec3ed83a68c07059450a86cd0d6e01c4036912f0c06188c93e8a7486c31b9c1a9832713b21b342c3858d0c0a278c54c832324e2550c43d87cf06be236c27e836114ad236e16f882302ca1504105873f07e6513a302c3270b0e27642c283530d9a1814378887b0f9e208c2a088db06460d7c481c5ff2f81236e36686f110fa206c4ea86a98e4e1abc35c8383292a240c381857d2dca2732302c3270b0e276437586a70d5614cc30283610a991816038806d0e4e1b3435b80dd01b227540b2912f24e2550c50c8883072e1f7c52c86610c06188c93e8a9286c31c9c35788da86a70c9c357899515621c9c1a9858713320d8427e88db131d0d864ca8353156227644c385850e4e1b34378887d110621ec3ef87cf156a0d844be86e713521b3435b806f00da44641af83590d520e5c39086610c0a188c93e89a286c3208c366854112fa1b9c4d4806d0c0217fc2fd915686a72ac44be89d9132a01c4037806d06a60d8455c911e957f13f429e436193b22ac41a9897d132a1b34378887b0f9e0d84355853706bd0d8636689d9132a25f4378887b10464b24459435392fa1b9c4d489950d9a01b41b086010bfe17ec376887d10f6455c29b83530e7d0d864be86e7135201c4037806d157e1c4c55c8360957f01c40369149157305844594ab1864e265406e80d900e201b42d689bb0b1e2ac455a914895630c9c4ca89bb0b1e037406c85ad13b201bc0368ab12242265455ac8b302c225f2558c07100de2ab44d4861b0cc21cc2556c6012d992a3e03683552269276619389d9136a26541ab86e30b1e26ea4ecc9d90a9a0c9c06c80cb004200541ab86e30dea29b40a98a1d2bfe498c0fb8a798afe29e2536c3273132163c2c48a6694a305945004a1d91ea163c46849d9864e05944ec83570dc6151c500ca150b1e288a4ecca830d5e27a447881610e5a267eb0b893591e20364065806d0042005449a8921829a07dcaeb48db8afa565a450caf30b1e2a0a349c9d10b1e27b22ccc72d062e1a82193c32714d90e8e8ed853b23c10d3e0b98fa8864f0c9c46d816113b10c9e4ec806f00e20c9c558861b0cc21a4c2a688db15721b4c378887b104649cc0b28a5101ba0364065806d00d600541d188a10dce44bc7b68287157e16b4b9292c715de51bc2cc8a01151e0b7cae4830f2d1603a405781f720b10c9e349854d15721b4c378887b104621f440d832702ca2874528807100da188c2fc85fb155a45342a08543156a13ec28185852b3a0d3a450c6930a9a236c55c86d30de221ec411927310fa1f1c06e80d900e201bc30d866107461b9c55f85ad2e4a4b1c5008a8f06c65a2c4cf956112410e8e03780712bba58fa1a7ca8f0afa15ca193c69315721b4c37688870fd222143c1887b10462944036806b11b627641d18ab104ae5954300843f2e96517c355834f064e14fc93c8585157e5d445008f7b02ca22840309531215200e40ba553181de0f0aa2fc3a31562595421f8a510bfe276412b86930a9a236c55c86d30dda22143c1887d108e059450e806d10e213ec2838503151e15f4c8a945f02ea04ac298847f22a5517e0b28a1d114201c4035806109ce622ca2f90a9007a179c5568423090d517e01d953128bd6456036806b1ef5622e0788176ae970e8c558965514a218042ff89d90d26) (ReplayFast.packedGroup 6 0x49cc350869b0cc21c2c1cb898f0cb62ee24c7c38d12fa041c0fb81dd06fa0a744c74999933e088c1238bc913320cda4cfc31b0e5a58e4350869b0bda17c426c85c50d1e32ec17a828300a212040434987930e2ee432e8c0493330c8c5ed492586360e0c492499587060df41f281dd3205261e1c6830f130e309c4928c2d2b2630a4396869b0ce6263e3298c2a924b249419383690e560f841f381e10d421a6c17b9902930f0c3c1c6870504860b144c38c2d270e17b42e185c51852189c5fd94c90e5a1a8427a8766930f5a141b492690501260607984c3265125f61c683170e5a0f9249ac05d3185245e2c297d1077d2446b0a92f891b71b6c9a648d58c0217e491148c185a659f245dc6db25ae4bb245bc2a1052e1452459c1dd012a041c9a348a7837e516a450c0f309dd223603193ac8c0703cc18084ef102e1f0a2ffc09705da03922fac4c707de110229cc1d927fd14ce2428103313d10fe8ce919b0a7644021a9c5c50c95096633a869a841b19d432540c18afa59b205cc72700c30e3c19a401580c2083406c80cb00de096400a81fd2bbe46b405c9186802b096403088d10182083406c80cb0e4e0054aff854d24c607dc19ac6c928ad096606c80dd041a0cd4393825900c2030454183530e3e169c4ca89d10daa236c1c7857f031e0dec35a959686a72a0c4ca806f00d60f244e886d5122e4dd200ac20d0e4e008400a814d02a6591cb0b433586d60306030899502ca2854468820d04b201c403783570e46161438f85ff0a8e292409b92bb23da430c85d90b1017317ec96a8a7680c30184106825901720d5c39185850e3e0e5c0608259064e5d444c085f5077d030606081610e4609641ab85850e3e0e5c19385870dc20594191835d0fa21f4c3e3881b0fca574c19a9751077e27ba19ac5ff0a8e2934971825906ae161406c80cb12225d440fe95e881830d5c193858702ca230446a85ff0a8e030419a838f14f10cd646588b3114e5c52060c3270b0e235406c80cb00e201b40fe95e9114e42ec29d909c8173018405c88b311e249c443e87c701820dacb86822300de01ac14240c18a9a0cd42be80c0866b083412c80dd01b2169cba840c1866a083205cc54d00c2083405c80c106a60cd6364833486a70c9c06e80d9019615f42c0852b0b4e26640fb858714390cd6393959684170e5cc0a413581de01f2060c20d00c2153405c872702c21b244cf80610646083405c872702c2096419392712a8622141cb88410e3e02f62c285b28173058406c80cb00da07f41b5910280c301842c2835280c3083412c9751137e0d4c06580d903fa22dc0b2807100d6018429d8fa12bbe05cc85d836b0bfe2712030c353019603640fe807100da441c299853900d63d9488188b712fa180c0b28061111a0efc3f287e10f02082c0ba8135025a02e403e8749267a096c12f80c1087e42a205cc06d041601ac7b28071220e018405e80b901de096c88087a704ee1ccc87d83f3066a1cfa446c20d04b20e5c392871e8c0701c4037806d21fa14ec8c445f5930e01c403587e30fca1f9c40d887f108249c44da8547131e4adcc8885b886a70d5c4d489e8841b17d44be85f5064e037406c85ad041a180c4dd927110f649cc45083528beb0834301888d0bea0c9c37589ed0b1e1cc41b58661299117d61068603111a17d4450c20d064e180c2c787310cc21baca64836a8beb083430188f502ca288c938887b10461b4c37581610a9a22842fa8a6d2fca2aa2450c4fb0a1629b429f488d864e49c443d927302ca1bac06e80d90b5a01b444683531446153447a8161226a29b428585f4911b0c9c06e80d90b5a27b4038806f0b1e1cc491091e10cc22ab430d89e286a701bc2c7835326f9180e10689950c0604ac54492f910fa1f1cb274603841a2a2430194af064d180e0b28a150dd629b42a6850b0afa180a2ffc021002a151c0a9420d841a23441068a8306ae265419385ff026e223452445ff841a2a0c4ca8a8904b217fcaba820d1512265454183690bff274419189f9139a53b2106c327041a26d44dd858f06ad083610688bb04b20c9c038806f00da27d4370832302c2059445083570b1e28042a38a6309fa04dcae990a52142206439f85bb0bfe187457148a1917627d40b0820d01ba03642d6832700e201bc036806b004a22842a689351452287489a8f792242452485383d9026a44a4b45849f22aa03bc8a885fb28e127d64fa89e8943b01b450e4a2981b2032c03681fd143b47cc8608a1982e644324fac3270d260d5a106c327004200540a9820d114222362a38a50841b008400a88bb02a614b40a680dd01b216b41ab8af30aa211644f486d9136a01c4037806d064605848909149228a0facb458aa30a064b1cc338825099e2234106887093ab1b6496b937c91770c9c4788a1d06ad1f7e360837a86a72a3c8f0427fa5c64b440d1425984b209fc1a983570fbe22ea38bc6bb0d72063ca4a83890e2d1f7e4f480d9019601b43ef48fd873a539245dc27f06a60d5c541435384fe0c9c1a98a830dc6059450086e304b20c9c06c80cb004200542a386f502a607f4aff8a1c86a7096413f80d9019601b41a989e90fbf23c40fe836b30810d4e12c83270b1e1b8c4f680d9019601b40fe8a1d02c21bd4881427f84b209fc45d89810dd61b344df836b06463c9c4fa427f86a6))))) (q (q (q (ReplayFast.packedGroup 6 0x5524576865315a15b3e0158017148210cc24588cf154d5a7e57a8ad101ae034c0158017157a5a7c2d588cf148210cc53096cd881e3fd2b4fd0030b1e2a1ab46c57717f22a9ab3ed2bb25fe035c06a802927ba1a3c134966da00e17e47e0565581a6009c4f288e902da3dcc0b08a7aac9f1bfcbb756478066065cbeb563f8b8a00bc14e8331291a504495484df032e127ab0bc09701325042b0ac29d070e579c16580fb016157fe1c8823f058957e617b864a964f03fca8d4af9964e2d0409d8af88df71bec35055f78ae24a3a9a5c6d526965c32af4d6d50a29577698685f4aaeb19645b955438cb23462492c925185d54f6986807eaa63075cc5f54c581e23892a57c213126952b609c8572a7231b549c8545f8caa243aa2dc6591c69515e0168268a89f196474e543f8d061a6aa1cc4f72f4950161ce88baa7ff196477553ad89ee1a829c4d8cd0b4d4dd65c1989517414db633a93578e465d9c8ce869aa69b078c0ee9752a68f02ac16653298d920e54a2b52eb8d0a185a96ec01b28094b5ebc1833aa58b03fc0fb4a7f8e4629fc25c52c189ca63f2931c36b0501482e27284dd28cd47ce0f498d885ff018c17f47bd81de1ef2192c32506711ef60798fa485ff01940348f72845b03bc168820500760aa417f87bd04592a4e0778a92a3db1b24b67519d8972507496e519b8b1251ba8c4c6d30b0e4b022aec4fd0db24df42c7855c81ef012c07b515f80aa4ea28abc5032aa10d0e02c8343029a065c1bd51518b96639a646cc8d20b145362c08530a28b19cca335129812e0bc4c815121a41617ec8eb511f85be098287dc2d30bf6288a853c4cf2d3d429615684af04494286074807ca0b7135422a4f6d8fa6209c1ae86ab0a813c9eafc9584991f457c0ce905a991b06748ae4c2d833a459a4b4cad112ee08a44dc451d925225a4156915a808342d4857804105621474876488b806e222a050c0370141059e089816698571714c6893ca980b13742b895b497f3400c2ab8ffe97d7155426e95b4979315540cc4bb987f610ba571c47528712ae61f784c708852ad601b807a9563134cba04aa380322a8a556c1ed02e12aa6047808d20912a8e017842e953304043504a9385a20c0a547cb31165e163c59d4a7981fe077c0fe4a7597fe2fec2c48bf894db5ec40ef81c694cf01340a94a6381fe07f252bc17102de033400c8086949b136c1fe8456949317e4ae187af10ae18b2511d475088626660058959802222224aac6570cd9254e4f785790aea5fbc2f7477780ca019c1af4735871a0c3c16245078eee1cd428298be88f704dcafb42259332324c64386d308f6311c1128c770c52189c6468c8f2c72088c9ba8c5884570bec1e242259916288c112822b1332324c6438b1518d649c444387e9110a21043c1887d103611ec62384592ba60efc1e28c8505aa141cb6e8c890afa14c4095817900761766077935700f9141e1128a2304561af42f585e1191908ae4cc8c93190e2c54938887d0f8e11ec62386d32e920cdc095813702620c846428bb30b0214c42858c8b2fb6610c6444225944625544ac831b0e5a089464686c70bd6532435086bd0d7e1adc27a84f70706507cbac4225962a31644cc8c930c4611ec6238a49045608942ec8c8702c211ec62383231332324c369895712a649c4aa1887b0f9e0d7c16f825d0f4e5f0428285070e65292623d8c4713325e346494a2985ea5872511c9991926288c6478623191a108c6428409190e5a3495b4a2388f6311c5118999192631642118c8d0bc25e32511c409190a321c4cc8c9312aa2564c8589111929285625f84ee940301741294999990e266423d8c471402321427e8b1518b204dc0b083230dc2285419c8c950f8a1b8c39187cf10460d74105853e940328046454a1586460da458a8c6b02c260aca624a018a8e28046478c59162a0584370847b188e0c8c4cc836918d6285464a87d7072e4bac1df4a15873a2752500cb1513321bdc63b847b188e17cc36e8625087a32341b498f918b231ac229832302c228042f6948b0b7628540b8910703fa4d44bd24a1588f6311c06680e131425dec17d83c50fc61f943e38871104e0ce42818543026232242c298af1765280662c847b188e088c13b934d0d361a8464a86811122633c0b8910693331b1423d8c472576325439486f90d6e1b9462c8c8f190e0c8c4cc8c850a8e31dc58a8c8b0c4a058464689d50bd60e742948f6118d526666458c8708f6311c62c92bb192a163caea8b1488f711ec649872908f6324c4cc8c8d06ce4aec64a8c590df21b946478c870c4a31dc2a38c8b162a32142c7816109fa619c9c08661299231aa4ccc367048e26641a386ff287e17b24ccc6bf0bd911ee62c847b191e188c3138c8d18ee4a1c2048423190a321cb0a926c88f731644aa89592ad632343148c7708f631acb98990b192911ee4aa895907160c6cc38836326ee078423d867b0ce63254194983d133111eec17869d09ea0394179861b08f60a1a4fac385069527be35e85750af21014c1249c5aa7a1c324dfc82110361fa441e89889377137424f4999872e0c6c99889990d3a1984577499983c24db24c7c5cb0c31261ebbc86770c9124965f5892517d6261c43e87c70e0a263c4cc8c26931f263c5f549b5893a15ca4d4c363047e4a824c7c31b0e5a30b4367898710f6) (ReplayFast.packedGroup 6 0x3d4c7aa8fe714e13d56b0b8fe70a293d4eb0b819b2d563d4c04c80971f4618e47cb4f53812602547bf94d31fce26cc4b982b51e812fe6063961701ae035456d868f0e521a6a404c0d5018e585c06b868f005209a4404966c95b71ca453d48098bf6202253dc5c30dca1874b90963894d70a0cb1c826892d329ac4b449cba576032400b89ca94d7025c04a838106fa1aec35f86ff0df209ec2f649cb84f6021c24185f092d3585c5768a8d1237024c04b9562818f035406480170052031c48d808714d609a44b489cb1fc2534c7f38a7a9397024c00b80970052534c4e58253158f0e1c16449cba9a626e422c88f3004e005c140926307960e0ca258939029a04c44e54969923629ac57080d5005209a413c831304fa534c4b491cb0bf64722535c91b14d62b4253dc25324c529ae04b915125d528b635d967e92371ca406b80d50192005c043891b06ce5b8437c86bb0dca4f74242868f29561a7413c83469237005c06480870e52035c48d92bb0df21b949ee84852741246e00b80c9010e009c1b4891b145a151c5334a2d81a6024c04a8a630385246e04b827d012609ec163836904ea005c064808708b2034c0fa891b0a8e22d248dc017004e0534069816d1396241c494890111f622ac48d822902c2427a4e5d15b216242ec2fd93410c62215c3d74949802e009c0a680d302da272c516890f119226340b095d68a3b024c04a81c30132432c87085e30a3a40aa41ac0932a2a20d2458c94912c222c44a1947d12b9279680d85e3204d20d60498097219a435c81690a521c5060615a8976818f06045fc80c7101217ec56389e5106a026404b864c93cb035406b80d3012e02544f2480981aa035c0698097012a20244f2c68f10de1afcb24838090130354014826901323f0c04b88091f9217dc3268ada818f035401482690132025c06389e51f8620247e485f728622b6a4f2c0d3004e17ec4f28a6b02da026404b954911d22b6c0b094f71ed129ae2fd8a7a818f031c2fd8ac70bf6552441ac65315b5031e06a802904d2034c01380c702da3d9a063c0d5005209a404c8fc3098e024c7a280951f02025c7db870500d2035c06980890226074441a8fc70e323ef416d85a70aaa060c3c680c701d603b47dc86951f8920d604a8f8103a202647e183ef098e00ac00b853b0aae167c41a935b0882116422e842f1f7d21be04c80970c9d20267db863b1f9106064378a6b101206047ae8bf901a6005c014983b2a8e534cb42896904a62a1c29d8fb490df06047ae80d501a6026404b809510de15ec360964890133d7406b80d30b5a2022535cf5d2db521be7ae967c9013025c404968d1ed12026b4685f317f20264049802b002e02547b18f3d1ef23dd42ab84cd03aa0fbc43782dd05a23df47b58a6b091e201c404935b0f1a110cad9845908ba3d547b8852d086129ae04c8f7501263cf425586951eed21be04c8f7507de02547b184cd0aae024c79e85f3011229ac24a848f095e21bcb678f7094d707542668a6b1eee201c404935b0f1a110cad9845d1eaa547c7b8486f81323dd40498f3d0056005c2578f71085e202e2a3843283033d742f98bf900d2026404980890056005c04b809528365a347c3967d21ee21bc7b18f3d1ed23de47ba855705b613341f78a6b1eee060424784af1ee211fc217418185b6155c4058809101a1edc3c6876b2b62060404e800d2d5d29ae03480ed26b921beb02968d1f0e17cc0498027012e02544378f531f1e3f4c16d8a6b0fee4d7c3c494f1284a3ed40cd819d25363d7a535c09920160fbc263802b002e110c22c845d085e3fea437c1d70be602640158017012e133429d886f1fa20b6c7d98447088a0fac22c8ff70862233c5354fb38132025c7e880931e9e133403480890fee4d6c9af876529e203ac7d982771fad21be2f98093012a21bc3fb878927863fac79f81132b614f0e04b80951f06044c9e14feb8be621bc9ad84cd03ae01a4044809505b6592c3b280eb01da3e147c682710d2a186a7c3c5f3013202547f58f872cfa3dbcb258feead1b034c013816cacfb035c06985acac97044c7ec541ba8363f84b25836aacab0c4c163564b812a59eaa0dcf5d15ea27ac9ec8fe1141d4f661ce8fda9fcf025c04a93d89fc3025c04a8fcd87060df27aecf5d28364aec5768099012e3f347f0867b0c763f9aa69c097012a0e14a6953c3812e02547c18f691fa63f6643793c32b613d4606980931fb23d24a9680f326a23d427ecc0eb01da3f649a88f98a8373d74a0d867b0c35506e049809704da09c41638cc6a5d7194c5764fad9e8e3eb41588fca9ebb1b9c2e592ea97f3026404b80951ffe3f3c7c58f5d2c962b44b3e870128365f54576863b2d3e401c38c8bf9154e233cb2a8a60acfb5a34373867b2cf95a36b4696cd319a5b6e06b80d30b5d5b3606a80d3012e025435c86c12cfa5b3438c9648ad9b025404b8380ad1b02547c580992d1959f604b8fcf01323ffc80386170c76172c576565594825b3cb66564b8dca4bfc37280971f9e024c1b3964b04e209b4b2a8fd5058e3ec415488b0ac9717cc04a80971f9e005c0148fc10c3a4d0435f87a726be592c7d892a904a5592e04b8fcf0126592c7a6565581a6009c0b68f73012e3f3c049827104da3f541638fb1055225240b0895e9ebb034c06496552db63d74b3e56dbad3e)) (q (ReplayFast.packedGroup 6 0x18f450781fd03864114095829313720bfc0c0463d818e20d449c838f041e155455e80d701a60254a69944b1fc20f2c1d78af50b5645ca107c0c7106a083a149ca412aca1964abd8ad0841f24e42aa8abd01ae034c00f8099012600ac00b8097012a534c1c489b931c25f5cbe9944b13d60c841cb83af079e0f2c57a85ab0b124bb445d92032452422c8fd8895284a0aac2ac98390f1e083c31e87b7052520d606380d30192066c0fb883529a6066c4798027002e02544dc814d12dd20d647980d30192066c0fb88350aaa035c01380170aae534c4dc814d0262169c8604835833602640498027002e02548b193e329a60532304c31304a5147606b80d301320254c6940c7818e035c015845701ae00ac063844f2d0a28f428e855529a61b1406980c90126009c00b809512d2151c0fe81530386160c4588fe7070e546228ec6e501aa034c0498097012a1474304888b106a3f9c95483b90d7e4aec30c827104da0b1a41ad4d301a6032404c8027002e250c4b0851512e6233c0fd815511f6257409d915b217a18ec86246098a3a031c23c94d30a8e034c06481fd0126025400b802702a6070c45a867b121625ec4b1895f25ea257228ed4d3018e035c06980c90126009c00b8029012a0a9c4b4860908f2151c89d81fd02a6070c45a85eb04a6147441a8a371192243c4c68229129d25a64b480c693870ab415590c892d311e4bb3493f8706638248fc3130d35242e189964f2aa5241e01b930d2141031ea6980c69117026404b95ba8f8b1aec35f861682b700dc31990a110ae1d4a063c0c7120e26e44f5832300c601cc069809901260224013801711e605b44458939029a04c497187c50f9e247c7f0893f0796056c85190db20464374089890a927f0e5c04c8093012a55dc4e5848d22b642744e183c927c60744c5990b4923f005c013814d01a605b4064836b03ea63a2445c88b123e25a2445c19b018e241c4f580d3004e05b403980d50126025c01483bb1fc20e3ca2583cb079e0a1c13485f3127e47e48ff908505a20aac445493f818e241c04c8093127e44c4aa6903c927f23cc0b08a8682b7018c04c80930112025487a916f209645b40ad890b82c20fbc074803708ca51b485449079216241c49f80d3004e05b40648093002e02540a681f5139622ac24684651186151c45a90aa939742ac0b990f292df04c48554907920e24fe49f89698712512a49fc90b123f034c06481fc9237119487249079216034c06481f5120d242e06a80d3012e0254ac78fe10d761b8cb244907802e009c0a680d701aa034c0648907116a566c4678093012a151c404890b1156246c461490b813205cc50c9109220e155c4b44907802e009c0a6809901260254483848d27c603540498029203203a401b94710be617ec13490b0920f005c013814d115624044b7890b012e0254483832306721f143e587cf103e272c1cb839d07020df449f86c10e025cd4c668809123e264c48a49cb9386026404990bb2032553485e49c38dbe0d6c2fd90ba92df034c013836902da55da4b4c4651435253e09890ae92371194246480981ae034c315c8cf0b4d0f1e2fd900685ff0e54a2542fd833a414a063c0c705fa0bfc1e382792c710f1e18d83c72c7209ac7a143c7ac721f5c13b8adb13d6283c9ec8af485ff031c17e8097012a0bfc53883810e521aec35f979485ff031c06480d50c560bf41e396170a2a534c17f802904d2034c0498027002e02541dc880904ee05340fa891b1f3a24b248dc093012e02547ae894f0bf63f3c7d8891b1eb5253e0498097012a3edc7d58f5912370ab47bf88fa9013031c17e82ff01aa00a413492bb15c23eec2fd8fde878f031c17e82ff012e02547f083c7075e20241bf462b86260bf217fc097012a0bfcb6286bf25510bfe13c827d063617b435f961701aa034c04b809507020ee495d891a85fb031cb0b80d501a6025c04a89691ea60bfc17e862b075e592435d958f12372a34576462b85fe534c1cb80d501a60ee44e580d5005209a4049809713d626e44bb8ae10dbe0c8c931822304f65c343e287cf06b617ecb119084891b458485d42ff8126025c56342fd818e246c4b48f531eaa0ebc4a780d5005209a4b0b80d3013202240138097012a05b47a889c312de282417e8fd51fae3f2c7c28fb91ed6131c16c820903a2222217ec2ff018e585c2eb80990112025c04a82fd055612347c18fd11ed218ac0e884c72f3d282604c80930112025c04a8f471e9e3d3479f8f491e8a3cf410484c703a2572a4e1c0931412270c7aecf4d0bf63d12504cfd50bf63ee24e1c2ff0132022404b8095091a17ec7db8fc31f023d9c15582d1098e434a246c2ff0132025c04a8fff1f9e3e2c7e08f7305b2082415581d1022625cc14796630f6a12343c68182929f03540148f5304d225a41cb80c70126025ca698f55075e270c4c28a0906461b7c48d8283129e088c19b87c50f9e0d6c2fd8fcf1e9a0aac7ea4f559ea625a406a80d3012e02541dc96491013202435d958f15c13d4e063891b15b625dc32e8a409e8703540698097012a576c51686e72c912fe67d68bf91e860aa47a44bf985560ab47d7496992d229c6063961715da3f9c5464969818e25a47f08a7115b62824404973501ae034c04b809507020df43608701271129c6063896917f25cd43918fe10d42) (q (ReplayFast.packedGroup 6 0x1804267935b0f52110c00883da976b03cc1708463214d2ec62fc8af71623023c0468b0da03e2c261ba901695ef0b4c033888927064d3c1008209106e0a9c80f866d06da0dd431a83710c3d25a62fc8ae112d12bd626d80710bf20b4ca7f901f26821ebc430866d0c6a5d6a576c27b20452b9e81685f305a62b849de84c1098a130c8149033205e255480c4ae180020024a28495583c613840389031008219fc4aa80e495b7024425f93bc92ab40c407f8f3b0c2640742f981e31e622b6c8128955202a5a4c1aa9027223e4cd4a344adb89c22b5e38c93da95a3075c08f901492ab05b4ad181210c1d1f0e38285ac8f770b5c07987bb060217dc26087c310ca25523e1c2d701e61eec18085f708c2214c32d862c8f7717dc23082d701e613043df87bb0f864d6c401881703ca1114a31867109e60fa41f7858f0c6a40acc12902e954f408416b80f308c6429c80e8aa7157b09b48114aa7a04240c423182d7098203cc80d803b00fa1d243a98803102e518c32a88a09543133cace9032951b19646914a8794ba2c7c32e8b6c94e3196cc274a5d8cb6196458a4a5194a2272a52ac3132bfd294632d8c12946f323485b4a31ac3a0a2250dd26d1b95253e1c3894e9433286415682a92075286681b82ab2229285632c8c92941324b45c049cb939628245da81371761282609881331891272e58b8af702762c3a0c4c57f031126aea8a90e2934f269c87484af2059269e25a84a92055267607893f512dd263e018821d0bda10ca4bdc3eb03c925ce00d80b082ab016c0aa496f895228524b4c2e12779258e30482ca92c34e4c277495fa3e604e2337c2dd0cdd25763728673131d003e0078440929f4aa40f3837892872c2460a8137179924fe14e82c892672bdc32d8b06925b2c34bda8bd09253338463082291b75245688791b3231d243e27f92f30ab516ae637865b1c2914762d5851d01c90f5608383d503c607f2485c103321918f619282ff0c79240659f865d16212326c6886790d3518f626b98cf0b5918e632c8e28864b0c94a1986390e521a6433986610b0a0bfc31e88fb0e12226442088c891f71b64bfe48c98b6638b432c8e52906b196c32c8c768c7b38dc32c8e5a87a74b9c4c9433fa4b216ca192c7290d3219dc9cf86a1064a232419f81e92f150cfe17f85a5064a1ca434c8677273e1a8446495230c72161417f88fb0c7a5674322856d106a16b406681ef067e5d1437c433f8a5a537417d82ff0d8a1bd41e986c3067e09dc189948b2a76070c48589012bfa35f432d8c56921737745ff8d811a222d9409896f29203375432c8dd891f714a42a548e989fa218ec2285188c731ca435088630c72040446cc051010d18e619287290d3219dc9cf86a10ce6504c31c88631192548c46c88e588ca11847d248d9864a1ca434c8677273e1a8433994130c72218c464952311b2118c7d448d9864a1ca434c8677273e1a8443188c92a464712431c7290d3219cca09863910c6439c445924b08be4042445c46308b63ff2431c7290d421a6433994130c7209f4431922d08b64872431c45d08c2486231cc639064a1ca434c8677273e1a84431900521ca2324445978a9193005c0159617101210c2445c63903c646fa431c6390e521a8413e92228c731ca435086390202021c13e8051242a119c90f4639808218e439486a10d324e7c33b83252a463e8241ad59d0cbf536c215463d8af214942a54639864a1ca434c8677273e1a84020952308da46ea258d00f08ca494a192c2ff06ae294419342ffaa9219d49b695c109710abe23a85ea841f05241c985812f75031e04c8097012a0df41c087010d8215e2020c2af11160bfc4458041018e083c46794d3116a0c9441a8984864b007c37583bb06d642da107c20f055f024c04b95450c79083e15780411116031c0138017012e05344d3820f0c4645444d542af8082222c01380172c2e0abc0a6820e855f55ec31e420f933a24044c689b3091623a2020c3331116009c00b88fb119e083c0cd814d11d223241078131002e009c199819b029a222c474915b012618e485b9019055e12c4431865f0ebe21a40bc8f570efe09ec13e87c7064a0102431d15b0126406415780c70c46178443190af04da42c231cc1310c712326063809711b2232424588ef2c2e2392474c099012602549f19162841f222c0498095041e585c47481c328be24ca474c3331116009c00b82ff0299083e199888b041e0bfe17f863c841f025c494820f22a2194c49948e591ca454431188e891f723ec199888b0126025400b802702a6070c45a80c70132025c485943122a2243c36797172e92178452a490f818e2b9c3118ad69217025444583330126005c0138153038622d447d80c72e2e30f452e48fb818e0ccc4458093012a005c0138153038622d447d80950666024c00b802702a6070c45a961712165c5c52e490b8666005c0138153012602540e188b50c73242c31c915a92170264049809527c642b247dd717122923ce5188655154122c6aa3893f0a2a1afc437488b81a603240fe8835aa8e18f23c7c093012e5082304c0170052182231eca3d2aca0892107c0c7125a188c49441819e4e5ab2063c0c7030218f4553401f919e007c049802b004e005c014814f041e054a31ec8cf0a99083e2bf98e28303031c06980c90126025441a8939041e) (ReplayFast.packedGroup 6 0x138c81484df20560fbc272902f09b240b424980c5021a00bc00c8021004e3cc42f9903108c2110c3fb87892f7a56c47a48127202d048e01382cf0042124c0178019005a3cc4bde81231eb309a47a4c60b3161048e017802700420064bde8493059e0434016825f0246144c0939015094e405c81582690be6184c81484951fb24fdc8174495ab8a4b0c1c04493859e0084013802d04be407416982d92042407c7a4849306320a92249d01d05be40947a482e12066124c7b3902e8927407416c901f05c240cc322902b0c6a0b7c8128375202e3d240108f59205a031408685572b621e44406849509260fbc7d795149e934074170903309be40ac271902907de139481780211eb240b416c901f05be4094062810d06ea405cad8878b26b63d447a44f5985c240cc12f84d91eb13f1638d86b70c913dfe2fc82e104ba1ebc40b88611efd3f0e016825f1e8617cc7e1826520393f0e7e180290046097c7e2808f0122407c81582e509b63f1e7ba80e49f8b0b842628fb1040222227e1c029004607640eb902f20324094270952682d30b8429d860102d121ae2f9861310d640a27dec4c505c61d927dbc2eb26e121d680f8533811e4f3a12fc87504be14cc8168f8f88da40c212fc533205a097c2618f8f205d21d679d887520520384066847d1f46113a57ac47d089d097e80c8533205a3ec457a8fb7203a073c12f81dd03c23cec80b9025011a0b7c9de4fb181e23ec257ac5f310ea40a457a8f3b08fa21d481480e1019a11447d1c01d010d2bd62f988752052073c0708af51f7a1144a6f83f52056409c0488fa295eb3edc57a901c9f7b17cc43a9029039e11dc813803d111a02447de4fa3807a223243ac8751f453e1e22d941890eb4064299902d09823edc80e825f03ba078c0f08f3b202e40bc81280f10a7621d2299c5331f61288e4f290188a6740c451180ef204214cc34a903294473e1c7db901d039e3f0c81485fb08ca288c57ac2df15ea40927e1cfb7203a3e1c0e78f852056024423c853320662bd48128fc3202a4f1c017816e9f870b7c1aa88670be654724b4c2e112d13e1e7c7902f099a40a42648f869f7f1914a1384a69f7b29348154fb7839e40644f281dd03c6078479d9017205e4094299808d2066408c138826d2062408480d80ef05aa00ec7d58fb69f7311e4a6f4fab88da3eaa7dbd02d1f6e40a423284cd11193ede3098fb588f2416a7d9c0ef1f6340644f28f3a86070b5c1814fafa27640a27d6c46d01e23eae261888c9f1f078c80c45339f1640c4299901d05c217e47c790152032078c0f0902f204a1c1c1aa82610f5e218433845338a663e8e80a8f8f83be40627c5c4cf098a132c814902d1f0f40ac7c2c479253d305629d84448a672bd42998f85011a305480b4f859e76409417181cf20464064138826d03c64084818901b205e03bc01d84d10e0e56bc446883708ca11ac23686712052409c81685f30b513e0e8108f8184e2408a57ac1e120311de6038804101ca53fc16782f305d2407c80e902104121de412e87af10c2505431d8af520553dfe17084bd09c2135426d8671205e40b4815846d01e22b6c2ca84f29efb03c44464f778c263d3627184569e4f04149e84c49897e0fb42484a4984e6377481049e584be14ce13a902284bf279412f8f772051097e299902f251a409c4f2901d2062010407f806b0bf611741f584cd08861ff49ad932f102a4d0480f82f104be40540ef93d13206137c816902b1e4e4084079896e84bf407481885fb251a409c22e83eb0a6640bc26684430ffa4cbc9a0901f0ff64a8c4f2825f06aa408c812827d03c23d34810425f84be003429c49e5a51a40cc8139031203a03fc52489e508b211742339029280e40b2524d03101fe013ca8d929908fa40b4624902893cb406c4f28a489ef31164235845107ea409a7bbc47d254e00749e34f4d85e2025c07f806b225240b47a680e48ef301042fd85f920524f34819426385da407c04782e720420bd48198065059e038c06f80f3098a1dac3b188610f1219b4338863b0e0a1c1c815902f0b5e15542b8901729fa060a0b4c2630ef205a2180c2d106013dd608290189ee70f249da428f85a20aa41474f718a763d0a7b5c1d903aa405480b946520313da63fa927b24d240a42f9844508ca40c27b3c1ef1ead3d8e811826d20352bb6576901a9ebb023c16d87649eb7130425f84c3098a40a4815902f2066026452692c112aa40827acc2d305b240849e0901e9eaf1c642d64f55aa1e041426084bf098613148109029205640bc819895514993d4e1fc94f28a6701ac07f928d03c6409c5318f530a6640a481683eb0982116c81880411892139407282cf05e20bd480f93f120393d4e23e94132d0a15427a8c46120613d3616980f309ca137c817902b2032024426080691b023d349ad876503b2075480a9465202d3d361f78f4988863d1e2fd90309e8b03fca878f3b1b0200ec79e4f4382da405279fc019254d3cf6078807c987b30f42214c49a51a409c1f590330f76408413c8c489e4f09f48114ddd8f7640c26c0c46308b63cec9469026991b0bc426f86450d1e12842518725006215aca4b82a486030aa41804c498bee409c4f2845d03ca30f6bd7862c8f730b7414887b90cd930560ee90188cd70dc4382836d2ce618d4344866b20652ffe047964c979b)))) (q (q (ReplayFast.packedGroup 6 0x167a14ac16920663f5480a81d1011a13cc8148065024640847d98aed0ed61ffc14a84df09ca1364815902f205a167e1f7853b1ea2110214ad0211f663f5480a81d1024602340328aed0ed620e43b1935f0c1e40743388355204a0bbc0b4903302f600bc00c8021004e097c7b3902f1612407c439860f203a082427990291faa405429d81d1024600bc382859f0aaa155c14a902a961313cc8148fd5202a097c0b4903320420bbc338860f203a0d548128f67205e14ec013802101ca3ecc0e88123011a0194576876b10721d8c3c4810d005e2c24382859f0aaa155c8158645094d2c2665d86451f5d2bb67ea90150c1e40743388355204a40841778169206605ec2799029005e0064010802704be12f426684c701ca40bc81587192b6e1914439d7bd2c9119c681082ef09e640a4010802704be19c481083a5204a3ecc0b490331faa40540e8808d09e640a4091810d04be4da429d902f09ca3d5a1d2c2ef1f660e9427990290042009c12f867085df3ecc0b490330c1e40747ea901503a213cc8148123021a00bc12f80e305ee0bc4812901f06aa3fac5848183099a131c2aa902f2056129c345936e82d3183c80e8fd5202a07442799029024618042678aed02d240847d98f5506aa0bbc812416995da038c27990290c1e40747ea901503a2043412f82e505d2407c812820906aa05a4439902f0f4e1e2492d818295db13cc814860f203a18047ea9015021a0084013825f15da039c7d880e5205a135c269902f1fb240aa576c4f32052133c307901d0c023f5480a81d1011a019409193830ed64cbc3ff8f551fa2408457683db1e760044002844702c24cfa7e8cfd5202a183c80e902309e640a426781d1024602340329383265e180413b95c320353d562799029099e3f5480a81d102460234307901d0c02219a335c4f320523f5480a810d0042009c12f80e71f62039481684d709a640bc952902a8c1f00b4307866b1f6640843fcc2e704d119ae3358fd5202a074404684f32052048c7aa9033204609d48188f3b0bee1fe27e5c4d70b4d3d56307802d05ea09a2335c4f320520084013825f099e1304819902d05ea640c80c460f8c1e40c21d2cfd5202a02340e8810d024601949c187dd0ec61e241d2866b02f92c267ea9015011a0744086812300ca4e0c3ee87630f12508c9f7866b83360eec0fc90188c1f05ec27990291faa0084013825f0c1e0bd43358671897a13047e8466b9faa13cc0bd860f05ea3e0c2f98fd5202a074404684f32052048c81182750ff23cea307d4a10f8a185c35e812889e73f5480a80651eaa3cc430784f3203a19ac80b81d1024602345849383106e1d8c3c48613206617cc086802f00320084013825f2f7a124c28981830ce219b47fe8635255a1c142d78fca9613183c279901d04ce0084013825f01ce3ec407284d5205919ae0928127092513ce5118f3b0c1e17cc2798fd5202a00bc1aa866b204a02ec0ec81d102ba40bc80b84e106ea407c9a0933d0e9240f2335c02f004e3f5480a84f306aa4094091860f0be63d545118f3b05de097c8118b0920420f24436902d1f620ee40328bff203e0dd480b808d11124ef49c1820308b220dc80d866b089d2c263078b0909c6048c7d98f550be6288c79d8bff203e3f5480a84f306aa40940178375202e113c0468fd29613048c7d98f550c1e17cc5ff901f1faa40542798355204a40cc57b808d16110bbe17482ef2042407c7d98bfe9eab12f42798fd5202a0084013802d04be3e2c80c90332a0a40741aa902505ee3d54072503d81021164227503ba04a53fc80f500b9faa4054010802704be5074084902527760d5480e460f805e183c22b4fff807a2674ad4902a92d30dd480f4861824649a480f808f1119183e7ea9015005e00b407184bd09c213542718269205e40b4819901d03b23ec4229845908fa25a479d44f39faa40540328123005e183c25e84e109b61354817902b205a07640488fb10ed6205c279845308b211dc4b7902689e7183c270902f1faa405425e81d909aa40b47d8810d0246136c815809126d201943b58817270620dc271903301a200642f9844b010e3cec818846d09e6163c338460f805e183c22747c3826a001412d460f9faa40547ff80c303b207448179017024a049c805860f20391de63bc90328c1f048c017825f1e62115c2f9860f04c240cc3d788610f8619c27ffcfff204a1164091802f0042009c23e84571e7617cc23c9019205a549c7d88f5b20753ffe22c8fd5202a048c017802103ae115c2f9847d1e7611e480c902d1eb63ec47ff903ba06e4074309869ca06f2b844334fff9faa40540328123005e40dc17382e905ca4074812901f03ae023c7ff87651f62511c81650378042009c12f8fc6a0173f5480a802f1e6207640e8902f2032405ca3581250926115a803cf8120393ffe3d493f92b4d3ff627084db205e155c8154feb8f161ea41048fd786aa096a576cfb30c024bf4576496992d240c27eac25f02e13f4e22c93bc8ef31de48184295894e18d414a4fd19f9e03927c1c021004e097c0738fb101ca1364816495992b2111a30ac5f920611836ae282a48927183430a86c282470b3c0918f83206600b4249867304d13f3ea8790189f073e0c24941238926048c8198f8385ae3e0a7e5d02f1f5f56c4815412389260b3c01682690246) (q (ReplayFast.packedGroup 6 0x17401983f507f640a432884650bee099c72e412380de097c10c902d269240ac09182e72051048e10c902d00de097c26a812285cf0864816806f04be0b9c81784d70247048c07242e7843240b40379031024e288c79d825f0082039426c90330bee0b5c7b58880843301bc09382fb04be40c402080e505ce0f6c81487bb043209a2173ca231e7640c40938fb30042097c18290290c26138426d9033205e40ac132816d05ce0f62182c5f314463cec0938fb304be1eec81984df0d0e40ac9d887fd0f8240640fe83bb15260c1480f82a725850f2631d87b885cf076480a4261807a0982093c12720410b862318f3c824f049c818426188d226720c6c20300763cf411787a30ea1049e80381270082097c2fc85fb206640a417593b8824f288c79d812700da01bc038901504c240748148465031a278c1aa9025204609dc80d8203007601f43a487f5267a0e8412e9033018a3dcc60a902e831b408c093818d00e201bc30d80db04be3dcc1e49595077106365118f3b00de4074038902904c2097c81282df0b3e1304811902d031a4062093c127206601045118f3b04be17fc173901d0c360b842d793bf01ca407c13082e9011e4d0481287a9088a3f5480a81d706aa3e2c81b444594463cec23590272d263e2ca97902e85cf17fc09390330082097c9dd82e7205209ac80d826108890b9e17380410042097c436844d089640b432380351f86085a323ca231e760b9c020825f10da40b42368f3d0ea2215431886418dd615422ffc5ff200d11165118f3b08ca00ec25e802104be51c403e902b0e9213743fa902f1ee211122ffc1272066288c79d825f05c216bc9df901f04c24d0499e87490bfe40a4267859e8bff288c79d8f7914463cec03e803d27f6409a2d7c2e10082288c79d825f01c612f4130859f205221b427084db205a40bc815846d15b63dfc0ea81db0412405c4b490248b3f1194ae441278082288c79d825f024e0bac81680e51f6212f427184df09ca40a4815902f276202443fe935b265e51c401d901b04d64074a9793410b3e409480f868906da0dd41b896728b3f097ca97902507720f3c80c4539806613ce1fa83fd204e40ac253c46712dd086681984e5205e01a47d884bd0422086480d901f05a23dac29943dba0423ecc27184db206640ac13482110432406ca86901e87b311b4031809105ae12f4b78888d2a2a00d41fa821687535a4c7c79027149a00f44ce902a87434cf43fa83db00220792181c4e71f662b9a177c5c50bdd098680c8fb320423ec4816825f204606361ec935082d3097c03785ff203e1d443e087491006018c02080e527760bd41799021206640947d984cb28e60c0c1d0866e824f04247db4123808240c2010cf31005e13cc8148169202e04940938021097a133c26684c7206640bc8158571094e190436187132c5900862cf901d075240bc279902904be00847d88fb30a7240b481080e320160bac17285a72066407c30095a72c6a19c2010c4f320523f5480a859f203a0ea48178169202e0084013812303ae406481289e50cd63cec819818d279240b45da90212a460f3cadc418d819e038c9ed928f07620634b5a41238b3e4074130902509e640a47a3859f203a05a480b812317fe25a2130c4f320523f5480a859f203a0d54130903305de3d1c091859f10ce4072130c2610b3e407427990290246180443384f32052167c80e86010cc20ea48178169202e00bc010802704be023c048892b203e40ac26e8571094e0394c2f86470c4109862cf901d075240bc0b4901709e640a4017825f01c609840478091203e40ac1788571094e40cc2d786470c02188449542618b3e40747ea901500ca048c3b287a904c240cc178932b203d0986279902902461804130459f8b3e4062338c169202e13cc81485550ae221dc815459f8b3e038c06783a9205e05a480b825f27be06342d3459f82d2405c0938125005a3cc42cf8f592065167e2cf86711e7613cc8148f81154d19c62798a49205119ae2728ad68c1f1374afb459f875240bc0108027205a4f2480c45398042009c12f80e71f62039426b902c87530ea480e8fd5202a076427990290a76048c7c0902120463ecc13a826d0a723cec80d803b00fa1d4c430888d0ffe17ccb13453984ea40c42328f3a8753406433890330c1e40840b4901709e640a47ea9015021a062c2cf82e9204a0d541d487d90a71167e3079021020a13cc8148671206618047ea901504be167c3358355204a408c1e481f48ce3183c8108fd5202a076427990290a7605a480b8123021a097c1758f8305de4da41aa9019204a0f3c082818b03e90bbe0b49017005e0bba14ac6010529183e7d9859f9faa40540ec84f3205214ec09183a59e8e0a52177c08f0122407c81584df0c8a065c2534295a8ea2664223416989e640a47ea901500ca048c04681d10c1e40743389021052a3ecc2f98169205e14ec266876b0ffe25620b4c671052a183c7ea817b294213cc8148169098e40ac550861c82d305a481983a5204a1c64013867120420bbc010825f1f66167c0728fd5202a07440468065024604343b1878903061554c2f43a58ce24084307901d1faa40541aa83a48ce305a48198021004e097c1758f831f8e167e0b490331faa40540e8808d09e640a40328123097a137c27284d90ed640ac817902d0ffe) (ReplayFast.packedGroup 6 0x2c810828f203e09747ea901516220dd499c81d1202d0086000901b040600143a4933d04b6002401280e714463cec031815d1622210a002c0012036288c79d803b004a039c03e90191f1e543a000c0250196288c79d802100024064a8780750e920b9c81380050f5e1ea499787ff0102023c048901f295e40aa040ca231e7600947ea90152032543c173902701ce018c3b295af043240bcb49902908c6500c1704005804a3f5480a8a231e76000480c950f00ea1d24173902700ba0014408810520420024073825d04b617cc0ae8161024640c48148bb109e611dcade9032800b288c79d82e7204e009406580c900420804002803305c20fd481440758012288c79d8fd5202a000401280e700c64cf4588884302ba07449958b0c80030094073800b2042097c1dd874d004a039c5118f3b00f20204000807484bf002c81080091faa40540128a231e762c4403a81d9205e4064a8780810e924cf412f9029176a4ed4819425f804a3f5480a90192a1e076481781d1202e034406580c914463cec010825f052a3ffc813429580ba0fd4019820104ba17cc9fd425f804a3f5480a90192a1e07648178a231e7611a4b499026810300947ea90152032543c0ec902f01ce288c79d8e250102409c6c09693205101d600590211faa405401280e701a2288c79d806310861d9499f96510e921ea4002808104ba116421e85f308aa40a2005cf7500490026012825f004a039c5118f3b00c63f5480a902503ae00243b287a910861d2406882ed204e002c80e83552c66219c3e181690be601d417093fb2051002e7ea9015204a075c5118f3b00c60094073800910861d241769027001600d401d901b0422009406780cb0192288c79d802104d217cc01998c307ea40ac81488812061002e7ea9015204a075c5118f3b00c60094073800910861d2480c82952a1d00268128fd5202a00940658021011e0244004901f2056002c80d8213126a409c1768749267a3f5c55e901c85db00945118f3b05ce3f3a005c2fb1446088c14180252032543c0838a231e76023c80f800b00020bec0739269206211b403e87490fea21ac34e429594463cec01280e71f1e01f212fcf75204105a67e780248247009407383a4804b0094814812302d213847b5902e82d3009481481231faa40540eb902502d2097c0e89017012a01c40ec902f25261de2093c3f5089d048e14a902d02d200948148071024e048c80e82d314463cec7d9802104be0c1480f82ed204e00f423482e7111a1d240488009267a40ac12d84db29fe0c0481242ed860a407c04b8169004a40a40388127024640741698a231e763ecc031825f07ea0bb43b280912056136c07282f120660c0c2f98ae108b24a7a181c123203a185449542ed804a40a4176844f05da05a40129029024e048c80e8fb309c6136c819902b0122114c2f9830315ee4092182c295205a05a40129029024e048c80e82d314463cec7d98063011e08245ff95350eca17cc3db936b05ce409c1fa82ed29be56f481595cf20650bb65118f3b052a40b49b582e7204e009423b902885cf00f42348f3c852b05a4012902900e2049c091901d05a6288c79d8fb300c6097c26a82952062010407282f1203e023c173876517fe4dac2f994690b52409a173c295004a40a403884d504be40c402080e505ee40940e98ad1202d0a56173802520520c1414a902b2066009481484d504be01c417383d505da53fc80f863b024640740b4812705a61cda1eac29520560244012902909aa05a40388127024640741698fb304be0f545ff830320750f56012902905ce0c162f9905a860705a40938123203a0b4c7d9802104be219c180c3551e850bb681284d504be076c81794130fae16b2173c02508f240a214ac02520523ee409196b9004a4a7c8144169804a40a4038825f1f1640cc0b4902f09861324816902b08f24d2433f94de82d33e2c81980252052049cb49902702d240b423c901912aa54720b4ca231e76030c0129029024e048c80e84bf08d240ac1818a4c804b008412f8169018600920aec02104be05747a142198042097c0af8f4282d3048c80e8f4714463cec09382d31f66167c818402582da049c091901d05a6288c79d8fb3204600942f990310b3e2204266902b205e40640b4902d2522183c2b283d503964f7a012d015024e048c80e82d314463cec7d98063004a40cc30084cf052a24ac4448867108600140b09240804b05a48168127024640741698a231e76097c81884d90bf624ac4408879205640bc80c8025203e4d0499e874928d2409c23f84f8804b44a43228025304905a60938123203a0b4c5118f3b1f66118c2608f472b91048e09382fb14463cec09182f520660864816816904c72a9c814416984c6048c0938219205a0bb480f8fb314463cec818846d05ce099c80d94df02d1098e09182f52066049c10c902d098a0bb480f808f05e6409416780d500de3ecc5118f3b0042097c22c82e7203608446ee902920620c0481783a90be605b480a81d704c50c065118f3b00c600840ed8fab108600d4408853885cf00ec03e87510f820c0210cc12305da407c17a9033024e3ecc5118f3b20622af480d87b3060218d431d87bf20564dac5589469204d05a6108812714463cec09182ed203e0bd481982cf01c603540378021205618ec0b49469204e))) (q (ReplayFast.packedGroup 6 0x2186098813717cd2156394891e9087188c368936690733fe42558ff6901f40fc8a0443180b65c8c218480d8136286488982b12249200ea2a844e8fb3006c016814e8f872a6404347c192861f04099813b16691f065be81311a5902d607c80b48f7745f482982ad23091ee62f1807f2c32105a3dbc4d3093d1ece16f8f7c89931324a8441c78392014c0e341cb80b201540e547b18192034c0fd47af870e0a74b1f969b2e991ea63b398b906f11e8e1c691ec8f230e44126989a8f1b014c4074779823207740cc42e185c21de432a8e7c8ef315f43bc8e871d22140c2c38b751b264b24413883f2db91de632a82e08edf04c40ba97df25c51d8ea2a845285c30b842be8f1d1d463c3479785471cc22ebc77a84e90b0e140c2db883f104e4b246e842e18afa0b8478e8f0d0ec620fc43f92711de91d8eb6e8ef485c31d8c3b7865505c21b4c73e42e18de215f478086550a562dd4743887d110a1e5442085b30aae5f1c5238a430346334c09882e11a451dbe2be86551d0e3a44a9b8e7c8ed71bf4ab742e1849a0b823b1cc0f0caa30fa170c70105c2535c1a5475b8b12539a3a8c65d0cb232d23a6ce850cba32e239bc64f0e27137cada46af9db23c7a343c5a50ce307bc3eb466f853a5952335d48b00ba50ca323c6590ca63a0a31dc2412e4d185633a871c8bff45148a892892b9916be392830b287d167ec848be5293a561cc024539ae1a4b94b9245338cf2505a297c391314a0d2a279c6d51b61124e37981750f062212247c38705991136017801d0299111604c84dd2a41108689990df02e63f8a1f9ced70b1e3bea1edc1dd25890f660f4970685db53045dc864885c31084214852f31350a561c8832d027e5332145c6cb320d058e35c86bb052a0b840b1828b0dce0a3c16bc65d1cfd058e0b183da840f0f6497c416385da0c8c17086bb07120b5c28b829503361b3497c887d10f61f1c41687cf10461ddc22285030b2e4b1cbe0853f263a14f40b1839707e60cdc19c837b040e011409e817b0ede158c048872e888b0a5435c86bb05ae1b9c14782ed0b021abc7b097311c150f6e1ed82e1052a1ae435d86e7051e3504145c5970a060e2414592f887b70b8435c86bb0dce0a3c16b829507aa0f6c11f8cb287b74be435d838907b3140cc2342e18d760b5c176829505c234d497c88870fd20e240a4834906c6561470042e18d760e2417686cd06461bc443e87c707b20e5c1bc83db194e5df41708edc87b70a7477086551ce50f66176832305ae0a5436697650dca04ac2a886cd0d72453423b92f915de21ec33087cf2646186a1eac39315b10ea624e864885af1b9c35d86b9051e0b5a1d2d48b12a50b5e1d282d7052a1aec1ea92f907120ea21eac29525f221ec4119273074a0bb419386cd02ba0f54281859728de4c5429e8661072e10dc30d82650d6e1aec1c4851506f6522c324818b0492630c2f543d590fa1f1c28a948b0446091cb868d40851f0e2414743a99d76612477c43a585ae3b741d28ee102ba195c65343a585ae3b74a45822305da091cbc68d3485af1b3416b931086e3196473942d78dce0a54176865b06e2206c35d86b905ae0ea4bb18c8b0dce1aec35c83a48753329c1d2c395051d0b5e36686bb05ae329c5c28ed3072a5cac9c583a91a690b5e14a92f905da1b9c35d83a50b2e4dd465982d7072a350440d9309075304aca4f43a589fa21ec41186cd0d7614fc0b08b1d17220e5414543718d9a3aa464d839506e23ac45bc9271305a4b1a1b8c6bb0d720a3a19ac29d22a10c16204891085db1b9c37286cd0d6e1ae417683011b762544211914d0bde04ac0a482232e923382181c47f22990c0632c8d8885db369414a86b71b2e4be443e881b1b1213f428c8409081e17ac6dd42958dce0bb46a98393052a3b9436686bb0de221f440d97e7025605249848ec085db1b9c6e183230d9a0a54378887d0f8e0b86b8f8336851f5254147987c85af0c8c23d887d24e10a563738f170dce1964748428fa3e65f8a131c1ef0b59097e14e864e84b7052ca5f80748433092c0a5834a815f03f4057416987120cd20aec2432c71048e17b952482170544c7440c5821e0d543d64081871e0f92012c04d2879008626180ed0956155c0bf87910f1a20343ad848f000e028a005c6fd31bd00260f398ee800b015cc614001a0320004012810520420b5481282d1203e0b5c81982d3203a03147ea901514463cec002902900121d247b4853b0cd640ba004c025020a4084002902900020b4c80e8f451ec5001600082d1203e0b5c81982d324f64072000c0251eea00040b484e7004a032c5118f5b02150006000901d00123f5480a802501ce288c79d80632046406413683cb020a406cc3d9021000a002c817807506d6008425c90291e8a14ec3a48f6910e901d619489f48043002c0048001203a00140128a231e764064082902120460f2cc3d826d2036039c031836b097249ec43a400b8012000480e8005004a288c79d9019020a408481183cb04da406ca8780e700c64ed40fc90330a66407c1b88aa713464ac4814400594463cec7ea90152046009480c83cb020a543c0e881d9202e40bc1b993b5000a098c8194005804a543c7ea901503b240bc0e8901714463cec79883a928d6124a000ca231e76000480d8203004a039c00480050e924cf412d80210f62) (q (ReplayFast.packedGroup 6 0xd5e0a498c483ff0d5c4f888f1064e2344938888510821b4c2d989f10d0a01c4037806d00d607fc88191a5230e3e6c44f939c93f3145c1ab854c8e871d0c37849f181b2032c0fe83570d0a01b488189f1150605844f449f180da0c9c88195df00de461c4a58f730de2221442089d10a7616ca4a5c3552a251d0e3a193088d2705241c9914d0d820d221abc0db01b2032c037806d25760ee419383570d2607f48c391a106aa440a342c68500de01ac1438313129619744f846858d0a281432c89f08d0b5ccc4fc8a110e4a49f44f885c50caa282a310c07100de172c3428620941b163c46249f993f20c9c2c78357118a28327c0c6c11ea23dfe151837e9ef3016cbc84f75853a530c1be86b50d7e07bc381871129193dce36986d513a1222e44590112cc249527b8ce570cae31f2445d675111640127b5caad28825cd27b4c4ab10d13d9e830819d217d3cee04a96d69a835f8479d8d409ec73d8c84480f321013d8e07580ed24013d6e396869a8adb022c048904c880715b426e84029eb30e1c1bc4bff8da62ffa7abd26b0a613d563618f518a2614440194d3b8d7a34ea407d03f101e410425a914e85b3097c26f948c852314b40a8420984120b641484f47870e24fa7a2c1970a2604a2253c0f3094d3d0e04b96949e7b02349aa4f3b9aa6165c69a4f31adb23c5a797c5890b0e3922796c3af07060de278ed26d24ea5c92786c1d9221d3c0691988d523c5270e4e180009df75ef4a58465181ae126c2bb857925261af43284ed78d7a1922758c71d25821c7a751c08f011641e274bc0e920b90966392825894132824bd995869d070a741a94e5d8d821434287983f07a9394635d86bf0c31285650a8cc99d2e19746644a158cb62852668ccd13069392e32d8659044938963308bb49c031b5c2c4870c9bef1964742487390e60efa6eec7c70415353e1898d4e932755544c94d4f872a1bfc1218d4e985b30b4832420b907a1f8c10583be8f3b18a4b2b97ce8e5f1cbc3ce822e8417082c2d94d8182ba37d26b2d2830c91358e26f849e9abb090c1898d4f8be21a84573848e9413353c2f5492d925a282460c81311a61355e32980769a9f527412785f0977b5ecc5de4d45846609040194155a56a055203ec45900f9055e09981569a7704a4b354d2fa1860d3c8874d2d9736194c5cf4d1f9bee198c6fc4d0d981e5d3c7374cfd8cc22152673cd6f0ca635ca65cd6d30f2d329e16f82db23a530fe934826905ea0d4a19dd555067516d62da81a88a7b140c2cb853c982b5ca47854bff8daa1b3c6d746a58a061a948ab4be79db23c3a5e7d7d525a5290e0838a4285c316041704bb9899a30525dac6d92f59222e230888a97630e3cb5348a1898a228259bc38f27552c7610797d2957b175c66347d7957a1f5a3aec1d30eb92c462639110944711e4511476389523122358c6b10ec51e8e39687a2961b13047c346158e4a185210cc39104312ad60748ab4961300dc8504aa180562a8257bc57d29352bb6242890a8ef306ac3bc4aa981162aa2573c0fd21f12b861c998a895b71374c6d4ad9871263aa56bc4c526c12b4636c92c6957b4b54c194aa781de51c2550c017289929261c1977094631c94c0e43ff87ea0ffc2984a2389aa22424d9ce3d1ca2163c725459d8b3a62fa4d8ca31050d03e607c90f8935f03e492143d98ae20f624bdc05925ed059e0e8816681430aac050442f80ae0fdc217493b85e21914a4348eb88ba25ea3b4c1db0e0e1da23c0c8eb243d1d8e35b86bf0ec5150e0a381412cd5150632d8b2080ef150c39280771ac6353c2a08cfd1a761b4c9388885108224ec9ce45439a9e35942a1858f1a75150e6b28d4f0b6601dcc608d6280ef1ca403b43618afe0d8203bcd4f0a8233f468f85431a7601dc69784b30f0126b62c796008a8701dc6978d4f0a862f3c2dc883d10362cdc8a18d3a8a8701dc6978d4f0a8233f469d85430f0326fc95b45439a9e347c36284ad0a865c3c6a245438afe49fc42c40779a76339c6a780770b0a161c6a2843b8afa288a03bc6e11a3e150467e8d4f0a8e3434c4b88450fd220fc413878109d226b44d88b3702c2596c1df81770a860b541cd865d00ee10ec9a7456f8d821ae4ba8856f255d124e0b08492862b1c9c1c183148a831504bae8d57299221641c6859909b226622a0c54129911b76396831f275915064d989af2eba355c52485410e5a0c6c2cf93ad003202c45504541936626bcc858d5d1a761b743308d0d087a5a1c6b186272f524c5c353887b104615046738161166d2a86b82885894931cb46a78a490b0a34ec2c38d450d6715fc3594a499a762a846a78515075e2922550c38f0e5a4dec6a788c51ac614540f8838f1a9e53a4b5b8a4999ce35943708a488b431684a214a998dca58e413695da95270e54a6e4a49a40e166433084e72c61291eb6a84e70b6d290e26c8122944704e4a4d4a19871a1cb4a4149f5910249a41bc4325864a4e824f2c6531e59268e1c4857f031e603a4cec38929d12666121963929161d9cafa496f8e021bf41b386f90d760d22218c52d086120364068a19207125a608281fc92b3095417d828092ab05841af495382c21dba4a1c2552571222602d852d256a054a440c2f304d121de0f383b890eb194c63f4873a5d20d6a436c4c109dd21ae032806302ed219e186872d0101) (ReplayFast.packedGroup 6 0x7c49478f43031e3f327a7cfc31e9e12ac25490829e9f485c25a90868047008cb2284a9096a3d3a7e1d089244e12bc90c42d185a2474a7dcc32907353d5e13295c682030a141408101010d29b608f8a6c9763079cbec47d98fb20d2a4c3c3af1fc21c9c0408bb1130e07c438b8f710e39261e1d78fe10e4e02045d881f11ee226ec52c87210d6e135c4c395e893770ebc39389bb2ea1005600a8f569e8700547a14f3b802a3cea7aac0151ea93d4600a8f509a77005469d497b802a25ea72ec0151cb93ac600a8eb09a8b00546a24a09802a2822328c0150ca13bee00a8efa977b00545de4543802a150a521c01514853ede00a93c48f2300543c8452f802a14ba222c01508893ece00a966a90cf00544334533802a14ca7d8c0152691001600a80049ea700547a94935802a24d2091c01502453ebe00a96469f570054a4e451d802a14727c7c01523393e2e00a9356985700546154f87802a44a27c1c0152fed3e0600a98fa9eeb0054c8148b3802a22ca7b8c01529253dbe00a92c08b3f00542cf4995802a265256cc01515b13d9600a987895c300545704a13802a284a7a5c0153185380600a928097f70054a0f4be3802a6292579c01531392ba600a989a95bb0054c1f4ad3802a5ef2566c0152fad2b0e00a958695130054ac84a83802a4efa53bc01529fd287600a9516940b0054a934319802a0c624fcc01522e927c600a93c893db005494949e9802a50724f1c01527950c3600a830c93bb005494a40e5802a0392019c0150065274600a926a939b516c72c43278cea0a7419349bbb0161c72193c3270e3526d632c8b5e92d7594cae9494b8b1a523241fd6dd107e1b4ca3c494591a2230248ac6750e4a4f5c38d86b90d6e15d41ba820c91a3196446848c1918238ba47ac6cb260d0cee27f8137067630c2478c5e50bbe5c4243acf710cb621d2473c3970b0a4f5a470c4e703fd0c9ea188327041923463298e329197005433a87250d320964aa48fc50c92507435b86149183195472b48ad86260962451d24d248e155c8bc4839870e3dd23dec0c10afa142c2bc849b04c51d3e14e96a904bd02de05b958300aa0bba342c57f002a0e140c78685292a05147c04747871257823a1c0151ea226d4019468580ea0ca41c2818f0396530cc07462197c60cfc5fd459b8712532a2c6c01527d50d3e1ec8648864f17444dd41ffa5e216e2037c0152d3a525414c8f5080d700540a298a6804720e47a5401580460c6c00a802300de01ac1b1828682cb166c1a5415f82920f54360914c81bb4a8c3a740d982924532038c57d299d01b6111948a8047008c09580710029008e036858d002a008c465814900e1008e03688d11146008c47386d10e85032e1cb8e0080e316341c4806d065222b41a5406d82be036406581fd00da228c375858d0c4203742a681ff06062384038850b1181057e19380d9019607f403688a30dd616340ff88e124e2221442080710a76057c2db407180e201acaf58fa082bf228c342858d0dd607fc4709271110e1fa4036815f01b2032c0fe874702ca01ac26083c50f7a43ec1a790c291c31d1c03688a30d0a252c4e848c18b4e14ec50e474780da228c375858d01b2032c037806b03fa3e540b990b103ff15340a4801480db01bc03681ff01b2032ca7d41ff80461d1c45186eb03fe2304442878302ea04ac1b58075047e091c4b5865b1585230601188a324e229da3a3c0d9019601c4036874703fa441a3a3c0d9019617ec0fe87469147008c0ff80d9019601c4037806d1146230447881fd150657b44f448c191ea07fa451c8f515b9076e1df84c301e60b540ed8761a69e19743b0458d8b1a228a456c247047e238432d88ac914707fc00a887986ce15322c6c0d9019607d4310802302ca1a14038806f00da01ac2a3832710f2278c4738a7715ba1b540b090fd1eca441c9ce88c50b1a230243cc6210a8e036406581f500e201bc036887913d223c4af68a8290f31884193807100d61b443788885108221e4294966f0b7121e600a83852aba1b4400a8879114522960958074914727e4342487981b2032c0fa8247047e21e44ee865b128921e636886f1110e1fa4342806f00da5614a898397122a188c3928ad28c4307fc1e180148b371b0429843c386ce154206dc0b30385008e037807103fe008c30d86610d0a036c06c806d00d6229447a88f111462a0c574862115e661944f483b902c20e74b92913d1ede446c89c889511361f4c41387e925c21aac29f859b10f20f0a452c1ff114a23d61b38014914b008c0ff8653159a55ac1b5439b847e0f52011c02325aa01bc038861b0cc22a244e68aee80474b5403780710c361984938887b24e6008c4f8839b176a0c9a1cdc68524e222143c186d301ba0364065807100de01b447a88a513da05841cd81fd0b5a05dc87e9107221a21e49ce49f180de01c430d86610d0a49c444387e910f6208c3e786d30be6059406d80d900da01ac57788f5077227b40b092e11ede0d6489c86ab0a7e133446083bc804701bc038861b0cc21bac011962f24f2036c06c806d077227b40b0913c8047036c50281ff0dd6008c1cb836b2d060a9411f89f09ee70c8cbc34a11a47e47ac2fd923894170e541624a0580e201bcb3249f9aeee58da4f8c3132c6d02ee05d807a913f0e5c9eb41ff93e227e4465801503fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x446c1a18297206e07bc1ba80c1072e274487b831322b6408c84e812b207d456e36486610d222bbc1709496a13b088c5ff86f1110e1fa484e8e09877e382284ecbff213a4c721a1c24113a20e1c0c88d451f66112420e84072f9a0d0c038515986261bac820c36b2da13b8e77190409b6b00bc00c8ad930f636d28abc6bd0d7e1adc094914f83da07ac38f4db5805e00641ca819103160cc477d92a903c20af40e44c738626057412196c72bea3944934859909020a0a037c39500de063c27293b50ece0df25ebc87b24e64c4c6398bd7233636d43118db2a2570cc4aa54e51a4c649a41624be186261bac02080e50cfe099c14b8be11ca2498c22492a90316351287cc6eb06d518ee1ca80ad0c75439e054863aa1cb4d344be50db86260e4486d8a54a15b057485650dba4d208fc87250d3832a1d82858c01b046644aa850c38d21421cd20c8c387005e00647c18acd052e06440724feb8e4a010418c8f710d350c36020830d240d3b7e8f994b09d2b188c5c3439f873e19046638a310e4a01042cf8be50b5e0a9486d8da986620edc0c883808327144c2d181930af50bf624685fb21620bf48ac4cd383e240da666c6d11b510e7e28a839e998352ec1238ae087e70fcc2c48ede997713fcaa84c739b96188c6e6439f873e334a186c68f3172037c1864bd79b7a188c6dd439f8c822f5c66697f1198e108c94385f1044632ec378887d0f2a190422c8c73198243e48a790d3073e2d2265dccc70c823334c7c98f529662f5c65d804129920c6c965931909ea3faa65dccbb305d33366698e9517ae5fc432080410de221ec6638c9f18e63334939859f17ca0cc48738859070a091c30f811900e9439eba7914f073a5c942fc90e6a183065cc064e958e5a0c6c74a4f4586623d1274ace952181453e5e9865517bd450618d8289050e587489ec2f51eb50c3639681f706191a4e0a483930d260d245f1c425083a2f8a89cc39328a60d340a28be297c3010430d869d04ce40da5ebc51517ae21deab58cc68ed313443b447d986520e1495087d910ee4aca3ecc329070a4a84a43837886570cac3ec4bd790b2190466380412c72088cac684090fae3b2489c978d17aa2f844888bd6a27319046638ec92e9e327a7f5c3831fd544c681193d30d42290c1f34c5b98b6196c6cc5129b19e3dd2892cae10bda1afca5d4ff58722295411f831324d23fd41664da98da61b546d450ad8626353cb6382431aba0b3439290aca22b0e5488a511f862e261a88dd0a10589445616680ad31ed444eb038950a22335fc32b8c56a21b16bc1345001a0026282719cd7f0caa35da11ec23d13a131fe7198c770caa31fa719c6570cba38ca873d5412ffd400607e82c89feb56fc141491b9236439c7fa846720014426c558fe308ca487a883c0fd097540863309020a1fb1b3c38550fb82760002622d78d188943e6bc68858a1ef01043eb50f3820e3cea853c6c70bd2429a874d0370d414396a4282829e9b3d34a1d871aa1c7046c0a741cd80aa01640e650dd8b86576c1fa948098e76394112865518e5436ea1c80e4a1af3d442b94e9bac72384e5f28249006538267048e13107e38623c8d0170f2133368698e9b0cba3332680c65d1a01434e32a8657044942b657390aca19b377c32e8c6ca19711fca1942e5854a0b94b6050c980822b0c7d585eaa18b19dcada50c199a64be4442965d198142f67a68698a15b43e407d98dca157345432e8c4aa14f149436150a5b04a04e2851d8cf2615428625d82c8861b0c341f2509f808217c42f684291f553d4e36380411f563d4c2f5509dae923502845c5871e31421e55980411433481c2cc8a431431420e966811a9ccf189c6844ccb9996197474c4c078cba31425ddcc070cba2eea64ecc9d0cba399a717cc710cba379a583cb0716da027c58f4c7d98fa197471750819c36189c6ec4e318cb238c283cc65516d93a7e74f8cbca0c3135c34c50539f6e0a0a0edc6f1110e1fa444288410b6616e40ed939c873f51fc1cf504d8626579a74fc65d1d1121ae32c8e9e8ec33d442bd45958cb239da2c9c29d072e3d621cfd2f9110a1e0c43588870fd2210436785b30b724e741df85950b2603cc1cf8760a0970c6435050458e5a136434a84f71e760f92820cf311df140fe23f8530a07b03349cd503b8d92142c36150398d7a150c181503789ea13dc07246fb8df61a72819c81b2ec540c6ad28486a05f0a6416246fb8df63d22816c11f2cf540ae4f48698a02f052c80b50298b5a409e0f48578a04b1b3c2c492bea0471bf434d502185f61a6a80fc05d3011112e225861aa03b5c0c03b50118ca62eba77ac6531de927964f29010a03707bc0725019a4e221f440d85df256d405e0a18032a02b120c8a65011b06e31c2805c58f0e61401e1c399129fff4accc628ffd8232053a72fc3231cbd3fe6095914c9fd72fec7c14fd98cc2088c29c4fd78ce6532271fc9b30b12165c71f4e5d841e39725f8c39517e13f560b089d49fa70ebc30a975113764a3c0f4897d14913f4655180149f9f565440487d6869f19d430a93d70d761adc1a7837a9caf395c41a88ad11a1395e717865d0caa31f44568e56864f1c941934fc78cea1a62415c82b0ac13f1639281688783196c63c424b853a0f020b2c3910a620594287850d049608e401941f581a203840fa4fc383e6) (ReplayFast.packedGroup 6 0xa5632e8b70847b55ec892422b84561a820edc65516cd05dea5d8ae081b705c408f93e9019a077c06d412d825a18120afd0ad2af60a54504412d8c8204b421186eb00de057c0fc81da82bf04b432084232d8e1452096c12d0c82116414c8ccd00de1bb443e815f02ee279c11e8bdf1b7e1e544af423d825a05dc6e38abd26521c9450e4177825a28b20afcce7025b19040bb812d0846057cb63823d10b104b6663839902ee16043208299199a1bac1ca8777163a124c1b584cb0a8201bc376865310f604b42df97612f4e11dc89b853724451506265858100de1bb443d86532ec204b42df898e8997194cbb4439982ee0e6428a40d99cba03621ccc1770b02190437583950eee2c741cc849306d601bc89b8161174a19645b84493872a132a1cccee90cb239e20edd1ad250e0daa0bbc06f0c8205dc37581f9235a0dac123830282ef1bec0bb978902ee1bec320845905323334329865712ca259c0ed8cbc82ef190422c8299199a05dc70e8acb1592076c78941778df6279414c8ccd0c821bec4d4845900de1bb444387e9110a1e0c1e283bf073215040378161092605dc01c865b0bb126a622c8a7d150238140ed8ee08df71bac03782990c821bec6158391047e562c0b789a917c2194c5398b56935308fc1c889a90ca641e4ac5816f14e7058460f49a988b23334376887d0f2a194c60e8a7312be3b7237dc6fb135130ae1b588768df701bc1c8823f2b1605bc37d987f183f07e488746fb853208fc60f8ccd00de1bb444387e910fa1e5437d807502560efc1cb97092cf51bee03786fb1615307e666806f0dda21f43ca8c1f1c0a56841cb967b00ea05ec09581a2825b24ac5d1812d1aa9057e123815e97c3194c7014bd78e4a4ca2579c16f02e20484c5b498f90fa1f1c43d8e8d2f4d04b6bc6812d2c81229632a98108f2355ecc7c97b30be210a43c846fb914a124a0c8c02703211a1682186848a7b1b6429e40a181d20282108c211131d057e37d820f02bd1a4e10786928b3715fc2cd474f870e1d3a577ce571cb515b6046856c8f6706ec29581508a0f045428347378e6e192a01dc03b0f65031603380c48f5b019c3d64ae980c642a24cacfe1132926666a789988f7300ec3dc4a6d8dc23db2441c6d51105263e00d898e8043075401040c7818e3eba52ad617185527a6bea8f828c77380489c429993d20a64375836b0c823b2428a93290c761c9450e8a2d8caa194c6c54a1d9b5636fc5068dd08c773b2428a82992ec25904bc6812b04460e5458e83130c760a2410c90148eef4fa4536412d808a1f3c1918777025927a614c89a98dd60dac037887783f246b23d3cb4502622f7239fc3870f4d1bee1078af287bb102cc1183dd1da90a66375854d10ee0c4c43b823f0d960ca403a814b29a60e44ac58fb304321b0c37386fb02921cfc14c9017083a1124166942f0f1a121a37dc87706261bea3d3c94f2ebd1beea698877047e01d40a5821902920ca41c882cd2b7e1e3437d82828e7f26a4194839106f255e4c3d80b08bdf0edc1da8a1c84bb380c9848df4825b04b412e450582c2613212ec7cf02c24b841af820305be09743d387330b82141439f42518dce3d5211ed6412f1a04ac111914d0d7a17ba0afc14902be4534128823c85830b04a77495fa8fe076a1f1c1712882077c1f142198432274220bc0130fe6105a492c6d30daa369a306c4232d8d0e7e5d48b45073a2d5a10cc2991ead01be3208041073e181403783910432132e2c0814902ca109420e823f15d108661cf821921b601ba186c9e90e350c0e21185f080df19041cf821900821bac302831306061664b2786a10d3a31cc3928e51048208cc186836b2fe2088c3308a1300de10742d286f102722f5c6a092292456486c39884a91a450c364e886fd04ca4b34364833131210c0e320839f0432181427b84f506061cb4030838d00820c347c090e51fd50c0e1cf83130432181432086eb0082132c1ca863b1ca208cc4e8830306d61214143926911020b240d8837c89970e7c1c3839f0c82086418984f7223649a487c8485050d0f2617a82c704d2006ca99434383ce1c42110c4cb079108661cf831304421a7433e86a10dfa19042cc90f70c0a086431d860d1f720d0a306c041046636d450989d11f66112420e8487080e09bc2518a2d051d0d0e3208605073e08842cc821921ee2ffc31d83130d3a1984375964f1d921b2402082c524c60a64309860b0c22284c4e886c3083a0c848a68f65025604e42c2873126e6407210cc641073e0884b2783130c0a01041a1823f14aa0ca410c958b059a0a64019942f089210742434343873e0c4c110869d0cfa198435086fd2ff21904b27859921ee181437580412082090411989d106d62ffc13283310df60a1c042833101ca06448f98397295a1bc457788870fd23822132c14d0066107400a42218c8213d427b84e7073e0c4c87b86050d9201041c3822107761e8c903872d00c242844d48bfb1ec2198433f90b1208a2ffc306832105c24be439888851a824dd442098ff0b722492110c39f070e190427b83130c0a088411f832904320b341cd80b084430e7c1c3864109ea13dc3028041068618ec81c816917c21a444af829904660994197822092bf010450989d10892107420387c512bd0d0e02086410c0a0e7c27b8313070e42c48ac824109ea)) (q (ReplayFast.packedGroup 6 0xf0e03a812b06c6099c1b3821906520e1419589f505060bec50a97f10de221f43ca83c30de2221c3f48a710cb2196c1cd986d18b10f0e9ce8de717da5294638439b8cb2196c63542ed84320ca41c294d304ce0d8c1cd82ed048e522c5f283c285db099c1b3836305da0d1a1e1c9f51c0a112482942ed84ce0bb41cdc27b2d4a242c03a42ed86c6099c1c2832903d6534c1b3839b068a08d4122827720461a741d48553002a4a0c17643a9848a534c7a28add0b1a0ea21cdc219070a534c03a83c32b16052c1b2858d24d20a8c3248283202e0ff424c831d09f22c9c41a42a18b1a40ea10cc26706520d9c10c85ab0736153210cc26706ce0ca41c294d30d960a842d5823f062601d416680530c16153410c8f490c2350bc141460bb05e4eda150c32929a61b2c3c682a1047e0c4c24780752b7e014c14186111e92182c10c90e285430d8c1c283290f1a19fc1bc82a1025a099c1b394872c7233423c6c3850b5608fc1898075059a1e3434e45ab84ce0d9c1b182a11939112606f82a51c7d0f0e13383670aa50a8613383671b6a45448a28673066a0a841e184490b562852224c329070a534c13b826d20461a7430d903708921edc8f9977315b916ae33983c317fe099c1b191450912454415183351b6a534c03a873f202e112424e861b04e21a7427386f1110a21042d585b914e23c5a2d5cbff0b561bc4442884110f649cc43c865b0cba377c2db8e8890f32ffc43c96ad257e318243ccee3271a196464545ab90f24afc2d548799dc65a6432d8c6e8e7f21e413343c38786099a342c329070a063c76f8684860f19645ba425b86520d8c11f829d2bce0c1c39f414386c60e1419481eb29a6050c03a80711e8a107456e41438a16096c19494d304ce0d9c36581430b1a62423d5c329070a534c365814302961eac2c68e3f054639464e8989083d7047ca5881eb06f5269ea438378901f2bdc3d5437986f238fc1dc4023934e008c0b9880e9c7f0de40f3837e9c6b537c9f986489c134a7ca334e0581c60d5c7494bf9901a05cc5fc4e01aa3a416c34c4267870a099a6e2caf726e91f0e02892850f8536d6123948a993b04b4b384c658cb22e9a47ac18f0afe144424e857886af038cba3426784ce0ca454d92a1048e0d5c39492ff133a23d494e8c9d18ca46aa65ece7d1d22161c7434c9da3563b8c72591ac86af099c1ab854c98fb48fc91c84651fe5307eadc93da97cf17e42fb91e697c3307c5f344b197c212c2632ccb10cb632f25f0c46d2c26400a5dcc6270c5242047918f1d1b8928f64458834945b32744b7c6590cb6321241ac83518f9212e7f8923b08c648da3fcc2890ff20a12318c24714290e2e51e9568868f04b46684267868e091411f826707160ca47ff457b909615ea1c5cc6517c225bc3758347048a08d41b181f904ce116436594d3065263146da838b13ea053c5168ffd01c2073c8f9810d06fe115c39487030b0615548698645235a46ac46a863110a2213c3c487f5030643d45dc916c98cb58145f0c2670a992b6e93c8a708fb33194667434784ce0d1c35d92ff0a99099e4b792a1048a08fc11a83630d96151ca698329318a27440a18267090a09e434e83490fb20b9417b837886931634339989084cf6314295852d2542091411a94d313a2405c194836312de151c123823f0d962f84243942b050e27d41a48267080e1f64244849d15b607e48d691ab1c96377e7718eed1e0e54dc78b4db5865263147fe94b09b5739f46c2839d1bc125be2a5855129ba14ac4b74d4f8cb22daa3d5c19929610e2e08f87ab06f50d8e1c583630d96534c673c72d063644c43814cbd9dda323e9ca8f0698e762ec2ba4c658cba3a72615c3ad2cf5307e1f98f090b0e3bc25f3c3f31e312f86224840131211abe76c86af17ce161c77b4bb18b0e39f247ad8c5037623d2593c88b0a5a643a010c11100412ace2ab900c94fb580c8e24a43a66e62fa4d5c48d1f3a117c6478a42934f269c4d590e0948742e422f90ba87cf103463243e18e5a408c1f38a4307c10d361b1834c8f031b04286901706950d361a6838b14fa1e0407f9870943328645594ac995923eea53eca7d0aa12b8632e8e3495972b2c2fc85fb24492b2e8ed85f723c90f1e1e38fc10bee3f2246ad1af11aa461a564d1db08c6477a2a7d44120590d96325864d013216321a6c38b0a9e0d94c38836326ca0d322a7c38b06ca09ec593933086cb153c1b28a7daafa450250cd54714310f1e2fc83c694e7484489a835523c128b6017801d029d187e19480750c3e016c7fe4a1d819e037c0fb49e5857260624d9ce3f13663cbc72a491b807200dc000488b9236222a4c0c98113ca11b42338fdc93cb3f94234921c8f03546c043814b0699173688485cc8b9f1e044f296291fc517367f2922d08c6488a1a4c6bf0b9a173c80b834893cf504ca8e84b893cb584422d8fdc93535764b80498f8b1e557a4c0d22d1fc611ac90c49658afe52624b1c50b0a820fdc2bc495f9cae3442430c2f50e391e3e04b809312c60b22297c78f06324d1c07242518b8609421cccad9073200ca11cc2390a5d1dde3c682cc8df700c41898d45070e40ba2ecc6591bbd15062859857018114de32b86551629132e57d8861169d124e0b798e88283051c0a08faa8733062c5d88efa85330b544c0415f82be3fd2145c7250515) (q (ReplayFast.packedGroup 6 0x47dc378478d9736309c6a588831b751b2e27385b88c231844311806f0cb21a240378fd716de30244418d8c8d1301ac7eb8d1c8c231b2c3088659181e2dd44418d928c234e1c43e87c70cb6194c32c8611063601ac344461186364e1c43d92730c22057c32c872d0d923d842be896319111b2e308806b151a01ac9c3887b0cb225ac939872d063634643d189648c2301ac195878d0d9601bca6486730c22392c60996412e2e3662365c78d063601ac195894f182659043658d98929f0cac52886530cb234349c3887d0f8e1a26af386888f1b0c6c396806b06561e3403786a12992139c33986112d621bc44428841153616e46a5478d80d65ac419586ef10fa22143ca8841129e352c68d8bcb18261e342dc494f8ca625ac4a78076962b1034b0f4a5194a21b2c516496b8cb6196462346fb826e25aa0f5c5d703d5150601486fa849b15f42a0423d849a08f23c8c24d0f212c1e2728fc28f7b01ac931450780ca141a10ac06b04291da61ba87bc818b0b8c3b44045808a031256ec0d321a51d0e4308742935b1b644d6465181a219423dcc46b0f71184639a926906361844b714a9b950e1964305865b188e220c5d94a718afa1b247b049f9891601da323c727075e0a5c4be934d13f21a041b396d48787194c32c8e6b0c8d0cb614e96150c860f0c00c801d00e2297435f832d2985297612f82d9093d27be8f985ac92cb345c4b1d19b2efe40924a7c3172bcd233e32d8c94913f314432e8d1a911f063c35986a90b0a1ad44478397120521e608198a090c3025404c857685db0bb432d9852901f0e544b247c39e96435a3d5c57d032e258a3c6c4b703511e062e2864f218a0d4a0a0c6bd028245323bbc1ed0181107e213841f15b11d9e03588588ea30a8c509473f89b21d9a365d5592d661bb2345c67506a512061c183af069d0cae195868b0be217b4c76899f063616bc98c85c714d60144240842c8d170cac2f89639133e1cb418d85af06062f9413480d88d1301dc6058d8f2ac22dc2342c29d0e6d19fe38082cc8c87585402b866e8c6307a4072461f8f520c6434e460b8cb2196c62c45d598c619746c545aba91601ba2cec1d90b39153e055971c8897222c2438e5687531bf44f74399805200ac2ea4393819a5f221b3c4d909ae1c821a0c68d08950c9e14e83a9064d0cb64a781988473072cc07420f8d161a240724165841e05240b28425083a08e401942938dc20a4a160c05505810ca635f8d3a85274eccb8042678b66161444f83be8383042427c4143a86601ba035c14329a61f5c03540d98f860a0a035c0d904ce5b8403580d90381091e064808683830ca454d8631254105de36c86d71dcd036612380d9068a0e4c0a18177062607020bbc36700d628541b3806b048e0a4c06c8341068a05da06cc39901b201ac1b3863081b3091c1b3839306960cb42a6836701b21542123d0db048d1126134888110c10fe63db869887ab19545d643a98d6e0832145c0011e8205cc81a424786ce01ac50a836700d6091ca45967083830a2c0e082cc8723109403843638c9619342e8849e847f2ab438f407583d21c7a035c36300d604b411f8391065201d4a6181b10cdd06262d18188872301ac1b1812d02860e4411f83a90cea1c9418987770d3d0f0eb0a80530cdd0ea60358399847e01d21c2d0b51f3205cc880434788fe4e82035c06b048e0d8c195d48b02590a864e190c684bb191434e425b8a66192a122c26b0d3508d65388cca80d70d8c0354145919e0a8206cc20f01b205241c9841d17c62b741a5406b825a0e140a186cb0e4a1c0c03598c50a56050c1c2834f076e534c1da86750e4a1a6409fd0370a9501ae0a18385027e01d436587250e0614ac035413f84ee0962035c143046a534c1c2834f076e19d409f81450b1a0d9432482a300d612647db8258846b050ca6983850d961c94381834f072e1f5c33a85830a9e08d41d48074846b33341b1812b29220e6c6b7926d10fa206c12e421983d6052a0afc6590cb6322a0abd7dd1c15050e10c814304b6057c0a1836304b604b4133836702ae07ae61b976c82af04b40a5cc371e49050e19494d3028633040a1851502860d8c13383850652534c1b386cb0d0a1cfc2c083d50292036411a824507320fec1fc83f70d9a19243308a150de221ec939814b0cb629c432c8c8b233632220a5c2ed1996466c70a98631b75050e10c836302ae052c6da814282970ca41c287a901c6038470284df09ca269c016880f0655050e0ab8329070a0d8c33c83790c861cfc0a1814b04ce0d9c50a414386c60e14194837905460864a69826706ce1b2c0a18075048a39420a5c26706c60e1410c81f902ae198419481eb068e20d40a58bb9068a09ec22443498cb62c520a5c73f0296055a1a3c36304ce0e1439f81f902ae198410c832903d620d45dc814b068a09ecb778d2f160e41920a5c363070a0ca433c83790546534c13383670d9601d4ac5878102960d22176c7511d01055e1c282ed02ae091c2f8948b06060cac30f415786c6099c1b3834705da08641b18267070a0ca40f594d306ce0f0c1a28235048a09ec13b83a920461a74273815713a240fa0abca152fe21bc4442884102ae07e472584499a5e29720abc5b91736309c78b8ebb02ae3be21e1c26705da01d40a183c315da5a920a1c21906c6099c1b381430f55) (ReplayFast.packedGroup 6 0x22dc38881770d9205a48a6858100161ae436081cb2b7217fcb4481dd206e121a0bbc11b0c2a016402a859b039a145445b8711003a1c2c1c4804f00ba088c04b854d0e520fe48a2876b09ce40dc0c380092cf60dec19086bf0c9219840bb89810b7220f43e3833712d505de433886d077e362c500883d112616e478b81771dc61c22500c7c7066e301a436c7e7108216e44c0486799f2380c6fa978716ad1dae85e84868e23025c396871103860dd40c38867206e19dc34c47118e5a07c40f98c368e171c941fc88ca8a4301ac1b5411b839a1454a19847f039a1454a198213012e107c28a81cd119e025c1099433158610242e281410d8e0e5c1ba836d10da198433b87110dfa15fc350967705f60b0450281c30256046c36682770ed6280438588931136206c3f48521077a4332500d1ab1962197465e4711a866017436387031ec21c4406681e1309521b634c869d0dfa1cb416081c903c225a22a9d77526fd073628a886d071207344a891130b8a232c2c094da839b21b40e685810aa526060af8e9e839b084c28a806b0c2a013c00e8a01116e0e2404b81cd039607745e689810ce656f451e498184261854027806b0d3a09dc500898110692f364488f75299256e21fcc64507f12b966c6845d08d63e82436c72902d2152a30ac21300d6094a186c6750e4a55244658259119e0424269886d15ca083435b830d0c292b9654185a3076e4f5a436c8cb119e134c12c810900d619d43db836300620074b8c8a8304a60edc1cd8389069d18b6a6186bf04bd133e18b838d05921cd488396d488eb163c5728bb484d70154a9991070e4a578209ad48b0c6a175c8d794c104d604d48d2426ba982136ca1983f7089e50cc23a869d28665304a4584cf234a136c13593fb298250cc23b98d4899f53048d7948b0c6a175c09ac4cf235a04d47cd826f230e09e48cc941510ca2f3422c84612352040c1d0c4d309f104d62fb84650c5a17dc267884f10ae1fd43a98443000e0e848c3826f04d63e6c09a919889db12fc25484ec8587116c43640f781e64d3c15380f6801f1dcc3fa853b099a003c8a34239858608e26c5ce991b160e746f34c8f9dc6323a702c1e103c65cd26efd4551e9936d600b8027029d36368da84651f3d359e23684611fd134eeadc88909a3b0e4cc4f4d1bab56127a686c0cf2851334e85f8fa502e6442a630cf9d18c2118c246445388aa114c0688fa2999b2d945d5843d171d332e34a8f8e998300b400c8252997f476c26691e098e7195478d4141884605042f54c619ece45921e9c3d329a930de81b8c0a9827198c03b44b1896262b2358c6b130ee17aa607c25314023b0a605c5330d31302696881a897c73b2c09d8c389797538c9cb4bb9994204ec5df49c3872a53a2337c00113860ac486a43ff889a0ffa2c6c5d1031616346a280ad0cdd2ece5df813116452dbead584a4964f16040a38f7922992af60a3842522990e460a383908eef047c3bb8abc95b708a465f4abd8afa142c6394a0d80b2094a4c3c1e924a12596272869c92c7037c070868e91cf02b41208083084a051c02f48cf8e4a3f1a462c18b06fd210e03583c28e8715fcb64874287870f0c03780410196231490388430a6607c41d6897c918b392c1e1488f8bc65cb2441c5991f0e481a125c24b15b11b2e895890287870f0c065831b130d0f0e06595670d96032c3968883270e21f444783c29107194cbdc43c390360f0c6ab4843853a6202365c0cb10860c5c396978f0d42481c33086790d960e5c93c8a8d060e19646298e6e90872af439680cb06365e3ca6486a10cc219e4365839715b51b2e18d872d071e3f8466983e48d1341cc30090928c1748dc30091e884970a8c4f440cb80d60e6c111865901961a2412580410c465e346c688cf0fae364a125c39b04464d2c1cd82230cb604b45e98d6718b21b2c42195930642092c44340cb8d121964441868901961b5472f839a81971a2432c839b1b122f4c3298d8f1fae088c6c686d10ca6363cba793672b26360c305832110f61e8c9398d87064e52240658d9291070e6c311806f04465e347eb8d8c8d970cd46c646898cb233644c6868919de1b2c3118a0d073a2592365c65912c61a2632c86cb00de188c34446cb8cb2336436a86ef0cb6311c44288411a321b2c2cc4611891256221cdc88306560e6c3088de71d12362cb988e99025a39d446288e72a25220e0358b6f0c220cac1cd812d0cba2c9c1968c5118c6220c5434b278c220cac1cd8b2702592dbe32e861116de41340964b6f87360cac5dd8a2d18a24c846544b27865a2eea54dce571c6d2946a44930f2bcd147e09d833d0bca147a4a7c55525110e6e32c894f0735283668e87d71a45253e308894e92cb3464b9d8d14929f04b432d904d0449233e6c48a0d1b090e6e308865900d6258c32d839b129e233c30889650daa1bbc09688870fd22214420904d04ce057a467c8cf1a19253e308812d209a31aa1cdc65912ca253c308812d209a0e6a4b2c6110cb604b48268c5892c704b46778cd91a321b543779391110a221c1ce88410fd2099c69148cf8c2204b419688ce929f0e749c84611865618444a786478e6a191cb71494f87060ebc1a78cc68f1b1204037461180d60cac308878d1ab630d46e586d5064663fc5d4478d8d9e0cac308806b0e5a0c6c350878d09ce)))) (q (q (ReplayFast.packedGroup 6 0x20f425694d0854313f43f1881b105a4adc2ad84ad16e109d65cf92b710361ca495d9301175d08b61f684af099260c4051421f89ae406a10ec6bd0d7e04a2108c52d31e102d610f86a0815f02bc10e8547016906c632c8b2a816b09b4057821d04ea09c4108821f24d202d450587290361087e23f85f083630844934869b05ea09a400d93a900d6006c01680db02a6392c0d88a86816b02bc138821d043e09d4136806b016a084427b847f054217c411642a1a4d221541e4911a84231a7417a865f04d20844243422d9c9608d45438981145a2eec855898f19c502d610e8547015f087c05a826d00d602bc68797a3291625440358d21215a197462a40af843e02bc138826d04aa01ac394822d0bda1a842e48d0d04d108b6394822d12be33b46858cd7165201741ce816106b21d1444d82a0845b1ca411686251ab633e45998ce31a6e0e7421e816114da2254150c63f2a5108b66728d6119f62cd469c839d02c20d643a2889b26fa35320d8c1b118a1087e10f822d04da02d4035948b2f9601da116c26d043e1b8c39198ed0891087e035827104b24bec12c8d56843b02bc290414d951a356a05ac06b0dd60dac057c26d015e210c1958734815f49a41b4827104da01ac10e82f318aa053410f806b04da09d41388369043a0bcc0579269045a09b41b4806b04ea09c410e82f3016a02ba0a6c369029908b60d68fcc83632fe433782a0829b01ac59c8ce902c234f2057cc55167249a41dd80af045a315493481b123024644156814d20ad06c662a9269036245fc158814d20a906c662a926905560aa4828814d829a06c47e6422d82b20e141e18173215e08b485943c382b20e147cb82a91f2502be62a83c3015e44f413440af80361cb498c8081015d0f0e934821f901a047c7e6414d80a6087c0a680cf28ad0bce934827104da4f9a10ec881043a09b42f68369079a0bcc1e5926904e209d4136873500d60f0c4dc83bb075a0ebc38890e90ed11cd61b4806b1ab249a4136806b0e6a210c44f476980d61da442185ab1cce35523b4c06b1abe343c4cf86251ab11c467d49183233e08b48cb465faa0a00c47bb434b869623948dd846d1f4107960f285f7187a1ff442196088c8715542d24639977231520f9c1f301c9186600585ec8bff530403b45cb844625622cdc1ef14ed0ace15983c4813f027ca7c451f8a06165ca2245138dca1be2177d69b0c860bba08ec6db06b6047497643e5826e082c1f0c7c71036144a04fc81b0f8e147a02ec09f07c201746eb83af142e0f944be92070b324d340838f7087cb18e472083e100ba166c6eb436787060ebc39382590d421a6c1f28a4906ce1a0c879459b875e1c9c18d94c90d422f942d78259054a26521f0c05d1bae18e472086c7142e1cb418d899f0d42088c6bc970d0f9a221c1c18f6107c20da49368e468af7090c195405d80ba15ea289c3390d5630c202ec05d1c9219d431c859b1c81017631c8e4100ba390c28986610cc639142cdce8318f219747144571a98217143949767286618f434d84d325063edca6d81950181144e28985391af1144e02e88fb0446144cafd82fb0ae20e1c162829d0af7391432a8e288ae30acc63c4513873a35e21e0c3691431091e8268fd910a905561b486c50706339a04fc06b1a05017602e8e41048e19ccb5d405d8b865b1463c82470ce614545fb96392b1a38a4b77809f00ba38e40358d0302aa43ea02ed6392b1a017450b98f915a6091c339867d2e8238a472285c30d8e2f9474d89d10f561b0c71e86e50916391c0379096848f285c12385cb228a454494f83c12e8656343eb928329b61da406343c1848e172c720948d07810fe62e58e092df9091e0358d03048e391c03783f9269635e21fcce45044658e41fc42479c8a091c1fcc6531c81091e1238e492d0a375c372806b1a06170c0ae861918f235e412a832325721f443e3970d044608a4b1c8e40848f29fc72b4135802e091a063c09907f25c6406384a5093e50cca4580d101c2137c3c08c0b0d3a0ae4005872d03ea09dc09a40c7ae320fe4063869d28025674b2185eb0bda01744f44403849e08ec01943a9961e197459543a5923601ea063c0c7074a15ac192962d2e320264bb98e12869729f47d440c7ae320fe42f685f10b925674a55834b0852031a1a5c3f90bda5674b8c948b2956172435f85f1074a0c94b1683a9320a0d2c09c43a98be2109c06343a5875217b41d497190132100c37f8701074a144a1d4d7190d7a1714c1283a90af5100eb8c84030bd5144e2ba85131c25100e02e8acc874b0fe434c959d0bd615c42018565074a526415f893b07ee02642f5805d15a60e021fcc3f92196166a1fcc59b291608dc2cd85c52866522c26995b50cbe0fe406081971269166eacf8ab12e7d0fe61fc832524a10fe6a19847f319d0c96392832527ae19d426e94330d321a6cada85a314a90c96b8c84a1304a137c9ea41cb839617ac2e385c52b3e121a0e5d4332eb5058e3948324802b005403783351c95005600a811b908604b200ac64100d6172c43787d70ce645148a882a3053a210c37585cb0b02046c30b87c50d72058c55e828f0ea2036c1b585a5083a44dc9119231002a5f8429d812b2c8205de32c8d8482370ff494483910ea101566478ee31dd9002e08d861500b201542cd8389009e01740e680970a2a) (q (ReplayFast.packedGroup 6 0x197c29680590202501c27c989f09b2478457b8aed2b0226cc25c8550820314b48ec805923ba0fb428b801115da149c29585471f76478c3dc91c90202232c8ee80111e7201bc5b98bad095e122c835826b172d04061e7834d15ed016629691d90a2e004432f8f390132134c27c8aed0a5611e42a38fbb0396478c8ed83eb0f7247241e887b72b3e599408080592c1a19d412c8acb057e0c34179405980b2149c32f8f390eee446429d91e104c61ba44bd819104290f465768fbb0022145c29691d90cbe134c27c91e308f2476c1f587b92392072c2a3852b0a4e0f44037821887a31014018849d079e01ac10696ff181d0f3e00885a526ea47821a6d02724a10a66aee8ab482032e2474a8b8c8023040483582991f7600448ef91870cbe0f3c0fb93df03be478488c834d08b211e423f91db197e476429d8734869b0a647dd91870cbe0f3c0fb81df223205cc86881f91e720d343d98f60879f461c00891df05323ce41e781b9037658921e7d18705320f3c7dd42e788ca478a14cc01123be461c32f9285090a2bb411cc2390aa2152c97f86b9229908e6c6781f68203461c08081b721a206f40df801123be197c79c82391f7600e451191db053213e426984d9285647748f291e323aa17dc553429984720a641608284853300448ef9187020206dc86882391f76288c8ed847f23b20fac8f1845902e644645568cbf035a45a41e881df00720234088809323aa03bc574888d220a0b3c7ba8aca8203461c32f81f704723eec8c381df0202446211cc011252e477a080c17308250046080841723b601a400891870cbe07dc0fc81cf03ba078c0f083bb22d247848eb808d05ce1cf4a1682a705324752080c41723b6130400884e7230e197c0db81ad037e43448b481011f762b240b980392232077c0fe823907a3075455691e084733eec0468f39240a0f5c8eb91d505aa3df2080c41723b6197c0089187036e08e420d9119020247640d69169037a06fc0cd988923c214ec5868281b2021fda11cc011230e06fc20b8f3907ae03de8c391db098201a48ea81ad22d202340de81bf036e08e41e891d703a60b5407b423985023ce411c441b94f2461a20bc01105ce11f4adf42e78022461c1738413838a43421efcca71f590b9e8c382e71f750f6e5028286879f4344173c173018b4f9488c4011802247641e780e1227641ac8c383cf03ba078c8f083df07b6446400891d91f7605cc868852d03c2475c173806501da022c79c91e3018a104c0dc81bb2869104eb3d815087bf461c008928d23b103168f28acb01890f3e173918712d20b9c8c383df07b6446479c865f002247640808fbb02e643441e794eb03ed0f3e1e7896888234a348c343dba7ca461a175c2eb09be4f4208bc11704210b9e00891d9230e4a3414340a581da258405140118022013e23391e2802341ac25a80430022013c05282e7013247741f6841300d6145c0138017131a054c09b90d085cf3eec25a80ed230e08c4a8082e6814b00447dd906b0fe61c42027c0111f76475483585b1096a1d64403881510d243b445082a7055647248f291d3042624ec17882a523ba18d46244011a0d60294027804d239243448f185e3096a010c1ed87a10fe258f4008841a87b7461c3ac940d033606741ed916882d705ac88c40a5a3c6197c043841120d609e48e484b5014a1fc4b1e83eb0d39029625a804301da1d6415b80a48463131426191e51ede4782008c011026e08c2208d1e300d641ac25a80ed230e197c8ea8281082245a40ee841709de204c9b1940d033607da20bc4c1097e130c8ed91dd2b524782208c041096a03b48c3865f0822129c45084ef23ba479425e84c3024647848eb8445143a0bc40cd875d23a5104625a804301da205440987f126c65034052819b033a0a9c15590d123a6054430a85170bae106a168d1e30cbe02cc15382d104f254ac20b91c923a6103c20882050e5d0b468ea828101ee0af4168441784f254ac8e491d30092178c10284168f5713bc9fe88128203120c028810104f261d23b4c06b02a11cd61f5890708811c463a98b088d3b11f48ed466f8e4a1a8232fd18701fe0414143463fa2d2047c88c45b1a6d62c22256c18f053a12b21e5c06b1a55017e041805e879338140fe42a9844616aa04dc2f3055201ac6af8be318721f641e58ecb070e5b1c189824308120b3404d92df0d56555a179ce9d05e61f6412182a91d3a1f6419683c889930ad40d482b38f2e1e6496787e705660cf2256c8392d390f363c0943285533a741e4944f1e423a74b4d82a88797513c79043c98caa3caa1e1c3af062e0e342cc920709b22fecc5c80fd127d0e1633c899486d716040a0911286b304c4604956085e7196479042a98cba333a150c6df0dae374a13ac58f265a2ed2115c54716fe08ac204827525fe1adc2f582a084eb0da41548b5a8457151c5bf8b8b04ea0bcc5d7822b06d22d6a154c22b175e0bcc5cf8b8b0552139c4d6839d16910bce2a38b7f173e2e2c39488e8855308ac5d7854716fe2e7c5c587292ece163c36c8661176a22544138abf086e1024b5085f105432e942078b7084570aa434088ef04560a8439486a106320a5614a8b20855323bc7c542a191de13dc7b88f8a84571b8c2a38b7f0e520edc5cf8b8b0e3e16142d18b9505520a8411542a989fa139c2d894b916e2) (ReplayFast.packedGroup 6 0x449d140c5a3b600148ee83ef098e003c0508775100a124431b91e48177461c0f1865f03f5028600291dd23b64464007807b07de131c223803d21a2043c008865f228e059ca9891e122d2475c04a89ed02f901ee01e90d1021e00148ee83ef098e004432f87f70ff620149518491228e059ca9891e122d2475c04a89ed06ea55fa029d11923b600148ee803d21a200447dd803900a601ec05d85f480f73eec17391da80a73eec007911923b614ec8f082e7007a434401c800523ba476c263801100a6477c078950280a7461c0f191db000a477432f929124a215548f18b110082201c7b8935b15962ae2007c03d21a24464087800523ba476c263918700223ce402991df00f64764257906b01260284ac0800f23c2078c26b89f1251e49441358e8a81771fec3ff92a30ea602ecc5f40a1a666461a03dd11900a6477c8ed9187014241ac03d800523ba004423f81cb05ce0a62050d11900a6477c8c38f3915ce06fc0de928d2c49014e00291dd230e12ac254906b23b2015c07c89af033645a402980f100f74a347dd405389ce00f4868918700224a347dd8ac9007258ec03d40478fde20142549659082a15542eb8e570b49003681485a4800b461c01e90d1000a4764023865f1e720284835805309a6288c44891db08b212148f1800d01be03748f280c511d5037626980990d2214cc45396df094103167dd80112a79003602984d31122116451191db000a476404c803d21a2004432f844511664f448f08cbf22d2446429d8111001a451a029c00523b20264008865f23be014c7dd806301e253143a4878700b203148ed84db07fa037407284451e76073c0f091e122d2475c2618f3d05c6329c7df91e481bb004404c91df00a603148ed84db27ca446400291d91f7653149b580df23be3eec07880630cbe0f6c8eb81d7050e08c45418f5d23a5031606284c100b2004400291d900a63eeca6287490ee64dac07880630cbe451c8f083d9088a45a4167808d03a21d9202cc03d21a20434087816a80a70284835800523b2026432f804b010e116423e91db23c60fac26080dd00b2053c2218acb09be048c02991d70ee604048ea80f305aa180c15395ad0e7a45a40cd81d30f55040604c80110cbe0bac7b79119228e4782029c3eb0fda204402940dd8cbe0284835804b010e11f48ed84c1000a47641f5806908b200f486889af22d2023408882d103aa07448f08aad2231028632f803d000a434406e9169033a02940768099014103b6242823881bb00148ec803d21a20044a329119021e183c8f080dd1f0a476c65f91470a761df43ff941908ba478a06ed4652232183c8f081d9007a43440878065011600148ec80470022197c8ef80ed01ba130c8ed84db253e3cec22c847d059e4c9c08b40dd88b61304007d1470a7600363be87ff2831001601e90d10022001483582bf23b600348ef80a501da06748c39169251a3eec56483a50e92519488c800f0c1e4782006c4d308fe0852002c3f7007a4344008865f00ae02c40cd84111f7600e4006845908fe477c078807b0e961dc400284330a2e037409e40058cbe54ecbd98005045e003422c847f23be104415f91db1f7603c408088650982478c02b865f0162137426f91e12d924794565861b12e20fcc31a8668845f197ca9d805701620fdcb4d84a0801b197c00683a123bd003632f953b00ae02c41fb842d085e175c28b803d21a210447dd803903360afc8ed82a70132004423180f100f61d2c3b8879f027a04340068403045e47220a7c03d21a2037608781110c7d029606e91df01da00f4868803f014a476c23e929f23ba12ac25f80a30eaa1d7c3f5881709e2104423e929f23ba477c00891d92cb215540a791e10b0e2d9a0a7d41309c21a1c2d340a5a3be00f4868803f0982053c8ec84b508b602920a7c41101bb477c01e90d1007e00447dd814f096e037215fc477253d053e8ef814f1f750856448918682fb2b2c8f140a1807a43448b4819d1f76044400891d9286e477c7c29581156a1d243a5878726c605f401e90d1033a197c0ea81d323c2475c26e8a89140a02820e5c65f280e627c1d141bb8aaa4a0a0dcd4c5274e13b20a7c46d23c502868e980a123a9037655a80e9273100f606e803d1e72461c0dd81b915da589208bcfbb002201fa080cfbb00224eba06ec0dd230d00f601e876881bb477c0e58459007a004432f810123b2016c24184771f76476c08b93df029e4a2c8f0810d223214ec06e9146822f478c02091df1f7603c48ed8011033606dc0d5906b22d22ad43a4874b0f0e4d8ca8591dd07ee569431d8211022e043488c81d1001e05fc5f591e08203072c22c803d0cbe04047dd802523b601ac2608151033606dc8358043096a0292080c03d0cbe04040a881f903ee077461541018022066c0db8100839700f42a54101a86e41aa02cc3eb0fee4d6c3f7881500a758f48e4827923aa03cc161403d807a14b48ec805923be00442598b66807b01648ef8011007a151c0298b730da61bc443e87c70022151c5b9852d23b204ac8f1806b00de2caca198b3f111e2db2029c52d0966476201ec52d23b201648ef85170022197c02991db004a4a7c7dd91dd08d200f4a6284a907da0402029c52d23b214ac02c91df08b6014a080d60b0e95014e008865f16be154425a906b00a64edc54980b280b3))) (q (ReplayFast.packedGroup 6 0x93c3718725047217ccbd9844904865b1c18980d8849f08e46a88d190cb215ec6a5418d9a9634d40dc82392f661c8c3718459054e33842248f6b02c2448c12196c7222e120c23f8f7b031a454a0aac9a102a908fe37287292d4625720a0c141039a1a2a11dd4b512a108e6627865d1a3108c636385c50c321aa41e6422f80f60bba10ac45130ee52f2109c38d062e40042cc420f8e5242b418980b522290806344909a83fb132c5e141e580de026a0eed1bf2372117c7d441d793525b720e8c20f129506f615a81a8829f2894b80407980f2151c0a780790a8e06f43068ba6837b151c03c9574829f2c8c32d8657174e52d45d6407980f207440eb814f2ace05a43928bff0de221ec93981bd0c4600545c48bab168e37bc5ac41bd970e2d145ab8def1751053e03c81d101962d1403581b92f1a088c1cd407983ba075c03c812d0de652d443d8885110e2e1c5a28b5724e621043f48def04ce2ea203cc1dd00f22e1ca5a814e80f31cb40f281dd03ae1b4c376887d0f8e06f41818ec90846088c03c84e7231201ac0dc833d2e1a04ac0388b42837b2d140de839a83cb559c0ee81d7025a1bcca5a887b170e2d145ab92731bde3f145d441dd83ae032c42186f310f649cc32c8b67169a2cfc6f78b7517ae0d220edc65916d1075e0eb94b51a9e2e6a0ebcb9f0caa2daa0e9c06b037107462118142837b088c035934b03732cac0dc81bd03620bfc0e841cb8e4e57920decb390656090c1d441b1836206f459d41b196762cac0e98547167206c45998ec908462a3ca198b350286072a0eac67307f1074e5988b3b165206c459984e903a62ce4597819d04ea26b459a8661072e198c06385fe83a72ca436794b7312d074603b86551655073e40790ac837b2cb45988705165e2a3c27e854b037a1ca40e78b3310c6103c59541cf965e4c0440d92b7081256342f89433166a01e403b84e70cc609d20decb2f167206c459981bd166a244420481432866072e6099324837b2ce40d88b33165e0c14ac641b98cb22cca0cec5c30dca17b4ac6872921ba09b4289417da50a546c2f8416b97f604b20b3c65516bd053e0ed8b8a8247418c82e853b2069045e5968b4f170214e45a04111969a2dd45958539167d043e1db8f70821b631c2f641019e760e0207cc0d501ae1a3a07bc3ad2bc503ce01690c081e32b2c78040ed842603ae2a982a481bb063c2bf96210e2e1c9435a83130b421acc49085ef276a153c34f40c5a88208fa05dd3e914722bca053d2772ba502960358cdc814704cc0988cda8143212c6b3923508ca3fb203dc5c504be08ec127963f093a00ca03cc6a104f217acb5084010ed501a635e85e90a61018e018801d04a5016623b8a98808f018c02380791be5011e6cb804718220eec034806b1a522de40fc81510262430a023cea9008e1ca4031404780c6011c64d839500d634a419186c516f2058402c8ec1073a22ecaf08ea680d301a4760805980b2018a034c07b1be601a41ce8d9680f7018c03cc0470782326a034cd9700d201ac6948063008e326c19186db2e4a14e4afd88950446178417d87d31d764ae4b6396c50e5209541fd901f016a10b2034c063008e33f464d406380d23afc6cb8047193601ac694807b2696088c17780631d7e01ec0358d291b2e4d2c111899f0259018e03180791d7501ee0238c9b048616aa03cc0471936090c75f804719360bbc323812c80d33aec031c6591cc9016617f8ebc80a740dc825404f8afe12b2025c39d2bf5011e32e8e64807f587417a8244807b1b441504011a242484a007c0d303d208740194005808e116401e90d1007e3eec01c800f230e00148ee80910022197c23c847723be478c8ec80f1298a06e4254804107da586c3a487530bc61fac40b91c90ec6596425393530c6a15548ea91e513ca4ac4271812323c2475c2c583de808f011c8ef800f0cbe501a023c00523ba012c8ec83ed007a434401f8fbb007200440788469298a06e4254961b0e921d2c2eb87eb008e395cb2c8f2f23c1012e00783f5089e4f1cc3b918700b24f9400784e123c22b8c8ef84bd0be64464025803f1f7603c48f2800523ba02448e9957f05ba56bc41b866c8097003c27091e12232076401f8fbb01e24794031800523ba0244025874926d61e1c7de91d706ea56c48b4404b807e3eec078803d21a200e40088078807f00fc8ef800f230e0014008847d251a56fc8ec8f4f009e2d7a01fc00f1446461a007d18727ca00148ee91db07de131c8c3865f2232014c007853b23c2078c9ef81fd033600fc049804b2b7e4a6422c91df23c603dc0f28f6f23c900fe8c3928d007a197c83580ed0149003e029800f007a434488c810f000a47748ed83ef098e01a48c3809100f617d40508775100a4d8c58884910aaa18d405d91e10aae45a4062819b035a41ac01f80a301d6029c39991d5054e0804146977523a503168c381dd08b23cfc0cc40bba3b600148ee83ef098e4464007807b088e02843ba8805092216fc31a8b110aaa1dec3ee93630be6014c8c3865f03c603147a191d301ba02ec07991d701f245a40cc8019005e0e0c4f440f9877619848c3800523ba00f486880110ab24fbca7a86df06a241ac3b6804b210e2172079c4e50e3262e206ec19b01e603748b440f38336461c01e90d1012a06b47b7906b23aa00fc07580a281bb) (q (ReplayFast.packedGroup 6 0x1cb47b086b30d6a3cd479b8f3309ba0f3cb2180fb01fa59a2104c20912ea089632e8a3e841328fc32a865915d608bc5674189ad0e1c9c0358383075e15bc5428209126e063cc3e8717292a06241be871d1e862c1c3228314841326dc046808b23da25b452f42078a2a002c1a9415f817619020a3c29d0e9e18b41a1864c823702ec08d80470cb238b41c88e72823719640a380bb0cb6175c08d8a9b07e631da08dc15f0722196c643840d0f3a1a9c31486f310fa211c2f38223209a046a0afc0bb0236196c32c8e271b0618a40af822326960fea0afd04d1909051e05d88430cb6176408d80cb108619646358dd50f3a13fc0278de28177210c0a380bb02be196cbdb887d040e082463583f718d90826416811b0196210c32c804f02ca378a103c0bb02be051c4218de507ee011a05dc843028e5edc32d86591bca31ac06588430236089443e882d10f6057c0a381651ada02ec5a9416590be0fd493340bb81961bac421838902361484349858101760a7411288230f9e057c0a38d6b0c6a196c16e81612e02449c67a832305ce0d7c1cb82db04121d3c80387b507b219843ed9135201616441d3415f9086051c0a4c6591bc1051e0a38177028e210c065811b040e08941808659107e361a0a3c14702be0fe40a4811f0196062c0a388430236081c11286eb053a059429082390cb239fc5b5850302c25f04bc685bb0bba1cdc89643f9828e0dc20a4c659028e032c1c4811b0cb6322c739829d29862dac1be83210a09051e0658843040e046c32d865902920fe4938887d10f61f1c3e7882305ba0a740a343f98712321c14e986b06f9052632c865b0292321cb9883f91cf90526065817b0cb2210c08d8207044a196c938885f10f632249398def115a3a1a0a3c225071216040a3980f00f204ac0a4970125c631320a3c581028e2af41fec6c12fb50b761c4837d06fe0e5c19092e100f108961c48b1d05b9081e08d865b040e188c32c822507fa0cd473b43fd8cb60894311811b20320cd473443fb80d6344a1fbc6d3263e5d8a103c65900d6081c379887d1036196c1fc8c59190a311c1fb8c8687f322b408d42078de621f440d82071b2639bc6918e7d07ef0c8c47892b6840f1bcc32d887b24e60fdc103823919b237bc68a42078236210c065804f072a1bcc44387e910fa0fe4b88934b064236141038d8687f32ffc08d88430446176caf38a5105f60c843a0986d10e236ac27e8d8287ef32546458c591bde321a1fac17b091218b21f9c11b0196210c97c888510825cc402794d51b0d0e463148b1485bb0e4447a818f05ba0eae569837e851f0e2428588f5031e0a3c5938ad283ef0eac50e95e2827f0c6c39686a107064ddc1d683ab2662041c0fb88b12ace04fa1f7d47f11fd008651b90b7235246ac82c915d0042469a1f6c52110ed033e06780cd21d10f7e32c8f04853700c42e9829b07b7192c6b1864e87af0c4c88d408183e202021e8cbb318a90f3e5fd837a81472be40518bd5026e2f021d4c3ff089d0e965028eb0852728840a7855905250e8e70293508743381453142ab824610fc1559193232a14ec87f4309861250fa1a8c7292edd0aa6a5a812c84632a4c09c857f2ff5059e39682310a29036636a92cf10fe5c3415486ee80972cf4035816716c226d4123948b044606e4025978d16c5012e0b38b61136a091c02594330b8a1ca44648fd706360da498d92851361012e0b38b61136a091c17f8b650e52230c5a5806b03722cf402586610ae1012e36d83230a725c940258223112a0bec2f887d3128603621a6c653048d0d262408514860b1b9437a86b10b99067640f86ac80b31ca4ac6851300b206720eecae503b90bce410881b0f3620f42da42eb93264b8a11fc673047d0b9e36a9812845f585c11741658b02059212dc86f04b50486090816e85c700b42a042dd812e1d42128c6c704a10b463a196f4858721843e142bf872a14ba15cc43521590ad609881a285433f543559380839b091c0e682a12916090c62b865d1aed0a868569110841f090c10741cd92a238cc5f2866b291610d431e9433039a1d0c3c0425f8256268a123c835143e091c6ec88c1062e3d1c15086bf04be523433c859901fa2a747d842a1866a0f0ca4442479afa2bbc1ce82471cb20a8472942479afa2bbc0358d09048e2512152ccfd2e490a86b9d805c85331ca421a8d5d04864ca4107428d85721a6c39f86a0849f05749038599062e1cb4aa3824f275a2824135815d049e0c5c39693ad2a8e166490384d91f022662135c4d90321093e903859909b2551c44883c312f908e6127815582aa02ba0c6c529085502be0578d4d031a0cd411c418d80ee5bb40578d4d02ba08e2057c18d047209ac0578d51115a01ba057c18d04d64aec39185f3047202bc14696c704860c4c05a80d8851b06e42f992bb015e1c8c3718ce10472352c31283131a0e1a842a38d1908fe11e469a80c5008e0584207911d0bf644fa135c18d04d60a346a885f30472090c21a831310aa1ca405a98c8851b08e40378623053a5a446a5418d8be633dc0c68d53051a3544b97887b24e63384b9296ad0cc2161411c812d053a3a0c803948d1a960d5c35e80cb292a0d8a146c18d04721ca442a83130d4213644cc826baa86352a0c6cd19049e17cc1358d070cb20632135cd1904d619646a5426b88b2) (ReplayFast.packedGroup 6 0x624046809128fe1e4c3cc92d90fce245c2af4209811a0244045899b0412265a0dac08d012206d43cb8793259e4b6411294770ac2140c525422580d602f4004891d1336293c09d92e313ad06d603580bd0012023404581b5123a266c5628a4e836b0024046808b034a01ac47f8913068622a20d7c1af001224f405e8aab011a024404581b48413140c41541af835e02f40468091152208243c992d90ac629ba104d47f035e002449141af817a002405c81af121224f448e8315120906be05e808d0122022c0d78aab036b20ac2818a8a835f02f4046809128fe1e4c96c94a9035e2a7c32a8a2e835f02f4035808d012206bca3f879325b252a44cd8797259e06d4527813b29c2275a0dac0bd00120cb411181b3ae1a275a0d7c0bd01720234048898313fe52a4419879b036902f60d78209036608240c48009017201ac47f8983017a0552104c18901720234045822505b20d4c3918209070e47b44fb8ac5027632e2104c225041206241a980bda8fe1e6c3cc88450fce0efc1cb80bc84130b64112808d01160d7c3e587990412069a1afc20925c50d4e16c8225035e022c1ac88f685b3062439481af05b20e1c112947f23da1e5c532881d02764c2454542d983121c8c36282d90afa525a16cc225139e51fc09d8797103a4c244e94225835e0624004893d0e460e1c8f680b9001224240d7893d1246062439186e312260f94454420980d608e409888dc836701ac4de40bd817a5cd20d7c1b3017206bc4f9822f0cb2281a0d9c1af031206cca3f879324e60824112822f035d08963628729292e0cd449586d7044a1afca4686612e4a0ad632c89de844b0a7411242098d8a0a743949497066a24ac36b82090d7e0896a6194890ad60e5cab6864c841352343309725139106ce0d78009045e06ca0dac2b5117906ce4938659121906be0c48009035e24c43948ab728fe1e549808a80835f062432a8653053228d20c4c009126e023455d947f0f264b6410481b31549002600481af15d606244ba969b159e196451f41af801206ba0d9d397150906be32a8a3e83130894004c0b90312267403582d90dc61c8c0048a91133605a452783e511ad0026035800903660b64391800902d206d41a181ae85b301ac4ce818905b20d4c0048189133a01ac16c82e7062a25e432e8a4485b32a444eb899b15560b6419188d71faa29a218ac39d06290d4e04680911582276cc148a6e862b023404894a9270a5baa173c9470cba272216cc9d7073a2aaa0e4c13729c106d64ad865d144d06ce4a0865d131506be457865d118d068609b80468313002406ec94d0cba27ca05acad50cb22912004c9c3016a1b140d780090dc65fa4bf58d1b053a06d41b98aa8801306bc06e89c3016a062400481a10366128cc378f46836702d4045808f2b7241520d0c375053a070cadc84a2831302d44e181af03664a2404580dd00021b140da89710946068426f95b9062a070c0e4837716de1b94495926903124dd4753813700d635020e4c08b011e41fc83d870720ed06d60448f47053a401c55484df036906ce046808b011e5fecb16829d209106be05a808b012215b41ca94dd035e417a06ec0b501ba06cc2b640dd938602d41ca80dd05ce5fa416c84a506ae06cc0e4967b0b025c8a0d9c1b315250b66044829d05b2163455442e78112128c7a3829d155206d60c3831881bb0234045808f0ef256e4824829d094502d60da80dd016908c6a61829d06620df41db81d081bb1c8c1ca86c5011a024406e83272fd6229c8b140b5836a0e5404680910e524ca4a748315016a08c451989f3145e52a42c4883111325ab44e442318cb22abc1738a06816b1ca499480ad011a0244047969b047a08c48b582bd057602d4c7b4315948a195432c8af12d362b520dac72903690b9e04689df14a654fc54a41b5836a0e54362870283434534038850d0949062683890990c0242420a7c133037102e60c481a101722a940489537150902e6035808d06be0e4405c88cd0a8e234c02585030b0e4e5c4178827260a0b9a05cc391074e053c05c8547062902e6048808d029e499ca54808b0a962a2c05c83531231053e395808d105e20cc413879b056a5a1449583d9079e02442818587029e4c144e343d98122151c525814f139d0f3e525816912310e461c883a7837202444cb814f12fd0e46048808d28ee20bc40e92db081220c427f981f1172231cb7388e30bd6234c2dd86ac86bf29a44cd88d706be293c39589d712a6018448e435faba620843e6982113ad0c56046809128ee499c52541a183122aec5488a6f011a0c544ed86e32ea216140d043159582276c18a8a6e868704dca534315811a165c0d0d7ab11b906260c48209034201ac39586c5062a1aa4454431587061cac8f681b9062a289c32e86550cb2256c52d822f14a50c56046808b02762b143cb881d2612234a0d0c06b0e561b1418a86a90686068449e88ff12325fd448241a1811a022c09981a10f2e2074984899706a70d644e94343811a022c0aa89db125e248a18ac06b07061cac36291ed011626444e783590d52244a173d68512550806495808d0116023c10082e7208e41a48368c8d0bee41d2100c92b05ba0234045808f209e41f4646820085cf022c2fc85fb212a191475142dd8122022c847906e85b7063c2bf838f01120234048808b011e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c945048053019a0edc0c841438e4a0c220a0c14102860512040c31b0101051651886c71ec20d242c18fd30d6e52ca0a0d6871c9d02f605e814502820cac0358d05044635ec3c6934a828b02f498d80bd299202f40a081430d2a0d9a0a1ca310dba551c90385991f0209ac50441418902210c74086551e0504fe0359850817b02f406ec30d025902f6193812c80bf02b402f40b7ab6a50ca057c0b71e1e01ac6a480af04465e346dc40af865602bc78340b797323b6c05b8eb900d635247b98db8816f1ca405b40b986d204fa05bcedb173201ac6a48db912a605a461240b5826e0f82057c6591d0d024626b8630811b2dcc04683d4811f56349419742811b2dcc63285c516e61974b628b2281171b1cb06868b26860db419240898712063c28a88f50b8a043430c83aa80f71abc8f7809a802b0d14148400980f6005443e800924e2274a03dc01510fa49b4004401580d602dc03d8223002a02bc004808f07760e6c02780890de101ee05b80150f8e01ec4bf89c9044a0ad203dc7c700f602e405b801500125c3404580cb134a171411798f914b9022e00a882d0565022641680090d461b540b5407b816a00543ca80b7011e0eec044808d01160244027807b017a19644d28ac5124d02f6046808b13162b1448640918122023441694770a2e1f1c0d980dc816b0244046882d28ee005405b808f077600241cd81b50cb2082200ac01500d602f405a865d040102f61118189028902d63e381a6802b1e5400a806b001202d432d80bd0656088c3e3825f02c902f6a3f8926802b02f42c086c9015e002400a83892c1a050a00ac0092b26005449540bd816e002437580890476050419540b5a8fe23e2057c06b015e02d405e879502cb250400486eb0112196c1f782af134902be05a882d0f2a02dc04783bb001201ac05783ef009e265c0b2899a856702dc04783bb011a024402789973106266a157c38906d502d605a8009055e0cac0a2c1450cb619644ab42af8f8e088c12fd70d05cd05164b3865d146902d605b87c7017a023c0048225070e21ec93983bb0112097c02791ed0736088ca5f83370642530ca448197072e05144a5870f0cc243f405a425f811e002405e88870fd21f1c05b825f044629441cd86c106421afc19c86851ff1097e05b87c70012089441683370d56097c32c8a2b145e0594519425f811a02442b08a94844b0bbc1118337064208bc3d740bd817a289c05e82010122023441694770f2a02dc04783bb011628bc035898b158a013c4864209809e28ba100c2010312289c048808d105a51dc045822300d61f1c3ca8249131628bc562833d04be2432100ca350cb6255a05ec0090cb202f4100832b0cba259a100c7c70446197403581a792825c344a340bd8122023441680bd28ee06d411181a6836b02dc04783bb00120cac1cd804f1529069e3e38795016e01ac0da970d034e5a6c4ef41b5905a02dc04489a500f6037205ec7c70012294c195822300d602e64c8970d139d02de004808f077604b2047c0b90012210c04780bd001202dc0a1d2f915a902de004808f13be1b5405e80b90f1a1bba047c0b70172002498d94c90af60624047806f02863f5c94185a9314624ac51482dc811f02e498d80090af60624a6480910116023c8af907d1276425a0c4c32b001105ae04680910ac2275a05bc0b902d61cb436386a9016e0024045808f0af64c6c5f28189036a03acb3c907c836b02f400480b906363f5c12c98728313532498d80090af61b1c03785ab028617147eb8a291c6a628c495820105b905ae00480b9108602dc05e824713be1b540b5806f0c4e3f5c49540b7817a02e40048843016e49b44ef416b8dde002205bc72d0012022436386dd06561aa425d857b2992167c017816b016e01ba0b5c0910116023c84b964320f902f605c887d031206d40358a710f2a02f4396800901120234048808b011e26945298ac5124e15fc0c78f611e661acc16d86b51e6e3cd426e88f512425a5c0b582bd166d06d643e806b036a088c3e380091086277cb8689a4836b20b400488430e5a00240468091152a51dc5298061073506260358188835f52d42c14189801215ec0c4419f8aca04e20c4c189016f17140b386c70e5a565c046808b011e02dc0cf9719035e0f6c2b59048835f067c32294c8833f00240b380b7065617148a28649125628a4a1982dd26360abc9f9418980121cb40c4819f01da0caa0d3c08d0116241456289ce833f00240378091011e47f20c4d719214903760468091132251dc4cd40bd9086002205cc0b9025a002205cc0090172057c50340b981722424b4d80dc817300240cd839b044601ac4c180092f1a2702004c009017222f40358983035e02f43cb92cf2ac2270205ec009017222f40358983011606bc098808d034d002605e8009031201ac4a04189801202f44578009017a06bc046808b0262067c3cb92cf2ac2251a004c06b035e00240dc947f0f2e22e496786570cb65c34476806d11c500260358189001206d411c83ef0e521e6c3cc88450fce26220dac1af011a022c09882b3033d06be00480bd11f2197448640bd8012024405e806b036a06bc48e892311fe2464933882f259e2414486970d0caa088c1968930835f01ac05e808b041206bc4eb835911ad06be05c808d011606bc50189fb0b0e140cacc41af835e) (q (ReplayFast.packedGroup 6 0x1adc2f58409007e17b413c8223021a1aec35c973517ca0c2c02c8269063a0c6c03582990a9611fc05980c72ece1984076841f02a2045c08f8020822f04a4c74817b022e4dd453992ef168503b6013828c807f1ca4350803f090a040c0be403f807e1ca435084790d361364571958d042900fe3948a7b05320934a1985150e520cdc2a393ad0d361a8453d8be5007e0da41269433051217ac35f86bd053201acc0285f10dea05440768f6b0556007c0a281a71a5e06e45a884cb2e29069e0208f531ee2069c09440ed8e5229ec01f824d286617c434d86a106d20a2419b84590a8e0a648af84d912c605c434782cf00d6054407686eb0bae08ac6978325051508ae14c853704550cde3948a7b049a50cc34d82990a9601a4c64424d8e521a8423f803f0dea0cdca45824d0a950a269a883a312c500fe3948287007e0a2219bc7290d4211fc34d84d905323434347832d80d2152a091c12320ba17d482f43258c66214c3df815b1f2e3e64a9693ec861326cc18442cda11a3fbc0ad923c857f1e4403d429780d601ee1928387039e01ecb3e91f302ba5b1cb48831304860a5c16682bf12ca0cb215fc4d7057e2b9a196c3870c3d0c9635f96c48587093c0ae82992d220c4c12192690f7901ee03d96c485735dcc161428d832e1d8203dc3870d7e638419282b902d201ec00c8a090a9501ee0e7807b064a0ae40b485c301c2038c1c386bf31c23eac0c5837f051a63dc81b976e864b1ca4177c55104860c0c2a6407b870e1afc2e186b70d7a04e40e797b3049e1b1c3d4968905de1bf43948573025a27d403d42ef8b86073c1c386bf0f52247a0e7c3870e4a073cb6286bf0d6e638406282ef0e3e0edc2f783190cde03f4b6142ef870e47cc2d342e9812207a44ee42958e4a1a6c38e902b0e35073e39281ce84c309847ed40f9ac2e03e2125c5951dce092c121829485831714b1f829d28222ef4a6d42958b2a3b9c73b948b0529092e1258caa852b1954777424b8cba39da105cbe70c1505561c4824a828b082c0aa820f028a37ea107c08b0259055686680471bfa05542c78df082ab083c6fd81551bfa4c7439883970cc2401c68f420f8bb237d410785d91bea10d4866420f9bf2083cbd0420b8bb237d20aac06b19e205546fc823f1bf60cd4636865b1bea58e4111978d1ad10556bd086531b01051617f8df9028a37d414c9780828b0bfcb5e401f85fe327c17f86e30e52007c14a806b00ee0f947b98ee0803f0bfc035801f0416055200fc5af05fe01ac37180c52ef61ca419182c10a9650e41e481450126010400f9885129222d4aab90eb095e0002160c3230582088c2f884092aae04dc29b42c186460bfc38283370f96207c29b820b0676583c73f840b016d082e371806b0e521d9c10587c70cae4b8c28a89ca855709ec034808b00d621643718725114a2d246b98dbf07ca367213dc08b1939087e035808b025a5e4a0d9c0c50e4a03947b8869b05d21c720c9c1e9070105162cf819301c901a61c5814500d21c9434d94b325964eb4a5998f506290516177872531f203140348ec908460c0c7a696a10e4a1a54084871d0e3607bc174862b043d01a6034855081f70b0407d953b0be10316392868120c2510a034c72502d21c9495d8fcf0a8e279c04586eb05ce1c142eb81f900d253748f685290be203b413d96ef018a628406683932d6e51040a240c584ee4aea034c72505de0b9c0fc8fcf0a8e279c95d808b00d6616c03484290a4a0a44ac1973d01d609342f682ab04fa031418e81b30d320c94697804b062a025463088aa862b0c547d543258082427c18acda91ee10aae39298a10d42040c535424d885263e4853827715a60324c50406985de01ac173985b0e021c940fc98f91f9e151c4f392bb01161bac38285d70bd617c460b86bd00d251ec94d93a504f609dc95597391b521a841268fcb028b0c54192805d028a161c1558c7a864b07e40ee431583f20774184c1f900ba3e9c8e3815b02450bbe371808b193a0b9e17782e70dc65fb2177c6c707e20ebc39282e708461c7c68e931a85cf1b1c1f8808b05ce305ca6486811e5a1aec7e9408b85de4d0cb8c868b0e1615f404542efac2e19d47c585c50a9217ac23f88ce85cf037c07183b10d06296216ec6c106424b5a16dc24319421974736400980121ce201dc00900750116004804485b3002428342bd80121eb215ac00926750ace0048ad6855f00249a240138012004a135c0090e65098e004873a84bf00249b4423b80124d3a117d8e9011908261ab8262840313f42c789c4835f06bca4c418985fe062465b41b58ce256520d3c1e703d25cd20c4c3510e0a06d40d38188836b1c1405b8459319e1c1405b84591f9e416c39186c5034e0e8c7e596f709f2525c081852903b906ce27c989f2ded069e3829687015d062605786e30e46194c17f8140816f02bc05e80b7028a0bfc0b5cdf71e09051605780bd016e395c0a28c1482cb4d340e541458dc6563c37185470e4a01ac0a086531c1a350c77c8b9307ca3aca0a0c06b02d601da05bc14100a6393c17f8e4d0caa38aa029ca3100a602dc4654053828a014c0b286e32ce105960a28053300201ac42c85470e4a05940b5cefd1c1e3ad41f28b9482cb14dc2a38c990e4a02d40b2820b1da63dcc6d841659bfe3dcc6b64145aa9223ca029c1431462) (ReplayFast.packedGroup 6 0x1663718e7b01164ffa029c0450dc61b9c04d86cd0d6e3adc0298ead1b5a0c8c02c95710b7a16fc775808b1de5016673d8409081e17ac77540538dc63adc0298d9f1b8236dc6c8858700b2146440c92d924ce32ec24488cb1b9d0166204840f1b9250ccbcb40538dc601646fb86cd0dc61b9c04d80451d6e014c02c85d70b7a0c8c2c3944509121b8c465821880b31b8c35b805900bb3b1416d85ec80b31c1402c80b708b2012a02cc053008a1b8c2c395d50119014e02286e31d6e1b9c04d86cd008e3a3c02985bd0b7e3c540458f1a80a70c8cab88409081e3c54a198c7280971b8c2a440458dc601ac022804b1ab2087c18d8366809701ac3719859008b1b8c03586b72d8a35646ab86b7291d00fe01f8727009601141d98080808b016402980451375014e421806b0d9a011402587270de221ec4118981150e01840298c531459016688f804a80a7338c6a18d372e0206e2025c04b06360592025c04b00d601142408a49033233041cd404b8b320c5c90381430e4e0ebc4ca81cb02ca3e1a022c72707060ebc02584810a2a0114b47872105e2521c1cd40458f1a00fc1c18843124a1c9c03585850dda21f43e3804480970ebc1c1804b069e01ba022d1ed0089012e1d78727061e578c0b28383007e01ac3d1804b11065a3a025c843124a1bb443e87c70b0a011695e82391736011cc108dba807f18142bd82e6803f18641e6400f98ae5614641400b80d6002c2c282990e521bac00792bb05fe5a1c034803f01a6168c0f480f90556014c93e859f003e455c0a2812b05d6243c4fc8cee807f0a6400780692d0e1b8c06285af0e5203e41559439003e03940a288bf13fa3dcc4c2400f80161ca4007967d207a49444ee400f807e002c0f781ed03d2034c5f287290a8e167c2d280c7003200bc7a8988f02a2003ca50954e807f038402c800b02c618f439484f90382632a01dc20b14210086adc93d0801700fc185831b17ca0a6437585d700b209a4005802108b203ec025948b0bda17c423b848308fe5d9c02e959d249e0284022896306ae56e40b880b324aa48dc80291f11e1a00ec8e740a1804200fc18e831b2e6a0f2405040b39f4218cc42b875302b63a5ca2c9066809700fc14c802101f6116400587290dd6175c13b82790df21adc2f584771fbe488c0ad908480431ca401f804b04ee1be435b85eb004255cc35d824901f20c2c18e831b17ca0a6415c87010a52269ca6d857115ba14ca025c02100d6522c21d854a804300fc18d80f9004204341ab831d09f2012a02ec4b124ae400c0ad90908043008407c872900b238040058be5007e0c2c134831d0a9663d4043804b0d2a0174c67817080bb01749ba91bc80bb46f45f088d504ee17c42968d2f2bde03b2025c03f063a1ca42a598f5010e03e402c8e010016175cbb380b304ee522c4b181710696012c02e81cd136605848a440b3807e0c6c02c831d0e52152cc7a808701f2380400582fb05321be435b85eb0a5a03ec059811f01b612341828a750c4102cec74834b009500860598729007e0c7418d8059004209dc37c86b70bd603ac13c80f91c02002c9108305136503ae34a8d64816700fc18d831d0616008413b8299016614540fa40b385322f9439480eb0df21aec080402181f20164394948b2b7213e49d0400b807e0c6c14c80210016522c28a81f880171ca401f802100b20c6c14c82770df24aec35c86b70bd60434059847f018e07e4adc800b310e1e049d040b3807e0c6c394802104ee4aec08686f9063a1b1c05989d90e8e5ad2086c1e130dd02ce01f82990e5209dc37c86b70bd6008418d80b32ece1c4c10a81f881671a5410390a28043008401f831b014203e4c3781e701a60c2cb158357086e0c745f282990e521bac2eb810d31ea63e44e88169018202cc5698033010e0c24094852d0382222a086c0210142152a07cc2990659028602c803f063a0c6c5f2806b05321ca42a3944101424aec37182ff0e3609dcb2f827d01d617c41558427003e0bfc14c83150a2a010445f82911a5d02862a3803f06360d5cc3780d303ce167c022802f00322f94035803f05321ca413b86f90d721adca5085eb02a2002c16887810a290116394948b068e17c2010cbe5007e0c2c02c8269063a0c6c14c87292e6a008413b965f04fa522c2f885c701d601142a3847f084e02cc0639767274203e410b828d2e6a258c0b880f92d0211642eb8119083e5cd421b86eb014218cc428884f26c61fd4086937517c2334c2fd918b1f2a048c3dd8f68821b5cd437582cd021a00040ad8f5e821b01ac496938f01460e7432a814515f633ba050cd2f26ea471a022c29917ca1ca401f802104ee522c075965f0d7e17c413e9735086e0c2c02c8269063a0c6c37585d70a9663d429680b3018e2bdc05081690702047c184834b0d2a04348f7824b0872045c8e8915521de01148fa4117886e1194076410d886e4dd45f08d2f08ca0f1a076c3c717c23e9a050c43701da028434a8c7d04162f8408b40ed93660b32010c7290df21adc0868be5004203b40d342158016504428a41a78a9643248d6417d8422124a010c03f0e521be435b85ed04f2088c2f5810d2e6a016418e831b00d60a642a3852d0166031c57b817d31d2047c0b898cf004105f60dc804b26ea3334b6598031201045e7f78465247903b601387290df2))) (q (ReplayFast.packedGroup 6 0x13f40ce95d2814f036c005806b01d6116405b870501b6151c0538d331a8206e469397f319be058427e853f104a40cc68b40a781b6045c2a380eb08b202dc0538db11b462d0c6ca858f08ea574c32d86611036317c41e8a46814f036c08b854701d6116405b80a70cb60f0465240a78646029c5c18ea702c204dc23d877f02e9029e36d87050b4a03e40238b9102c2029a07cc0f92fea076a07cc0db0e56022c1c78b7702c203e208bc459016e032c06d8dff1c1633d46b6858f16a657542a3814481d7116405b80db1daa151c5c98ef91d6601ac6a197f51b65032e07580cb01b601ac0058d42821b0a747ac837906ae0bdc1b140eb827e032e08b865b0236055c08680db01960c8c1ce8fd501d5032e06580da82470c8c1ce98bc822f036c0ab811701161604549812282af0434382811b07763b4c6d881570646056e97081418fa604a63f283be822f043408d81171b2a62346d14123821a32cc9c6818118bd043606d80af0e461b8c0c4811b0116048c0868cb5265201641f28ef882470a9c08682ec8237046c58d865d16d1046e04580db02361604549411b8236045c5a1411b8776036c04580af03121b8c3918b932652046c21a8140823719545b44117822e0e7406d83bf0fc249ccb92866103fe139cbb34117873a011c5c887c93041043600580db8102022c06d80af021a18142c083892c19036e045810d01b604b408b82a7003e046c09141178236043406d811702473834b988db2822f045c08d810d01b604b4045801f1969046e0af810c822f15ec08640db822e043406d815f152d036e08688430236048c153811701b63c0a08dc11b02460c3c14e872d0d3616641e183848247045c176411b821a210c08b8fd71e065dac08bc10d011615ec0b3410d9d0a0f7c035874d011603eeb4d807a803f171400f40ed881a003a065c00b1b65022e035808b0016032c07682391a8606240578cdf11fa34ca076c0cb01161ca400580ed03121b8c6118ef9172636cc6ee956081db032c05780ed18422f645818323073a3f5460d40ed815e03ec6d88b431b4604c407640fb815e032c3d293750301032e07d8b5301f635b45f4806b19ea254c6ff408b81f6022c70880cb01f601ac67a832b04465e346b6408b8116043477e86551cfd04360458eff09e61bc4035808b04723bfc065887d0f8e089416b8cb28117045c08d810d00d6351c04583bf0fc61f1c112874c8117022c07d8bf48237045c086806b1e1601ecbdf411782d604360658117011602bc08694b5001e4be44428841312e531c738410d821a0e6c111811b2f1a2f6208dd74f0586326208bc0fb02590436035811700ee0434329807b1a85045e03580cb19be022cb9880ae819703ec06c80cb1b650436be28076820302d441e40fb820203ec086803f019602bc6d98c230d9e0c8cc7f8b92821b040405c8f05017237da080c1010172093c3a6410181f60e6c111824f2f1a63ca07dc06b0172351c0658d4300d6093c626865d1a2d03e61b483e3226903b62c786d912a6531cc0b883d072e1e543e381a303520ce40bd95390642571462f40eb80163b5206ec72d035d036e31a865519120a5c74040d981b2032c0358cf906462fb436a98ff16ad036606c812d115a037406cc0cb2e6230d4936887d0f8e03640358d5a81b355845d440bd84461ef2059c39d2ffe1d149bc40ad82f202d43bf406f8e6201bc421918d1e2d02ae2fd81e48143184ca82803108a1020636286c90a9901b609992f480c31624055400f80c201b4007800b047e21d2036c06102ba003c11f894480c301b41238e31014201841e0800e80c3018405680a1001e002c42a82470cc2194c6bf80811bb5018603080ad1cc201b41a640ad801e02841a8831310aa19dc7a380fd09f102ae27f89c48143003c005883481030e749ac952880db002c0074061801e002c72b400f80c2003c63f406180c2091c035800f00f50186468800f801e0184040400f814201ac2eb808b039a003c0368081188a093cbc68cec801f028403585d70116073404080ab01b21f94161800e81570204b988d10814317142f68223010201ac04585d7039a5e346804081939a0b0c5708c8080c3057c123405d83b214ec12f40598c0a3b1417f975680a70cbc7bf404b853a0e2402982cb1e8e0c44120804b0c5a0264118404b853a0e2402982cb04823d1c18880950095014e1c48093015602b4118804b8316061c0e84045808a00fc02986cd0de221f43e380590236012c6cc970d04463aac4168047025a1adc1cd86750c92122493387171d650166022803f00a6046c096806b011634aa029c0450236014c01f812d0d9a01ac11c808b19f21bc4442888710821fa41334053808a046c02986cd2e9e1bc443e87c71036012c02c871707363b3c5ee40599d020f7405e4053807e04b404584ff007e04b436686f110fa206c416851b00a61adc03580591a6e19d444e405989fe1b34b95813b0d6e19d432484890ac2156c93385851b4e4e8c9eb83233099014e2aa803f025a0c9c4c0404b808a00fc1074045808a1b8c6c886591b921adcb62808b2ce1011637180450d6e39b432c805c808b016402283230d6e012c2f585ed0812088ca6c92b680971b8c10c80530d6e1aec33a820d0c92126c025982f04b22a0c2d1891527ae1c042f740598dc639ec02c86551de5) (q (ReplayFast.packedGroup 6 0x73c0ce81353142041c07e81030cfe020405780010e4a1b8c37c97352826027c0d181990ace046a04fc72503165ada040c19d0e4a628407e867f158e0e1c34d8103020e073c0008715009e0dd437c89e70332068c0b4814b0102027a0d1d7551c750666007819b033210ac4d58081253506662958529135504d639289e30d2a332c02787208213096446581091f6104960b580ba8237066493781250235018604b8061090a04d204bd54900d6073c1c3878e80c3025c04a81a32a920104064806b0a2a07ec03082fb0d2a076c0ef84b9101222d46da90c283bf00fc32d81e483b701ac0058069048608ac11b82312df208d2030d549002e00a4035828304a6002c03041b5801609ea0cfc19f2f99046e9668156813f01aca83811b02a6027c141416b8016331a086c16b0891027e00d8448812700049348725041a1adc2e98448804f00045f2910c80031c9433d869b00020434b02809f036a3edc1388340800319ec04f810d2ba2151c00585f300d6025c00b802701260264020860902a6621445a90cf21d643c486c8001055a0814110410d8fae55241318244813f1f5c06b80c909f219ecb7d4061842a195c0f2404f80c2013c10a82bf04cd013e45681df019e61ec1c383132d2241341209553223600fc11e804f0cb2085c1b2808b041606a433081da80c301ac03088ad04ed0226274800e80c301ac0ef839701120184b0b82c080c3033c8a8809b070e00fc3c785bd0cb2082c0d4822504321b5c04f804f01160184190810c813f083c04f8206847b0cc44624213876e01140d941df80d60a7413b40fb847a03ea0c3c107206e25440fd40f78cb206a2067c0f7019e1cb410940cf819e03de127829d0429033e067838d062e1cb416481df2236061c07b41df819e093c10a95470a66096c26796d50c9a17440ef84f5093d033eaa383170e5a033a127c24f04cd09de10a807b04cf194c01f42638caa085610a829701750856065821484bf5a2c04540cb8cb200fe01f80ca84a300fc1e8422f807e08ba046c03f0119093601f8638813700fc04d41eb807e07aa124c03f1429091e01f8696848b00fc5204243807e26e211bc03f13d508d601f8938846700fc3174231807e2982115c03f141d089601f8e6c843f00fc6c8421b807e324a10cc03f1a41085e01f8e7a842b00fc750420f807e37b2105c03f1d1d081e01f8c0c83ef00fc5df41f5807e32820f7c03f198507b601f8c7483d300fc66a41e5807e25da0d4c03f1d49057e01f8ef6828f00fc78f412d807e319a06ec03f195d036601f8c54817b00fc05d824f043102ee01f96708167189400740af807e0862044c03f00d601ec10c405599a200fe0448055007e057c05780d90ba902be01f860505521902044c641007e181402a839b04860364120823300d6057c1c38089053a2784456831322362ff481e86fd04ca0cc4bb9810c80df5b2404540638a16022a02ac641007e18140318395163a18340af88e70b0201ac037808b01120a740d4804b0536051c086892500aa284c2448499015e413420e836310fa088c33087c705ba0792044c03f025901be01f860500c60e5458e804f0259018e044815f00d6227c0448063007e0c340af82351c5e02243028981007e018c1868aa102be0a3c04585890baa00fc37595fd0166600c17d82550179018e0448cc6807f018c1c1803f0c0a1cb418d931b2992559c32084f523da3b2406e81f70d1d018e30286412ace0c6c3968383007e1bac03187a3240e2ff405d8661053a01ba031c31b0e5a1814ab381f700c607a43308f5a80c701ac30286412ace0e6c031831b0e5a0e0c30a825313d200a41d690e883d318143209567007e1bac1cd94bf01761cc411a418f831e022a044c5150af60222038c0710115079643d927310fa20b438492651a7d070e2b9808a818303040454089ac2e007e044801e82970b241ba81c28237020453340cb942a052c0358d591dd6372419180cb01160a7408d8f290db23c540ed86610c9a1224a4685bb0a3d076e2818bb52a22224c0bd882d0c2218b2065c11b019506f609881bc82370234035811b03b608620d1c3af1f99032e06581e51c3e0e0c50a82190e5a0c5c14e8bfc826704cc3c29142819728540658e1f072a068c39281e583ca3ca2065c57f0195077e39681de83cf00b47e841e59e2a37240c0858f1dd5013e0c7857f053a013c7e698810ca22fea065c38f0195077e1c381a283b7012c66441d19f12155c7fb41cd9116003a0e5c6591a6d06be6018659183905260a4800b1c0e06bc5a841498292380a0d7c1491c0601ac67986411ad604b41958223296a225c0a240818102420a0d4c08124fd069e0408dde83470204af0419d810258820c5c08106c106260408802830f020445341798102525a0b5c0810435059e040945482c70204381415781021b0a09fc6e112a902ee35780bb00a9046e6ac8dc91dd6254c619411783be070a053c4d50751023e11b8249228a19ccb8c8f4b31aa091494f80a7011d03ae32c8d8281b7599c13140cb8102528a057d2f91435029e37f86fd2c2e2b4cbb98251241627ba045c0db0016022c07580cb014e003c6f184e91c15022e07580cb1c1a032c07580db031202bc053800f1bfe022c0a283e71c15022e06d8729011503e62e7800e81d7029c2a580db0e56022e0b4808a816f) (ReplayFast.packedGroup 6 0x2b9c02884e7008205c419481570c3a0cc412a807680a3023c21280150e52149400098cf00b649440ea8ab101b22b8c035805700a20064273968500b234ec12a816900ef2f240c3807716162c04582978515f901de07b8bc5178e2f445e0856900ed03de0d780f702b9061e7ce810d091905765ed8bd32f0a2f7a07bc323027e1f443ea87c710525584b808ad1185d023e00a808f085200fc0ae84d301ed0576047842908fe13e4124838721cd023e23f8015030e00fc00a847f2c72023c0ae80ba830f175c55192dd1e9603de8a281ea81b3017c0e140598c361a5480f403b8d2205a200ac001002a065c01d804581ee00fa01dc00100d601ec013c1a90cba07a200ac197002a009c21180cb0415009e00a8197032601ac105807b0cba07ba00ac1970076061c0c9806b00f6064c0138ae71a1a01ac04d87050b5201045f2819f0cba07b406c81f70e5a532418d804509b2016434798a1187e040c4d8812d002a09440ce82fc833f064c5f2802715ce3434035809b0b5201041078219040e1cb4a64831b008a136402c868f314230fc081821f1362005404682fd026206760bd827e830f065c21182490076065c0c380cf041d061e0cb8423019500ee23f806b0776065c0c9802700f600ec10382190436006c098808c8077065c0358193319e01041dd87051a1a061c03d803b013616a43829251033a163c05591bc833b197462e407b886a01ea01dc39d07761c140cb809b0b5211fc0c98d0d319e0ee45f282690076136434a84f902061484143419788fe065a0ccc58f073a0a820cbc729001600040cc84e700d64a140ce8197033e068c5c38ba9073e06c45ab8b9b0646163c08e98032bfa0954af941a38002068c67c8d5b047234dc1ce8def01560584536889483471b7c000832303460524776839d10e617e4c3141a3800205840d1876f02d230d20d1c1a31c2a1e940b48c2683470584191895313aa0e740b48bec833f092c7918f111aaa2e8c70d858f06460584a0241978166092c0008197175635844a981691875065e0cb8e1704722e743d281611852236c9948ada832f163c0b485b7107a20ec3e392732d5a2d640cb956117dd06660cc9285033b0da48a0419983320674394800b0002139c035819f19c635bc6e58da7168a1b5c2c785b7107a20ec0b487950f8e49cc5ee87a7037a0ce4be1870d18c60c842c98dc6833f066423f80b2833b002c1808dba833336f40008dcd0e52092c2c784e7017235c42db883b108a49cc3f48bb520420f120cbc06b19f506565a280b3168d064e04d80b3007d0646092922c82bf078c92d4147848e051c2c3815e83171164275407f88b201fa0bec459046505ae22c844282cb1164220400f88de003a0a5c471001d050e239800e826b1184007412588c6003a08dc469001d043e236800e821b1194007410988ce003a079c45d001d0316235800e815710f400740a18aaa128a045c5750115027e2bb808a812f15e404540938936022a048c1950115020624e808a80eb125c0454069832e022a032c511011501862bf808a80bf15f40454021add2008202ec4cd00b90166686912880ab090402f40458002267a018c0591d8d002603280088057010c11640298052036432e82188053086432c82c3007d009e00089508037086410384c9041d005e0ee800e8003000439280272edd000601388cf00020114371809e8003009c4678725002e1afc350800104fa09e497f85ed00a900063928027119e145406286a1003600043d883a480031c9401386a1063a0bec00d8001002e1b040868331065e233c28a802925fe0a14015822f229e06cc0ed81de805701ac50680691cc500a600b8725004e1a8435f965f119e331a00dc725004e1a84c2d88cf075e2924ba8831f1fc20ba200bc029004e233c00d82e500021c9406286a10062005c01581df07321be40ab81a704fa112c292843280630c747db8061076e064a014c027119e006c1728f2d30b6145439280690d420bec18e81db00c2084c174838080372f9401387250d4200a401388cf0a2a0004392831d063601840d3801b04e609f497f83ed03f2001405591a4803700c4016801b00d6112c96e843300ea01e49f0852102f901d6018801b10164b72030c7250e36043c38f402780c2000439280930102616c224832f004e0edc03a8494804f0004392844900520a540628027036640dc7ba8103001e028496e81dc8103018404986e301220184000838701021aec17189f48103050c04b838700c2000414a869524d25874162406180021c94035806101a6033407083b7010222b40ce8191033e03ccc2e98cf0d821aec35f871d0d2a1214a24847f0506101c6a240f38102018407998cf115a01ac03d8547015d03ce03083b70102067439280450e3e168c2c1408181e6020412c816a81e701840408165036a020412c80ae813f01a402a408180c2034c34a82950102332c048c215008a01a4133408180c20edc34a93d501a60a5435d91f30e02033406f8091255e0e0402280690d72332c040806b0546303c29082848103018424298ce80c31c94035806101aa038c341985b076a1ae435b804527aa23242d381690afa34340ce903f0616635c17c808101e60a7c02682648103616c35b8045296615f40ce86b90d060ed403582f9053e303c14140618e4a018481b8109024a)))) (q (q (ReplayFast.packedGroup 6 0x4862001c0351fc6000c002929f0089001605c806b2352000c028803508421ecc2a581f92b72149c01d81ab02be025a001c0b9003600d47f192bb245a010400191a903f256e49ed819b000e48ac9f29133084207640d581b722e2422423b8113006e486404c802b0e92489c3c3894f02fd000e8d480b90036487c91680030bee48bc2fd800505ea0104adc872900161a840218f272265001e05c80351fc6039c0749089235200840db8420800702e401a80e3243e121c91680411fc601742eb817d109e215c3fa8753000605ac003809900fa4224073953b2352167cb628021038a06b410e4003803648b401a80e300ba175c0be88570ea621443c484870336487c95d8fe3018602fc26684c700fa48ac91380030c8630140bf917081c702e4043c1f923510176021913300a34f948d44043803600d42a3806b02b21084b919030806b46a405c80ff03f256e4b748a6314f2066c79d81e3226645c491580352b7e4a3423e9219243e0fac29d84cd0502059201ac0ff2112014401a8043010e120c90c40518172422453181e1241e07e40cd805d000a09bc139920100a20b543ab405d817229e48998a6303c2483c1aa82df2b7203fcb748f3b22e2044c0f1922b251a486407191cd04f2546c7b1847d00ba487a071c355057a0fa41f58af5243d023607080d101c6135c04640d5a8c2035204dc09b00d608e46e1801b17423b940058f170e52196c0b08cc50ede4ca4617409b8036002c78b804701da01ac11c8dc306462e840238239015e555a044c01b01120004005814c811303ac05c8239013602246778d1511fa336204dc01b0172002c38282390b7221143f480fb0b1e026c32c8cf90302338a07dc0b90292561466e40eb8a8e006a06ec0dd01d602e4023814511fa531c41d9273176a198400d800b10aa316a075c00100d634c46d080dd12a62e02072c01b001603ac6cc40dd81ca037400f8d9881cb037405c801b028a039407d87a5001600c207dc01b00162dea072c01b00160f2a06ec0dd00023aba06ec96f01d602e400d81452b0a1f8493982a4817302e400d40d9985a430a06bc5850b12033e03080d681931b5c36c824a805300a43218061031e0dec3608096818f006cb028e01244502ee036813319d502be0d08238815b006c934835110aa13dc17a8a2904d20b1c5f88972813303a403e4095805a33043fc408d9f6200fa02cc059011a025404c80c5015e3e3204cd2450aae45da04ac10f02120742046c08d021e04247fd408da01e0314924405980b2228c08d80c8808b013c022922280f7063c4814077826e02b2034c5df2d7d00462f98011149a11dc7da847d241a4824130920e80972e745d5858f049500ce0199893174100ce2cb8032808b043c90f403d81e603147ef40338b122e12013c3510035007e005801b80d6006c03d803c803701ac034801b041e01a400d865d03d9006e013803d003e02ec00d85c501ba07bc13a89ad0cc20e5c0638648803f033c00f801b0096086a00dc04500d2197400d80770119007e00f805f00c6025401e94b3296a0c0c2e485c728f600ca022c0cf0089025604a8098819f00040a3802701b2197406740d9842e082c47e821e804f0004013403d807a092206ad29f007d033e03481e903da060409640298052111205ec643245501a605e801f0aa252d40678248807f018c06c4033806601a401f402981be4c0a00fc06b007a00a432e81ef000207a40fa801f03ee093406e93090b1e0bca014c01f00d600a411280d5042e5c5410f403b8a4e06ac01d80d88153092c2cb908a809f013c08681351fc5013e0c88fe4807f025cc12808a807b0bbc01f81eb009e00f41c3829d015203341eb40a9a00e19dc7f3853306323d1c14e8f5906620e1c1be874f019a02a45e4808115a5035e0c7808a81ab089409d820681970c8c36d8872819345ec92f855724b902be8048557201d026e6778d2303023362025c08903dd007e01e80010096007a04cc099012d014e0c7837a803f145400f8248808b063c022404b91622a82022c00100c2011404c80c901a6035406b851d01ed01160308001007a14540258045012603dc04b84e51dad012e1c488b706fe0df435f95f8808b018401e8515008a0e24029804b038e2b64569803306fe01bc81e859a8097012c9ed80f68097012c03083890136041408380cd007a14541c483b904ba0df204dc0e5088a0784032c7df0115012e0f881f2808b01940408096807b03ec01f8653007a012c10a403d81f600fc0f5803d031e0e2404d403d871200f4022809b853a013c1be404581f602ba01ec17b008a03ec01f80cb041607ac2c4804f066a1d3c803809b0912198401e971b2951032e07d80ca808b03ec02240a189be028201dc03b244d03de0c78061013d023e08c8bc880ef0864098820680b3404c5598f9080af015c8dd91c5021a3e9202bc057024a04d47d440579f42043c8df4051a112480415891cc807748ac2ab9170802b023c0058ae300ae014402c8581002a010401d8fb30a8640fc0f3405b9f66061408b83288077023c02b80150dca00ec30b4059802a023c372804113a22b8cc0d405780ae151c0474057811e0054372958f011e0054000823f0a4a14a45588057012e261c06c405780ae633c5518bc880af633c04780150dca0004942823f15c607e4035852d0a4a) (q (ReplayFast.packedGroup 6 0xa025c27d0005010613880028073121c0e640358b122ec2016c07d026e0192010c0c3000600842a5803902d1008600d801f198e009c001806b00421c0409981bf0f66046423c847f025a015402d83130c3a09b4247402182b2007c00d8cc680331a3427081308023196432d8c590ca619646c78153004e1984189800700d6196438295e71e8e088c12080fd022202c466c932900823622007c4d10a6a1794007801109fe03ac02340118b3a04dc07580348007012c001816f27ca4fa455680eb004200040358011003202a403787c1216d006600193e5155a46aa008c00302de00b4010817101be09a4070802f08ae00640699441000203c434781550002012c001944102e205bc016802101be09a400893e527d203ac03580a3216d013e0c380d88097008400f800300d6295c0b8816f012a037c18989b0808b016404f4003803e000a01ec00711d1002e03081588007000c0058705004201ac2a5803d008a012c086810702c2013cbfa858f00da157489a80e7072e190c012404f8472045c07185bd016d012e022806b0006012c11c8047015e3dcc1b880b88097002c022839d00d6008406480030332605c2c4804b1d5634943d28034809701ac0cc81c91a6e196c6258027062612140568286808b000c005806b008a36646dd8da7311a338a022c1650d76000c005806b008a08e466d8cdd00da53945e08397120601ec0bd8bca808b002c03580030082011c6d286fb0ca6088c494904d1b7d01060bb988d01c900f60018021001600f45a28659167d00f603581b901920c8c01e80410106010e2de8007021a02f408384fd10e24c02020c06b0372064c32c8b670b1e2daa01ec06b037201045c3400380d6000c0dc800b007a2e1c5a28041817e2e6c2c78192807b01ac00181b901d6002c3828021007a065405980830096064a01ed1ad004203ac0a28455018601040c2804300e600f2021c0eb01860614010814508aa01040758455008a00f2020c0eb00d610c49b2818501f1000e01d8002807b03ac22a800702ca1a8435c831d229a102446c804f028d00ee0618029800e05a2001c0eb004200a42298003250a46948d180f32359000e01080eb0052114c00191a501d604d48d6402980d603acc748431234600a40018109235900a603580eb31d210c48d180211f6a00f48d6400b8002002c01480210086014405580411b9602cc8d6803b244501460058029000e152c77680b30cb644dc8d68b252652030a021cb8f001600a40558ba90166001c06340418156058489791030077051422a400b80d603ac092800b047206e469f8ceb1a6205840a780bb220616142c38bd10712051407b8139010204ea005c12500160c1c5d4400b807603ac0358125001636bc7578323026e556c0b294ed0d7601dc1cb807b00e6030c085400b807603ac092800b1b96368437d9787016a088c11483210fc6194c6348a511ba1002e075812500520c8c0b089531ee6306402380310cb616f4651816522060a4c1ca86bb0016014a014c02100d600a4075824b024a3b346e68bab1ee63582014c001005200845d54029804200046e6824b00d635840b089530a96440c61d8029226a026c12f403b821a00ec000808a807700ec000805080770084000806b02c2010401d808500860c8c4a985bd021e0a4c03080b7020e03ac03180ab032244ba0c9c323073a600cafe85cb0239057668a8d2319b2066407f414f89fa57c42d940b99b765c5476e40a3925a028c1ce815d0172053c0834147a42a23647ef400b828e002a0c8d29f2826070a0c7c0e11791026e2c38597013502e605c81fc803708fc00d4185817234ea088c0b9022105fe0ea801a82fb02e46d5416b81720e7a0b2d2ff0035057e05c837882bb02e426541599526006a0a9c8550035052631e801a828f02e4c3d4145817256e209dd855003504ce05c97d2826312e400d412d81724d42092d2bb0035046e37a801a82331b9400d41178172385a089c0b91c39043e05c8bf2821b02e40a4410781720512082c0b91bd503fe05c8cee81f702e46f440e98172379a073c0b91785038e05c8e14818b02e41dc40c3817207e205fc0b916ad02f605c8b54813302e45ad408b81722d72043c0b919f1021605c8cfe810702e45ac407f8172386a03ec0b9188501a605c8c7080cb02e4589405d817231ba028c0b91ae9010e05c8e20808302e4711403b8172386201cc6f7003500de2f08068806b006c32d86590e523214600806102f100ae06e8afe805302e460f400b81725172002c389031e0192001c01b0172001403592bb0016000c0418085235256e4b7481f91e764f6c03780610182054c1fe808a8007006c05c80052576002c2a3806b000608240438025a07a01841c4818f00521b2a001c01b000a0094243921f2576002c7f1800300d648ac071806f042205bc86f91330072076429d8a4300fd009600d80b92576002c00386f90d721aec3728a4d004a070c0308086804b006c95d84e10b5a003438091f2800f1ca400d40058a9602e400d80050042001c012807101f2002c1d091a8804b0084003921f009e4a348d44021ac0a006a005c003006602f2002c01b0006001495d922d0a9614b494f9219018a3f8cadf80251e9e40f45ba8b6b16ce163c915400780364a7c001941313ce37149154005a43e01ac91680f31112) (ReplayFast.packedGroup 6 0x5400e8107170200340048539003208a4281800b162d007600186df0646000400e80430115007600a84fd0b7a1b7c00c84fd06460004ab8840f16e90066004983930d1005632c8b66800b000c01580270002004c00a81371ee6608417587cb103e00641cb80052c1e054406185df21850066b85810c802b000c00980270646000408380231d5e00740ad800100260e5c00c80148057000c0138001003e004c016802f1ee600aa017ceed00460432016cba9017e05ac00498608057041c0118030804f004c01380298006000400f8dcb1b322d146d3988d1b75009e00086590022364a011c00930c5004e00f8001029a007c00982390046029469b839d0cb6312c012c8e1004d008e00981b90472066467184750cb619840a98c40803b000c06e8c188033000c05781d7000b000c01280610009005e10180da802b4b8c3e5878302c205d2006c02b000703ac00a80e10032003409398cf00e200ec000864300a20054066800d000603ac0708019024e00a4227801d01620464c678189024201c494f8055002e00ca00cc055002a03ac01d98cf00ad005e0118034802b0054014800700060464075801f000205fc00b805f031a1a8434c86430142012c33e8059007206241988bc8802f001c001801501d600a4035803b0d421a64025867d0752015a00ac029000e000c0758001002e1c046868015003259e407e84f9280e628426c82bb0f8a057a00ac00701d6040c00a4019800e000c0758119002e3434000817f05c2007c380925100d604e401f8029003210dca0584d502ce00bc0e083211792031434d8bcf0cc2123c111802d0cb2601c3ad8f311dba1a94789402d80d600ec01a91b102fa14f451d8088803303ac00b801f031a016a00bc0030002494400380eb00d605fc09c803f001a007c014803b008a14c40538179250a2b9c5518bc902da013c0298932801b00ec075852d005201ac0069737009a005c00680eb00d600a4226929f089e503c01f80e1011d00360758019001a242c0259400801b03ac035852b005200341d4852d00b50036001800701d601ac014844d01a26434006940b09b2186c02098a08033001c2958162801b000c075806b005211342968039253e0064a0780590019000e02e80eb000600b408184f880bb03ac001800701a2005602598a0800703ac032806300060004321803b023e017402b8015238e014c0194065800e3802031c0030002190c075806320b64a7cc3b805880c7000c000864301d600ec02e8057037600548e391c10aae459a02ec0eb00b700ec00b400381d6016c01f80c100be01740318045000e000c0e0816331ae0dbcace815680c7016c01f8a4d0076015a02ec06b00b600fc03a80932149016e01d805b09c20234075805680b7011402f805b012e000481e80eb149a13e40e681492e81016e04880010b590116003804502d2030a022c52301d601ac2928055005201140538016808b00a402a80630d720004321852301d6143c29286c100724a7c0c4818f0089015600380eb009621e401640538a5a015c00a8d2e801b018c02f929f001a00fa028d1c3238e04248db400d89c24a7c006402d800e012c350400f820216ca004c0090cc200440a9801f0ba90026035800f0012004e00f80870cb203fa007c00900d61c140d8801f047206640e5815c8013003c01686010bf200242de83230dae17cc009870706aa014443888250a8a0432028c05309f6043402a850300be06448a58aad24ad004e007801311260c8c3e8810d26fa4b8405e4013801e004c33080510e8a226c086937d02a60172028c009001e00b430085f90cc61b5c191835d0b7a21c43e392e30256014402d805380a6041a02dc10d0a064b84038807901aa016a029c4fd0219014629a810c801f00242de83230dae0e740a098b503020efc3f188710a6a003a016c05300260024191866100a2019408380ed0666054c016955680cb002402880b30b7a0c8c33186d70be60434055860710922134438874509f6140c1ad813f00be1c1c0c8805ba4ae052404c4055821a13f402a40518012004c2de83230dae1984028805581d6041a028c10d09fa21c43e8813f02a60192009c65b0013007c00480510cba03a2004c01f073a014419186650cce1b5c02d80670bfa095c2fc860100aa62d403492cf1002216cb8692e3044e01b4afe83bd0fc61e54009853503b2045416c98bf055e00243c587750a0214240c18771027a02740d24013873a0ef43f395fd0a6a07642c2970d044e045427d92e30f4a60840b98c1d01ae033c28482b504d6004c32e82b701ea204c3f984190316052a036c05100d24b3c6484069873a04a202ac39d00a9016e1ce8323257201563e887d30f8e1f94bcc40518cc2014400f815300d1014633080510646198400f839d02a6056c58f4051803e054c654400f864604341ce86d7001e17e4439400f821a1b5c1ce865b0b7a0c8c33080530c020504c5a800f077a1f8c3f287c710e2200419c84fb00a2001c095810d0f4a04dc0b98153192e2edc2c08699207e139c0a1400f8cca043436b839d0cb6199c0298067028262d40c081d9047603bc19183bf0fc61f1c19c85bd10e2048c15987e51002180433080510f4a07fc0074053873a032a028c01f000e1c14086806b02a606c45c38b1904521a6c17d9408806b00d4c1340038236))) (q (ReplayFast.packedGroup 4 0x3bd2006c06b0026000c00d800100122ebc7b9801c8013194c003c06b003e0004009800d00223c5c00c8ba90012001cae94011803e0044002802a8023007c0068013002207240144011803e003401d80170061000e01280330022092c013800f00d6007c08b8f110026000c01c400f8b1e01ac0078012804f00bc01d8199004d004600f802500662e740418ba3005a00440e94033804a00cc000886a8067007c0008f22802f163c2d9833f10760bec9398e250065001600f803500d6004c0028001007e2e8c5cd8b8702d62d145d488df003613f436c858f007a2b7c1918ba5023a57f44e29803009204bc16985c1002d00fe000803f00222eac00d901080230044191839d0db619645b3858f007a08042ee9802807f007c5ce801b1a5900e6a708010806b007c035800c804b01ac002402380360034011803b006a00941ce80108047003401198630cc2054c01c4003800602ba01dc003008d00e6001979c800f001c4df403580065e6a019c0070d3500c60018eaa805f000c083402d80062df2015c00316f5009e0018d9a8047000c6cc401d80063b4200cc003006100560018151218500360068019002a006c3298104803319640064015800a196407d400d800a01fc00d81130caa03a2004c0011dd90016001802b0b7a009c0008013000a) (q (ReplayFast.packedGroup 1 0x1c001801b0042001400781370cb600dc32983d3002a002c6564009803e000c00d92608003000c00d8001002200340048dd08023001c001801b0002) (ReplayFast.packedGroup 0 0x3e000c03580010046002403580010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38166 : (runProg 6 (evenMask 217) (s38166,get4 s38166 0) p38166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h91 h93 h102 h107 h108 h112 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z6864,(R u1 Z4 1)⟩,⟨Z811,(R Z4442 u112 112),(R Z7692 u28 28),Z811⟩,⟨(R u65 Z1701 65),(R Z5002 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R (R Z5618 u107 107) u112 112),Z2632,Z2632⟩⟩,⟨⟨(R Z166 u20 20),Z3861,(R Z6982 u28 28),(R Z166 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4607 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1857,Z5256,Z1857,Z1857⟩,⟨(R u120 Z2859 120),(R Z5726 u102 102),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4060,(R Z7191 u16 16),(R u71 Z366 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4742 u76 76) u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2091 57),(R Z5352 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),(R Z5822 u112 112),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z623 u29 29),Z4262,(R Z7400 u16 16),(R Z623 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4867 u76 76),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2393 126),(R Z5453 u91 91),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3434,Z6766,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,Z6890,(R u65 Z25 65)⟩,⟨Z859,Z4498,(R Z7751 u28 28),Z859⟩,⟨Z1746,(R Z5029 u112 112),Z1746,Z1746⟩,⟨Z2665,Z5642,Z2665,Z2665⟩⟩,⟨⟨Z268,(R Z3947 u112 112),Z7040,Z268⟩,⟨(R u93 Z1064 93),Z4636,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1920 u102 102),Z5275,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z5748 u102 102),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4094 u112 112),Z7224,(R u65 Z427 65)⟩,⟨Z1235,(R Z4780 u76 76),Z1235,Z1235⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5371 u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3261 u125 125),Z5855,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4288 u112 112),(R (R Z7444 u16 16) u28 28),(R (R Z674 u16 16) u46 46)⟩,⟨Z1563,(R (R Z4888 u76 76) u112 112),Z1563,Z1563⟩,⟨Z2441,(R Z5472 u91 91),Z2441,Z2441⟩,⟨Z3491,(R Z6786 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z6911,(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R Z4548 u102 102),Z7798,(R u84 Z902 84)⟩,⟨Z1787,(R Z5193 u91 91),Z1787,Z1787⟩,⟨Z2757,(R Z5674 u107 107),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),(R Z4002 u76 76),(R Z7079 u16 16),(R u7 Z309 7)⟩,⟨Z1114,(R Z4671 u112 112),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z5294 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z5773 u112 112),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4191,Z7266,Z473⟩,⟨Z1317,(R (R Z4803 u76 76) u91 91),Z1317,Z1317⟩,⟨(R Z2213 u44 44),(R Z5390 u112 112),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,(R Z6716 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z696,(R Z4319 u91 91),(R (R Z7477 u16 16) u116 116),Z696⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z4937 u91 91),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),(R (R Z5492 u91 91) u112 112),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z6811,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R Z6941 u16 16),Z88⟩,⟨(R Z942 u20 20),Z4584,(R Z7848 u116 116),(R Z942 u20 20)⟩,⟨Z1824,(R (R Z5215 u91 91) u112 112),Z1824,Z1824⟩,⟨Z2825,Z5704,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R Z4026 u76 76),Z7146,(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z4704,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z5320 u91 91) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),(R (R Z5798 u107 107) u112 112),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,Z4224,(R Z7300 u16 16),Z503⟩,⟨(R Z1366 u28 28),(R Z4845 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5411,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R Z6746 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z4348 u91 91),(R Z7594 u28 28),(R u71 Z739 71)⟩,⟨Z1654,(R Z4965 u91 91),Z1654,Z1654⟩,⟨(R u54 Z2573 54),(R (R Z5599 u102 102) u107 107),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3614,(R Z6842 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3666,Z6869,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4452,(R Z7733 u28 28),(R u1 Z823 1)⟩,⟨Z1712,(R Z5007 u102 102),Z1712,Z1712⟩,⟨Z2651,(R Z5624 u107 107),Z2651,Z2651⟩⟩,⟨⟨Z194,Z3866,(R Z6996 u28 28),Z194⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4618 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,(R Z5260 u102 102),Z1871,Z1871⟩,⟨Z2865,(R (R Z5732 u102 102) u112 112),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z370 71),Z4071,(R Z7196 u16 16),(R u71 Z370 71)⟩,⟨(R u120 Z1212 120),(R Z4746 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2100 57),Z5357,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z5831,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R Z4270 u102 102),(R Z7416 u16 16),Z629⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z4871 u76 76) u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2404,(R (R (R Z5457 u91 91) u102 102) u112 112),Z2404,Z2404⟩,⟨Z3443,Z6771,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z6894,(R u65 Z29 65)⟩,⟨Z882,(R (R Z4518 u102 102) u107 107),(R Z7756 u28 28),Z882⟩,⟨Z1758,(R Z5037 u112 112),Z1758,Z1758⟩,⟨Z2680,(R (R Z5654 u102 102) u107 107),Z2680,Z2680⟩⟩,⟨⟨Z285,(R Z3975 u76 76),(R Z7051 u116 116),Z285⟩,⟨Z1077,Z4646,Z1077,Z1077⟩,⟨Z1925,(R Z5279 u107 107),Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R (R Z5754 u107 107) u112 112),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4100,Z7245,Z436⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4787 u76 76),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 Z2173 108),(R Z5375 u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z5862,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4294,(R (R Z7448 u16 16) u28 28),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1579 u29 29),(R Z4893 u76 76),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z5476 u91 91) u107 107),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3501,(R (R Z6791 u16 16) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,Z6920,(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z4554 u107 107),Z7809,(R u84 Z906 84)⟩,⟨Z1794,Z5198,Z1794,Z1794⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5679 u107 107),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4008 u76 76) u102 102),Z7084,(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),Z4677,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),Z5301,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5779,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,(R Z4196 u91 91),Z7275,Z485⟩,⟨Z1337,(R (R Z4809 u76 76) u91 91),Z1337,Z1337⟩,⟨(R (R u108 (R Z2289 u107 107) 108) u112 112),Z5396,(R (R u108 (R Z2289 u107 107) 108) u112 112),(R (R u108 (R Z2289 u107 107) 108) u112 112)⟩,⟨Z3351,Z6720,Z3351,Z3351⟩⟩,⟨⟨Z702,(R (R Z4327 u91 91) u102 102),(R Z7491 u28 28),Z702⟩,⟨Z1637,(R Z4945 u112 112),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z5497 u91 91),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6817,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,Z6959,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R Z4591 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1831,(R Z5221 u91 91),Z1831,Z1831⟩,⟨(R Z2846 u56 56),(R Z5712 u102 102),(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4032 u76 76),Z7158,(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z4714,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z5325 u91 91),Z2041,Z2041⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z5803 u107 107),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z519,Z4232,(R Z7322 u28 28),Z519⟩,⟨(R u84 Z1438 84),(R (R Z4851 u76 76) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2326,(R Z5433 u91 91),Z2326,Z2326⟩,⟨Z3388,Z6752,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z4362 u91 91),(R Z7603 u116 116),(R u71 Z746 71)⟩,⟨Z1659,Z4983,Z1659,Z1659⟩,⟨Z2596,(R Z5603 u102 102),Z2596,Z2596⟩,⟨Z3619,Z6849,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R Z6876 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4466,(R Z7738 u28 28),(R u65 Z840 65)⟩,⟨Z1730,(R Z5014 u112 112),Z1730,Z1730⟩,⟨Z2657,Z5630,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7019,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z4623 u112 112),Z1046,Z1046⟩,⟨Z1894,(R Z5264 u102 102),Z1894,Z1894⟩,⟨(R u120 Z2912 120),(R (R Z5737 u102 102) u112 112),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4082,(R Z7201 u16 16),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),(R (R Z4769 u76 76) u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),Z5362,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3246,(R Z5838 u112 112),Z3246,Z3246⟩⟩,⟨⟨(R u93 Z637 93),Z4275,(R Z7423 u16 16),(R u93 Z637 93)⟩,⟨(R u126 Z1544 126),(R (R Z4876 u76 76) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2408,(R (R Z5462 u91 91) u102 102),Z2408,Z2408⟩,⟨Z3449,(R Z6777 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R Z6899 u116 116),(R u65 Z33 65)⟩,⟨(R Z888 u20 20),(R Z4524 u102 102),(R (R Z7766 u28 28) u116 116),(R Z888 u20 20)⟩,⟨Z1762,Z5043,Z1762,Z1762⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z5658 u102 102),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3984 u76 76),(R Z7069 u16 16),(R Z295 u102 102)⟩,⟨Z1088,(R Z4654 u112 112),Z1088,Z1088⟩,⟨(R u54 Z1934 54),(R Z5284 u107 107),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2951 121),(R Z5761 u112 112),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z452,Z4107,(R Z7251 u28 28),Z452⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4792 u76 76) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2187,Z5381,Z2187,Z2187⟩,⟨Z3318,Z6030,Z3318,Z3318⟩⟩,⟨⟨Z683,Z4299,(R Z7458 u16 16),Z683⟩,⟨Z1588,Z4921,Z1588,Z1588⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5481 u91 91) u112 112),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3517,Z6799,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R Z6932 u16 16),(R u65 Z65 65)⟩,⟨Z910,(R Z4562 u112 112),Z7820,Z910⟩,⟨Z1814,Z5202,Z1814,Z1814⟩,⟨(R Z2771 u125 125),Z5686,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4014 u76 76) u107 107),(R Z7097 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z4688,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5308,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z5785,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4206,Z7280,(R Z489 u76 76)⟩,⟨Z1353,(R (R Z4829 u76 76) u107 107),Z1353,Z1353⟩,⟨(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),(R Z5401 u112 112),(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112)⟩,⟨Z3357,Z6726,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4334 u91 91) u107 107),(R Z7564 u116 116),(R u7 Z716 7)⟩,⟨Z1642,Z4951,Z1642,Z1642⟩,⟨(R u121 Z2550 121),(R Z5505 u91 91),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,Z6823,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,Z6968,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z4596 u107 107) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1842 u44 44),Z5241,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2850 u56 56),(R (R Z5717 u102 102) u107 107),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4042 u76 76),(R Z7172 u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z4719,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),Z5342,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5810 u107 107),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4237,(R Z7357 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u93 Z1484 93),(R (R Z4855 u76 76) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2336,(R Z5438 u91 91),Z2336,Z2336⟩,⟨Z3413,Z6756,Z3413,Z3413⟩⟩,⟨⟨Z787,(R Z4426 u102 102),(R Z7616 u116 116),Z787⟩,⟨(R u1 Z1674 1),Z4987,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5608 u107 107),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3635,(R Z6854 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z6886 u16 16),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4482,(R Z7743 u28 28),(R u65 Z849 65)⟩,⟨Z1737,Z5020,Z1737,Z1737⟩,⟨(R Z2661 u116 116),(R Z5637 u112 112),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,Z7035,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1054 93),Z4630,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1909,Z5269,Z1909,Z1909⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z5742 u102 102),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4087 u107 107),(R Z7217 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1224 120),(R (R Z4775 u76 76) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5366 u102 102) u112 112),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3257,(R Z5846 u112 112),Z3257,Z3257⟩⟩,⟨⟨Z647,Z4282,(R (R Z7434 u16 16) u28 28),Z647⟩,⟨Z1558,(R Z4882 u76 76),Z1558,Z1558⟩,⟨Z2418,(R Z5467 u91 91),Z2418,Z2418⟩,⟨Z3456,(R Z6782 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,Z6905,(R u1 Z37 1)⟩,⟨Z895,(R Z4535 u102 102),Z7781,Z895⟩,⟨Z1767,Z5049,Z1767,Z1767⟩,⟨(R u54 Z2729 54),(R Z5663 u107 107),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3991 u76 76) u91 91),(R Z7074 u16 16),(R u7 Z302 7)⟩,⟨Z1103,(R Z4666 u112 112),Z1103,Z1103⟩,⟨(R u54 Z1943 54),Z5290,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2956 121),Z5767,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z457,Z4116,Z7258,Z457⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4797 u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2206,(R Z5385 u107 107),Z2206,Z2206⟩,⟨Z3323,(R Z6410 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z690,Z4308,(R (R Z7466 u16 16) u116 116),Z690⟩,⟨(R Z1604 u91 91),(R Z4930 u112 112),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z5487 u91 91),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3525,Z6807,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,(R (R Z6936 u16 16) u28 28),(R u65 Z69 65)⟩,⟨Z935,Z4574,Z7831,Z935⟩,⟨Z1818,(R (R Z5211 u91 91) u102 102),Z1818,Z1818⟩,⟨(R u62 (R u54 Z2789 54) 62),Z5696,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4020 u76 76),(R Z7116 u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z4695,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R (R Z5316 u91 91) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),(R Z5794 u107 107),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,(R Z4212 u102 102),(R Z7294 u16 16),Z493⟩,⟨(R Z1362 u28 28),(R Z4833 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2313,Z5406,Z2313,Z2313⟩,⟨Z3375,Z6735,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4342 u91 91) u112 112),(R Z7589 u28 28),(R u7 Z723 7)⟩,⟨Z1649,(R Z4958 u91 91),Z1649,Z1649⟩,⟨Z2564,Z5592,Z2564,Z2564⟩,⟨Z3609,Z6834,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,Z6975,(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R Z4603 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1849 108),(R Z5249 u107 107),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2855 120),(R (R Z5721 u102 102) u107 107),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4055,Z7185,(R u71 Z362 71)⟩,⟨Z1177,(R (R Z4736 u76 76) u91 91),Z1177,Z1177⟩,⟨(R (R Z2078 u102 102) u112 112),Z5346,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R Z3119 u116 116),(R Z5817 u112 112),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4251,(R Z7375 u116 116),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z4861 u76 76) u112 112),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2346 u125 125),(R (R Z5445 u91 91) u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,Z6761,Z3427,Z3427⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4434 u107 107),(R Z7645 u28 28),(R (R Z807 u76 76) u112 112)⟩,⟨(R u65 Z1694 65),Z4994,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z5613,Z2620,Z2620⟩,⟨Z3645,Z6858,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z6866,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4443 u112 112),(R Z7694 u28 28),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5003 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z5619 u107 107),Z2634,Z2634⟩⟩,⟨⟨(R u84 Z183 84),Z3862,(R Z6993 u28 28),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4614 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1859 108),Z5257,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2860 120),(R Z5728 u102 102),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4062 u91 91),(R (R Z7192 u16 16) u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4743 u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2095 57),(R Z5354 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z5824,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4263,(R (R Z7409 u16 16) u116 116),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z4868 u76 76) u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z5454 u91 91) u102 102),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3437,Z6767,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R Z6891 u28 28),(R u65 Z26 65)⟩,⟨Z864,Z4510,(R (R Z7752 u28 28) u116 116),Z864⟩,⟨Z1752,Z5030,Z1752,Z1752⟩,⟨Z2668,Z5646,Z2668,Z2668⟩⟩,⟨⟨Z269,Z3967,(R Z7043 u28 28),Z269⟩,⟨(R u93 Z1067 93),Z4642,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1921 u102 102),Z5276,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2940 57),(R Z5749 u102 102),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4095 u112 112),(R Z7225 u116 116),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z4782 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2163 108),(R Z5372 u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 Z3291 126),Z5856,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4290,(R (R Z7445 u16 16) u28 28),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1571,(R Z4889 u76 76),Z1571,Z1571⟩,⟨Z2443,(R (R Z5473 u91 91) u107 107),Z2443,Z2443⟩,⟨Z3495,(R Z6787 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z6912,(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R Z4550 u102 102),(R Z7801 u116 116),(R u84 Z903 84)⟩,⟨Z1788,Z5195,Z1788,Z1788⟩,⟨Z2758,(R Z5675 u107 107),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),(R Z4004 u76 76),(R (R Z7080 u16 16) u116 116),(R u7 Z315 7)⟩,⟨Z1119,Z4674,Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R Z5296 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z5775,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z476,Z4192,Z7267,Z476⟩,⟨Z1322,(R (R Z4805 u76 76) u91 91),Z1322,Z1322⟩,⟨(R Z2214 u44 44),Z5391,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3337,Z6717,Z3337,Z3337⟩⟩,⟨⟨Z699,(R Z4320 u91 91),(R Z7480 u16 16),Z699⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z4939,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z5493 u91 91) u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,Z6812,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R Z6943 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4586,(R Z7852 u116 116),Z943⟩,⟨Z1825,(R Z5216 u91 91),Z1825,Z1825⟩,⟨Z2836,(R Z5709 u102 102),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R Z4027 u76 76),Z7147,(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z4706,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z5321 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3045 121),(R (R Z5800 u107 107) u112 112),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z509,(R Z4228 u112 112),(R Z7301 u16 16),Z509⟩,⟨(R u84 Z1431 84),(R Z4847 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2321 u61 61),Z5413,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3384,Z6748,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R Z4350 u91 91),(R (R Z7595 u28 28) u116 116),(R u71 Z740 71)⟩,⟨Z1655,Z4979,Z1655,Z1655⟩,⟨Z2576,(R Z5600 u102 102),Z2576,Z2576⟩,⟨Z3615,(R Z6843 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3668,Z6871,(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4454,(R Z7734 u28 28),(R u1 Z825 1)⟩,⟨Z1723,(R Z5008 u102 102),Z1723,Z1723⟩,⟨Z2652,(R Z5625 u112 112),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R Z6998 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4619 u107 107),Z1023,Z1023⟩,⟨Z1879,(R (R Z5261 u102 102) u112 112),Z1879,Z1879⟩,⟨Z2866,(R (R Z5733 u102 102) u112 112),Z2866,Z2866⟩⟩,⟨⟨Z386,Z4072,(R Z7197 u16 16),Z386⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4747 u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2115 121),Z5358,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5833,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4271 u102 102),(R Z7417 u16 16),(R u93 Z631 93)⟩,⟨(R u126 Z1539 126),(R (R Z4872 u76 76) u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2405,(R (R Z5458 u91 91) u102 102),Z2405,Z2405⟩,⟨Z3445,Z6772,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z6895,(R u65 Z30 65)⟩,⟨Z884,(R (R Z4519 u102 102) u107 107),(R Z7760 u28 28),Z884⟩,⟨(R Z1759 u102 102),(R Z5038 u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z5655 u102 102),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z287,(R Z3976 u76 76),(R Z7053 u16 16),Z287⟩,⟨Z1079,Z4647,Z1079,Z1079⟩,⟨Z1928,(R Z5280 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z5755 u107 107),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4103,(R Z7246 u116 116),Z440⟩,⟨(R u121 Z1270 121),(R (R Z4788 u76 76) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2175 108),Z5376,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3303 126),Z5864,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z679,Z4296,(R (R Z7450 u16 16) u28 28),Z679⟩,⟨(R u93 Z1581 93),(R Z4897 u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2451 u112 112),(R (R Z5477 u91 91) u107 107),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3503,Z6793,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R Z6922 u28 28),(R u65 Z62 65)⟩,⟨Z907,(R Z4555 u107 107),(R Z7810 u116 116),Z907⟩,⟨Z1797,(R Z5199 u107 107),Z1797,Z1797⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5680 u112 112),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4010 u76 76),Z7089,(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),Z4679,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),Z5302,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5781,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,Z4202,(R Z7276 u116 116),Z486⟩,⟨Z1339,(R Z4826 u76 76),Z1339,Z1339⟩,⟨(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),(R Z5397 u112 112),(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112)⟩,⟨Z3352,Z6723,Z3352,Z3352⟩⟩,⟨⟨Z703,(R (R Z4328 u91 91) u102 102),(R Z7524 u28 28),Z703⟩,⟨Z1638,Z4946,Z1638,Z1638⟩,⟨(R u121 Z2544 121),(R Z5498 u91 91),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,Z6818,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R Z6961 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R Z4592 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1834,(R Z5236 u102 102),Z1834,Z1834⟩,⟨(R Z2847 u56 56),(R Z5713 u102 102),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4034 u76 76),(R Z7161 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z4715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2051 u56 56),(R Z5326 u91 91),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z3071,(R Z5805 u107 107),Z3071,Z3071⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4234,Z7337,(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R (R Z4852 u76 76) u102 102) u112 112),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2330,(R (R Z5434 u91 91) u107 107),Z2330,Z2330⟩,⟨Z3390,Z6753,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z4364 u91 91),Z7604,(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z4984 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5604 u102 102),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3620,Z6850,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z6881 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4470 u102 102),(R (R Z7739 u28 28) u116 116),(R u65 Z843 65)⟩,⟨Z1734,Z5015,Z1734,Z1734⟩,⟨Z2658,Z5631,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R Z7020 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1048 u29 29),Z4626,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1895,(R Z5266 u102 102),Z1895,Z1895⟩,⟨(R u120 Z2913 120),(R Z5738 u102 102),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4083,Z7203,(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4771 u76 76),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2128 121),(R Z5363 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3254,(R Z5839 u112 112),Z3254,Z3254⟩⟩,⟨⟨Z638,Z4276,(R Z7427 u16 16),Z638⟩,⟨(R u126 Z1545 126),(R Z4877 u76 76),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2409,(R (R Z5463 u91 91) u102 102),Z2409,Z2409⟩,⟨Z3451,(R Z6779 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z6900,(R u65 Z34 65)⟩,⟨(R u84 Z891 84),(R (R Z4527 u102 102) u112 112),(R (R Z7768 u28 28) u116 116),(R u84 Z891 84)⟩,⟨(R Z1763 u102 102),Z5045,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5659 u102 102),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3986 u76 76),(R Z7070 u16 16),(R Z296 u102 102)⟩,⟨(R u54 Z1089 54),(R Z4655 u112 112),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u54 Z1936 54),(R Z5285 u112 112),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2952 121),Z5762,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z453,Z4108,(R Z7252 u28 28),Z453⟩,⟨Z1288,(R Z4793 u76 76),Z1288,Z1288⟩,⟨Z2200,(R Z5382 u107 107),Z2200,Z2200⟩,⟨Z3319,Z6038,Z3319,Z3319⟩⟩,⟨⟨Z685,Z4300,(R (R Z7459 u16 16) u116 116),Z685⟩,⟨Z1589,(R Z4926 u102 102),Z1589,Z1589⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z5482 u91 91),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3519,Z6800,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R Z6933 u16 16),(R u65 Z66 65)⟩,⟨Z915,Z4567,Z7824,Z915⟩,⟨(R Z1815 u107 107),Z5204,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5687 u112 112),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4015 u76 76) u107 107),Z7104,(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z4690,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5309,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R (R Z5789 u107 107) u112 112),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4209 u102 102),(R Z7285 u116 116),(R Z490 u76 76)⟩,⟨Z1355,(R Z4830 u76 76),Z1355,Z1355⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R Z5402 u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,⟨Z3359,Z6728,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4335 u91 91) u107 107),(R Z7568 u28 28),(R u7 Z719 7)⟩,⟨Z1643,(R (R Z4955 u91 91) u102 102),Z1643,Z1643⟩,⟨(R u121 Z2551 121),(R Z5508 u91 91),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,Z6826,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3837,(R Z6969 u116 116),Z141⟩,⟨(R u84 Z1002 84),(R Z4597 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1843 u44 44),Z5243,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2852 120),(R (R (R Z5718 u102 102) u107 107) u112 112),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4044 u76 76),(R Z7173 u16 16),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z4730,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),(R Z5343 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z5812 u107 107),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4240,(R Z7359 u28 28),Z548⟩,⟨(R u93 Z1485 93),(R (R Z4857 u76 76) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2342 u125 125),(R Z5439 u91 91),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,Z6757,Z3422,Z3422⟩⟩,⟨⟨Z798,(R Z4427 u102 102),Z7624,Z798⟩,⟨(R u1 Z1675 1),Z4990,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z5610 u112 112),Z2613,Z2613⟩,⟨Z3641,Z6855,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z6887,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4484,(R Z7745 u28 28),(R u65 Z851 65)⟩,⟨Z1738,(R Z5021 u107 107),Z1738,Z1738⟩,⟨(R Z2662 u116 116),Z5638,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,Z3886,(R Z7036 u116 116),Z247⟩,⟨Z1056,Z4631,Z1056,Z1056⟩,⟨Z1911,(R Z5270 u112 112),Z1911,Z1911⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z5743 u102 102),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4088 u107 107),Z7218,(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4776 u76 76),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5367 u102 102),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3258 u125 125),(R Z5848 u112 112),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z652,Z4283,(R Z7437 u16 16),Z652⟩,⟨Z1559,(R (R Z4883 u76 76) u112 112),Z1559,Z1559⟩,⟨Z2420,(R Z5468 u91 91),Z2420,Z2420⟩,⟨Z3458,(R (R Z6783 u16 16) u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,Z6906,(R u1 Z38 1)⟩,⟨Z897,(R Z4537 u102 102),(R Z7789 u116 116),Z897⟩,⟨Z1770,Z5050,Z1770,Z1770⟩,⟨Z2735,Z5668,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R Z3998 u76 76),(R Z7075 u16 16),(R u7 Z304 7)⟩,⟨Z1105,(R Z4667 u112 112),Z1105,Z1105⟩,⟨(R Z1946 u46 46),Z5291,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2957 121),(R Z5768 u112 112),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4118,Z7262,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4798 u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,(R Z5386 u107 107),Z2207,Z2207⟩,⟨Z3325,Z6713,Z3325,Z3325⟩⟩,⟨⟨Z691,Z4310,(R Z7469 u16 16),Z691⟩,⟨Z1606,Z4931,Z1606,Z1606⟩,⟨Z2507,(R (R Z5488 u91 91) u112 112),Z2507,Z2507⟩,⟨Z3545,(R Z6808 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,(R Z6938 u16 16),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z4575,Z7834,(R Z938 u20 20)⟩,⟨Z1819,(R Z5212 u91 91),Z1819,Z1819⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5697,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4022 u76 76) u112 112),(R Z7130 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z4696,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5317 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),(R Z5795 u107 107),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z496,Z4215,(R Z7295 u16 16),Z496⟩,⟨(R Z1363 u28 28),(R Z4834 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5407,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,Z6741,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4343 u91 91) u112 112),(R Z7590 u28 28),(R u7 Z725 7)⟩,⟨Z1650,(R (R Z4959 u91 91) u112 112),Z1650,Z1650⟩,⟨(R u54 Z2567 54),Z5594,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3610,(R Z6839 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z163,Z3858,Z6979,Z163⟩,⟨(R u84 Z1010 84),(R Z4604 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,(R Z5251 u112 112),Z1851,Z1851⟩,⟨(R u120 Z2856 120),(R (R Z5723 u102 102) u107 107),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4056,(R Z7188 u16 16),(R u71 Z363 71)⟩,⟨Z1182,(R Z4738 u76 76),Z1182,Z1182⟩,⟨Z2083,Z5347,Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z5818 u112 112),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4252,(R Z7390 u116 116),Z599⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z4862 u76 76),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2347 u125 125),(R Z5446 u91 91),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,(R Z6762 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z808 u112 112),(R Z4435 u107 107),(R Z7649 u28 28),(R Z808 u112 112)⟩,⟨(R u65 Z1695 65),(R Z4995 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z5615,Z2623,Z2623⟩,⟨Z3647,Z6860,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z6867 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4446,Z7713,(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5005 u102 102) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R Z5621 u107 107),Z2635,Z2635⟩⟩,⟨⟨(R u84 Z186 84),Z3863,(R Z6994 u28 28),(R u84 Z186 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4615 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 Z1862 108),(R Z5258 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2862,(R Z5730 u102 102),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z368 71),(R Z4063 u91 91),(R Z7193 u16 16),(R u71 Z368 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z4744 u76 76) u112 112),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2097 57),Z5355,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3211,Z5826,Z3211,Z3211⟩⟩,⟨⟨Z626,Z4264,(R Z7411 u16 16),Z626⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2401,(R (R (R Z5455 u91 91) u102 102) u107 107),Z2401,Z2401⟩,⟨Z3439,Z6768,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z6892,(R u65 Z27 65)⟩,⟨Z873,(R Z4514 u102 102),(R Z7753 u28 28),Z873⟩,⟨Z1753,Z5035,Z1753,Z1753⟩,⟨Z2669,Z5648,Z2669,Z2669⟩⟩,⟨⟨Z270,Z3971,Z7046,Z270⟩,⟨Z1072,Z4643,Z1072,Z1072⟩,⟨(R Z1922 u102 102),(R Z5277 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2941 57),(R Z5752 u102 102),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4096 u112 112),Z7227,(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z4783 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2164 108),(R Z5373 u107 107),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z5858,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4291,(R (R Z7446 u16 16) u28 28),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1574 u29 29),(R Z4890 u76 76),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2448 u107 107) u112 112),(R (R (R Z5474 u91 91) u107 107) u112 112),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3498,(R Z6788 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z6917 u16 16),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R Z4551 u102 102),Z7803,(R u84 Z904 84)⟩,⟨Z1790,Z5196,Z1790,Z1790⟩,⟨Z2761,(R Z5676 u107 107),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4006 u76 76) u102 102),(R Z7081 u16 16),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),Z4675,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),(R Z5297 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5777,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z483,(R Z4194 u91 91),Z7269,Z483⟩,⟨Z1328,(R (R Z4807 u76 76) u91 91),Z1328,Z1328⟩,⟨Z2215,Z5393,Z2215,Z2215⟩,⟨Z3339,Z6718,Z3339,Z3339⟩⟩,⟨⟨Z700,(R Z4322 u91 91),(R (R Z7481 u16 16) u116 116),Z700⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z4941 u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z5494 u91 91),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,Z6813,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R (R Z6944 u16 16) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z4587,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1828,(R Z5218 u91 91),Z1828,Z1828⟩,⟨Z2842,(R (R Z5710 u102 102) u112 112),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z333 71),(R Z4028 u76 76),Z7153,(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z4707,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z5322 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R (R Z5801 u107 107) u112 112),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z514,Z4229,(R Z7302 u16 16),Z514⟩,⟨Z1433,(R Z4848 u76 76),Z1433,Z1433⟩,⟨Z2323,Z5414,Z2323,Z2323⟩,⟨Z3385,(R Z6749 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R Z4352 u91 91),(R Z7596 u28 28),(R u71 Z742 71)⟩,⟨Z1656,(R Z4980 u102 102),Z1656,Z1656⟩,⟨(R u54 Z2579 54),(R (R Z5601 u102 102) u112 112),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3616,(R (R Z6846 u28 28) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R Z6872 u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4462,(R Z7735 u28 28),(R u1 Z827 1)⟩,⟨Z1726,(R Z5010 u102 102),Z1726,Z1726⟩,⟨Z2655,Z5626,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,Z7006,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1030,(R Z4620 u107 107),Z1030,Z1030⟩,⟨Z1885,(R Z5262 u102 102),Z1885,Z1885⟩,⟨Z2868,(R (R Z5734 u102 102) u112 112),Z2868,Z2868⟩⟩,⟨⟨Z387,(R Z4079 u102 102),(R Z7199 u16 16),Z387⟩,⟨(R u120 Z1217 120),(R Z4750 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2117 121),Z5359,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z5834,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4272 u102 102),(R Z7420 u16 16),Z632⟩,⟨(R u126 Z1541 126),(R (R Z4874 u76 76) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,(R (R Z5459 u91 91) u102 102),Z2406,Z2406⟩,⟨Z3446,Z6774,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z6896,(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R (R Z4520 u102 102) u107 107),(R (R Z7761 u28 28) u116 116),(R Z885 u20 20)⟩,⟨(R Z1760 u102 102),(R Z5040 u112 112),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z5656 u102 102) u112 112),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z290,(R Z3982 u76 76),Z7062,Z290⟩,⟨Z1082,(R Z4650 u112 112),Z1082,Z1082⟩,⟨(R u54 Z1930 54),(R Z5281 u107 107),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5759 u107 107),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z443,Z4104,(R Z7249 u28 28),Z443⟩,⟨(R u121 Z1271 121),(R Z4789 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2177 108),Z5377,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z5865,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z680,Z4297,(R (R (R Z7451 u16 16) u28 28) u116 116),Z680⟩,⟨(R u93 Z1582 93),(R Z4899 u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z5479 u91 91) u107 107),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3505,Z6794,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,Z6926,(R u65 Z63 65)⟩,⟨Z908,Z4558,(R Z7815 u116 116),Z908⟩,⟨Z1803,Z5200,Z1803,Z1803⟩,⟨(R (R Z2769 u118 118) u125 125),Z5683,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4011 u76 76),Z7090,(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),Z4686,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),Z5303,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z5782,Z3018,Z3018⟩⟩,⟨⟨(R Z487 u76 76),Z4203,Z7277,(R Z487 u76 76)⟩,⟨Z1340,(R (R Z4827 u76 76) u102 102),Z1340,Z1340⟩,⟨(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),(R Z5398 u112 112),(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112)⟩,⟨Z3353,Z6724,Z3353,Z3353⟩⟩,⟨⟨Z704,(R Z4330 u91 91),(R Z7526 u28 28),Z704⟩,⟨Z1639,Z4947,Z1639,Z1639⟩,⟨(R u121 Z2547 121),(R Z5502 u91 91),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z6819 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z6964,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4594 u107 107) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1837,Z5237,Z1837,Z1837⟩,⟨(R Z2848 u56 56),(R Z5715 u102 102),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4035 u76 76),(R Z7165 u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z4716,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z5340,Z2052,Z2052⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z5806 u107 107),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4235,(R Z7355 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1475 93),(R (R Z4853 u76 76) u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2332,(R Z5435 u91 91),Z2332,Z2332⟩,⟨Z3397,(R Z6754 u28 28),Z3397,Z3397⟩⟩,⟨⟨(R u71 Z749 71),(R Z4366 u91 91),Z7613,(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z4985,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5606 u102 102),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3632,Z6851,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z6884,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4478 u107 107),(R Z7741 u28 28),(R u65 Z845 65)⟩,⟨Z1735,Z5016,Z1735,Z1735⟩,⟨Z2659,(R Z5632 u112 112),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,Z7021,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u29 29),Z4627,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1897,(R Z5267 u102 102),Z1897,Z1897⟩,⟨(R u120 Z2914 120),(R Z5739 u102 102),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4084,Z7204,(R u1 Z402 1)⟩,⟨Z1222,(R (R Z4773 u76 76) u102 102),Z1222,Z1222⟩,⟨(R Z2131 u107 107),(R (R Z5364 u102 102) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3255,(R Z5841 u112 112),Z3255,Z3255⟩⟩,⟨⟨(R u93 Z641 93),(R Z4278 u107 107),(R Z7431 u16 16),(R u93 Z641 93)⟩,⟨(R u126 Z1546 126),(R Z4879 u76 76),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2411,(R Z5465 u91 91),Z2411,Z2411⟩,⟨Z3452,(R Z6780 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3753,(R Z6902 u16 16),Z35⟩,⟨(R u84 Z892 84),(R Z4531 u102 102),Z7777,(R u84 Z892 84)⟩,⟨(R Z1764 u102 102),Z5046,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2719,(R Z5661 u102 102),Z2719,Z2719⟩⟩,⟨⟨(R Z297 u102 102),(R Z3988 u76 76),(R Z7071 u16 16),(R Z297 u102 102)⟩,⟨(R u54 Z1092 54),(R Z4658 u112 112),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1937,Z5286,Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z5764,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z454,Z4114,(R Z7254 u28 28),Z454⟩,⟨Z1296,(R Z4794 u76 76),Z1296,Z1296⟩,⟨Z2202,(R (R Z5383 u107 107) u112 112),Z2202,Z2202⟩,⟨Z3321,Z6246,Z3321,Z3321⟩⟩,⟨⟨Z687,Z4306,(R Z7461 u16 16),Z687⟩,⟨(R u93 Z1594 93),Z4927,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5483 u91 91),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3522,Z6803,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R Z6934 u16 16),(R u65 Z67 65)⟩,⟨Z917,Z4568,(R Z7825 u116 116),Z917⟩,⟨(R Z1816 u107 107),Z5206,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5692 u112 112),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4018 u76 76),Z7107,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z4691,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z5312,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R Z5790 u107 107),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z491,(R Z4210 u102 102),(R Z7290 u116 116),Z491⟩,⟨Z1358,(R (R Z4831 u76 76) u112 112),Z1358,Z1358⟩,⟨Z2295,Z5403,Z2295,Z2295⟩,⟨Z3372,Z6731,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R Z4338 u91 91),(R Z7578 u28 28),(R u7 Z720 7)⟩,⟨Z1644,(R Z4956 u91 91),Z1644,Z1644⟩,⟨Z2556,(R Z5587 u102 102),Z2556,Z2556⟩,⟨Z3578,Z6832,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z156,Z3839,Z6970,Z156⟩,⟨(R u84 Z1004 84),(R Z4598 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1845,Z5245,Z1845,Z1845⟩,⟨(R u120 Z2853 120),(R (R Z5719 u102 102) u107 107),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R Z360 u16 16),(R Z4046 u76 76),(R Z7178 u28 28),(R Z360 u16 16)⟩,⟨(R u71 Z1174 71),Z4732,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2062 120),Z5344,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u108 Z3107 108),(R Z5813 u107 107),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4247,Z7367,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1487 93),(R (R Z4858 u76 76) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2344 u125 125),(R Z5442 u91 91),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,Z6758,Z3424,Z3424⟩⟩,⟨⟨(R Z805 u76 76),Z4430,(R Z7630 u116 116),(R Z805 u76 76)⟩,⟨(R u65 Z1689 65),(R Z4991 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2617,Z5611,Z2617,Z2617⟩,⟨Z3642,Z6856,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z6888,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4486 u112 112),(R (R Z7746 u28 28) u116 116),(R u65 Z853 65)⟩,⟨Z1740,(R Z5023 u107 107),Z1740,Z1740⟩,⟨(R Z2663 u116 116),Z5639,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z261,Z3899,(R Z7038 u16 16),Z261⟩,⟨(R u93 Z1058 93),Z4634,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1914,Z5271,Z1914,Z1914⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z5745 u102 102),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4091,Z7219,(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4777 u76 76) u112 112),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5368 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3259 u125 125),(R Z5849 u112 112),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z657,Z4284,(R Z7441 u16 16),Z657⟩,⟨Z1560,(R (R Z4884 u76 76) u112 112),Z1560,Z1560⟩,⟨Z2423,(R Z5469 u91 91),Z2423,Z2423⟩,⟨Z3488,(R Z6784 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z6907 u28 28),(R u1 Z39 1)⟩,⟨Z899,(R Z4540 u102 102),(R Z7794 u116 116),Z899⟩,⟨Z1773,Z5052,Z1773,Z1773⟩,⟨Z2738,(R Z5672 u107 107),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z305 7),(R Z3999 u76 76),(R Z7076 u16 16),(R u7 Z305 7)⟩,⟨Z1108,(R Z4668 u112 112),Z1108,Z1108⟩,⟨Z1977,(R Z5292 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z5770 u112 112),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,Z4119,(R Z7263 u116 116),Z462⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4801 u76 76) u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),(R Z5388 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,Z6714,Z3326,Z3326⟩⟩,⟨⟨Z692,Z4311,(R Z7471 u16 16),Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z4933,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R (R Z5489 u91 91) u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z6809,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3808,(R Z6939 u16 16),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z4576,(R Z7835 u116 116),(R Z940 u20 20)⟩,⟨Z1821,(R (R Z5213 u91 91) u107 107),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5698,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4023 u76 76) u112 112),(R Z7131 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z4702,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R (R Z5318 u91 91) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R (R Z5796 u107 107) u112 112),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z499,Z4216,(R (R Z7297 u16 16) u28 28),Z499⟩,⟨(R Z1364 u28 28),(R Z4837 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5408,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,Z6743,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4346 u91 91),(R Z7591 u28 28),(R u71 Z733 71)⟩,⟨Z1651,(R Z4960 u91 91),Z1651,Z1651⟩,⟨Z2570,Z5597,Z2570,Z2570⟩,⟨Z3611,(R Z6840 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3859,(R Z6980 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z1013 84),(R Z4605 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1853 108),Z5252,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2857 120),(R (R Z5724 u102 102) u107 107),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4058,(R Z7189 u16 16),(R u71 Z364 71)⟩,⟨Z1184,(R (R Z4740 u76 76) u102 102),Z1184,Z1184⟩,⟨(R u57 Z2086 57),Z5348,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),(R Z5819 u112 112),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4254 u91 91),(R Z7398 u16 16),(R Z620 u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z4863 u76 76),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2380 126),(R Z5448 u91 91),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z6763,Z3430,Z3430⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4436 u107 107),(R Z7676 u116 116),(R (R Z809 u76 76) u112 112)⟩,⟨(R u65 Z1698 65),Z4998,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z5616,Z2626,Z2626⟩,⟨Z3649,(R Z6861 u116 116),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,Z6868,(R u1 Z7 1)⟩,⟨(R u1 Z821 1),Z4447,(R Z7716 u116 116),(R u1 Z821 1)⟩,⟨Z1706,(R Z5006 u102 102),Z1706,Z1706⟩,⟨Z2637,(R Z5623 u107 107),Z2637,Z2637⟩⟩,⟨⟨(R Z189 u76 76),Z3864,(R Z6995 u28 28),(R Z189 u76 76)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4616 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1867 u116 116),(R (R Z5259 u102 102) u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2863,(R Z5731 u102 102),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z369 71),(R Z4064 u91 91),(R Z7195 u16 16),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R Z4745 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2099 57),(R Z5356 u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,Z5827,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z628 93),Z4266,(R (R Z7413 u16 16) u28 28),(R u93 Z628 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z4870 u76 76) u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2402,(R (R Z5456 u91 91) u102 102),Z2402,Z2402⟩,⟨Z3441,Z6770,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z6893,(R u65 Z28 65)⟩,⟨Z881,(R Z4515 u102 102),(R Z7754 u28 28),Z881⟩,⟨Z1754,(R Z5036 u112 112),Z1754,Z1754⟩,⟨Z2674,(R Z5653 u102 102),Z2674,Z2674⟩⟩,⟨⟨Z272,(R Z3974 u76 76),Z7050,Z272⟩,⟨Z1076,Z4644,Z1076,Z1076⟩,⟨Z1923,(R (R Z5278 u107 107) u112 112),Z1923,Z1923⟩,⟨(R u57 Z2945 57),(R Z5753 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4099,(R Z7228 u28 28),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R (R Z4784 u76 76) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2166 108),Z5374,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3294 126),Z5859,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4292,(R (R Z7447 u16 16) u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1577 u29 29),(R Z4892 u76 76),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z5475 u91 91) u107 107),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3500,(R Z6790 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z6919,(R u1 Z44 1)⟩,⟨(R u84 Z905 84),(R Z4552 u102 102),(R Z7806 u116 116),(R u84 Z905 84)⟩,⟨Z1791,(R Z5197 u102 102),Z1791,Z1791⟩,⟨Z2764,(R Z5678 u107 107),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4007 u76 76) u102 102),Z7083,(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z4676,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),Z5299,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5778,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,(R Z4195 u91 91),Z7273,Z484⟩,⟨Z1336,(R (R Z4808 u76 76) u91 91),Z1336,Z1336⟩,⟨(R u108 Z2282 108),Z5395,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3341,Z6719,Z3341,Z3341⟩⟩,⟨⟨Z701,(R Z4323 u91 91),(R (R Z7486 u16 16) u116 116),Z701⟩,⟨Z1634,(R Z4943 u107 107),Z1634,Z1634⟩,⟨(R u121 Z2541 121),(R Z5495 u91 91),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6815,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z6952,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z4590 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,(R Z5220 u91 91),Z1830,Z1830⟩,⟨Z2843,(R Z5711 u102 102),Z2843,Z2843⟩⟩,⟨⟨Z334,(R Z4030 u76 76),(R Z7156 u116 116),Z334⟩,⟨(R u71 Z1161 71),Z4708,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z5323 u91 91),Z2030,Z2030⟩,⟨(R u121 Z3055 121),(R Z5802 u107 107),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z515,Z4231,(R (R Z7305 u16 16) u116 116),Z515⟩,⟨(R u84 Z1435 84),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2325,(R (R Z5432 u91 91) u102 102),Z2325,Z2325⟩,⟨Z3386,Z6751,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R Z4353 u91 91),Z7598,(R u71 Z745 71)⟩,⟨Z1658,Z4981,Z1658,Z1658⟩,⟨(R Z2584 u58 58),(R Z5602 u102 102),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3618,(R Z6847 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,Z6875,(R u1 Z16 1)⟩,⟨(R u1 Z830 1),Z4464,(R Z7736 u28 28),(R u1 Z830 1)⟩,⟨Z1729,(R Z5011 u102 102),Z1729,Z1729⟩,⟨Z2656,Z5628,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,Z7016,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u29 29),(R Z4622 u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1893,(R Z5263 u102 102),Z1893,Z1893⟩,⟨Z2877,(R (R Z5736 u102 102) u112 112),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z389 1),(R Z4080 u102 102),(R (R Z7200 u16 16) u116 116),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),(R Z4768 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2119 121),Z5361,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3242,Z5837,Z3242,Z3242⟩⟩,⟨⟨(R u93 Z635 93),Z4274,(R (R Z7421 u16 16) u116 116),(R u93 Z635 93)⟩,⟨(R u126 Z1542 126),(R (R Z4875 u76 76) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,(R (R Z5460 u91 91) u102 102),Z2407,Z2407⟩,⟨Z3447,Z6776,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z6898,(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z4523 u102 102),(R Z7762 u28 28),(R Z887 u20 20)⟩,⟨(R Z1761 u102 102),(R Z5041 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2690 u20 20),(R Z5657 u102 102),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z294,(R Z3983 u76 76),(R Z7068 u16 16),Z294⟩,⟨(R u54 Z1086 54),(R Z4651 u112 112),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1931,(R Z5283 u107 107),Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z5760 u107 107),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z450,Z4106,(R Z7250 u28 28),Z450⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4790 u76 76) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2180,Z5378,Z2180,Z2180⟩,⟨Z3317,Z5871,Z3317,Z3317⟩⟩,⟨⟨Z682,Z4298,(R (R Z7452 u16 16) u28 28),Z682⟩,⟨(R u93 Z1583 93),(R Z4900 u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2453 u107 107),(R (R Z5480 u91 91) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3506,Z6795,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R Z6930 u116 116),(R u65 Z64 65)⟩,⟨Z909,Z4559,Z7818,Z909⟩,⟨(R Z1813 u107 107),(R Z5201 u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5685,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4012 u76 76),(R Z7093 u116 116),(R u71 Z321 71)⟩,⟨Z1129,Z4687,Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5305,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),Z5784,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4204,Z7278,(R Z488 u76 76)⟩,⟨Z1352,(R Z4828 u76 76),Z1352,Z1352⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5399 u112 112),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3355,Z6725,Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4331 u91 91),(R Z7550 u116 116),Z705⟩,⟨Z1640,Z4948,Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z5504 u91 91),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z6822,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,Z6965,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4595 u107 107) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1841,(R Z5240 u112 112),Z1841,Z1841⟩,⟨(R Z2849 u56 56),(R Z5716 u102 102),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4036 u76 76),(R Z7170 u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z4718,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),(R Z5341 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5807 u107 107),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4236,(R Z7356 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u93 Z1479 93),(R (R Z4854 u76 76) u102 102),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2334,(R Z5437 u91 91),Z2334,Z2334⟩,⟨Z3412,Z6755,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),Z4422,Z7615,(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z4986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),(R Z5607 u102 102),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3633,Z6853,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z6885,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4480 u107 107),(R Z7742 u28 28),(R u65 Z847 65)⟩,⟨Z1736,Z5017,Z1736,Z1736⟩,⟨(R Z2660 u116 116),(R Z5633 u112 112),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,(R Z7025 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1051 93),Z4628,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1908,(R Z5268 u107 107),Z1908,Z1908⟩,⟨(R u120 Z2924 120),(R Z5741 u102 102),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4086 u107 107),(R Z7213 u116 116),(R u65 Z415 65)⟩,⟨(R u120 Z1223 120),(R Z4774 u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2136,(R Z5365 u102 102),Z2136,Z2136⟩,⟨Z3256,(R Z5842 u112 112),Z3256,Z3256⟩⟩,⟨⟨(R u93 Z644 93),(R Z4279 u107 107),(R (R Z7432 u16 16) u116 116),(R u93 Z644 93)⟩,⟨Z1553,(R Z4881 u76 76),Z1553,Z1553⟩,⟨Z2413,(R (R Z5466 u91 91) u112 112),Z2413,Z2413⟩,⟨Z3454,(R Z6781 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z6903,(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z4532 u102 102),(R Z7780 u116 116),(R u84 Z894 84)⟩,⟨Z1765,Z5047,Z1765,Z1765⟩,⟨(R u54 Z2722 54),(R Z5662 u102 102),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z3990 u76 76) u91 91),(R (R Z7072 u16 16) u28 28),(R Z298 u102 102)⟩,⟨(R u54 Z1095 54),(R Z4659 u112 112),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u54 Z1940 54),Z5288,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2955 121),Z5766,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,Z4115,(R (R Z7255 u28 28) u116 116),Z456⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4795 u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z5384 u107 107),Z2204,Z2204⟩,⟨Z3322,Z6270,Z3322,Z3322⟩⟩,⟨⟨Z689,Z4307,(R Z7465 u16 16),Z689⟩,⟨(R u93 Z1595 93),(R Z4928 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5486 u91 91),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3524,Z6806,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R Z6935 u16 16),(R u65 Z68 65)⟩,⟨Z932,Z4570,(R Z7830 u116 116),Z932⟩,⟨(R Z1817 u107 107),(R Z5210 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z5694,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4019 u76 76),Z7113,(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z4692,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R Z5315 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),(R Z5791 u107 107),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4211 u102 102),(R Z7292 u116 116),(R Z492 u76 76)⟩,⟨Z1361,(R Z4832 u76 76),Z1361,Z1361⟩,⟨Z2310,Z5404,Z2310,Z2310⟩,⟨Z3373,(R Z6733 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z4339 u91 91),(R Z7588 u28 28),(R u7 Z722 7)⟩,⟨Z1646,(R (R Z4957 u91 91) u107 107),Z1646,Z1646⟩,⟨Z2560,(R Z5589 u107 107),Z2560,Z2560⟩,⟨Z3579,Z6833,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3840,Z6973,Z159⟩,⟨(R u84 Z1007 84),(R Z4602 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1846 108),(R Z5247 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2854 120),(R (R Z5720 u102 102) u107 107),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4047 u76 76),Z7179,(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z4734 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2075 120),(R Z5345 u112 112),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u108 Z3116 108),(R Z5816 u107 107),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4248,Z7372,(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1490 93),(R Z4860 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2345 u125 125),(R (R Z5443 u91 91) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z6759,Z3425,Z3425⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4431,Z7631,(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1692 65),(R Z4993 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z5612,Z2619,Z2619⟩,⟨Z3644,Z6857,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,Z6889,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z4492,(R Z7749 u28 28),(R u65 Z856 65)⟩,⟨Z1741,(R Z5025 u107 107),Z1741,Z1741⟩,⟨(R Z2664 u116 116),Z5641,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z267,(R Z3939 u107 107),Z7039,Z267⟩,⟨(R u93 Z1060 93),Z4635,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1919 u102 102),Z5273,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z5746 u102 102),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4092,Z7220,(R u65 Z424 65)⟩,⟨(R u120 Z1228 120),(R Z4778 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5369 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3260 u125 125),(R Z5852 u112 112),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4286 u112 112),(R (R Z7442 u16 16) u116 116),(R (R Z673 u16 16) u30 30)⟩,⟨Z1562,(R (R Z4885 u76 76) u112 112),Z1562,Z1562⟩,⟨Z2427,(R Z5471 u91 91),Z2427,Z2427⟩,⟨Z3489,(R Z6785 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z6909,(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z4547 u102 102),(R Z7796 u116 116),(R u84 Z901 84)⟩,⟨Z1779,Z5053,Z1779,Z1779⟩,⟨(R Z2745 u61 61),(R (R Z5673 u107 107) u112 112),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4000 u76 76),(R Z7077 u16 16),(R u7 Z306 7)⟩,⟨Z1113,(R Z4670 u112 112),Z1113,Z1113⟩,⟨(R u7 Z1981 7),(R Z5293 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z5772 u112 112),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z472,Z4120,Z7265,Z472⟩,⟨Z1315,(R (R (R Z4802 u76 76) u91 91) u102 102),Z1315,Z1315⟩,⟨(R Z2212 u44 44),(R Z5389 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3327,Z6715,Z3327,Z3327⟩⟩,⟨⟨Z693,(R Z4318 u91 91),(R (R Z7472 u16 16) u116 116),Z693⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z4935,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R (R Z5490 u91 91) u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6810,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z87,Z3809,(R Z6940 u16 16),Z87⟩,⟨(R Z941 u20 20),Z4583,(R Z7846 u116 116),(R Z941 u20 20)⟩,⟨Z1822,(R Z5214 u91 91),Z1822,Z1822⟩,⟨(R (R u54 Z2795 54) u56 56),Z5703,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4025 u76 76),(R Z7132 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z4703,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5319 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R (R Z5797 u107 107) u112 112),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z500,(R Z4220 u107 107),(R Z7299 u16 16),Z500⟩,⟨(R Z1365 u28 28),(R (R Z4838 u76 76) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5410,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,Z6745,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R Z4347 u91 91),(R Z7592 u28 28),(R u71 Z736 71)⟩,⟨Z1652,(R Z4962 u91 91),Z1652,Z1652⟩,⟨(R u54 Z2572 54),(R Z5598 u102 102),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3613,(R Z6841 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,Z6981,(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),(R Z4606 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1855 108),Z5254,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2858 120),(R (R Z5725 u102 102) u112 112),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4059,(R Z7190 u16 16),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R Z4741 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),Z5351,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),(R Z5821 u112 112),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,(R Z4255 u91 91),(R Z7399 u16 16),Z621⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z4864 u76 76),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2384 126),(R Z5450 u91 91),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3433,(R Z6764 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4439,(R Z7690 u28 28),(R (R Z810 u76 76) u112 112)⟩,⟨(R u65 Z1700 65),Z5001,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,(R Z5617 u107 107),Z2629,Z2629⟩,⟨Z3651,Z6863,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38166 ok38166)
