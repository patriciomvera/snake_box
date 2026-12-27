import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s30256 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359079) (lf 909831584239665214) (lf 155653)) (node (lf 55528357404677) (lf 8633895965198249279512) (lf 55528357404677) (lf 55528357404677)) (node (lf 5033746499) (lf 1008905279020564532) (lf 5033746499) (lf 5033746499)) (node (lf 1062975421309026468) (lf 9150666053121420951658) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 80999653353768227677749252) (lf 100059182235659) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1053925884144992280) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9150611981338590085174) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 9127526408) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516071190661) (lf 1008906381149601846) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187619) (lf 5771984924) (lf 3557187619) (lf 3557187619)) (node (lf 1080987069898670224) (lf 109956934762568) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140754200477880) (lf 8191075027137100775446) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 4228128799) (lf 1053965465221333003) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184537) (lf 8855301941074556616748) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364451407) (lf 1117018059967332428) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 130852622024736) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3359091) (lf 8191291226307494019142) (lf 1597587)) (node (lf 99517413499013) (lf 8043681219631762702360) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530236715013) (lf 8855464075059188760628) (lf 55530236715013) (lf 55530236715013)) (node (lf 1108016365720846502) (lf 828744803935240200) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695879) (lf 126452897726492) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 1116987273641295900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996997) (lf 8412616123096857378880) (lf 5167996997) (lf 5167996997)) (node (lf 202317723467824) (lf 7453178237092054122508) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 819738705199775878) (lf 1035933474257108999) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387137825643986964) (lf 8456421404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14094467220) (lf 8265123239698251857992) (lf 14094467220) (lf 14094467220)) (node (lf 17248821441) (lf 12349259798) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966841503) (lf 126452897923174) (lf 14966841503) (lf 14966841503)) (node (lf 1548469) (lf 1035922479140929580) (lf 1548469) (lf 1548469)) (node (lf 6510338129) (lf 1117012562409111638) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 107763280150566) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 14898937944) (lf 13221568645)) (node (lf 100617059360931) (lf 981868287690981400) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 8486403093894271664182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 747672310840082440) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 94567060389932) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 900819985864507420) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1035933474257289280) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 101164465717260) (lf 679987) (lf 679987))) (node (node (lf 10330573015638421438472) (lf 1080973869248479243) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 65424633159703) (lf 1080989262411497500) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 9150620998433449492552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 10067050518) (lf 3293449) (lf 3293449))) (node (node (lf 106113677861009) (lf 1080947480969052184) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575599) (lf 1026915281496997932) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564843680) (lf 1117024657037197398) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227973) (lf 12349472816) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 981868290710913048) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 8486511163792654336024) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852101) (lf 1026920777310191670) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929871) (lf 7305793433487435923464) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013707411) (lf 98965106901044) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 1026926274868150300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 1008911878103760960) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 7305604288900155785236) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404368998033136959498) (lf 119855827861590) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288719541) (lf 8486313016404165951532) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489244826) (lf 1008926169741606988) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490073) (lf 792721501253402656) (lf 3490073) (lf 3490073))) (node (node (lf 6644097059) (lf 7084360455804573614104) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744817) (lf 8043645206227906461748) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 1080987064327864416) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 999907981276201030) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 999903577189843006) (lf 286739)) (node (lf 11611185315) (lf 864774696439644184) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 1080962874132234292) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 630578720528236552) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 94567664820356) (lf 109960223064092) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941055082509) (lf 810742494416699420) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416439491) (lf 9150620988537844842550) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994831) (lf 7305577262904345001996) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 810731505810817156) (lf 1053942375476805639) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 126450682920988) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 1035937872303718472) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 828753600967917590) (lf 2105533) (lf 2105533))) (node (node (lf 4228112407) (lf 123154363039840) (lf 4228112407) (lf 4228112407)) (node (lf 12819341467) (lf 900814489246040108) (lf 12819341467) (lf 12819341467)) (node (lf 105785658228184424664121374) (lf 1117019159478976588) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 96768029491236) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3375481) (lf 13288276038) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8855337958876459368472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543875) (lf 7379562420672666271798) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 8191029983444245594120) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837191354318982) (lf 131948911755275) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488437388) (lf 900818886352863260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448781) (lf 900825487046672448) (lf 5436448781) (lf 5436448781)) (node (lf 132507057660081) (lf 7674566187574735667212) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143619768341) (lf 105561572507655) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517816152213) (lf 1053962166686400540) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 9150566955237920948296) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 104463671476246) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749213) (lf 136348502573176) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685058221) (lf 981879282807259180) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 1080987063388209238) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 114360350015526) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 9060401163) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 1053925882802651160) (lf 11879637157) (lf 11879637157)) (node (lf 927851487757353094) (lf 900819989488533558) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1062978719843958954) (lf 7010555456314998652936) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 1008900880973791243) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1008906378532012060) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 105561572687936) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 855760900920426508) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929289) (lf 123151745384455) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 1080990361923141660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882073) (lf 1053952272424058952) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 7674566195271317061658) (lf 3211535) (lf 3211535))) (node (node (lf 864779649745617040) (lf 7084324427007554584600) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12819292335) (lf 1116987274044571692) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 9150593986731289870426) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 882809992917844030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143287027277830) (lf 1026904284635267083) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 1008889887871205400) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 100064014549046) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856897071) (lf 7453376393276635529224) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 1080962874132037639) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 1116998268757737500) (lf 12953460911) (lf 12953460911)) (node (lf 101553310987325458780586000) (lf 9150611986836148224064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 7674566191972782178324) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236565) (lf 9060728918) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719513) (lf 819749695282135084) (lf 106115288719513) (lf 106115288719513)) (node (lf 745549) (lf 1080983764853276748) (lf 745549) (lf 745549)) (node (lf 3522845) (lf 101165807894560) (lf 3522845) (lf 3522845))) (node (node (lf 12013838499) (lf 8043591147639215128600) (lf 12013838499) (lf 12013838499)) (node (lf 106115288670369) (lf 8855301945472603127860) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531981545509) (lf 1035953267077333092) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391835) (lf 114361558040656) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 891820484265033796) (lf 1106053)) (node (lf 125905692565667) (lf 8412580072309605793816) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1026919677798563892) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012120989734) (lf 5903624711100845686792) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 11543879812) (lf 5100503051) (lf 11543879812) (lf 11543879812)) (node (lf 1351104630041640972) (lf 94563100622876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119860593516738) (lf 1053942376819408950) (lf 119860593516738) (lf 119860593516738)) (node (lf 8855513644349823500462) (lf 7231799293808627335180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447049751) (lf 100064014286855) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499315) (lf 8456339484) (lf 1499315) (lf 1499315)) (node (lf 1794259) (lf 109959619117128) (lf 1794259) (lf 1794259)) (node (lf 1720444884563640414) (lf 91269531746326) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805829783) (lf 1053967664244621323) (lf 10805829783) (lf 10805829783)) (node (lf 12819259547) (lf 8486403088396713525292) (lf 12819259547) (lf 12819259547)) (node (lf 123160269373646) (lf 128651317035084) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211569) (lf 11006574628) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 130855172161606) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 981868287690899480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543813) (lf 8412580088802280210486) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545428901930) (lf 828750301493461000) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 8455946251) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1008905279020367900) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1026926274868248640) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367919390896) (lf 90169349013516) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 48930482233367) (lf 981894678989979720) (lf 48930482233367) (lf 48930482233367)) (node (lf 846777897163571364) (lf 1026943867054456860) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232641470487) (lf 9150593976835685220424) (lf 52232641470487) (lf 52232641470487)) (node (lf 3449251) (lf 107762206408726) (lf 3449251) (lf 3449251))) (node (node (lf 53328528777241) (lf 864774695634042904) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956087) (lf 1080958476085805100) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 1053967664244621398) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 130853024677926) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 774702701744422923) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 8265123213309972791320) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177349128326) (lf 1026920777310109750) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726061) (lf 891813890416492552) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027202705) (lf 1116987274648551468) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 1080963973643681820) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 8634058116775067467840) (lf 14966972615) (lf 14966972615)) (node (lf 135255098540210) (lf 108861046964236) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101715094446217) (lf 125351037075467) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 1117021358502264860) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426767385) (lf 119852807929932) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522835) (lf 101165405241370) (lf 3522835) (lf 3522835))) (node (node (lf 8265006124671624741008) (lf 8043555118842196099096) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356162593) (lf 8043600170231632674868) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024067) (lf 1035947769519194202) (lf 6913024067) (lf 6913024067)) (node (lf 3424585) (lf 12752191550) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13490069641) (lf 1116976279532273688) (lf 13490069641) (lf 13490069641)) (node (lf 129204361732267) (lf 9150611964845915668504) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614601) (lf 9150566945342316298294) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833871) (lf 108860778528776) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 15944596496403) (lf 98964502642699) (lf 15944596496403) (lf 15944596496403)) (node (lf 16174686381) (lf 981894675969933340) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 9150620994035402981440) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 108861583835156) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 1026940568519524363) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297241) (lf 8855256905078282829868) (lf 136901614297241) (lf 136901614297241)) (node (lf 630813) (lf 1035951066443415628) (lf 630813) (lf 630813)) (node (lf 3227941) (lf 107762877497376) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 7084369463003828371480) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 8043681235024925491252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1603336999258325028) (lf 9150666049822886068324) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 1507416) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 13154058308) (lf 1204359)) (node (lf 15369347237) (lf 9150449835259330035736) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 8486484157588052852788) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 8191020976244990836744) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 123154362794012) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 1026915279751708700) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173398212802) (lf 900825483691229248) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 675616915825278988) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 105562176585792) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466515) (lf 126450683002908) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 1053952271081717832) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 855785094336987158) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 125353386295396) (lf 12819095707) (lf 12819095707)) (node (lf 104466222497946) (lf 94563771973676) (lf 104466222497946) (lf 104466222497946)) (node (lf 123160269275294) (lf 1008926169741606998) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 101166210547750) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 999913472794493008) (lf 4630814725)) (node (lf 15503515811) (lf 1053925882802569240) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 864791192469504054) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900137643) (lf 8191075019440519381000) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288604689) (lf 900814492534374444) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1080962874132037660) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1116998268757835840) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 765688908372852748) (lf 974947) (lf 974947))) (node (node (lf 48930482233353) (lf 1035937874518523976) (lf 48930482233353) (lf 48930482233353)) (node (lf 846777897163456660) (lf 1117015860944044060) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103367511405016791359471638) (lf 8855464086054305038408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 909809594007109654) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293657) (lf 981868287690506264) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823216672799) (lf 8855446056262632734764) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345375905) (lf 1080990361923141718) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473729) (lf 111062083518506) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122439) (lf 900803497418096664) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 8855419023669752184856) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 1116992771199696950) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152620) (lf 12349145096) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1812127763) (lf 900818886352863239) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 105558217064476) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434573) (lf 8412724209487914467392) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 5903633724897170210836) (lf 8121147479) (lf 8121147479))) (node (node (lf 828746454143238280) (lf 131948912148491) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 136347898544156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 128649974693964) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 90170691190816) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 8855211858086892765208) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 819754096684089396) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 8634103170363527299168) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 13154844740) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 98959536390151) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 9150620972045170425880) (lf 11745452195) (lf 11745452195)) (node (lf 936859236700815496) (lf 8855446061760190873654) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291535) (lf 8191291192222633558024) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29138736029701) (lf 100064618446902) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686353) (lf 1053952271081603100) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 1053947874377547840) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924184) (lf 828750302432985110) (lf 25233924184) (lf 25233924184))) (node (node (lf 10477894764999764770828) (lf 1026943869403299936) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416622745) (lf 864785691555921964) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 123153758814284) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 114359947362336) (lf 3260711) (lf 3260711))) (node (node (lf 29140078338083) (lf 8043600154838469885976) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602263833815416992) (lf 9150485879449511854132) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307497435301) (lf 9150639029324633423974) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391845) (lf 107764890763326) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 111063425695806) (lf 286725)) (node (lf 55528894275589) (lf 8855256894083166552088) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570650179) (lf 1026919677798481972) (lf 5570650179) (lf 5570650179)) (node (lf 129757741613220) (lf 1080992561886003306) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 81000833945388945089052676) (lf 105557411463175) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 9150666008041444212760) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 1026920779055136822) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 1071931485487562760) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268876933) (lf 1008906378532012043) (lf 10268876933) (lf 10268876933)) (node (lf 3557187603) (lf 119852807847964) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906933904) (lf 981894675969966152) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712122552) (lf 87970996813846) (lf 16712122552) (lf 16712122552))) (node (node (lf 6375612447) (lf 1080987064931844192) (lf 6375612447) (lf 6375612447)) (node (lf 16711622809) (lf 9150449846254446313516) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418639) (lf 125352782102604) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 765702102512386084) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3391859) (lf 114362497499206) (lf 1597603)) (node (lf 125906229502117) (lf 8265042148516679974936) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 1026919679543509044) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071983720075411622) (lf 7010438362724686807048) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433759) (lf 126450682527755) (lf 1433759) (lf 1433759)) (node (lf 8707655931444491223180) (lf 94566456066076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 8633977051981774651456) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107217) (lf 7674539165976971395084) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 819742003801809030) (lf 1053947873035026439) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 169328347742228) (lf 1008926169741606940) (lf 169328347742228) (lf 169328347742228)) (node (lf 1605780) (lf 8486484168583169130568) (lf 1605780) (lf 1605780)) (node (lf 1157561459784024256) (lf 7305766419586253045782) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8191210140627843104918) (lf 1080992560946429963) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548461) (lf 1053936877918847020) (lf 1548461) (lf 1548461)) (node (lf 6510338081) (lf 119855223881814) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 8191246172719034187814) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 1071978764487606360) (lf 10000375941)) (node (lf 127005875298467) (lf 1008889885857857560) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 8633977046484216512566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690250) (lf 8191102041038283653128) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879456909) (lf 94563771711499) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 100060658843676) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1053947873035206720) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 999900281742016524) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954929301) (lf 1117002667811340360) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579116744491030) (lf 1117018059967332380) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348761) (lf 1035937873914544200) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195149) (lf 122055857782806) (lf 3195149) (lf 3195149))) (node (node (lf 123705863905425) (lf 1116976278524887064) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575583) (lf 8634112148975479734316) (lf 12953575583) (lf 12953575583)) (node (lf 140752589553824) (lf 131949851967574) (lf 140752589553824) (lf 140752589553824)) (node (lf 3342661) (lf 108863462883376) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209157) (lf 1008889888475185176) (lf 40133852209157) (lf 40133852209157)) (node (lf 101166211170440) (lf 8634085116382599184408) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120437257) (lf 1053942375477067830) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929839) (lf 7674728314962298044424) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 98961818288139) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1035933474257109020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418129) (lf 8486529200181396406336) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 7674539170375017906196) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698143899) (lf 123154362794070) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 8855247897879028072492) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 1026940568519524428) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195163) (lf 96767761055776) (lf 3195163) (lf 3195163))) (node (node (lf 6644129827) (lf 7379508360984463310872) (lf 6644129827) (lf 6644129827)) (node (lf 106115557171377) (lf 8265006135112823734324) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 1117015861346893920) (lf 15772442819) (lf 15772442819)) (node (lf 3277139) (lf 13289062470) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 12751405118) (lf 548883)) (node (lf 12148056227) (lf 864774697110732824) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 1116991671688069172) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 8190984947447971807240) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9664831620) (lf 109955994845195) (lf 9664831620) (lf 9664831620)) (node (lf 1351106279510458404) (lf 819749693805658140) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509461699) (lf 1035927978309894198) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994799) (lf 666609716570521612) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47830433718291) (lf 1053942375476805643) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482931) (lf 128649974611996) (lf 1482931) (lf 1482931)) (node (lf 5839151171) (lf 1053952271081635912) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 7305658333195195957270) (lf 1941693) (lf 1941693))) (node (node (lf 6375596055) (lf 123153758814219) (lf 6375596055) (lf 6375596055)) (node (lf 12685041835) (lf 8043681230626878980140) (lf 12685041835) (lf 12685041835)) (node (lf 105785658228184424395685918) (lf 126452293746764) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440941) (lf 12349374500) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1071965570348023878) (lf 1409359877)) (node (lf 1368103) (lf 9150485864056349065240) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 864791189114060854) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 82472499068936) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 136347495137287) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 98961147199516) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 105558888251456) (lf 5167947789) (lf 5167947789)) (node (lf 141303419117745) (lf 720652912099065868) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13745439023113) (lf 109956263641095) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447589) (lf 1080983764853276700) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 981894678385999944) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7453367393773962166294) (lf 3260675) (lf 3260675))) (node (node (lf 35736342749209) (lf 774702701744455704) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 1026915279752052780) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1117015860944044118) (lf 6510288977) (lf 6510288977)) (node (lf 3211583) (lf 999890383050309670) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221666949) (lf 123154362793995) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 1080947480969527320) (lf 12416508069) (lf 12416508069)) (node (lf 8486430125394151096454) (lf 100061330112566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 792708307113869320) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 1026915282100977708) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 1026920777309929500) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 8265123235300205346880) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 7305793435686459179020) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349911) (lf 123151745384459) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503480342) (lf 1117019159478976540) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769417) (lf 9150666034429723279432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 720660608680460314) (lf 3244303) (lf 3244303))) (node (node (lf 1008894837821472912) (lf 7379472332187444281368) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12819292319) (lf 7084369478396991160372) (lf 12819292319) (lf 12819292319)) (node (lf 6778806339) (lf 1008926171754922074) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 891817192172601406) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9731907717) (lf 1035911486239457304) (lf 9731907717) (lf 9731907717)) (node (lf 10994466657705893576714) (lf 8486529178191163850776) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101424440460528091144) (lf 8265123229802647207990) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826572574799) (lf 7674737322161552801800) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161240211) (lf 1080962874132037643) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 105561572507676) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298454544) (lf 1026926276613275712) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130743) (lf 720657310145576980) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 8456421387) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 8264961094718503436332) (lf 136902151184567) (lf 136902151184567)) (node (lf 745501) (lf 1117012562409111628) (lf 745501) (lf 745501)) (node (lf 3178785) (lf 999900283084193824) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 8264952076524132401176) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 864790092957876276) (lf 141300197695665) (lf 141300197695665)) (node (lf 195719848542276) (lf 8855491123045232099428) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178845) (lf 13960151120) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 108864805060676) (lf 1204357)) (node (lf 125906229436579) (lf 8486367048604578218008) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1035926877187522612) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 828743704423596040) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 9060401180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 94563771711516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128656686538946) (lf 9150666024534118629430) (lf 128656686538946) (lf 128656686538946)) (node (lf 1080995317913600174) (lf 7305586270103599759372) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84022336846697872777953286) (lf 100064618856502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 119852807929884) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 981894675970048072) (lf 1728707) (lf 1728707)) (node (lf 1720444884563640382) (lf 7305703369191469744150) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819112095) (lf 1080989263955099748) (lf 12819112095) (lf 12819112095)) (node (lf 12819194011) (lf 8633977040986658373676) (lf 12819194011) (lf 12819194011)) (node (lf 1008928926708908190) (lf 1117024657037197388) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 130852890460196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 999910174259609674) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1008889885857775640) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026930679425286276) (lf 8633941017687197483062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 7010483398720960593928) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 810742494416699403) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1026919677798285340) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 1035933474257207360) (lf 6376005711) (lf 6376005711)) (node (lf 9445818464107209818288) (lf 7305658327697637818380) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48929945346057) (lf 1008916274136809479) (lf 48929945346057) (lf 48929945346057)) (node (lf 846777897163571348) (lf 1035951066443415580) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232641372183) (lf 1008916276150272072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 891795195497594902) (lf 3482023) (lf 3482023))) (node (node (lf 35736342732817) (lf 900803493189877784) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956079) (lf 94566456410156) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345490641) (lf 1080989262411497558) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 792726998811541546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 810731504870522904) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 8412697165899917639704) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 1035927976699068470) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 936849886690279432) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 94566456066059) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1116992771199516700) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 8855419045659984740416) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 111060070252556) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 126452897726540) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802505322663) (lf 128651317035036) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 123151745466444) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 108861986488346) (lf 3277077) (lf 3277077))) (node (node (lf 1008911880453030032) (lf 8264916047727113371672) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 175926223028272) (lf 8412535051706494795828) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 1080983765792981082) (lf 7181459523) (lf 7181459523)) (node (lf 3457353) (lf 891820490707484740) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13490135177) (lf 83571944439832) (lf 13490135177) (lf 13490135177)) (node (lf 11611234467) (lf 1026904286380720152) (lf 11611234467) (lf 11611234467)) (node (lf 114912455598217) (lf 981884782781349942) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076833839) (lf 8781541966586139164680) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29138736029715) (lf 900819985864507399) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 1008916274136809500) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 1035933475868033088) (lf 132506252353737) (lf 132506252353737)) (node (lf 206716307161176) (lf 999880487445659668) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214830101) (lf 1053962166686400523) (lf 2214830101) (lf 2214830101)) (node (lf 12953526453) (lf 9150404810258172526636) (lf 12953526453) (lf 12953526453)) (node (lf 1567305452923486236) (lf 1053965465221333068) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3162407) (lf 891800693055733792) (lf 3162407) (lf 3162407))) (node (node (lf 15235113123) (lf 7379517368183718068248) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545760) (lf 8265042163909842763828) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 195719848296484) (lf 1080989263351119972) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342687) (lf 130854232637528) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 130855037943876) (lf 1335431)) (node (lf 12148056197) (lf 864774699795087384) (lf 12148056197) (lf 12148056197)) (node (lf 55530236715075) (lf 8855419039062914973748) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941351) (lf 81372987424776) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 123151744991243) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 1035922479140667420) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 900825484362317888) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 8191029985643268849676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 105558217064459) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 128649974693916) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 1080973869248593992) (lf 14161584277) (lf 14161584277)) (node (lf 17249018049) (lf 891813891356016662) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 125352782102539) (lf 14966579355) (lf 14966579355)) (node (lf 103366039781530) (lf 981879282807177260) (lf 103366039781530) (lf 103366039781530)) (node (lf 122610177917086) (lf 1035947767908483158) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424565) (lf 999900283486847014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 13959364688) (lf 9463472261)) (node (lf 12282355879) (lf 1080947480969445400) (lf 12282355879) (lf 12282355879)) (node (lf 56630687883331) (lf 900819986133090358) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962059) (lf 87970057289736) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 900814488306286603) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1116991671687872540) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 105561572606016) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 93467883945996) (lf 974899) (lf 974899))) (node (node (lf 10330573015638421454868) (lf 1053952273028038728) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499191) (lf 123153758814236) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 9150611991234194735176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178761) (lf 936831191771381782) (lf 3178761) (lf 3178761))) (node (node (lf 87046200935750735069642768) (lf 1026904284635299864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11732417495893667069982) (lf 8486529189186280128556) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140752589668560) (lf 126452293746774) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522881) (lf 11409227818) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 83571944030232) (lf 1237127) (lf 1237127)) (node (lf 12416589961) (lf 9150566928849641881624) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852103) (lf 100064014467126) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 8191210127429340741640) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 900818890580885556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446957) (lf 105558888153116) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 8486511185782886891584) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 828744804740546580) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635278472) (lf 136348502523980) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 131948912230476) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 828753601639006240) (lf 3293463) (lf 3293463))) (node (node (lf 3422855203) (lf 9150359763266782461976) (lf 3422855203) (lf 3422855203)) (node (lf 106115691389089) (lf 7379562419573154644020) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 8855464099248444571744) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 1071964475802632260) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 98965106622492) (lf 352267) (lf 352267)) (node (lf 15772016811) (lf 1035911485635477528) (lf 15772016811) (lf 15772016811)) (node (lf 110514207752328) (lf 8486529194683838267446) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291503) (lf 114358336749576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182728842672787832836) (lf 100060658843659) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8855301943827497320592) (lf 1080973869248479260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898670280) (lf 9150666030031676768320) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303956299961) (lf 7010483406417541988374) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302559) (lf 1026943867054456843) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 8043645201829859950636) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1035953265466703948) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 999887084515426336) (lf 3309863) (lf 3309863))) (node (node (lf 55528357404707) (lf 8264961083723387158552) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294659) (lf 900818889976905780) (lf 4765294659) (lf 4765294659)) (node (lf 129757741859012) (lf 1053968765098475622) (lf 129757741859012) (lf 129757741859012)) (node (lf 3424613) (lf 891817185730150462) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 936853182003937342) (lf 548869)) (node (lf 10773132750418740527108) (lf 9150404799263056248856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277955) (lf 1035926877187440692) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1117021358905032810) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 105562176487452) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1080947481909264408) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 8634112154473037873206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 122054918258696) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147957909) (lf 1026920777309929483) (lf 12147957909) (lf 12147957909)) (node (lf 3691405347) (lf 123151745384476) (lf 3691405347) (lf 3691405347)) (node (lf 1080987069898621072) (lf 1008916274136842312) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17181909176) (lf 7305649325995941199894) (lf 17181909176) (lf 17181909176))) (node (node (lf 4228112411) (lf 1080987063388209163) (lf 4228112411) (lf 4228112411)) (node (lf 9150449853405433594008) (lf 864785694911365164) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364418591) (lf 1053968763756265548) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309867) (lf 93469494558756) (lf 3309867) (lf 3309867)))) (node (node (node (lf 873787397950718084) (lf 3424627) (lf 8781587036667273412678) (lf 873787397950718084)) (node (lf 125905692565637) (lf 8412616101106624823320) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 1035926878798266420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 7305586267904576503816) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695903) (lf 128649974218759) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 819754091852234780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448837) (lf 8855337980866691924032) (lf 5436448837) (lf 5436448837)) (node (lf 132507192107185) (lf 693631314334793740) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819742003734659206) (lf 1053947873035026443) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973740197) (lf 1026940568519524380) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721043) (lf 8634058121173113978952) (lf 52232775721043) (lf 52232775721043)) (node (lf 3187075) (lf 855766398478565398) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 128651317035019) (lf 1318945) (lf 1318945)) (node (lf 12953559221) (lf 1116987273641558060) (lf 12953559221) (lf 12953559221)) (node (lf 53332690018385) (lf 1026943867054456918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 108862791794726) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 15972810840) (lf 11074117765)) (node (lf 127005875364007) (lf 1026904284635775000) (lf 127005875364007) (lf 127005875364007)) (node (lf 113812943986883) (lf 8855337975369133785142) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071986469458690218) (lf 91268592222216) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14026940557) (lf 981879282806915083) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 100061329932316) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 1080969471202082880) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 12349177868) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 109960223506504) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 125352782102556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 8855491107652069310536) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 130851950936086) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454617) (lf 83571339657240) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691372719) (lf 1035922480751755308) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 136347898544214) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 11811881008) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9739988966106397196292) (lf 1008889885857349643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275464) (lf 8855446045267516456984) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933166948361) (lf 1080963973643943990) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 882780299661443080) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 1053947873035026460) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192777) (lf 8634103152771341254720) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 693635712381304852) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 126452897726550) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974297) (lf 810742499382820908) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410617757850) (lf 1035947767908483148) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391773) (lf 855785095008075808) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 810731500911099928) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171361) (lf 8412580087702768582708) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772442787) (lf 8634112179761805312100) (lf 15772442787) (lf 15772442787)) (node (lf 3359063) (lf 111063023157322) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 130854635290686) (lf 548899)) (node (lf 15369281699) (lf 8043645190834743672856) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 98964502839348) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 76974940848136) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 94567664820356) (lf 5100503047) (lf 94567664820356) (lf 94567664820356)) (node (lf 11068262641749675245580) (lf 864785690750451740) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129207314800843) (lf 8855491097756464660534) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913796814) (lf 81373255860236) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 47830836387863) (lf 1080963973643681803) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 131948912148508) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 1080973869248512072) (lf 5839151123) (lf 5839151123)) (node (lf 17181802684) (lf 747680007421476886) (lf 17181802684) (lf 17181802684))) (node (node (lf 6375858207) (lf 1035953267681312868) (lf 6375858207) (lf 6375858207)) (node (lf 12684976283) (lf 8265042159511796252716) (lf 12684976283) (lf 12684976283)) (node (lf 123710025195727) (lf 1080992560946430028) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 108862657576996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 122059079008326) (lf 2483101701)) (node (lf 56628540203047) (lf 900803496814116888) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495621) (lf 8043645207327418089526) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545429098570) (lf 693629115311538184) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 136348502523932) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 98961818288156) (lf 3288719403) (lf 3288719403)) (node (lf 12248998395249496195084) (lf 981890277923455040) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1153054011731837136) (lf 87970325725196) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 48929945346069) (lf 109960223096904) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916265447573) (lf 1117012562409111580) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 8486511190180933402696) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163))) (node (node (lf 18143888220177) (lf 810731499300290584) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356211759) (lf 1035922479141011500) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288929) (lf 123153758814294) (lf 6510288929) (lf 6510288929)) (node (lf 3244351) (lf 11140792358) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 83571943637016) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 1116976278525362200) (lf 11208532105) (lf 11208532105)) (node (lf 1035937878814244998) (lf 981884780365316150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177963) (lf 96766150443016) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879587985) (lf 1026915279751708683) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1035927976698888220) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 8412697187890150195264) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 891789697939456012) (lf 1859763) (lf 1859763))) (node (node (lf 88520954912905) (lf 125351037075463) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 126452293746716) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 1080973870188331080) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 91269800181786) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880453079192) (lf 774702703892070424) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 864796144030826654) (lf 7379517383576880857140) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806307) (lf 8855464095949909688410) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 104465953390654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490004101) (lf 1080947482513244184) (lf 13490004101) (lf 13490004101)) (node (lf 10994736874783047434250) (lf 8634103130781108699160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912455614661) (lf 8486484158687564480566) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574767) (lf 891787498916200456) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 1116991672695062580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 109956263641116) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 8634112159970596012096) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 101165002588180) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214830107) (lf 1008926172358901850) (lf 2214830107) (lf 2214830107)) (node (lf 12416639129) (lf 8412535047308448284716) (lf 12416639129) (lf 12416639129)) (node (lf 794701) (lf 119855223881804) (lf 794701) (lf 794701)) (node (lf 3244321) (lf 12349341728) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 8486313005409049673752) (lf 11476983971) (lf 11476983971)) (node (lf 141300197630113) (lf 900818886621462580) (lf 141300197630113) (lf 141300197630113)) (node (lf 195719848542244) (lf 9150639028225121796196) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162463) (lf 1071971072872398928) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 936856480538820676) (lf 1335429)) (node (lf 12148121765) (lf 8633941001194523066392) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 98964502921268) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 7674512142180183867400) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 119852807454731) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 981879282806915100) (lf 97318390292645) (lf 97318390292645)) (node (lf 128657491869899) (lf 1080963974583681078) (lf 128657491869899) (lf 128657491869899)) (node (lf 1080995317645164718) (lf 7453160222693544607756) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517438318590189256710) (lf 100064014286859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 123151745466396) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 1008916274136924232) (lf 1728659) (lf 1728659)) (node (lf 1720444884563509310) (lf 792716003695263766) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966595743) (lf 1080989262411497483) (lf 14966595743) (lf 14966595743)) (node (lf 104466222563498) (lf 9150485875051465343020) (lf 104466222563498) (lf 104466222563498)) (node (lf 123160269373598) (lf 131949851967564) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309873) (lf 93469628776486) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 13556711498) (lf 2483200005)) (node (lf 11745419427) (lf 1026904284635693080) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 131407546245291) (lf 7305631303900850290696) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3288473609) (lf 819749693805658123) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1035926877187244060) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1053947873035124800) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731607728) (lf 91268860657676) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 18143619751945) (lf 1008916276754251848) (lf 18143619751945) (lf 18143619751945)) (node (lf 828761849185206420) (lf 1053965465221333020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151174) (lf 8486529204579442917448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 108861718052886) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 83567984214040) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956063) (lf 981879285223211052) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025113761) (lf 125352782102614) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 96768432144426) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 819738704125280280) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 8486484142194890063896) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 1053942375476985910) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 101164197281800) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 819754097288069172) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688749) (lf 100064014286876) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845519) (lf 9150566950839874437184) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 9395961868) (lf 8523817079) (lf 8523817079))) (node (node (lf 720660063086346376) (lf 126450682920971) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7010591510958326464662) (lf 1117024657037197340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087635) (lf 125351037157452) (lf 6376087635) (lf 6376087635)) (node (lf 3162391) (lf 10335485978) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 8412490000317058220056) (lf 1335331) (lf 1335331)) (node (lf 175926223028256) (lf 8486322028001467220020) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 1117012562812010586) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 107764488273988) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7379382255801213173892) (lf 83571339624459) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498147) (lf 8634112137980363456536) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362699792580) (lf 8412724203990356328502) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438324303) (lf 111059801817096) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 29139004465171) (lf 900819990092513334) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 1026930672914726940) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 8855491103254022799424) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924214) (lf 9932832788) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214830093) (lf 1080983764853276683) (lf 2214830093) (lf 2214830093)) (node (lf 106115288703129) (lf 819749698637578284) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 1080987063388209228) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 108862389141536) (lf 3211559) (lf 3211559))) (node (node (lf 8338730055520019054755) (lf 819738700165857304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595480224) (lf 8486403092794760036404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497681061) (lf 1117018060370149476) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 14899675230) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 111063962566726) (lf 1597575)) (node (lf 15369412773) (lf 900803493458673688) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150531) (lf 981883683269722164) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805189808295) (lf 5903633718300100444168) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 125351036682247) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 1053936877918584860) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448843) (lf 8043681241621995257920) (lf 5436448843) (lf 5436448843)) (node (lf 202317723713616) (lf 82472767504396) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6715326495144419672198) (lf 105562176667712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 169328347856932) (lf 131948912230428) (lf 169328347856932) (lf 169328347856932)) (node (lf 1720516) (lf 1117002666804428872) (lf 1720516) (lf 1720516)) (node (lf 17248952545) (lf 101165136805910) (lf 17248952545) (lf 17248952545))) (node (node (lf 12819095703) (lf 1080990363466727526) (lf 12819095703) (lf 12819095703)) (node (lf 104465551409306) (lf 1008900880974053420) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 1053962166686400598) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 12349390886) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 122059750096976) (lf 10000343173)) (node (lf 15503581351) (lf 1116976278525280280) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 900819986804178998) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962027) (lf 738665111585325064) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 94563100622855) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 98964502642716) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 981890277923536960) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 792710506137124876) (lf 811091) (lf 811091))) (node (node (lf 10330573011789929414664) (lf 1080973869248479239) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 30239992635415) (lf 1035953265466703900) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 8634112164368642523208) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 114359276273686) (lf 3211529) (lf 3211529))) (node (node (lf 123705863954585) (lf 1035911484024258584) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732696719070564040734) (lf 8634103141776224976940) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123709957996704) (lf 1080992560946430038) (lf 123709957996704) (lf 123709957996704)) (node (lf 3547567) (lf 891813893100847152) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 83567984181259) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 981868290106933272) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 981884780365398070) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 104462731952136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 98965106819124) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 981890277923356700) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395977) (lf 8634085138372831739968) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 7305586274501646270484) (lf 8523800679) (lf 8523800679))) (node (node (lf 828750302635262088) (lf 136347495530507) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651826838) (lf 810742496027377708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 136347495612492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 747685504979615776) (lf 3326231) (lf 3326231))) (node (node (lf 2886000675) (lf 774702707247513624) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744825) (lf 864790089602433076) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772475619) (lf 1035951068054077536) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 936857586492899398) (lf 3178833) (lf 3178833)))) (node (node (node (lf 614411) (lf 98959536390155) (lf 614411) (lf 614411)) (node (lf 15771984035) (lf 8855491081263790243864) (lf 15771984035) (lf 15771984035)) (node (lf 114362699792520) (lf 8634103147273783115830) (lf 114362699792520) (lf 114362699792520)) (node (lf 110621361578709332299202606) (lf 8781587002582412951560) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268876947) (lf 100064618528822) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 1117002666804314140) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1080969472141819968) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17181909238) (lf 7305631311597431685142) (lf 17181909238) (lf 17181909238))) (node (node (lf 2214846491) (lf 1035951068658057312) (lf 2214846491) (lf 2214846491)) (node (lf 12953526425) (lf 8265006130714777223212) (lf 12953526425) (lf 12953526425)) (node (lf 52232909938767) (lf 1053967664244621388) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 10738139168) (lf 3326247) (lf 3326247))) (node (node (lf 55528894275619) (lf 8412535036313332006936) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 98961818484788) (lf 5033730115) (lf 5033730115)) (node (lf 129757741858980) (lf 9150666050922397696102) (lf 129757741858980) (lf 129757741858980)) (node (lf 3457381) (lf 8191246185913173721150) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155659) (lf 3457383) (lf 114361960628286) (lf 155659)) (node (lf 10773348923200854310916) (lf 7379562404179991855128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 1053941275965358132) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 1117024657439916144) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95117487743109) (lf 105557411463179) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 1116976278928293912) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 8855473083357955145782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 130851011411976) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925125) (lf 1035927978913873974) (lf 12147925125) (lf 12147925125)) (node (lf 3691405331) (lf 125351037075484) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 1026930672914759752) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 738672808166719510) (lf 2105581) (lf 2105581))) (node (node (lf 6375596059) (lf 1117015861950873696) (lf 6375596059) (lf 6375596059)) (node (lf 12819341483) (lf 900814488574951468) (lf 12819341483) (lf 12819341483)) (node (lf 105784551419033653416149022) (lf 1080990361923141708) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375405) (lf 792723700276658212) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3252619) (lf 999907975236354118) (lf 1089541)) (node (lf 125906229436549) (lf 8633977029991542095896) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495683) (lf 1080962875072053300) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720617126) (lf 675614716802023432) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695919) (lf 128649974218763) (lf 1695919) (lf 1695919)) (node (lf 8707709974640019669132) (lf 864790088797028380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 9150485886046581620800) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 7305631306099873546252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 1080969471201902599) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 1035947767908483100) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587207) (lf 8855419050058031251528) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195139) (lf 8191210135125922136086) (lf 3195139) (lf 3195139))) (node (node (lf 18144022470681) (lf 1117024658043895920) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559213) (lf 94566456328236) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 1053965465221333078) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 111061815083046) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 130856782774366) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1035911484024733720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 9150485880549023481910) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458493610) (lf 93467615510536) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715081) (lf 1008900883591462956) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 981884780365135900) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 1116998268757917760) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 7305766414088694906892) (lf 2023635) (lf 2023635))) (node (node (lf 101715094462613) (lf 9060401228) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 1053968763756265500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106505241) (lf 9150639012831959007304) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 7305631313796454940698) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454609) (lf 6641602569237720039448) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372703) (lf 1053936879261270060) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 8855446081551400173658) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 130853695766576) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 1026904286984699928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 9150593950447406153752) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852041) (lf 1116992771199778870) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856897103) (lf 107761266884616) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 1035926879402246196) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 1080969471201902620) (lf 11879702701) (lf 11879702701)) (node (lf 62127843385361) (lf 8855464081656258527296) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 7305631310497920057364) (lf 7986667575) (lf 7986667575))) (node (node (lf 119857371898002) (lf 136348502523990) (lf 119857371898002) (lf 119857371898002)) (node (lf 12953526455) (lf 7379517379178834346028) (lf 12953526455) (lf 12953526455)) (node (lf 794715) (lf 1053962166686400588) (lf 794715) (lf 794715)) (node (lf 3440925) (lf 891813892027105312) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 810731501582188568) (lf 11476967587) (lf 11476967587)) (node (lf 106115557105825) (lf 8486367063997741006900) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 8855473108646722584676) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 13557497930) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 8265006119719660945432) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 981883680853770292) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 5534689829625983565832) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11543904397) (lf 9060319260) (lf 11543904397) (lf 11543904397)) (node (lf 1351106279510458380) (lf 900814488306286620) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314768067) (lf 9150639002936354357302) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796782) (lf 828744804203675660) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447000599) (lf 1116992772206690358) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 136347495530524) (lf 12148170899) (lf 12148170899)) (node (lf 12470404365078690807826) (lf 1117002666804346952) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 69826438225983) (lf 8191102048734865047574) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829787) (lf 1053967666190827620) (lf 10805829787) (lf 10805829787)) (node (lf 12819259563) (lf 8412616112101741101100) (lf 12819259563) (lf 12819259563)) (node (lf 123710025195679) (lf 1117021358502264908) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178801) (lf 999889283538681892) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 8781650087062056714310) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 83568655695896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907571875973) (lf 8265006136212335362102) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098538) (lf 84671522357256) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 136347495137291) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 981883680853491740) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1008911876090331200) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011731837104) (lf 738667310608580620) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143619768329) (lf 109960223178824) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 119855223881756) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 8634085142770878251080) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326211) (lf 882787996242837526) (lf 3326211) (lf 3326211))) (node (node (lf 35736342732825) (lf 819738698689249304) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356211743) (lf 1053936877918928940) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510223393) (lf 1035953265466703958) (lf 6510223393) (lf 6510223393)) (node (lf 3277119) (lf 122056931524646) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 774702707851493400) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 83571340132376) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177416278150) (lf 1008906378532192310) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726117) (lf 8781442887394336833544) (lf 15906726117) (lf 15906726117))) (node (node (lf 14027071633) (lf 1053936877918584843) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 1053942375476805660) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 8486484164185122619456) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 8191246158425383026700) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349909) (lf 125353386082380) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505339063) (lf 1080992560946429980) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769369) (lf 1117002667207360584) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 909828290133966874) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453079184) (lf 774702704563159064) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 819754093328646196) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1026940570264436826) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 999903583229689918) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268844169) (lf 1080947480969019403) (lf 10268844169) (lf 10268844169)) (node (lf 11745468587) (lf 8855464059666025971736) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 8634058111277509328950) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324327) (lf 8191246156226359771144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 98965107228724) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 109956934729756) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595529) (lf 8855473088855513284672) (lf 132505178595529) (lf 132505178595529)) (node (lf 136356019617974) (lf 891794095985967124) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 15944730714125) (lf 1026940570868416602) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 8633895976193365557292) (lf 16711622839) (lf 16711622839)) (node (lf 794653) (lf 1026943867054456908) (lf 794653) (lf 794653)) (node (lf 3195173) (lf 104464342564896) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 810731504266543128) (lf 12013854883) (lf 12013854883)) (node (lf 7121298999747529801888) (lf 900818887292551220) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1603336999258325028) (lf 1053967665586847844) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 122058139484248) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 114362363281476) (lf 1597573)) (node (lf 11611185285) (lf 8855301930079440338968) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 8412697181293080428596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 666607517547266056) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 123151744991239) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 1008900880973791260) (lf 130304007577771) (lf 130304007577771)) (node (lf 128657491845314) (lf 1116992771602710582) (lf 128657491845314) (lf 128657491845314)) (node (lf 1076488969238724782) (lf 7674521151578461880332) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546408279781031942) (lf 900825487650652224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466531) (lf 125351037157404) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 1026930672914841672) (lf 14698569923) (lf 14698569923)) (node (lf 17249018097) (lf 96767089967126) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671579287) (lf 1117018060974129252) (lf 10671579287) (lf 10671579287)) (node (lf 104466222563482) (lf 900814491930394668) (lf 104466222563482) (lf 104466222563482)) (node (lf 1008928926708908190) (lf 136347898544204) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 891813892429758502) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 130855440597066) (lf 4630683653)) (node (lf 12282290339) (lf 1035911484024651800) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 9150449851752004452406) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307900334283) (lf 720650713075810312) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 5435957257) (lf 900814488306286599) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1053941275965161500) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 1080969471202000960) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011597390000) (lf 7305676342096147333132) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 48929945329673) (lf 1026930675263766600) (lf 48929945329673) (lf 48929945329673)) (node (lf 846776247694688404) (lf 1080987063388209180) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151126) (lf 8634103157169387765832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 7674755344256643710998) (lf 3547567) (lf 3547567))) (node (node (lf 35736342700049) (lf 83568655302680) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823216672815) (lf 8486511174787770613804) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490593) (lf 1053968763756265558) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 12349423658) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 819738698689216523) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 8634058094784834912280) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964805) (lf 1080963973643862070) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 999900281473581064) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570207763) (lf 819754091852234763) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 900825483422728220) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 981890280339488832) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 130851279847436) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635278484) (lf 128649974611979) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925158) (lf 131949851967516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 126450683002956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 738678305724858400) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 8633850929201975492632) (lf 2617548835) (lf 2617548835)) (node (lf 175926222913568) (lf 8855256909476329340980) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 8486529217773582450784) (lf 15772459235) (lf 15772459235)) (node (lf 3195211) (lf 999906881764573252) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 94560953008139) (lf 106507) (lf 106507)) (node (lf 15772000427) (lf 8855473066865280729112) (lf 15772000427) (lf 15772000427)) (node (lf 936859236700815496) (lf 8486511180285328752694) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324271) (lf 936823495189987336) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 900819985864507403) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174817457) (lf 1035937872303685660) (lf 16174817457) (lf 16174817457)) (node (lf 132505178546321) (lf 9150639008433912496192) (lf 132505178546321) (lf 132505178546321)) (node (lf 206716307161176) (lf 7305604289999667413014) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946329101) (lf 1117012563415990362) (lf 1946329101) (lf 1946329101)) (node (lf 136902151184565) (lf 7379562415175108132908) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 1117015860944044108) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 909815091565248544) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 819738700836945944) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 8855337974269622157364) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 125909316706469) (lf 8855491124144743727206) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 15973417070) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 936857580050448454) (lf 1335443)) (node (lf 15369281669) (lf 900803494129762328) (lf 15369281669) (lf 15369281669)) (node (lf 55530505183301) (lf 8486529193584326639668) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 6493929528659879837704) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433735) (lf 125351036682251) (lf 1433735) (lf 1433735)) (node (lf 6936768500368374268044) (lf 1080958476085461020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 8265042170506912530496) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713584) (lf 7305604284502109274124) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 711652314142883974) (lf 1008911878707740736) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 169328347856916) (lf 136347495612444) (lf 169328347856916) (lf 169328347856916)) (node (lf 1720468) (lf 109959619199048) (lf 1720468) (lf 1720468)) (node (lf 17248952513) (lf 999900282413105174) (lf 17248952513) (lf 17248952513))) (node (node (lf 14966579351) (lf 1117019160485757030) (lf 14966579351) (lf 14966579351)) (node (lf 1581245) (lf 1026915279751970860) (lf 1581245) (lf 1581245)) (node (lf 6510338137) (lf 1080983764853276758) (lf 6510338137) (lf 6510338137)) (node (lf 3506485) (lf 8191210143922015158310) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 130855843250256) (lf 11074084997)) (node (lf 15503646887) (lf 83571340050456) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 8265042165009354391606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 828753600028393480) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 94563100622859) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 864791188308672540) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1026926274868330560) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 96766418878476) (lf 811059) (lf 811059))) (node (node (lf 10330573015638421454856) (lf 1080973870792310856) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 34638307581975) (lf 1053967664244621340) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 8855473093253559795784) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 999881586957287446) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454623) (lf 1053925882802176024) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575607) (lf 9150611975841031946284) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668512) (lf 128651317035094) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195205) (lf 101166881636400) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 83571944112152) (lf 1630343) (lf 1630343)) (node (lf 101166882275492) (lf 8412724187497681911832) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166964745) (lf 1008906378532274230) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574827) (lf 8781505937789120135176) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 98961147199499) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 1008911876090232860) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 8855446067257749012544) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800663) (lf 675621313871790100) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 8456339467) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 8456421452) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408153) (lf 91270202834976) (lf 3408153) (lf 3408153))) (node (node (lf 3422871587) (lf 6715425574329711493144) (lf 3422871587) (lf 3422871587)) (node (lf 106115691323553) (lf 864790090273521716) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 9150666047623862812768) (lf 15504007363) (lf 15504007363)) (node (lf 3293521) (lf 108863999901766) (lf 3293521) (lf 3293521)))) (node (node (node (lf 42334217805837) (lf 100064618266652) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 9150638986443679940632) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114362699776136) (lf 8855464076158700388406) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507192090855) (lf 999873890375893000) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12147925139) (lf 981884783385329718) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 109959619084316) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360086160) (lf 1116998269160849472) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140754200477880) (lf 720658409657204758) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214846487) (lf 1053965467167572064) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 8633941012189639344172) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 1080989262411497548) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 122056528871456) (lf 3195179) (lf 3195179))) (node (node (lf 55528894341157) (lf 8486322012608304431128) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570601027) (lf 981883680853688372) (lf 5570601027) (lf 5570601027)) (node (lf 125909249589412) (lf 1117019159881777254) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539301) (lf 108864402407486) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p30256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec136448780fa121a3b0c82f0ec11fee41788048fcf20bc3f347d1905e1f423d3c82f0f4d1fd641787fa8fb720ec3ed478990761e223b2c83b0ec91ca641387288ee3209c3b847bd906e44aa06dc7bd01b51eee3de87ba8f431ef43d047698f7a1da23eac7f50fa91fce40f880e8fe3207c40347d3903e1f4a3f7c81f0ff91b0e41f86c28fd720fc40447e3907e20023d9c7b30fe51f863d987e08f871ecc3e147bf8fe22052287c8130a1d1dbe40987ee8e4f20e4393475190721efa397c8390edd1b0e41086c28ae71fac2b9450f8fc6143a06dc75101b5003e397800e8e571cac00747298e52003a393c727001d077602a81dca29f0e8486050a38092428a123c05d048d112e02f844a823b016c08e412380b6048a092c05b024901d602c80748243016c090411f80b6047a226c05f0899113e02f844ea29b1ba48675089881a4222828c05d20a1443e2f18024a2130a443ce878d903e1e32881c04301151dfe05a91088eb7440c3bf4581807602fc045457d8182022a08bc57d221e045c2c0875b0eee0ef22bec57f0afa441e88383bc88a3017c22847b1832a166a3d6c0cf09fd1dde3f887b087ef1ddc41387ac87df0fdc38483ee810301dc0578289006602028a5c19b227d452606f8024a28f06440545145823203b2838c04120e1450e16586968e9b0a2405790ec8463015411840938e9a024a8a0c0d1098a02a289fc0d1227b131c054513b85d202a23ebc2eb01511d4e40987528f8b1f1439d47498c16208c40142b581261f5c3a441dd856a07723e3c7c70faf20e43eb5139857e02a2898c0cd039543fe04990ff02290b0602e82c1015106160c28079226144de06685c2a26b131c2cd5133867e1d02898c0d9067e443a897c029010944b638783bc8e8f024c3a388370e76019a895c747012543be8778230a20f44ac04948239076208c361477b80a21dea3c9c73f0f2501a602880688ef700b40324755825e02cc157874180a21d043f8877b045e002400187548e8301443a0875b220d44ae3a687af90261eba3bcc00f01261de439347858fe21e123e0c8270f811f3e3d987cea2530b143565127a2460f5a135c07b04d544960e285c2a24720b43db51218daa1bd23f4c83b0fd120b6417882c8e9f1d3c049511f82520c7a88ec31f223703bc28f511984920d5a88bd0db0639445636f857b0e294386237851c907b20fc41e90e0a2271324054472d817e1cb240ec0971039444641387768e7f209c39f510980aa4422887c053012643fc08b510d863a442e86d86f4a12700f484951098056019286ed0dd0de91d0e41c87428f1f1e3c17150f5a0be1fda3e6c6c321ea1fda3b9c4190a391cb601d80888e4b197c5a640058ee61dec392872d0e761f34002474b8e96024a002c00500cd1f2641387c8a20f01940008112a20b02041708743220720e43c85101898602a23abc8270ead43fe3ab88270e951e563968794800b001422050fd80a600b4059812f21d7019404990eb0e7543ee2368432a1ef43dc3b950f9906e1dca3b1c8390ec51f1641b87c48ef320e43a4476b8ed606ea3acc75910261de23aac11300ca1d5487bc8370e7543d641f8820a1e71cb43bd50f19082202e41d880aa1df1dec049872d0e9d07760ee822ea1db0b843c7c0930f1e43ae41b8746903b010c04446ff86de1bfa399c733103943a636a87390e25439e215851ca1cb087485050e389a2166a831c6d520c51ea626885ba8e6f1cdc3d447398e7220f2870c6d50e29437e37b90dd863e436e415879990761e62398c82d0e621edc1e947398e7220a437b50d985a60f4a86bc6e3087214d286ac3090665434e077831ea1a31bac38d836b0e01433e38b86fca19b1b5437b508ba1160092865c6e10e291e8e41f87a2a18f0e84863479b8f360f5439887b6a19320f441f8796a18f0de486050c585fe0c7a861c07308f943061858105066542fe0878346904b1c6c1bf87008ec3209436147358e6a1d8285ec10f1e6542ee39887a7068d1f9641f87e4a17320bc3cd50b783e60b2c13f50b58dce150c859c10f0a6d42c616f81b707ad0b1e163827ea15f1b14856c7190df942ae388869d0a0b20f441f881689f713ec04d8504a1531b841d8834483d307a40f3839aa14f0e5c1cd81e7214b0b2413f50a386520384084507b881a41ea850c373213f0e94198509d8e321c1284dc3a3073542661d3870ca12f026c05281caa12b116c738444980be1122849c059018e053403a509190261d62847c3a106160cc2846c0a10049422e0f481eb0da1422602f84cb0891421e26a80a8a10b1c6c38250838dd21c0a3f6c8370fd9074e04a809d039d07360e980970399420605181cea0ff033417d507d858a1a5283dc4cb092116e62dc870ca0f316cc38650778e421c3283ac40720dd1656262805f08da101422545918b2a02942c85073832a16d42638596a0e30164065847300e941be2618490a0db089c1098024a0d7120c31850698dea17b4833c82b0ff320ec3fc50658d9e1b1c0cb819906b113b627684f50151418e37a871320c320a482fc83f1079417636c85490ded416e38c83710e0141660758166a0af1b6c37b50558a261454012505385b61a82828c1ed058e091a827c53f09ba412261ed04f187a152c62f504f8a82151461f504d85b60a2a825c4df09ca35da824c43908d1) (ReplayFast.packedGroup 6 0x3882958c09d012a072a957c0a1012a13f272dc05b00b238a419f8e5aa08f40b43049046a55b017c7f052ab80ba016c375831106b54aa61d890cb254f0f4c952c7bb108d4a8e2b6885aa5431e6418f529f85a6098248bc93510b206e448b4f6f867e3dba94ec3a10e194a6e1cf83f4a533017c02d80591e3639440978f66a52f017402d830906b54a562ea8624a5270abc4044005800a08c2948c6cb0d9e07d2947c3a3072d4a3658b854116614a2e0eb9289857608c201dc03b017e01d23ecc017003a008c3e0d0550a4112be257849b090a108c3e087d8a50f026c04c8696a50b101c248512d831a0af4896528380a6062c3a752818182022293fc4150da149f60a1811e8d6b012c23e84328d631ac438386b4824b03a4092527b88620124300527992aa1be231dc4cf0c7610542495203873e480a93bc05b00b207140aa527590561fe42f55273873e1c32938c6d70de542663909098a20b11ec882847e8dff1bac37f43218d7e0c82937c5c90bd549b620f85eaa4d717542fd51e38b92478c3165269861e03fc19b52678cba173c316526587620f52931c047012149861f882d30d3d497e3fa881aa47f1ba491f51dba3b61ffa92ec215053d496e215847aa4b301cc1334f2d9f6e3b141428fc09d2f137c34e4e919e5a3a5c24d8e909e5b127c2518f2ca4af07141fc5255a0be1c4a929c6530e19494633f86aea49f141c3b9524d8db641a2925c5ed24931fbc3ce524785fe03dc18f5245897619f43df874ea48717242f650bf8dce42fa920c7330d3942ee85d88429d4705c40b48ea2a47f1c6c380523d82de3aaa0f8c1f103e61b423e3c07b055a1d3a243c599012e1402200c4b70802110c3e3848681b3036487f523b80fa12e43de5239857206343a5420583ae081291bc6dd0e2548d60669233832602a2918c0cd032a02a2917c4d3089d48b682a9210a45700fc03a483d907a20a2914d0451f5a182481452278be6489683386f4a44717242f85221a0a2098290fd19b0c5d487634f921b8e6620c21a5c95520ad0d0e1a186bb0695486623384631e5d485e16183cc81f716d427e4037806e03ea90ac7270e7943fe02990fea427013401252118bbe483e37686d0a41b026c04c86928eb70ab4170875b04d5482e0cb80e502494826268844e8897132c22552078c5e0eac1348394a40b42e43db5203877e0c441ca520189aa41f28b6c1c522d947fe2e385eca3fb18348fdc7e30fed47e61bf9084a3ef08541984375820a0dd419951f58e361c328f9c65f0e2547c628e91ef8d9617ea164c2c9079947b6288851ca3d7193438651e989aa1a52225c40d089545b62e185bf07f245b41f951e78cae1c328f2c6c70a39478e2f587f51019478638b870ca3bf194c35b51dd8dfa1b142fe51db8f420c728ecc1a50b7d475e35f85eaa3ab144429051d380ee01ec8d351d18a22147a8e7c71f05ee1aba8e6c42b0a45472e39085baa3931c7438651c78e3a13cc2e151c585fe0ec41a351c3874a1c328e0c3a5066546fe13b909a8c63197c31851bd8bae190a8ddc70b0e121ab28dcc07308fd46de38f82f707f146d641586f6a36346c418f51b38bb6176401251b18d761bda8d7c5110abd46b603e807b0c6146ae1d1870c92ab448c1ea48a392aa228a8d4c0cd039125562b88954a34f0b6c14751a584ee19128d1c5d70bf9468613b8394a33f079c13f519d80fa01ec8b8519b905a20328ccc2ed07e1465e263919589f202a28b8c5c90c65397e0628e4f808e022a3e2c0cf22e1110622087c500cd392672f8e49057a393a89ec195019e44f28c9c5dd0c8546463a787770775397e15982b11cbd156e2ad9058a31f1774349518da10a42740e7411383120cfc089518b880a457a8b2c64f22c9462605384fe811b011c046510f8bca443a309c6130c321b428c3c2c305f51d660c981c88823104420786d087db0cfc06a81dd0eb2044a1f3c3ed07ce1c328c2c4c50895460e1848330a3031344228517f8b6a07428bec3e30e1945ee02480dd065e051c08451798022022a8bbc5d70bf545d63c2826ca28f016c8a346ab8d561aa438651738b8e17c28b8c5b5039d45be1e180a8a2db0b0c0d0913ea10f0684843443f87f610fa8b5c681015145a606e8124a2cf1354895508785a2421a8b2c5d70c91458e2ee8624a2c31934324515f89a211228aec4c50891456e18e87990f6a0f4a1eec3dd0e19456601184328ed71ef43b55157803e08a28aac0fb0ea71d4c39551538c92175c2f28228a2a3101422850f7a1ee07728a0c4d3080a112a897c6c30f2d44ae1688694a20b131422850fd833a43be06e811c854713cc35b429f85461c2c14f50958fba13a2073c01f01ce0ccc114483f8e7e019241dc405086520e60218090906f1944152482f819e072a413c7bb07a9102620584090da1208616883cc903f1e8c3cb48158e2e1c12407c0af00660a244074813819e13f22bec0430af90d76888822e86ab0d54364835c822f063408b480f80ee44123a6c0770e99202602a90ee800b015c002480782fe43f20c2c2b90309201602f91408eab05fc3aa480180ee44ba3fec4672129019e028806680cb0144032422f80aa08ba042c0770109058603c81608883015c220443f80ae10fa221c057088508ce02a8232822b014c08a411380a6044a242c07d0909020e03b808284db)) (q (ReplayFast.packedGroup 6 0xe0c1bc896721ba2382032c45300be3bbc7fd8e3500ca1c3472dd2dd0f91019604f809d0e420f32000c4bd009e062c2998849016a0abc3de90ff0e7600040324e1ba5ae110e02c8e591e8e016474080070aea386c71a845308864b74720870d0b721c647d14e4180be01647384e358e1223042df4e1b80b2386a4b2c7210e1a0f942df47cb80b2259470d89650f96117c77a4965800e456c1ed805f12ca4aec384857508a6028404a88c10b7e13f24b2c7090aea114c050809500be016c02c92d9118216fc28186a712ca39b47128e350a56169c4b1496580ba017c311805b00b24b6c7138e411cb614cc4b252db80b214a44b185a71c754b6602c8e58a5af017c95d40d980be03647f4d2d708be11747f452d79fbe4af62338fdca2b7456c1ed528b80b24b7c95e515b88a6028404a86ab09fd3e8e003805b00b214a44b389691c7638ac8908e1510560de41b6879911c2431447e47c9a026119481445b388b2117c80c43db80be01641ed87fd0b664b6473545b388be39ea1edd15b25b64b62003c7c907b6001c96b845d08be3e8c81d845308b2117c2d9805f20324b7438692e32576027c04a805d00b60f8c12a8f911efa3eb47a0802d016604bc032873b21f20e8c17d86a7208a18249454fa3800e4b5c22f845d0f920f6c2d992e11f463fa446085c29f471f241ed800725ae117c97092e300be017402d92bb1efa3eb47a08fc5016604bc0bf8755055e44cc19d8fa320154b8e2da88c11fdd4b862d992df08be1164229870d25ba406296fc45f25b7117481d52d7800e017c70c805f2052001c02f92bb000e11941ed92d70b6a16cc229805f1eea404c96d92dd0e1a4b7c7d18ffea5bf016c02f8f3502fe04bc059805d25963e9296ec0a1012a121427f52db80b6017c79a817f025e02cc02e8fa50142025419d87551f8613fc02f805b1e6a01747d286a720620aec3a052d780be40b22d9c05f25ae4b642d9902ca5b3017c70c52d788ba117c82085b32075001e02f8059000e39c402c92bd9d02016422d8e7a9c8f20f489048c1829e006400882e3865a042206cc05f00b2394472a845b1ca5001e1ed92bd000e01647538e0c800f017402c8e4522b6017c02c8443000e39c2056c2e30e5e1e42003c453012a028427f848520f201dc2da805b00b2013c7158e3b0a5a04c40bf80ad01b21a9c74382bb097e182400340d980b216d471d80ad00b638ac098852d08a612142d986af1c9a0e8c06c8e47050a230206cc09f003609fc1c6863f01b14b56144878e8887017c02c800b9ce2115c7334007a1fe001c0058442a5a7195438640d980ba016c02c8e2b1c8a38ec73a8e2f0a5a0abc0bf807d096e0362968c6db258b442c86252c38706042295ec0591d0938a6328849287b738a41ed92ab88ba4b0a1edd2ab014202744b1859907b53bce4158799218938a622980a1012a017c02c84fd1de638a470c8e6a9de7114c050809509fa017c02c8e191cd938a602f80590ff93866811846720511f263e487cb80be3bc23e4c7c908be3bcc050809d23a2166a3e4c0591c32114c3e487cb1c52385a3e5c05900b6383c3e58e111c2a385a957c1e103be1b0a848c6c310513856098852d10bd1f2e2da8e1708b638523e4c0591c32016c70792ab0f92384470b845b0a5a38542da89628f93016402d81a502a9001e3e587c921221d2c0038114a5571674962836b25564af42298059255e39da967c5d50bf94b363ea8832a5970ae489952c98ade22b2961c4530142025422f92c2a58b4aac96284530142025402f84fd20454b1e38f9272a58b117c22980a1012a4aac961c4fd2075189e3cc83228c47189c3628622a1d700a487552bb9fe245e622f8fe29e8f114c9574ea7812a45e274fce9f1e8e05bc7534e9f82e205a474f52aba576119c955805f20514b0636086bb0a693b7e0978edea57f1b5438852bb86d64aec95ec54b0a7e259a95dd2ab00b2017c73652b783ae4a4a955c45d08b6456e02c8e80890b0074008865308650ad615a84849f47027c04e83d907993e7e46888ed03fe265a7a1c79906391d462e385ea888307fc2f9400d86de4aaa001c00d0006110239ec6530bf5109621287510e793c1e17f915a9e0344bc18e4e83a3b647fa72dc05f00b23a0c3048e6c86d74adc1b54e3d9e0e38f40978f569c73017402d80591c823c340978f5c9c5338a471c89630a9a24ba71cc5430a8e24d2714c86310b214fc42f436ba5760dfc02e8e391f56016c79f836b07b64aec04f809d012a38a40e88f7b025e0dbc42a833f079a402271cce3900b63d0a71cd2bb06fe0dac29683db02664aec714836f00be027402e8fa3013e215419f83cd1ff938a61c192ba87b7017c02d80591cfe38a42968e6e86d74aec04f809d00b2258c7cf8f011cfe0dac48e83db10be0dc41e68e5b11f90f6e04e809500b2049c0dc81d11c710dae02d80591c520e041b5885f11fa04c472d83db1c713c0695d837f1e01463e312918f0c4d3c0602d896912c64aec04f809d123a4af4780885f06e20f3447e83b11e4d3c0604e809500b6049c0dc81d11e014af648e92bb12c6027404a838303a2217c0dc81331ef53e7e02d8969013e027402e80591f56390c787813310be0e041b8891d079a23f41d88f9ea5774adc7fa52b98dba199485552b7814202742cc52b58b323c7a959ce550262) (ReplayFast.packedGroup 6 0x209c423532f84320a82996c31107960e52995d09b072a06640b3511785fe445a994c6e90c514c9e0da81af14bd35161d38d44a64b4bc437b53238d7e18ca86dd0db0df14c8637990cd0db21b6c634514581fa451295dd2bb15c14c7e05283cca63b06d44df51498a3a147c2039148a63706bc1a5531986ce0d5298bc0df0211369e2a585451b4d4c56000894286970ec41a55313800224ea988c3ab06894c3e38c870ca24f449c37b530d8e3a16ea985c6e107621c4a08bc5cf0dae045a984c415080e17ea0f9c1f303ce17f2983d2f725bb4b7442153058cca43a2981c3592603065c0728166a5ff033c28152fda22e1be23cdc79b21894bee2678692a5f3202c40c869ca5ef1b743328710a5eb099414a8262a5e742e41914d3f8cbe19bc69f52f18c4e20aa977c3ab1c8d4816862920507ad4bb638e85c09c8339040ad483d907a1bda975c4390c154ba636c8c149a8b0bb4154484990923512973d05f25b54b9632f90e8a5c71e8418f4ef39de6415a970c7f3108a1c4a96fc2250c014b764169120a5b7199491b52d9831e02a296bc1f706454b4e50584391425236e00088daa59b086430152cb8daa41a295dc1b1142122260008888a337466c31852ab837226b2945c2cb0d5d4a262378260a4730b2c34952358daa1b6c5ec40e781ba039a221c6dd088512be1fe84ae9c37015491c4487898e121a2c5c6510b151f260198e1a8b6716cc3e44205805a0812161c2c324690a8e38e82a28b2f066c2cb527d832249f21bac3a506e949de1d890caa4eb068441051bd818a022a3e2c1950f89200605588009d9b0c2c76650b78c9e46f22adc19b0ab518f631e90b6a47b226c2b8894a892b12542498511080e148291dc25b0d61000e3048002a3fb13548bec2cb0151456e0ff8290a1ff43fc466864f119d43fe32b865113213ea607783229f430c441ab4f4b87061c127a3c7f50bd9209637488249def237c2b8887c9d9f1b1c37e4ecd87420e52765c46708ca117c7d48fa10b2a3e9275bc6ed06b63ace36686249d4f175c32785fc9d4b02d40014e5b8d9e0d6a72bc30b07420e5a720c12322d20572002c0c5011d000e001800481ab035491e8f4a9c5b1b8c36c86df1bfd3866376844c9c2b47fc2f685c91b0925864248d430cba3522424c6650cbe34f23fec83f1cf61ff4740483fa5be38623e3cd85083e34f23bfc1d7057208ba3b8c5110ac11db636884090ebb178401240fb8daa03ea39cc40522b90b1e0f682c68b2f13342ae85968e5f1c74969468f83ca091a346c68d014e1a3a2c5c27705410fb62e391ff0cca47f21c4c72f0ee9081e36b85c702ff49d437a41538b8e045e84886f480571824944400180b60004015811708be3d0208bc05b00b238aa08ac7450ee2081a07dc7390e21036633f862280cb05fc05c90fe809f09ac3c287c6800300ac945802b00020454027845f1d4e3df4077812b00ca0164077805b02aa213406ac17102d23a92027c38900560454000812b0b6a013c42f853307d9013e00080ef071249dc2da81a50b3a00ac08a845f0256035406c804f07da062c25e853301f6054c424891d0eba1ecc37c85870b1620d43dd83d507ae0ec41d980b5022d0fb6015845f2081054e2998152871300ac955811580020454015852d01de224c8e8856b12c1054e1c18966822b045402c800101de016c0a981551c6e3a9c70481711099054e015928b08a6028404a80010056045427e80d5013a025402c8019002216742da8e7f031612f429980fb0eba1ecc44985870aa6059c716816f0116382208ac00101de148c0158453000203640938059025238dc945809d012a4b7495885b512ca072206cc00100b2036408a812b025a395208ac02b00b60164710845f1e39036606c92d70056000407784530142025402d805909fa04542da8e5502b2395c294885e822b016402d92d71c4200ac00080ef02a638c470a8e5481f7062c29981148057390402f92bb1c82000402f83891f860fb401580011c821db409580b501de114c050809500be01740278e191cb63e9480e82af0efe1cec07d883f2059396e8e89074907f062c91d476d80be016c79a43ed9c82017c3e443db85b60f5a1c4c38908a6017c72d8e188713017c0778453003a00443e484330a3e1b2c0ddc2550bf900ae02f802b1ee905f60c492ca80570f6c02f805b005605fc0be81811dee3c8c1c4805b1c82000409a805901de3d1c7658155109900ae22980a1012a13f47208001026a02cc01581bb107e1db20ddc59d1c82000409a80b300be017402d81bb02e23a9c7598e9f1d263b2c1c4838d1d8e0fb475b4ecb80be00047208ea702e204d407784531d9e4b7476584651d993b3e02d805f1d26016483c8ecf02aa3b34295885e80cb47440325133883247527d1c6c70a3d3bbe36585209c6b0cfc3aa4e1b851202123e5c8310df10fae1f5917c8e83075c11744438cca182a1a0c665076248da032c09d0032059a003d2cd08d100061ed805b0886019422f8f4108a6001c3e584431c363d1c032845908be0d042ba90191dea3f1496e8e35000216e40978f7c868301747d6406580be01747d2805f00b63cd43e5805f1f86001c2218e1b1e8e15d4229805f00ca04cc0978eef1ee638d472d85b880cb0abc22180b5000e062c70d8f470aea1d04899833b06820cf4032852b10be))) (q (q (ReplayFast.packedGroup 6 0xcc2a3ec3b107a5487632f921d219942ce28490b2a8f7106410352eb8cba4baa633c6df0dc2319aa3cc3b1104e4c2aa3bc6e9215951d61638ecc980f301c2f6475d8d96144c9ef45df8bbe1d72a10c5e1284151ce9dc8024a8e31524534544fa5ba4fba41ec6d510791f2e3e585eca6df0ac405e90eca4470d9c780c71f26dd17c60ff8f010a0e07fc17f831d0f3a1fbc3b985f0a3b7476c91147f58fea42e4191831d01de1afca278520a25f07fc17f912ea8df1064291510985fe4422a36c20b04360092a35c6ed047e177c2238624a8d341a40fb90a0a8cf0f3416882cd0c4551961be91b6a8c71e243da50f18cbe509c878862ea8c3429c19b47cb8fde1f2a926c1ff0b924932833d0670df1013e156804ea8bf0acc3c7545da5260d0a8dac6db2369516e134865b0c5d51660878f40a8af0be427b86b0851709a4145536d8de6419e8339242a4ab12048b8476fa4aa205a2c3c3b10cbe4db2049c0930ede161a780c2ff1e014a9e16d92a6a8ab15fc6a9512f8dce44bc9ab545386324292a28c04922ad513e20c85f09b3f15e42bd8d9ea21307fc884544d8af215ec52052e1a5c2512e2e4862ea5e707fc9798290a893434c4115447a87e0f4a3afc7990ebd51160ff91fe8f671ecc007544385fe3a0aa05c6d92815510604d8598a87f1ccc3dc543d814a13f2a1dc0cf03a250e60528500a86f0eac1348ecca86b08742ff54338cbe4f8a1c0c381210942d62848577216950c632f930aa85f0dbc381437186e21c0a164c39b05920e5aa16c2db0d3d10be21785fe8fc71f8c40b542b830616b2a14c2bf0729509e32f86e10e2150962668492a84709a43175271a7c2486c938542184721892a0fc1d90e521e04135541d83ce4fcaa0dc5d50bfd506632992cea82f194c30154158cbe1a72907c5d5241d504e10f8602a8230b6c398521fa43e1bd2884d1090639424636b85cf212249c2a07c66f0c5d0fde1fb83baa81b0bfc36d8344a817173c32e9374a813000442c45a9a0763df42d49040a80f4fd41ca54058892188aa01c6d50db61b5c6455401899a4fc29ffc5cf0cba18ba9fec6250c3e08f434951ef8a3a1c1c8f753fb8cbe03ea9fcd3f5072d287e2a785410a96287a9fbd3f70a92154468a53f79446151452153f5862e0c6401253f3857e09fa9f8c40709254fbe32f92bea7db0c5c2ed86d0a40f173c3379207246d4fae376823f0baa1882869c5070d82434a9f4c65323c14f9e9538712a48320c426f9240a7cb141c28e53e3a43a448296bc0ef25ad4f86332869ca3e3194c8f853df8c4a18849eec4d308914f6e07790dea7b315fc38850d3a1a61482979d2f30f154f5e1d5934aa7ab10542fd535fa4060efc9af53d39b224f462b88b52a79f10e422153cd83fe1b549e54fa18d8e3e8286dd0db06454f2e8908f43a0d220ac35f8f42980f1aec8ed4ab7956e15c460353c98ae235f29e3c65b0d5d4f167d491d0a78719548d54d73a77e35ca9e0c56d1a154efe2b7856d161535ce6b98571166934662a0854b1a3144561d89114a77b15bc5c653bb81ee06bc3cd4cd585064d5a638cc7119aa0ec46ea53b98dda178436853b78afe15e46d553b5a76a37242b58b38a76b159c2b78b2ca6f70c449bd80df073542961cd90a5072d35e66bc85670ada35b26bccd790ad2372a846d08d092e101c209851ca767415428e53b195ba159c56f53af8d9a0e526d2c5451b494eb620c8520a757106491253a9a0ce1bca9d3c407274b012c219539b8a22147420384330096147a846d39b2676194c288930909261474218908d2747176c10685fca4d715b45994d818ca649aa5a1cb430ae236029cdd33b27354e862e79374a73f4924911539d8dda08fc1af539ba666144428e91d1080e012c24984330212130c861539981de14825f1caa70ade2f8a6bbcd77161e15b459c4d778ae215bc6bb52b7a72e43122d6c0b9256d168e1d885a30b5a167c1ea92a52195168e1d89057069620a42d1905f21954e569ca856d0ade2c1a9cbc0ef23a132be9cb8caf0ae22b7a9cbc56d0ade2b629cacd6f0ae22cc29c9d3931af215c459d53938ada15bc5885391a72230042b88ab0a72315b42b78aaaa71f300c2b88ab2a71b1444026938b809214829c4c3110dd61b42398c7310de94e1e1e68394a70b0c441ce4f0787623c1a912d22524dd4e0e12b86b0a70319bc36e8710a36b0bfc41191b4a69708fc9a5537f96ea2ecc08789dca6fb09fc1ca537b86220e6c99681669d8701fc761537989e61ac2313c82b01ee189a9bbc57b0e214d1e3839346a6eb10e42a286f710621fc430553738b8e1b5c83453718b9e19bc97550d9875643629b7c2f707e149269248322a25344a435b536da54e4c2a9b5c23b06a94da618893678dda0d6a9b2c0a303914d8e0ff9117a22e415a9b0c7170dfd4d7e1638fa0a6bb0b2c1ca47d785f21f5a4f5c1b5035e27aa9adc6d70de901160228090a6b307142df535785fe0c7293fc41324fd4d5631182490d6147d61cf91f4a6a7173c337862ca6a313cc356534f80fe0a429a6c39f06220efc1cb534b8dda3e829a4c04501154d1e27985baa68b0bfc99f5343898616ea3cdc3b10f354d0636c8cc8a67f07dc18e533d8986133c359533b8a3205942b053398986124a99bc4f326194cd61889210a66710342658492a66311d4020847c904f) (ReplayFast.packedGroup 6 0x391433388068b2701a40958901021e218c1b5898700be017402c837904c607dc10e8f9d1fc625e429686070f950d7e284951d12d904ae75b859306d6261c1b6886320ba20d43dd882b0f320d9c48f836311ca15240008935012a02740e880690db2017402d8059113204ac1d590db063e07dc17e826106be0bc436288c72a4e07fc4bc4eb78b260dac4c3836d10c60d9c48f836311ca152404a809d03a2181403486d90142027c02e8059130604ac86d81f704c20b4c4c48695224e19940978e86825704ac0948e3a9133017402c873107aa0b4c094826103ee436a2c9c36b130e1b6402e805b00b209941aa82d30756164c398891e8e6f017402d86cd0d8a0d6a2c9c05d00b60d541d5805904ca01a41b589870142027417b89890b32260c30280a1013e017c34c8665260a1a54295852d205d14de20c84d708ed149e034837d06ce218c087890083b7017c02e805b06da3ada0a9c36b130e017402d82fd06be0eac874898880d30dac4c3805f00b6076c799854910c615142c986d91e360db41bc890111ca0bfc03480ef23a2054c284896c80d3218c02d805f1e360de4472836d12020bfc1be891f06d6016471289871dba0c7c0a787970f423bf43d1883501660d1c03483ad07a21cec78990f904aa3c140eb935b0461076e1b589870db21cdc0ed837d06da0de448f890111ca0bfc29b85290a4e054c077831f0f2e417c93b898882a70dac0008935130e017c02e851f239a1b1c365897902a618944be453780b63d020edc73706d6261c02d88630a924ac477f81db06e6247c0d7889883b7016c02c836b130e218c2a48e270b264ac477f80b329c2000436c884b11ca417486f932510521b040ed802d0fca019c29b873b0e7e12f44c490f91c3600ac874473780b6028404e8f1d0a524ad22c9c05d00b63c24786805b00be0174785836b130e1b64050809d06da0de448088e505fe0d243d287370f3220d418f86f701de14a48e885931e1d3c3602d805d06d6261c43185491e190e0690a806686d70dac006890086d70e041b5805f12c614cc295810f10c60e0c7ef438186d6027c04e805b238a218c006890113124a841c08963123e0f3429483b11e494a868e288630706017c02d8f1aa38b4714472837b2a594716006952d06fe247c0938095013a074448082ff013e016c02c8989079a1b841d891c51c463bec3d28135254154b602d8f20aa57512c0fb8269054154a632a871f05e61abaa93c42b0e79549602f805d00b61bb49db86cd06bd46861d191a0aa471bb494b552185a60fc2a8fc05f00ba188a777c6571dde18028d2c6512349547621591ec87db1b741f64fb38c9a3eca8dbc3a5236d546e32b92cc8b170e8c2c547c9815e1f226e4c6571b91539e1d094e6a4fb037493e505b8dd6416a916c0232459491603e9244a2db1c848b65519807a01d28fbc3a923ed545e134829eaa2b032c03984fea227033c88955138ca617f24aac9550de9544607b90deaa1f2b3ca86c57118a93bb616292309cab3bb472a812b1e39542e05180a50d2554262d98e80aa0f1c2435b55059fde14cc7ef434f869e1b42a81c11906b5540617586870d6153fe376823f27bd53f62ec84290bf5504e3298431282553ee2ed820d046e0c4c0fa54f986aa09242fe86cd0d8a0d62a7bc6cb0a3953d630d86d0a9e715d42df53b78dda189296ec0cb04c937262ed82110bf936869db8da11b9138b671692dc9fb7064c1644fd7861248427e4c4290fb13ece33f86449f0f3f247eb870f1fb53e0e94386b09d7b06841cb4eb98e121aba757ceaf1f663af41438f869d5f3abc14182891d713abe75782851f0553c62638598a9df422431142bf857e0b14322543d812e50f2a76c3ab20c5065e0cb811ea9d701342fd54e98ca64942a73c30b066553960cb80e50239538e20380249dbf101c99e84909c2f53847758edf1c2d5386a708e27026a3bfaa70c129025638daa6fc35b06ae067408f54dd85a21a5a3aacf7d1d023f147a087551f59536e37091c4a9b3047c1aa54d79f9a3fbc3878ff2a9ab50942b2481fa6ae207c8e254cd8d6e533435753f78dda532c3684a1f943e4fda074c35b01d21b42a69c30d061e0092a65c313299553460cf815aa99f4114805870f2081533626484fca9970c5401254c9898e13f2a63c6970d6136862bd8da0a98b49a419b830d0049530e284857f21ad412626f9048a9833f347df83d11ed15136a268a510afe290aa5fca5d297b15dc52754bb8f4e210aa5cc0e101c61b42633c6d518cd52de8648710a5bb1b5c6dd516fa5ba4afa1e0c3c122dd52d63289098a96730545fd854713dd52c66d18d2b0a8e2972a57c65f215552b66e185451a9952ae1d591f2a953135c0d285c2a94f134423e54a58762418aa51c8410ff249ba4e7d4a3171215444e754a38a8a15244e554a18d9e1472a4fd19f1d9952766198a15021e330a5c5cb870ad22e2aa4dc3851fe12fc65f8856917d952662e4926c992b1b5436d8c94a79707fc9e554978afe4fba45cc001117152567b68fc107a23f42062cc1d0ad23032046c0c50119524e38c86fe94b7296c2b48a3ca923026404b83cca91f1014226519589e24652a46c5c90c59522e132922b04bd52262b48930a90f13cc23e50b38afe42caa42d4030de546de1b991b6a9071c8432c91c2a903043c78e547fa8da)) (q (ReplayFast.packedGroup 6 0x4cda722c6530856180a59cc56f1739261e279847e904b1b5c33787108beb1b2c2b08565082a50922f8c66523fe3b743fc83ab10324982255c69d24be17aa058cadf016247e459c40b1904a2ccc05884ab15be17c459b85f50c9e2cd45829121105620c4405873324ce12749f045f5904a2ccc56f80b1095617c459b86651136225c59885f506ce418c7cd935b15920ee41db8e448beb2cc42f88b370de217d22f8c6dd0caa194c3268a9716622cd42e385f11e1a20ac8904825816212ac56f882516721b544c3865505ee194c3268a9716622cd42e485f104be08fc564908f249a2ac24c3cadf016212ac4c34f0d8ff23c3c9214987966e209459c86d51e1a0dcc5588987166244849e5882b10622a5c40587330ca22cd4582865f244a5234789c49b0d39261e786837d166e209459c870b0e0e193c59a8b051e16197c57984fb09be40fc4c3920d2a16072a786cb37104a17d45988b051e162bcc27d84df1fd53c2e2ea842b0bfd17d659c86d50e161c1c890882920be17d454b82ed0ca20fc4a558b348beb2ce436a93cb1e1912ae56f81f70bea2cc47858b33104a2ce436a922720d2172459a8651152e2c149e58ab106e6086c04884ab1d8917c61b38373159217c45584f0b8e161c1c7898b370caa2a5c7cd8f0b210a2ce27cdc6dd06e60dfc55893cb16713c4e2e386dd0cca47fc76e87f9075641a440c8b390d3e0dfca9045f58e161c1c32b864f041a087432985f5166a2ac459b8f1316663e6c17f8ac906ce0efc90193f307e13e6e2e786dd043a2ac499f879d0f2e1fcc82f86c324ce4bdc2838555090215d42af8b229e270874558882516723c4c56482ff267e1e8441a91209e270d9c11f86ed276e18842698693058a0f141f84f0ba3fe1fbc41891209dfb17743104ea5831a12cc8c84989a67a1a043214983896606349b747e9875608ac1ab45cd8fe22112003c0070de503ae1d28ea481632b7c8fc8adf1dfa20a482f882b0f322ce436a80b116620e7c07587130756173459b871f05ee3c141f8821d06ce2ac49a28ac88b9b2b7c77e882920be1b54075871307564afc1cf88310e6620ac40587990b9a1fa42fe480989be2c123f4c18d1136225c10c821d152e2ac499f869d27c60bfc25982d505ba46422e6c5c50d9a175c1ca9423166903ae77e882b0f3201a432d91cf166e173432f866503ee083410e821f166a2ccc55885d7216e0c742fd82fd05fe538c564934d01d6483a2e6c65f23462cd22acc3a5043a3a92058cadf16721b5477e882920be20c4399882b1016260c59b8989152e4f2c558837301624afc389869f0aea0eac16983ef00d23b34a73908f1cae09a4024820b01be063ca25802502ce2cd428b828d891e157a058cb390daa260c59b8a9727962ac478583731dfa20a43d1905f10621ccc41587e90f121fe444d865b0cbe19ac3368665166a2ccc2ee91930c8a09a4a73908f04fa01240fb85ed0d7a17342ac87151e260efc5648345068e062c40482dd0d4202c41464f1386e63f422acc48100d20eac3878e5702be037c2ac8025091e2c8a785c6bf05fa51a24c4cadf13062cdc59c8efd1052417c418873310561fe41d382ed1e1626242c58b349c8b20a482f88310e661a7495f8e450d3d262632f89889e170a0436a8adf1136225c0fb85ed2486171459a8277234a480c32d8ac90d3a4afc389869f031a0edc722498385ee1c7c59c86d51dfa20a482f882b10161adc357865b0e260eac4c18a9727962ac41b98f0a93070bdc38f83a713060fc4067837d0396063c1cc826904ee512c59a4f0f83fe3c368478ab09e170e941f84f0585ee1c7ca0c86b70d5e17f430184c90bae1a5c94382cf04be09841be804108e601d277ed1f922422ce276ed2db21ea47fa75bc36121a93a961b091829c8b02f425990ec931317243f787f32a5617b24c3c65f29da0fd416993e293070e9c179871f07e925fe97c862c92fb0134a7149798caa4b1a40fc6e1103d25b63048fe292c70abc75249358dc242ec865474780a21d1a48fc63f247124762eb864492033e6419f8fcc91cb02d403348c78756549244cc65b2a3d223e0fb826290c717748d2422d845a183239bc2ff27b51a4648e83b111f9181e38f91ea86d70dac03445938c7e124a1b5c56f0ada223a0edc0a1013e194432a869082a7168434e412ba59201a2094c56d12a501a64b1836b130e017c02e80590db201a4095897d02522394311865b02a62404087886306f2099416981db1306149e34f835fa4361bd20edc05d00b204ac4be812911ca01a40a98901021e218c1bc826505ee262429383b1123d054e3768363252d04a6095897d06be2404376806906d6261c36c805f00ba188c9db952503b6196c39b83ab10c60d9c2a4891f0dee054c41a90df0f7604a41ea435f825625f403480a1013a017c02e82ff0c46196c4c485990a4e0cfc1af452780ba04ac4be805f0c46196c19d806906d6261c050809d13121664874852b0a5a4ab47fe852728cd0d7e034835f0a4e247c98594bb21510d7e02f805d1f2e14cc7cd412b86d6261c09589010b26239417f8001126a181c4bc835f022e25fc425c5d70c9e10ac2fd460786d6261c36c812b1202164c47286f5106a1eec418873305fe01a4425805d00b244340fb81ff04c60984463852705a60bc448f83d713061cc41d6833f0d3e) (ReplayFast.packedGroup 6 0x27440ff83ec826f39547098edb026e3882709c133025a384aabdd0970b3155e636386cf06b155de21c8610aaeb059cab9c0df0a3d39b673284631cd912ae2e384aa8817193485b840b0c8538c67258e30aae30bfca88556f8cba1a72aa7c6570c0153d632d891ca96f10a428e51c59d4e4712a59cfad067e3d02a58c0b90f1d432e1a3852b21954b0e36390e6a46706842cc4fb58ca209dc3244f89820e4e3478742218442041c19b4f858cae086496747bd896606343de42d185a248ca143c0b925850a161428fb5050e3e22142c289050a3e129a7c2c50d4e0bea994c3a51d6d4b263468695099e1922787c30b1e1d43e687c822ea5870acc3a552318bae1802909c6510551447e19f822e8c3b4a3c13f46178c2e187436846158c2a53d283dc55320f51f6620287d8a17b005c03a509b89a6114280ac25107dd3dbe20492128013002411747df8596133c31f86968f7f1efc3ef4e778bba17d2732ce771cca117480a4e7788aa116473b4f4b8ad6358a77ecb450ad6373a77cc65505e2553a718cf691c6204cc77c4ed9826604dc09c8ed897ab0e8c5ea4ee788a24544207c40f0a393b1e0b18e56991719fc77e4bd5a13606641ca4bcb9e063dbc7af49e7a23e0f524efc5dd2651271606595188a7b1c5c7a542998c9a1c5c37e870d246255ac44487170d8a55b48cb858f034216d437492090dd61b4c36385750c9a147483a86430c92196c3538ee70a3a147c0258705065a14f414c8ea708660084961453da0a209a428e851f009646f4196814701de0e0c838826103ee14f44e289df13c62fec5ed89e11551277e191879d0f2e1e3482f871115fe2e5c9648290938b31245e694b7064514f64e289c70a7a0c8c4ef8bd517962a942a38439035e3dca29ec79d0f2e1e343f294b718e614f464549c7989615c456249c5938a42f44e38aad17be279c4f0c1af28f1271e9a789e5138e27844f689ad076210e403f8ec6a69f043c2a38f40a17b27bca598c1517d62af408781af1dfd2716191879d0f2e1e3482f87e50e2227149a784390a7a2974a5890bca69f2d345e2934f1b1514f64e284390a7927166af8b21269e2eca29ec50921ae14f42a3937f147e4d3c4e2556d8c9a0afc34186aeaad7131ca1e8598a463222432687170d6e1ab489486810dfa1c143639231032e16442cc819b0aca4e6c12a8ea6aad334cc2b68d10aacf30ec2b88ac0a40b03dc9024889800224b42b888889d1708fc13240d581aa3a2aab2c6cf0a3d3bae77592769e0b193434b4e9f8ca63c12350ce9f0d41558e32992c6aac309642fe4eb38d923aca8ccc3a72331557e32a91e0a5c749bc91287ff0d764b8aaaec6d927634ea493745ab965e15bc6e5459f8b3e16ac8554ccba76215bc2b58ccaaab70e8caac8273280d5566012816527f1555e2eb802104ee0c648d291652136133c0b28490a5bf195c21892deaaab09dc1d1858b2aa70a9caa8c0c30115553e1d48215054103d618180f5063d1f9e36f810f07620f4c3f387b6aa9b031c91541df83ae077c18e554b8db6442c9ab52efa5de0fd2aa4c6bf0639551e26184feaa8b09dc90147cd8f9a17aaaa1c0b11675550625884e8a8cb0714a3249558db62552776ceed0d5952fe27a81c30b850fdea2694bf14d108ce15c833f07ee08caa9fc6510bba1912a9ecf9d1e420cfc7e8521f8b9e197490f5131831e44c2a9dc3731e013c4e32e8f1324cd54e61ab835b033a03a408f553783fe1ae28acc01522b154d610c86570bf954ce06381ca9ddb13547764ebd8ca61ab2266c4d5099a464a712c19b1d79015e02880568f270c0418f405780a6015c712477b8f261dea8a2c511062205948a255318ad22c02a97c04b0a393ece2ee8fb2aa5b15c43e4518381be038c2b044a386c6460a212c67f2325000e25f800287fb00bc1fe84a3084a54ae0558066aa4b131422752b386ce458e11f825e8fcf1e9c3f38347206f1b0429c4eeba54a4992773c37f0e093b962dd80cf0b7d3a267d3901d0c1240da350c6a11d113b8634991630d293a2e7458ee502d63baa350cee702d63b821afc35f0d4104560198289022a1f2278ac2d10d25392e9598139025e3c7270fce1f027204bc78a4e1f9c96387aa90c4c7073e4d12725c1311c9553b63909272a9c3007c08454ab8ad22a52a17c5d70c9e50baa34d4b9021150be15f913ea8470e7c1f954018a3e145408f53db8aa6059a9b7c45f1e69102e20584328f271e4c17053458d561ce606884fe88db11b439c5343812e029427f533f89864fc299ec4810abd4be603f89daa5932e5c03f8d10a55b004c95652bf833e048a95ac04d004a10a4817475b83b20a0c3ad52b1a6fe01fc62d8a3f021e357a956c02108654a86563856915854a5e1cf83f8a4c33e5c19f8fcaa4bf41c42e1524d8dd650ba91ccb33137a06e457141978e32170a072c0e5032d486e0918121012e004c03a5215899610342284a0b941606e40da89b69417282c0d88ada99c348546708a1b03622baa90ad215167606bc5345215837206d44e251c58bea15942b094010bfd2476327891ca347014c02a8348a32300ec12e510d86fa3c020a3c14721db037409050db833a048a85dc58d2686157a7a1c39f07823b3489c83f0980f041419c46b99e861ae46034f439e861bd2817c04d04513e6e18590a09e1f0e8419b4f0d8aea)))) (q (q (q (ReplayFast.packedGroup 6 0x1f4750467da0ca3cacac444eb89d61efc25a82b30d3619f27fec3a3072931a636c8c689ff719541514fd79fae14cc2958ffa9faf3ff429690089e2f3c0c79483d11e2d3cde38385c29e571b4474ac5190a2e0092209c4131fad3a467488f2b1d2a129c79b561d8a5a3f2ab0dc193039d13ae25a869b09d558667c08f750c123d7ab0bc5c3032a16ea8c9d1932b4558562798474ac271bd4415880b0a4e0a0c317475b8dae19749ad921f26e6149c418875b0e6602f434e56118ff2202c93784a124cd487e36b921eac1f3ed426791a4ac1b15b4b05c5712a8558262a885451495581e27c86b2ac0b19442f282750c8920de1d18277106d2cd659a8b0d0ade35d22c9c4cf0b2503b60b2851901d9000e0558002ac0730fc63b843918bd580604b80a50a0557fe2bc85771a3d57f62f185e52a55418682b9061261557ee84691ae8b4b57ec7bc85a50b5157ee2d385a895eb341c2b88af4abf33fdc4b68f9cabef178c247864a8c6f1b2c31b8564abeb4fd4164434fa9960d3aa96ca1f1a62150c5154df99bf254b2413c82725b557ce50f8a4d1a3a15346d555f18a5214ac79155ef9c261252af6c5c724d957ae2b48b2cabd3104431455e78a3a148c8dc95e58a2a0422af1c36f158d575e17895d6abc315ac60d55d78e121c2c10c95d6abbf15bcaef55db8ad6576aaefc5670ada2c0aaeec56d1611576e2b48b04abb3133c24855d7a82e477c72f95a69c1f04c470755d58e1213143d4512387aa448c89055d3aba62b742b48ad8aba715ac2b88cac829716fc0a5819129e5464e3459192812701e42ab84b9012553ce77281c90b7d46c60d294f29bc70f543da87b70f3220b48d84cdd96b215bc6f14b358ada15c459b4a638db6316a334c66919ba2cd40d78a62aba3299450b81b51381573e000891698d31b6c36a8c6898cf319c3738c96ab5b36846ea4eb189ca3ac2a95c0fd020600929dcc0cf2b59447e15c911ea6ef1b7c9bb517f832a45fa4c4c64d13114d66390935884430ea4110534f81a24d3a014c0292a55247e267891e9c5b1bc471651778c9e45da212c64d084903a618a80e8a5ab1b649ba517d8dd21882859c6df2165039e00980e69c5b1b54716508b86264ee2690cd131a5615ec69050118c861924269917ca01f03047274e6d8092422a3abc109009647b2238c471022705444e240098eae444400481129cd7014c0c4874e9ccb02bc96a4e638c7e4ce272dc6c71cb539867308e6508be116c22b8e629cc339b4730846508c239aa730d00f08ce3982736ce6d2021560e38c85baa63b1b143669582a31b463472050fb880a43ea334c669036206e45724669a63a285216bc2d70cd21a7aae6c65b27d5570e2bd95c2ab97043c88c55c9821e3ceaae3c3832105571623f915108f955ee0ca957aab8706d477555c18e321c02adfc7f90b8a17aa092c12522d2147aadec4270a3956ee26a8692ab73199483155b7821a16f2adac455203d56ce0779118ab63199436e8eecab5f0e0c84e410da3da4cfc8d7410b821a042c3bc55ad89920b42a40c549290156ae32a9098a65f4e6c8d7501f8b8e182a736ce6d203d380632b83a705da4cba6fed59f20a20e526fccdf91bfa19bc7004df98cbe19946fc552d9bfe381c32e8e04a1d701dc02880ab21d502063ba87432a5a0202ad4c183030220f2ad3c3a3055156962e392f70b9a110aad1c6490c86566e1658694a3871c848e14eed8ede1a72255c66509552e2677686b696cf566c5ad924d16ce0bfc07791f916ee0c7c3cb87990f461ed4ad283831396568c17f831f0f2e1e8c85f8b88ab4b2e5c1d890a907a608ac169825eab470ec45cb55a18cca4b6c2e6860c810b15c4042475f821e1d7a7adc27d03e93c2692491fe9c7f3d6c784812f1c7d567e1668246ab3b06641e653bda77a2a3aacdc37b211d4b9e97387f6a463193c91855998ff6110a190c1ff0641565e0ff95498ff21e64aa485ec827f014c028813eab2b12048d75593a21e4582ac8c2f507f1537626a91672b025372704c12f02623822ac7ca210ad22872ac6c7210e320e12795ce911e5510462088448a6cb02649b254a38182023aa13d4a3284d562e32f944aa6570e8c13b9557265553168a194dd072951ce1848fd728e5088e1d482232989562606f8166ab0f010c8de558581be063c0b3475f81ee04ec3af90c4ab071044226506d8a32145c83655818e3a47aaabfc649099e4a12abecda11bc54ea69d485f2a9f346cc2ff516b8ca209dc1d182a686431fe43cc83210bd943269ab90c926150bce38f865505e61ada341c68322d53ade2ff86030d9a1c2c19b442f8baa10ba1b2c3a501d6012475b410186120d940808334a88f06bc93c51198df204ec39a8832a02b012401f81589db71b6436a8da29d7f511c34f4ebb875208542514eb189be358272ac3a5061203ac1b0911907e1388659185711ac1384e010801702110a161428ebf1d620a0c75d49e98e0e1c2c1f849d193a227a26e9c5771b85274670980df13a2059c0c78e309b8f371c6cf8dd293a327a406f89d10e42059c0c7942293a327a406f83cf06aa08ac0b3818f06220e7c1f783f306b21c1c38f86ed04920bb4a7c80eb13a2159c2b595429c2700f470980df0e4204240b383a5031e0fca709c355202a294e0c7953293d355e428f49d194a6296452e89e914aa) (ReplayFast.packedGroup 6 0xb8e438886d10e64c14435406980d20cda00ec0a1003a38a20e8c87110aa587c436415b8af63fba0aac6510c8904b6ab283368257003402d8059038a056a094ced91c1e04b206ccfa3215902de32e942c813b154c24840698d9e1482006c069001a017402f862302aa000444280a1013e027404a805b00b23b848c786ed079a02dc4a188711352243c4b3847d0762043c7928e232be204e4793917f1df502de0aa80b7231e027c02f805d0c46028477086ed070a1bb402e805f0c46196c0aa80d901f604a43489062825305542a4815881f721cc2a4896881b31bb4363815500b60364439891328b225a206cc09f013a0f3402e805f0c46196c4428059003a03ec83081290aea23f423e857f11fe3b34731855e801b01a4095800100be016449c899d08f611f420c84d7134200344cf81d101b1003609580b713420554435888506f600344738907277622820e8c05d00b21b5491381f7253e0d7a06cc42b131901a609581550002017c02c82e300d225144d0887308f611f44c9951f01b21a9c99f848480d304ac0aa800100d2264c98a940912723e64094c05d00be188c32d8001110a418487488c711e901a60aa809d012a01a40e88129262a5024ae789de825301a409581550142017c02e8059003a11f409480d90c46124c35392a3090b02740aa809503a201a40958001110a06e4242854f0a86259a242c05f00b238e471b8f731eee3d8425b896285c700048a6885b127104ae00082e30256216c4a2412b813e027409582e30e2e1bf437583cd02aa0004442805b06d6264ca0488f5125e0ec40878f2885c704ac45c848505c522e61b780b6890b027c30280a10d2a017402d9229090a22e478886091e8922e604f809d079a0164099852d1cba1a444b4448580be016c02c8e7102663cd2171c09f013a0f3430280a10d2a0554442886d10e6215433283b1201904ae24282e3132e016402f8001128611f426b847b083204ac25589a88257269c4c9812a825b016c02c8ed91c3a04b4708448580be016492d82e302aa02dc0008885013e027498a940906f600344a288db11ea0f341d88485127e1c5c32991dd125e07dc40f4485928a1814050809f0d3224ec34a900c85c7055405b80010dae23bc17189770dea20d43dd88c1281224dc24282550432245c45c448580ba01647538261090a4c4a48bc88500b6016416d8e1f07b5230636b88ef05c625dc37a88310e66017c02c847d09ae21ec9f08998890b0b4c46e42e391de0004171894723e224da171c8ef02aa0b8ca04842b10cd0b8e0aa8885013a0254171899300d207442a781b91ef90b8e05b8001090a24b448b91c9125e15242b4893123a223040aa80b700b6016400c801105c6385a48bc1550002027404a8069122e07444efc54f1ef9264e02f8059290d25de000805f00b224fc92d899292a715240d795ca91df4d6c41587f90b8e00044a985eb0832251c4774953a8f60004496894780be016423d48efa3da52220aac0b706da055246ec6d711dd055605b800102aa23741c1894291f3446c86248ef8cba149a46ec0b70002055447a837911b60bfc36d90dd01de24b42b491d1126123567eb8f2681b3017c02e80d89197489c4c6487b80be016492d48618cae10ac966415590c221fc05b83790706016c02c815501de21ec447c8ad0ae2256a444c41923d921ee36d86f510561e64862887b0ae22372430c85b10fe02dc0d2814f23a2147c8e6852308321b3c04e801902ce02dc1c1862512ee1b6c44289550dea0eac41a87bb10c222241038992911322141ed8207251e232a430c8a10ae2254a312c6cb0d8e017c02e862490b7017c02c847d09e60daa29bc05f00b2081c29b835e83a73d7419f8efe816f498405b81d323da21842b4885a83a7588493080b710e2222420c842b10ce081c4359261016e217c02e805b10e6277c9b4885482b3216c2b8884c816f02dc4498571128d02de05b805900b6056c0d28159110a074c02e810511de277c46a83550756448a05bc1d300b2016c444815b034a0564077805f111e23e46f180b72a09378e02f805b1e363c742948f1e91f3017c02c87c508f902de44281a511f20174930805f00b214b42958e511f2e3f843e28fdd016e05f247cc05f00b6378cb0e8f18911f221402e80590756223a43fc87f0ae223e20e9d62100b601640ac815b020a06940e989672c42222444289a913be396c487497792b615a44bb4e5b91da017402d83551cb64da41d5851d133e0f5421588270f6e265c4d387f50e3a4f0c7cf49df910a027c04e833b07620f344ef562592023c72b11c05b00b204da930c127013a02540e4805b00b238c2447c3d50f6a1e6444783229f3315244974f2393be017c02e9261067e14b47cc49df80b63c8c78c852d1f9924ee02f805d0cb6199432f893913be24ea791c05f00ba016c9308f22a31f028404f805f00ba1ba48c75621a13a0daab0fc6db0a4d48a602f805d245124667eb8f24910b22142b88918a75b09f41cd50598a2241628f7c6d90db623f2832d3ad0be53ba66fc900c82b3016402d815886eb0414ab283749d5306dc89380b502813a3621591ef0df9207e087881e82df198426d869c82d752e428d8e6c82d305a40b7816b1dd105a674681691d512cee5918b150afe2cea804cf7f0b6240f2750d0192052115481d47bf80ee)) (q (ReplayFast.packedGroup 6 0x4f2ca6d926507a613040c581b328bd222e890882b0f32222c56b8bdb218a03bc2b591d11939222e89088350f7620a43d1905f10561e6436d83b1261649dc1a091f322460f4c32d84c117ea060caa590c5281a05cc44585ac971f34e45c78ca09a472fec17f8e3897172e2c4d44d1b8a92346a5c5d5671c3e0ec48908e47106a1eec5c58afb24ca06bc51480891a4d2e2e89088350f760ec4723857520c6196c332865f224651f416d8b8b2676348c692ca8f0ae22e1a691cf891a6a15640d78089144d2e2e5c58d350ad6348c4318d249a6b2bdc4318af8971f0ec48909063106a196c332865f0f7634d469b947d10c60b6c5c74bf597ea38445ad4bf597ea218c55b4c418cb6199432f8c4110c6310a731c3a52a7502560e280949cb71c742df4e3f891e190a68acd210af215fc68a4e398db62bfc5fd90dd0ad603bc8e88d2a9c531cc4335942a9c3f2bfc2b88d109c3b1c8492b4e178dea448436d8c489c230b6ca3e4d279a4e15fc68d468b8d121a2c0544e0fabde50926f1c09909f934b60cc877095db15c46804485890a2bb2694c9b30ae228723afd255235d150e0d885430ebd28865108afa9a2f47448f692ad0ead344e312851e97f3460c3ab4bf3835e0f6a576caf10ad22bb25f7cbef0ae215bc6824bef95e615b45764b8981324622512ce4d07a238ea510c5711a19278e04c908093bf343c2b88afc93532b5c4d3c571193126860c88122933f026c05281c8933b3cec797849b1e7126665fc89e30a922fba4cbcd3b144a152468b49938832434c8da498f81ca4e724c6c5491a0125f66948a210a92344a4bbcc3f0ada30ea4b7ce1f1ec125a664c856d193d076e0ed8d2c92cf2fcc2b68bec92c708e4948495ba0ce2ada4a7c5130a39251e9b98bf4928b1b2c36795e891830bd44604943838e170a49fc1c7015105ae061808e800300040b547c180021f0249dc00123f924e600092d88cfb000433e493780023caa498c0011d2924be00095fc925b00047364917800254aa1a7c001069d244e00095f4921f0004808490780024ee2480c00117111f5e00087d691ff0004ac942238002088a47ec00129f123d6000906c8bbf00042ef48ef800251ca341c0010d0523b6000910091cf00047b748e1800225f2168c00105a1236e000955a91a300049fb48cb80025562463c00123652306000913a91730004a1748ad80024ad2450c00127652266000940691270004889488f80023d0a442c00129c50f0600083c090ff0004a69487b80024652438c001299521b6000946c90d700049fa486780024fe242fc00122911db6000876c90b7000489c4855800248b2161c0010585214e000916c909f00048cb484d800244f23e6c001210d1a46000914a8c83000489f40a9800202a2276c00109d9009600080248c4b000482a45f19016200a1acc0e506b115660ac91a48a6f0d3486d4527a6c230ea241c48323c512d62e387cc890b15c42b58d0287e71b3418892750c890f8613b93af1f690dfe320839a86d710c493d852085c7024493180430a410b060778f0e857b2064a16428d80023a54146802483b715b468441d186320c2c08441598002443a095c00128fd04a6000820b28da178c79540fb87b650fca1640a1aa5a57ca04fc26929e902561be83ee811304148e8405f8ca21c3202dc1810a4e0d7c15e84b50176441a02cc18f0391006e38e935080334904379400d81a20b02000c00d00020dfc0069085000100462e792ea80030164008801900be00040849623111e017c000801b001a0bb44278853281221eca9b886680b3017c0ac888f001a0d9c8f7801b07d2004400c805f0002042402c808911f9016602d80590112224c470957101ee04a2044c5490255000600683730002017618591c0800300341b9801b05ee028404f805d00b607442ac931901d6548c1d581f70d2a02240008ff68113006c00682f7134e265c4d48edd133d00060e8800d00ba016c98c8373003603ac0fb83e107be0eaca91855900be0e9417b8059000203ec718886d10ce17c443540018022025400d800d05da022417b805f05c601640ed800125323b140018e5883b7017402d80591c7d000e15d800283a3017c008800d06e6025400d82ed0112016c0e8887111a222b44b3890f021e3a3c03f895a83a3017c006837300360bdc16991ef03b612141b5886d10f6219c29b886b113207421b5c01b001a017402d80590a9238c447e83df2a79076e8f786f710661cd443f805f002200341b9809500360bb404481db109a217c006805b1e3a3b0479183df02ea3da20edc0ef001a0dcc00d805b00b238c4006805d034a0f7c480813a826f1524ae5412b801a016c02c813707d2385a02fc00d06fa04ac1b5401d8e4207141f9401b8036003402e805906fa099200dc05d00b209940068367003a243c1b5805f00b2221402e826103ee11ec215899700361a44817800d0142027c4c990990ca22154349951e803b2214348800d06ce017c02c847b0832017413081f70032004400d842b205e216c00e86510212474428f91ef0c4a232c0ed93731d12253c4b78483131d2216348800d00ba0164130826503ee0d9c000931511b623d4242911690e71e64923485b801a42641b5485981de141c28f4855933e510c4764691801a017402c837304c9121624285510a8a217a242cf9910b1) (ReplayFast.packedGroup 6 0x51fe311862108da4792a3ac42d0092148aa39c62528e2042401284270f8151c628f95bd122d3c662a785491e31030e7c280c2a8db058c2b2508da11a158a883d333267e11ea843d087220d4d469a89314a8a74a1ca2b4d2f82ca514a076c31901d91a3e039837d05ee099c132868f059e0b34697545f885a109c43f542f8b1e1f5a70bc6232666157c3638e16a62b4c54a17518f837e463a275c0bd09d5510e0d789faa8830c2c1d0908f287e5674853543f86160e84847919f072950de1e18ecca85f2b0c2b68ac8a85715d4775525986fa4962a11ccb10ae22b8223fc00508fd224ea1e8892a59b0ea432a8ef9042a0bc482882a904c2097c1bc803aa4d715c493540c38caa0bc4aeb92cd0432030c1545223a44626f2a06c5711b095026566857118a5501e2b78c76854b0a9415053f98aea4cba9fbc42900493f769f78f1b0c61383e2888e0f1fba4742650c30b073e46dc1b990a11942539cac290a699430bdc8db83731942495c0df887b0d0a1ac29facb410ae235fa98dd31b161a15a4595531b8ae215ac6b44dcd8ae228ec98d8d94996f32dc2b88ae68e6f31fc6738b410ad6373439b8a6f035e0d2c6f94737a18e474439b8c20a797315c2b88ad0a78330242b88ab8861b10a41868e94a77315b462b53b38e3a4f0a6c1cd830ae22d129d7c3850076099a707c1651c1d4e765178571136d4da65558569155d4d6e2b8856b18994c562b79314a6a3445c9c8533d8aa2152cb058a32a62b15c4627531398b615c456a53038aa24a52975c57119614b662b88d54a56b15bc66c4e0f8a221dc42b2858d1c1d4a8e5cf857115314a5694a89baa53315d4afd4c7598ea15b462852958ae228d26eccdd90ade2cfa93dcacb0ae23142931c6d50e2549863cb87a3215120f605183c3293d060e1d89061030620f282bc39f28c919de0b9834a830719dc82b88350f764184260834b28fa060ca58525b90da3c3a92bc099047a522a92ac5df0c41493e4cf85bca483026c17d51958baa4a5420293de9b3710a48ca45d9843a17626abcd570ad247b46cd522d9aae15c458c5229a32e144c8f152238ae228da882c42b0a3a465c289851523c5253e4a79104a3fb087c10688a0a3e3087425151ef8cae42628f1c21f041a00928ecc6251e7146ce9a985752679465ea7b85fe8bb317fc75b85d90bb63a521eec099014e14021ecc3d907b946562ea84311f31088e74a8222a31f163c2e051898ad615c46b24f8397da15c455440c39cbe393c0618f82a2db046c1e58354a2970da41e3811b06a909163768687048a1882833d239035e06d45305055a0aa419a8a4c56f19b544fea12908c854b4d24152513d8aee377289dc5db122d090e32986ed1b0250642ea804d048544e604d80a5039d090ea7e93df04863e6255acab50ae2301289bcae3222715c4659510f967a15c46bd51078e3a3c1627991c72c2e267c3eb84f3238e0a8c35893651e09440657b85711a1143a66bd92071af9430e931872d011e024423c9457002e426a23fd2630e5a11fa843c4f30e3a430c8dc87a922a100b60d7905d106a1eec1ea83b5076620cc39a88290fca20ac3cc85490dae03dca8880f502823aa499287930d8200b41c087470876160c29a50818fae098269cd1d11a7247b2836c2f10b15419e59985711ae141562b795dca0230e7c1df9222a01b07148e34ffba4fa0d527eecf2f021134be38f89e90d5d346668c8d2e9faf025ca204fa38a221b427cfc70b2a0d3e6631288d089ef13bc27b80a89f2f18543584eb98e163ae27bbc3c9079602a242ac01710a90d360728e56823f0c241a6811f01ba0cca42fcf2f10bd213e38e884f015244dc3584f6fa78651d274ac1071d293d0e2cc819b0ac93ce648b851e9e5f54bc28f4ee58e3a3b92795d1d907a93c9e358907104c13c9628f851d1c264e92791c5511a3d3c7e1788ffa9e3715d4aca4f19962a15c46a94f119e2236b42a78a4e9e231504a384eff834202a2770c70b072d250e276894301513b6693e851e9d4b0c441df93032699292e5258da90a922992525c54f0a82292a74ac0ff00493a3e3908369038a39b2744c56b1b9939de5928569160d39b61df94229c73170c2df858f09d923be376823f06da349c08088ee9c2f1b2c3104d39884e245a69bcae10ad6333269ad1d10eae037c73b94b89a4f0c54a814d23884e47b268dc3bf06ce4d2a080c21b020132962429567135210567c4851107425604185930b24ee499432d8575034a15848d792ed02c6422499c8023082a24dc37794ef28ce51d25fbcd1b145107665fb8e1f03b22bd465285711a4a4f345f64ca595524f345474ca18e420c2c1cf90a106e6429c0b1888f193b071cac84c419052417c415880b2b1650dc8f94bf79c3e2bd436a888b0616428410d820b03ee1894479c773244d0ee62478fb483b3288470f8e171052417c41887331056202c3fc828115ea222c1e788f3077207645facd0b093715c457c43b98ca242645f741d98daa197ca2792252486562c8f9948d0d3e1a7425981d9077202f424d892b009d2e3e9e08d2e91ef493c36148f3988a23cc47b8c410d3e418c8b7869d056202f47524b8b8cb253b24a0c37d1c3924f6185837323ed214e1be88529117559c5c58d230db64484414883520be1e8c3dd8b8f1116250449e8ca517ee2bec1d8930b24ee))) (q (q (ReplayFast.packedGroup 6 0x4d6c4fa8c2b18aa4744a2381af248603bc1d5814107ae07dc7b78061253d0d0e63484370de620d43dd882920be20ac3fc86f1094619d41a18345196a15c457243458b92490c93681f7141232ac56c8f0f021e03bc8768107223202440ba8e9c868719d463484370de620ac3fc86f11052417c41a87bb0946168c3d1880b076241841a5927728fa56a426082b306861054a35952f083e2c2a1a1c0b9248649bc8ce80390b5a106c1a28343060a0c1c02987788ceb31a421b86f310561fe4378882920be20d43dd84a30b46508c20a8e768b47360c08f93d30b92490c93681f71622357c51f8f0f021e06bcad944a3994a387a21bc4370aa215149ce44378de212144cb8bf5085f4eac8f643b78e3a13cc8e393472c2e267c0e487b1018e515c288861308f90d265628acf1586107caae411f95d615c465d40b380b602cca2094e70d0e540411e810701fe177ca3f40b380b61a640598c690de620a482f88350f7607347be8ce12b52348c029816d1f223c3c0839315195e0244830927728fa3b5415984c100ee3992059cf1118d21bd44149315195e54ac82f83b10b4649dc8f68955289a06bc59d405ba18e018c02d94f500b6325437a882b101654143b286050692047c0ec87370166323461a8a0316e22b449b69447035e07dc1d591271e1e395c147c28901de057c0bc40b38dea20d43dd88290f4602cc58e8b4f15ce2a7c4e08b57021e4db4830834b076251f40fd86752b5206dca2e40b38dea20d43dd88330e6a20a43f287a320be20ac405856b051e2e0467a8927142e33f46628cd326da4ec408791d1007207ec20d80ef026e04f4ad480b308b2188429d8539076e160c1adc50d0ef10a3e1ad9447051e0ec40778e031e1e07dc9b6435b94fa29644ec8a8526da51f493b82830aea1d7a147d447035e0ec409b8dc2823f016c64a86f510561fe41a488350f761cdc7f893cb08fe32dca7c828f023e3b54a3e8a9f05123e421abcc950dea20a482f842f06b615bc1ab8cdf0cee37821adcb1d166e4ddc57343578ade29946d4895319bd0d2664a86f51052417c52594e3263632dca7c83b124ee448c2ba81a52b6d0a3e6e68cb682db082c10d832f1a25047e105821b01b71894488405b80b6036c080c363211e0e841b190d504160c24376823f1a4e040447785df0cfa429206dc05b00c70c243768363047e0d5c1ad819d0742047a02dd0c709460764850955900b62e2c63486f300c620d43dd80db186628045b783db035e2b3a06dc8310e66197c6208c31285a2db2031cc690de620d43dd88310e660a3c1a486f3106a1eec41487e510621ccc41587f9107a2854661949d124a2dfc4918ae521663344288806301de3c3c48894e680c71bcc419873510521f943d188310e6620ac3fc8835026e04f4ad4816d035a018c06d846308b21a74310870f0a75036e2f985eb03f61af435f85cb0a72036c1a38437076e1de2488c1f7065e419241ec3b1107a414c54e944713ad0d265de955b19c90a3e37988290fca417c415880b25ca547c62083ab197e0d2476690b304d23f74666405b83b255645c58c690de620d43dd805b02de2f1c5408cf907b606bc5a9405b922a2dd44888c3905b60f6c02d83d282df31a437988310e6605bc41a87bb10661cd441487e51056202cab293b126da17248ce841f0842106c0fb8f0f01de0a3c50d8b851252332457581fb2c26043c09b8663027a06b40d384590ef2143429c428f98d24db40fb8f0f01de1bcc41a87bb10561e241478aa326fe27740d79118851f0f6c16d83d307563b34134828f02ea2c42ab2ca73178233ac5f98b44aab331a42a28551149e29145248c41224142862518a1f061631a4379882b0ff2556409590a10a3a07dc20c85f327295566aac86f2aab720f48295559906a1eec708d393262a32bca8f8e10aa77086c0258338a8c3431c50f50379d2a21b419c4d2386160e847f88f41028e482ca30483da8fa1a6c8304621821e40dc85f44a389460dcc1d2830b211e539c10590a7107a3a54691958882570dcc1d286cf0a2a144c09544a389460c2c63486f5105620d43fc880b0f76384431091ed0832548ca9d85e1041608e413481f48c4339dca97862108324792708d5590ae22b3c54e8ae51c222d4aaacccb51b222e8c7088c54aa771bd4414905f1056202c7ee92251b0554be73b926f2a5b51ac5948569161551ae2b585711acd128e1d0946b06c6435425180ff10d9516e1c983cd1c4a1dc2310c30b0742490c2e481f71e1e49a408385df0da2189411c81f528b61882a95c419262a4e5436d92251ae5548e21684271d2a344a944d2890c455206a819480a9ef0854787830b044249a44b1851d0bbe109c74a93c9847253da9bbd11516ad03ce0798230a5b3197c9bb46c3a5b22c5a2e9d3c9167d0d265368a11286229ca118c7a3021e42fc1a481d7057208c43ba87270ba6142c361551f8cbe4182a83cab717ce50c46125505934646744ca5503824243b428a851ea77315c451d442fa77231e2113c227085d39de73b8f4b8ae23d2aa7ccd950ae22d5aa7bc27303e9258e4b18624a24b1c848924b058ace2c12a7ac65929da2cd2a71cc650a92280aa69c3a705da2502a65c6d90db631829fec6c70d964ff24b1c27312c552c63129470a93f1474af28522a913132434954878dde1b42410c1991041) (ReplayFast.packedGroup 6 0x20ac40583a10616481c5ab41d39692547c5a64183815a2494a0186f310561fe40c181d3194633b45b68ce483a7500c37981d310561e243fc820507424722102c70b040a29d45138ac914d908160d7944706960eaca06835b040a35221adcb8b177a35f40fb8ecd00fe09a41484205840e4dccaf6841903ee2cc46ac41d390561fe457c8b47167e57b45854183815a2494a0186f3106a1eec418873303b2060c102835b0742074a1adca7d107a2a02102c8310fe2330c6768ce519ea10e42e3844319f1074e0d783d703a62ef41ed8dea83a7074c1039373083207dc0348b3b01de0b6c09b8bae83a737dc16d8bc283071bcc41a87bb10521f94418873310561fe45728b4f137e22944538b4716362cfc54e83db05ae42c42e393730872043c96a841b03f608040d585390cce0d6a056c9250de2060c32a82f1015a575c10c82a9259a4eba056c92528061bcc41587f90de202b41c281d3039a3da433489eb12521724937841923da08144eb8cca840b4f948da41d3a766060a056c18305e21954140892528061bcc415880b0636085477c83a904d24144154803b015a1cbc0e681d30692501c5018f571ec23d7471b82af040a0e243a0434995960d2456041d383061cbc10a83a924d2048449294030de63be413482f10636414405688e903a5280e2e7940f19c123a6379882b1016173c317866f272523765998b19137a42d459341d39052417c46e81cd2292419c0e9927891bb2ccc5a68b19222a2b8a397c65507524722056c655055200ec34c82810e5e07343348f571ec23d7471b82af040a02d4056460395ce06e459b433da472419c88941838de2180c1c2833d04322494a0186f310661cd441487e510621fc456181832812173c46e8c45186a2f5c5688c651406243421c9375288e06bca8880f7258219c4896867302763aa43bb928283071bcc41487a310561e645e988e905fe468c0c192472771060e1408ae71152060c5ab48e9850223ac5f488e90306309a5e9c2190de620a482f88310fe223744519507222e3bcc91680f3244523762e7921f0cba2374134860d05a60a7c11591909587500c37988310fe22adc5618c43159e32146468a0118c610e4a888c910d7e110a561cef301de2b0c5e98eef0832308461c8a7d14ae2d3a61cc8310fa641245fa4c219472295c5854603867a088e10c865729fa3724301843104450cf6378833d29352f4e5a380f714e92b0e58d80f714910cf60ec892528061bcc41887f1067a2b0c63f8c7b18fa00446304ac383b2500c37988310e661fc441587f9158649bca4c8c5716de314a561cc85191a318c2e393cf192127ae4f593272576336219ec215075249a409081d9124a500c379882b0ff22f4c7f88f411586172493784190a3a141c2898823089a0cf4a8482531f592b0e1d4926902423d040ec94030de62b0c0878a750872081c8148c078832103e207844c97a72f4c5c54be399ce004465f4bd3a8061bcc41887f10d864fd4008910e97172cfc5368ce51b622e160d78b7f858204da5b7c65d2b6a55ba5b6d5ed19692cee6fb8a7d169e36f410381af08322cc609b80ef00d12b26af68a38958720ac3fc8db72bda3562558c71d2c0d2a1636c8c6687c30e8c1f047bf819e45fa085c0790f7d014e029810a94b31b7c8654381aafe1912028c0510701295e36d957094971944aaa4a098a8a55723bdc0b50ef508ce0c4823280231b8c00840f3806a1e8c17f91a301e5172e23190528837106c2e585ea93d72b844dd81b91661275e4c9856f2885264e56481b9135d24a65f189eb25562ac2492c05b12471bc4a4d491589be414a488c6f910561e643fc85c9132649ba477caa71572547c55e47a9a8de49ba3afcc2317a63084a8f8be48e6f2aac33bc56b17fd10de6048bdd179e547c606435787460d5a187d0ed02420c3c8e042978ae22cfa02dc05b052e0de41d48215180d107e2b58a571b3a31bc09b81af19a110562b88ace866b06bc932429780b60ea4a7b830b00b608547878107075249a42ef89630da21b4c49e8ebb1f0a0cd417882ef05ce076437a843710561fe44058415052e0d5e5ea9386852f0c2c1d486f104d209cc14b8e9523561c8c1ab945b1d8e216c2c68489235d0d5ea978e772636562c20f8100866b016c10a8f0f020e258c18583a9066a1954154803b2b0e3e5c130433580b60854787810706160ea493485df12c61b4419a82731d2a09bc369908f127a3aec7c286f5086e20ac3fc83570a3910562d19312876f28e42b889be86af07648768419080e1014a978f911e823f1481a902928b64cbc03e84b7201656ec158862304a61ff4740884d100e3df219ac93d06163aec1d4839524ba52440454101a8d62c2a031d4a123ed016e02d821d259e1c2c0318379180d018e031805b043a506418590e50baa50d4787804b259e1c2c8f8870724d210a40128c6904721bd40fa883504f21eec08083350c46501423687a8866b542cadd94f282035184708835680c7016c2ea842b2869016e02d810100c5016e863805a81671b3c28a851310da0cd202dc05b01660e941b982f7236e3c040c9908f04160c2c8539059068632841a2d5230a390d0e0e580c7019e3e5c13240b380b602cc38e86050de20e8418591c918d20edc21b86f3105620a441988350ff2417c39a87bb09460d0c93d83490ae2)) (q (ReplayFast.packedGroup 6 0x4dc09e81a7035a1d1a06dc10f026e04f40d581b70e8d01a62e78671087a182a031c5cf0ce608b2028c0ad124a500c379882b0f321fe406d806900c644dc379882b0ff2202c4198735106a1eec078910f0de620ac3fc92430b9249bc01c84191146114c379882b0a3a148c8f6850701de208c183830500a226f42b58a5480a31bcc419873510521f9408781370a7204f40db83fb00a103c65d68cc11632291c6d781af24860f6c1604069a8061bcc41486f1070a01a40798911290227b2034cb191826295c5234063924a500c379882b0ff21e6441480db114602b4419873507520854916806315c6284c4908ce3248649bc20c803900d203bc078833705fa08c2034c10f027a01844a74063924a500c379882b0ff21e6406d922d042a02b41ad926f083201a4031435b967a2e145354069842a0ea43fc926f083201a408382b5842a0ad20edc1db0c490ad628e894f0c4a094c0edc2732521036e5a38ced1bca36dc53a9247035e2adc09b81db01de082c10d80db29cd03ce4518a6b01e6307a147cc1129322ff20c1d4fd089905c65ef8be700222fa20b7c17307b502b6056892281e7445c0798ef2815b24940b780ad02e2060c102c5711855060ea0186f3106a1eec41887f12a1a15c461d89f51896314c2b781af0022173c62783d727964b5438e82d30ca64f1a0b8c0ad124a2b145668acf1582173c96a866f15a902b60b780ad124a500c0c18205039a2fbc147835b056a194ca09809129fa4e8c7be8ed502e23a5477a435b839a15c47be81b5035e28ca147c925280608145f786f310521f9441887d3051e2b7c5718adb13622b6485a83ad209d0a3e10281cd030605bc10e80ad124a500c379883107120d6c59a95131efa4c74814843914162c52102c18302de02b449294030de6081414789a7124a500c21082b58de620c43f88571196e32cc0088caa851f087441887330ae2108414782b5170e02dc68642b5905615c441887f110160a3c15a8a2f002228ea15ac1af288e0eac7878ecd01de09a409b93ff1ab50a3e51b81af056908160c1892528061bcc414905f1056202c1028af707420c2c9038e1e8307128c0b780ad03060a3c65144a382de02b40c18af8856b20d43dd8d8707b62e82102c0ad02de060c4929403040a2b8c56d85cf05690816056816f03062494a0186f307120814210c71d0742494a102c6f3040a20c21c4c21d10621ccc54d83a11e1e49a408388c72a262d2448a8b088307087449294030de620a43f287a30306076c1c48cc3142a527421c86210a7614e435e93750e1e33e21c4c92528061bcc4148183051f087449294030de620d43dd85711e1e041c07f88c7076e2e8c0d7951307b636320edcdb714ea2e1467641838fca1e8c57289bf168e2c6c21c862107622d4a0b7c92502de060c0ed94070ade31d42b58207111231aa0edc977039a2b145668acb157e264c1038439180e3dca0c1c16f03062494a0186f31052417c415880b051e55a41d0830b240e076a147c16f03062494a0186f310521f944158389051e4ad43fc926f083247b4665428f95be0a3c5708adb136242d410383ad91122b721c4c16f0306073449294030de620ac3fc8389075a27ac7be43ada4de1ea42b7841901de15ac8f68d9912a629421c4d403272a1bcc41587f924de526420c91ed06932c14581428f96322cf446e88891411060e0e686691ef905be056892528061bcc41587f902de060c1478c2918625264615428fa8061bcc0c18349106a1eec41587650ff215c46288571248627d42b881af288e0f5c1d581d383ee0e841858f0f072e0a3c5b4418390561fe463e8c85188657b462a416f815a2494a0186f3106a1eec414905f0de2060c0b784a30712074c97594030de620ac3fc949919661bcc415882920be202c1d0830b240e047a1c4d4030de620d43dd882920be1bc425194030de620ac41488330e6a20d43dd81d30712417c40587f907420c2c90385a2871315c46bd85710d32202c3fc9243174228dc160c1af288e0f5c1a5813f075e0eb416c828322e24914a2541d3a806074c56b8ae115c62b6c2e482b5a6ea19bc57541d3a8061bcc41a87bb1052417c41586f103a6128c379882b0ff20ad44dd949913690ad637988290fca1e8c41587f9056a57b433a42b58b9e16745808439021e4b54310853b0a7219bc33883af0aaa16243f6857283a71fe457b8b3d29322c220b7c59d28061bcc41887330fe220ac3fc81d903a605bc8898be324de0ad45b78a16856b173c37988290fca1e8c41887330fe220ac40587f9248649bc8ce841b08422dbc4938cc5170215ac21c810f26ea07ec310853b0a7219bc338818d0b1214343d9416f83b2500c37988310e6615c40b782b50582275405b8a6e85831bcc41887330fe220ac3fc926f16de28ea15ad4030de620ac2b5857103b220d43dd88330e6a20c439987f110161fe40d7944707ae04fc1d783ad056a35fc41a87bb10621fc400883db17550ad6921926f233a106c0fb8b6f05820b641419171289612ec15a42c196fe2ec20b7d4030de620ac41a87bb10661cd441887330ff20b0453b951f02dd0b060d782c117760f6c6f342c1a48649bc0fb82c1026e05045d685cb1b71074e0e98ae115c61d6c57341d3a8061bcc41881d3040b08141adc7330fe21974008942d15250816379882920be) (ReplayFast.packedGroup 6 0x1ccc415878923a60f6ca1682db20a602ec331866107121cc20edc1db051e0ab215ac3ad26d10ab64778571086d0a3e007850d0059076e00786db006e1bd441a87bb10521e8c415879905fe552c86281f701de474428f91cd0a4610c4118931b090a0a3c2b8856b02e60f6c0ed8b9a851f547caa581f705fe1b6c37a88290f4620c43998b110ad2137c82981db152908c628f86cb2a2501464639512801f0d6c016803704620a3c156859d0db61bd4415880b024e48948ce800f0832147429191ed0a26014415a8347075b15c433b43478db61bd441a87bb10621ccc544887907b650b416d83ad20a50ab609382ac851f08c436d80370dea20ac3cc828f068e03bc862875e868f47441a3951f1df90d6e9c786db0dea20ac3cc90c501de14e21a3ce8916810a3e11886db006e1bd441587990b924ec41ad841923da0a3a15ad5e115710a3e98d951f018901461d18051122d04461d78111068d08c636d86f510561e6401682b5094608c436d86f510561fe40939225001e106429191ed07fe2fc42a2828e89471b6c37a882b0f32128c118c53901de08c229cd1d11ced128e36d86f510561fe49d889110832148c8f683ff17e2526439b435ba18a21648da42b58db61bd4415952b272a4e442e4835a855b0ab40079390855b4a342b88d6f0a82355201bc50f006d05c632f8e96806f069c0168037094614e40b885550baa14e436d81270dea20ac4d482b50a8a1b1c2898ff127be0b1c127825304963eec7e28e811f220ab4141877a8aab00b401b853909463e140b8c6db0dea20ac41889a90fe205c40d382ff0a8a15542b882b51966141c848455595ce004457145398856473428e80fd2451128e251850fa18e00b2286c6532746504ca7e91d8894700dc36d86f510560ad436585130a2a478ca8942b58f32147c15a80ef0ae2431455342b58a3e03bc8628bdc806f00dc01681050a46022436d82b48847172447b85ea87ff471c0a68986806f1b6c01b80ef23a2148c15ac419244a34da01bc6db0dea20ac3cc8037218a489455384190ad647b45f042238756236a028c31704e60e6c5ea9588806b1444a6a8770805b00b401a8051140215246314051806a0edc0168549006a1b6c66186f5106a1eec58d81af24ca36fa01ac035005a014411189f70a8a27cc21591ed13f215a44fa4051844600d44fb86d913fa27d4912856908320142111c02d006a15244e34035805a00d415a849d0856088a182d58f0a8a28bc2b48a40856b00d436d9295244a1064111d1ed060900d601685490aa200d409bcaed15dd00d601680350a9204dc11186db0dea20d43dd842b0a3a47b4365873d045a06ac0d7857107b6356a116cba90ad62a4a111c137005a15442a48c9b085647b465e856b15b504de01685490d8600b436d86f5105615241164037a18a2f9201ac035044600dc36d802d0de204dc21e82b5148a15144cb42b58de2489420c856b23da25f42a28a40826f00dc09b8571084628d209bc037006a0ea436d8137137500de01a8223006e00b42a882b507fe15c401685491aaa108e01a83a90db604da1ffc6db005a152401a83a9162e04de2e4922520d20c2c20c81f7044204dc19842b5a766076209bc05b056900de78c802c806b00b409b84a2801f1b6c37a882b0f324314aa5803510521e8c17f91a3101617248ce922503fa00dc41180f50ae215ac1ff872b001e143c3e185450845128e07986db0dea20ac3fc82ff21ba03bc291841924de4a548e6849d887a15c422cca2f0a8a287221ec9b70a8a26ca09bc02d0aa2152436d86f10dea20ac3cc813710c226649238aee846343149c741378db61bd44158799026e489420c852323da03bc8628230806f00d437a882b101617248ce922503fa208c06b83ff0ea600da0edc6250d9e076c139822b26223ff2210c1b116f9107e0d78602875b0f4c05d86630cc20e261d7876a86b71e6417f9448840b081455f434b8cbe487497293ef13061a72183c56d1b290b06272956e83a7116472c40ad8c3a0e72034cf410246051c90d81911dea3a0409a8f7c80c700148614051a3da27e2016c0ad00c601440568453124a500c37988350f7620ac3b287f900d20b044858909190a28046318c7d159e06bca2383d7075632440168ab71d9a0c1c2b881d323fd0c1e18591f7044209cca9182b48583014493d8051124a500c379882b0ff249bc09ec41923da03c69ad92a081b71974933849d0d3901a6028892528061bcc41587f9186630c49378419157e47b42b58c2c80a302b40288063924a10ac4a7919704b23fc2028c0ad124a500c028813d01b6069ca1186f310561fe49378419248600e4405919d10621fc4034806308a620cc39a85232a0647b407782c101e215ac50642c1a8b226c20d3cadb0ae232aa06dc925015a014409e94030582036ca8183070ae2069c51a4307a8b226ea06dd4030de620ac3fc926f0832490c01c880b233a20c43f8806900c6114c41987350a4647b407780db060b0c142b8856b14610c164dc856913690b0636186f3045a20aa118caad0ad6303a116c7f924de10648f681b7835606b62b8856b1aa106aea988b12827b04f40d581a714d906ae09e8051034e26fc10384190a4647b4077841e834f540ca2c413d9636292466181af069636fa09bcc11162e491c52240f3935a15c44f240f1821e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fe4458ca7188e0ec46a7481d89be3bb2166c855059a0174185908f29ce510410e80ff0146029c47e8599265d19de0078d768b47029c92042cd90aa0b321fbd625298230c49d48c36859b0b3432691e1211e086c10583330bc60084312821d00ba0c2c36886ef084a19fc9cd840d26aa50f447e42cda11e082c10d83330bc60084312821d00ba0c2ca7386d1059a1cbc04b8fd7051a23f2166c021024218940e682cd091e51b41468fd70b3253c426880a7079a0bec71883f70dd237f441f94c12c4a27c21fbc1cd0142530465742cd804204840e6859111fa029440e9601121638c437483f7089e0b3433b85a29217008409080a11c62168c42c49098146025c17d48fd82ce0b2247bd4e521fa0e5a477cdf50cbe37b2474cd970ae22d6246ecb0f0ad635aa1b9c3f104920d52095c9c30ae228f202ec373025601721d2d5f722ce0a320c9cffb07dd04ae7cd820b06e6064c1d2812b01fe56f481b47258e4a2a0a452cd890ae22d2a447d36d23fe29d22bbcda12afa56b42bb8dc490ff15242a78d5290f735cc59a8d77243a4e4a42ac215211d20fe33b8bee907b131c27f482f8aae39d2005c00b2a110dd61ba8e2a9027193435b47b3a50a568a231c4630f6611942308e7a8f67399c23390168f53553441e47559e764864713472b89f61caa3a9ce991c123aaa395ca2b1a3a311c27095c888c7406481d84631d0113866a58d0f09c234c20c9c3730325153680594b30ea90f9e5148a1d09c2288a1bbceb7020e23f21bad2191e790d4e36785131d2a0cda0c9c3a506ea064c39782f5018e1cac1bb830f81423fc20c9c3a50326181c84783a50a9a082c1f3830f04ca0874a9d908503260dd4199840506a62124325c7531fe10d4e2f18021074a0c2442a88e706a60fbc1f889e90e42425cad143e7aa76101c199430f85ea0ba4124820b043a0e942a6953b210a064c1ba864b061e0ccc010840507ce0c2c31ac6ef11cd0f9e1ba8623100a1a2c3fe8859286e38c431a83e68c970dd41248621a69a0efc30ec0e506a9168e2c8833907ee40e21a1c52b1d250ce64528a6509be28ca186d0890c950b364e58a1d1d8626ca0c9c3a5127a064c166909f0672470c1a1830d105e19621a1c621059b064c2d1834305ee04ac13291b7037e0bdc731820b059a0c2c43d8f972b3d0d0e2d181930e4224f41d2861d24a645641a192028c3b064c390851d0d8e0efc72a45a38a9a064c2d185f92385168e49e948303251536095851c868709fc04c80a3014e223a0c9d08f06ea15348db8e6305ee1ea484b8193102604ac358851f0d2e0ca41a1454d86ea15342d180a109f61ecc740861d291e20fa2a6c05b247e35da050c54d01411876050868d208a16ce2d9861c8f6747b443f854d0f6521fe05086710b224102199c87f0665229626e84e51475153650f854c90f3089c75884e528a921660ec8a2a894f3cf479884a71d39201627f9343100a1324311464ba45e192a424c1d913bd14de9648644869b14dc1a643f982b219121bbc3a506ee1c6c1fc483da1260ce2417c2f704cd04be7be8e81025e3d023f6c5b9105d1f0e01184488f674064740950908c6549481d47a98132028c0e5477b861624da3afcdf90d1a411214ac295283919c668a8d212bfe34ca2d9c9610ce1002e2d9800a8eb7131c2df4753a2f239623a3c24b27bd1cde7f58e5908c63f62397d22b00ea041c19c472b8e423272392ca4d150e2a1432f8eec8a9b1c942a6853f14991c9653385471b5519de33b8e5308b6394233bc45f257919d68228fc50d3640ea339c4fb0ff919867f48e58844f089c330457b8af63f82199ce95066519c669f8d4c8ccf13746c946638cba1c92330cda91bc215fc6e342279b3e374c6e342138856089ca0d832f04251886a50909e8c3b21246a445a386ee4212287c4f30e3a471cb0b91a8875b12141d685a30b12172c28793710ad62c422e5cd510ad62c022d1c5690ae22cbc5899371164d16268c48b088a1b047c4d4850d0ae22b6c9b88ae28ae70d1c1a485558ade15ac6b042c1858200446a9450f9ada340c9b88d648a1b32ec6558c9926e232ca283c71d09e64cdcb0a961721c5128e4ee8549176510de6da854914e50ffe6aa854914690ebe1d7857129550ebe548856b17350eb636c8edb0ad654c21c4c511056f00d42038564840b48442ef88d0805b1b649d0400f801e00b4a87413da3da03bc20c91d721b900b609e800f005a03c48e8810301fa47b42148025085637249898c692ace081437a88310e660adc9e581710cbe50b45b442b7805a143409ec13d001e49ea147c65f12fd04f60078c69027a4892118c1f70d71003e118800f005a0224a96421384261f02118c6db0dea20ac3cc800f156e431407791d12a5908b62b48b2883b703bc8994117890a15140db4037a33a52348b882b7283d003e287803703b6003c08b822d0ae22ab42a28aa8845b2ff42a28bec822f10ac05dd1ed056900de0168037001e076c147859d0db61bd44158799218a03bcaa581f705fe20d43dd812723a2147c11891cd0a0e045c98d84850712151411683db02e602ea1c4d1cd23a212142a28f8524590a3e36d86f510561e6486280ef23a20d1c8e6828e868f15c42b4856d16450a3e147854b055b15146a9428f9a02150468240bb8db61bd441487a305fe468c41a87bb1062) (ReplayFast.packedGroup 6 0x6641cd4271825a01ac197832704e2254a153c4271d2909c62ee89c6846752448c3412d80d60dec096837900ba08cc007868d1bf20e8418582711d0e00ec12d825904a63b5c7e38f0f1f263ec447b803d03ae02047a28075223e5244774427180ba04b4035837b04660de400782a71bf21a34138901b0eba119c22f903f0b2a40c2138c4650eb908ce035823304e209647874325889645043214271846609c4787806b064a082c096837b061b4ab431a4271825a01ac1bc837b00ba09c409684632a4a002a119c06b06f604b41bc805d065e0c9c1968233007a044c03a809b04e20c3428d926908030564a43430d889e0d12119c06b065a0c9c1bd812d06f20174119827120a20c343fe898307290c36828931d061908ce035832f04c208cc0219550846701ac1bd812d065e0984196832706f201748b582710466012c219840504de1ff2138c85903b220fc6a58ca71a9e350457e81af104d08ce0058463098a1ce2096c06b025a0964787805d00d60dec1bc8673025a096c12c8253046600ec01e9093064e0cb408980750132026ca48920d04e23cdc15443a998b232e41d88d9684e3188c1ca87c304fd08ce395803d21260c9c1968075012e524487785dd0c5618147ad82c92b123a542a9848f127a20ec311865b0752277c1388233124204aa138d00b124209c21d4c88b08021274119cfad1e823df47e283d104650cde3f38a3c84e329345418a87147a2a1440e426f81a2461ca1482fa825b0cdc10a8f0f0c3e146c083806b064e0cdc10a83a924d204b472f82710832135c02e837b06f2251415388f70eda11b4369805713064d0c1cb839511fa09bc99794890aea1f1434887250e9a24442a3896f1e2e331a392c72512de3ca219bc12d04e20cdc28f861f025a09c4236806b00ba0cbc4d882c700d60cb419389f70729187e0968271066e147230bcce919020ec46fa43378d8e1b2c289915d27fa132430f412d80ba01ac1bd8379128a09c41538337042a0ea423189ed02590cde1388673128a01ac1bc837b00ba0a9c4df8617066e01aa3a9c0a710924df230bc06b065e0c9c08380ff0a361ff41a6c40500ba261c30b85df089207d413c924104c10a9e42c8d4b15fa329c6a78c471a8e197c4f0427180d6275c4f88e5f069a08541d48651054e0aa4138824f01a220121a6c06b0ebe01ac1bc830b069a0e8402e837b128a277c4eb89f11cbe0cbc07f89f7072e0e5413d9343025623f4490932f0aea1f143488753133127de02e898293e3275c339894500d60dec4ef833713db041c41d87fc93af1774035830b0a4605b449e89c784723d6a4dfc94500d60dec23189de93672a1c50292a914310cde28f872b0ffa1b1c367824b0822575419b4945928a1d7c03549b1936609824a2c94500d60174445800f020e20ec3fe8e5f065e45ac4d8824f13674d3c31149b180d60cbc02e800f128a222c19381070a3620ec3fe8e5f06f203fc09080570bba1b44339832d0c56181413082390c362214321898326861c1c47e94f30aa61f14200849d0e9b3b547be8fc520523e44822818107a20ac425f874c8803402c2a28400928b01ac193805d1116118c005851d098a1b1c20846298d961b1c4a2862909a2267c26285c091df23bc6f849ad96a215c46c7485590aa2a0a4c9cdc513262a1a4d3d50b11f925be42a896f1b8a264e0878c9692df42ac32f8cf716a2264c64747538ea638f4144896e93332a845b98b831792264e0d78eea893b154424e4983a922212427f475f82da3c3a3aec00f0ebd1cae28f86c70eb919ce02e806b06f219cc12c83a106163c3c01e8075012e0b2406f809702ce3f5c997467380d60dec1bc898322b24ab44c38405069a19cc39549879d2a496a395c0a103b21caa4c1c4fb23da118c24242cd995e0b349c9450f8a1e0a8a4bfc04100e925f638494be92ef01c48388961ac2e07242e14953820e0baa4a7c2bf05f524f608388a0925357542274927a9a23902035c3a100d51c963928a7e924b44e497f492396aa15c46c9490b9fe23db40988f2091cf029c78a935c9093029c98f47a98b8e182c8fd85ec823b3ffc08e90068e5f087491844e18132026c34a42c5858a0bea200cfff0802400a22bc45708b6119c73944579cfa117c81243f7a3f6407a1a2cea1068a405c22d9012868b118422b90228543554c1504331801e37e46ff8cf126163222064d04b09c101ae860806b01920ca6105821b05d718941a242cd87624c52073c00f27690326035833128be5282035c2cd05d61ea439780cb00ba524403580970192423c105821d049a0ccc31280210a3e1474194841911ce1b4c10a81f70b861c740cb80e710920fdc4908923121524862a385511aba15c458f411d88aa3fe2073c0e70239242ea9e8a0490ab324c0878dc08fcf364c6ae8c59174a365c65c82db0fcd1eb66af8c4b076232aa175c2cd213a423c105830b23ee0b3402e87ad0e3a47aca2082eb10a91eb6a7380ff211e082c18582cd0436189428e88e71d2a101410e81f700ba242c42c8921133e1eb43fe4923893a4ea4b1289fc92431b4c20c8921268623f4997858d268a13fca48812b093a4ea4a608a1092431ff442c491194fe2a0c5388a05284e2a1a485d08f0436082c31294e71d2a0874185805d0a3a101447b8e31133e1eb43fe888b13bd215613292571bf9)) (q (ReplayFast.packedGroup 6 0x3b60d78a9681cf26bc2b889f4811703b410a8f0f074203ec32a82f10552010c24e80e70226022c0b6d2871561044e076805d093a003c08940ed81ce0174076816d06160e84a6280a50ea6133c26a801f046505b6076865b074203ec02e864d239205b41669063272505b607d864d07424724089c06b06f635da076c0fb01da515c035837906f6017408981f50ced044e035816d01da3c3c073805d00d60dec200846481db039c18583a101f601ac02e811301da08743298ea727460ca2076c06b01f6044c073830b06f603b410982e7065e082c10d830d0f810b9e07d871d01ce0c2c1d0806b06f20174194832d2392098435482e6842701ac02e80ed01f60e8418582130416095419b87531bc61ac2109c06b06f6017407680fb0226039c18583a106f20ca41968023003e0054109915923d9084e00788fd014a1264109432da0a211c2194cdfd0ea609c484040ed80d603ec08983a12b0203b2089c2592476044c78740ed81f6193402e806b06f20e8418583a906520cbc105821b04aa1ac407687c120ea102a076c21b01da21b40ac8e3e865303ec32680e707423c3c934810707f20564828827d0c86098474a840d09160be427e87fd17dd0b9e2e1961726ca0b2482c83270a3a456413f4279889648248d7412da14a09c4ac4411d87360664ac440e781f60c2c1d080e7023a085417886551e1e0aa4021812d12c618542c08260825b515c881411d81ce03ec096830b074201ac1bc837b00ba0cb408e86870d0a0c9c8cf86770e3a47248e393370d4a1ec48f6897704c1047602e80e701f601ac1bc9457023a07d6279871d12c1047602e806b06f604b433b40e781f60c2c035837903ea039c10a82f10caa569c787803b008609844b1861481cf01741d0830b01f607d4343832704d21a1432d812d001e01ac1bc83a906f60cb48cf827f0c7a3c3ca0c801500464f749ef86d301ce1c748e484931072456435186a504c2424c03a85c1292215d408e82790e222104405944b135909e64c98e911b2d047669d86170239039e02e830b025a0e8407d81f50d0e0c9c13f802300d6467c00a941906f6039c21991ec83eb03ec1d081f5042a0bc432a8f0f0552561c35841f5825a03ec18583a100d60de402e832d0c4607d438e91c90ca618a428e8f2f107509c6051827f033107d602e830b025a0e84196806b02da01ac1bc837b03ea03ec311805d025a003c18583a11e1e49a40838213235e47b471284d10fae3c9a109c0a1039a0ea447e85910aee025c7d5903320863dec7c78f3f00ea0aec03e84bb100e39fa0fac623266604b607d806b1f66109433f827b025a07d418583a104aa092c358862309ee111c8378e25267621b20fac0fb0cfe04b40358fb304fa3c3c1538e95088e188c129847a825b01ac07d867f084a53bc7d9827d04963c3c1d09269020e0d4c442851c81f703ec109827881f701ac1bd805d03ea003c07d8cfb1c0e324c1bc8a831bf2141207dc0fb03ea0174007806b06f623a207dc3a1025a087407d842b24d20dda109c12d042601aa07dc271025a08741d0805d03ea003c035837906f609e46fc834d085249a44c382e706620ca41d880fb15a50cc60078331254a0cd2173c27305cd0cd653c8c89066a2d2a1a6c5d902590ca636e92db1dda2114399942d172a137c5d24279825a0874787830b074207d4035837900ba506c7c2804b065a10a493482790a365014311809b00ea0d32138c05d03ea01ac1bd85e083eb0174096872f043a3c3c1d085d7061611fc02580ff27ed04b602e806b06f60de409681f5065209c41738273042a254c78742e7842a3c3c185805d06ae02641739103053d09c60078df904e22a0c67d8c931c0e1416a3c81af16a909c6138800f0a0a38146ff8bc919fe02dc40c96111b2d14160078df90bc2184c28280fb8c3e281407d8b728c3f0ec41a08827108a06bc399942d13b5184e53c8c8913c22d2a282cb5115a62a84a188505016d03ee0d780fa8bc3003c574857119711276185805d042a09dc2c582e706ad0ca602e806b03ea04b41bd840108ca0ca4787440180ba01ac1bc83a106160ea42008f0f23aa03b4213886c880314447c4830b00d60dec07f840088ff3d6c13e8471846a0c9a232c30b074203fc08388fd02b2066413e8625290d0ea6a7282c9033a0e5a0fac1f5042a0c2c1d48f0f12a604b21d4c5e1279107d60fa821b04160bac0964337a33e0c9a138c00f11de185c6f88bbf190237d467492a7261507d602e827107420c2c196806b1e1e003c1bd812d01fe07d430b82790c460eac1ca8269001e0ea419b846f23da15a46384337801e0984137890908fa23f499991af0aea15c45a88ad316aa2d642e490f083eb017413883a106160cb478780ff03ea188c13cc8e72a164becadd8233a35e23f20fac12d04e20cdc035837900ba0e84185832d1e1e03fc08384650d8e177c47b800f06f6111c9998e9503ea09e4870826105a608cc484907f11fa46bc2ba89b308e204e40988e2288e338cc0998efa866f01ac1bc805d07420c2c1968f0f01fe041c23286c706f60cdca85861328ce402a19bc47f11ee0cb40078623086a4ccc19b849d04c211c4237867510aa267224ec26f04664014764849f200111962ef8fa3134e4952196c23d058e0c9a138c2711e1e082c10d8d12864f0e541e68199872a) (ReplayFast.packedGroup 6 0x16c00c833906523a9c06d83e7822e0e9628891d123da3cbc1c48165073e214c084422d8ae208b2141c2830a962fba141d5db1ac108e6600854b17d9054e2e58545090904062b8856915e21514589401980322cd400c8ea706520f3c02d810102a6433453186f282a720c439982391616550c58893fb0cbe054a11cc82920be20ac40587990de24e442aa9393262a21ec6b9856f26ae3f741418b9c82030ca406dc3cf2c1900b606d926a80330ca402d8019005a302462b8b0d14ae28ec1cf8852805b006464a86f306523a9c98d8511067200b496791c50e16482c429857115a22c74a2c89c0805b325441887f10ae22c745ab8afb16924dc45a7401986723a9c194805b005a4b3c385932118d220ac414905f020214448e2885310161e64a0d843108524b3c3858ea700b6006411c83e7074a2c421f3d1f31fba0eac1348898874b4c4c6069247147d08e655b8b0b18aa491c51c4019a83610c421484191d4e016c00c85711c3e34945fa8ac1155248742008fdc8033006426f865b000e10d4311823906a7059401241018e164c84414905f074a04042e583531622525c58143538ad6214c1a943a5a64220c43998569090a15c45948171165d00b619c832900b63a9c1d2948510621ccc01683e70832475407783ed0b66129434e43eda806016c00c83ed0ae2198a1f6cab71de61052016d4851052417c41887331056202c3cc83ed005a16cc61d8bed0d3e4d5c70f8d2505063f721f6c3ed161500b6a42882920be20c4399882b10161e640168d8b18a62e84602921d19aa3f72016c65d27fe00b434f8bfd1732312c200c283222d0fb655b8d8518aa364492392f7147215d49ac43e7a90a20c439987d31056202ca0183a98ae20ea45fa83c981b62bda1d4c01909be198c2348b4708722c6a1d2d403070312141c081010b12502c2e543818ae215a400c8b270cba2ca21bdd33d17dd0de626a90b686ef19945844363899213548e54357ac122fda1a9cc4d17fe295c518433384ee0e0213ac2752c0a45943448490808f292c023916a86533a9c0074305837a070c34142eb860a2214498838d0ac90b9e686854b1ae9075e07890c5056904561ed94a920a5020614481150f262d72015c1d7010200aa14bc0fb173908ae5b18a9f16e2491c4ec421d974e32ec6c580b71b21006e326867f0035086e04b94388417194c1514129a94600142e1411d97aa059a083c05d0b7503fe27685c281f715bc2b68a90811727542a48baa80b7016c1d0830b01160d8c376823f26ce435406e90c729bd01ae13b811c80bb529cae2405b81f603fc035805b025201749b08d7680bb017407d908f07420c2c8fb806b043a082ca7386590e1a1c8c3758106825303fc07d908f061647dc1a983a1214e0594035914f052e0f24194821d0436082c498805b05d604a438e90bb265e531442741298d1a19649878df91fed03fe07d908f0436082c1a9893129ce0e8407f833304565604094422b86a603ec847821b041624c41d08333091e15948a794e701fe0c2c03582e7066208ac07d908f0416086ca73835700b608740fb8923168623a41f688a486a703ec1d0908f06a6539c105821b061647dc096835781fe18940ac938901150d4e02d8d7700b603ec035830b211e082c8fb94e7074204b48a7821d03ee56041a983ab263639dc4748edd11490d4e02d830b211e539c1d08e5706620394ac2824d1c62296a0dcc70912fa06e21a6c4390f510ce62159196866b1394404432d91ba15c4af542cd808a05ac396808f0122098404c8015048d0a9e0878e9c846715f4ac385c28087292c021916a80b7016c75d808a81670ce41f3405b80b60874166405b81f602cc119805b00d609c6376823f191508ce07d808b016638b419683090742423c105827129ce429c06f821b004a07dc8a78625025a0a5c153823311e60c32119c6f3105620a4405905f066a08cc6c143358de620ac3fc85f326da47fc3e342a78792082ca2982a709ee3ddc2448445235e11e43e69382865b431c166821b041602cc32680fb0c4a0e84a7391c9065a287c7f843318c3a0e5a196c20b054e1472094c64d02520a34247946d0d021662194c3cb1d8d0c16012848f11fd04a60ac8e3f004902ce07d808b061202cc09442f1890a15441824129859a086c10581f71c5a04a486386250a3e0bc420c82a7244e0c363789303132d0bc6166821b04162282173c39307490b3607d908e820f03fc0838025081224f210acedd0fd20fb20dcc0a9037a38e2094c08b061203ec09480b38dda08fc02d85dd0da254e408280b28253022c07d805d0742423ca7381f702524dec1348e2d0de620ac3c4931b2ba641341d7412981f6539c84780ff03ee453c045830900ba04a414b83ab03721b5c36a8cf3169a511c53d41b987421bcc41588311052202c399905f037208cc10a8cea852f0c241d0908f041609c4a1f823b29b108ce88790e9240e0a5a10acde91be62f0405b8dee83731bcc41a87bb10561fe49b6888f23fe37dc5e18b4717e633b2094c0fb29ce423c1058e950436189407f81f701160564094828d091e1b4c2ba86f31052417c0dc8d83221e4bdc9fa41b98de620a43f2882b0ff215d43e585f323fe1af420c8417086a14d46ab40ed837203b2094c3090251084e36a941083eb1354ad141138cca50b207dc3630115))) (q (q (ReplayFast.packedGroup 6 0x1bcc4158799023a196c17b871f00b6001c21e84f3201a463c409806302460aac2228380855713cca0186f310561fe422282ab08320a9c5d3937f094d0a9eacb83a513de2f641538c14888b3c348b7443da0ae500c379882b0f32047432d82f700b6001c222838108ae45bc2ba843c888b500c379882b0ff2016c222845988b2565c21a4459981a3094af68bfa888b016c08e844508af196c8b7857528061bc48d786ef0c76133c7d182fd043a437c07784950c9a53b2222c11d0cb645bc2ba82f7087b0adc8d787df05090da61d5836927f2391a20bd4030de620ac02d8444823b04740038417087910d65e28435172d111ea0186f310561e642188380888b565c9c8443d80b60f2207dc6f301f620acaa189d316be21cc5b5411d882e04741d5805b073e181c94c8e47272510d6af68ba688630ebc73b93cd0569105e17b811d0d6213e427883c088030e7c4a0411d88020bdc08e871f037e4a6a1d2d59704d5047608e82f7074a02542b943a5874a100608e805b000e0f269c983ada72a0ebc1d4d3cd27210e9608e82f7074a0ea483986b0875304741d282b7022e472a1c0ca73168a308c9238c82855749bc3a88dfa822f048c0e382f726f20f3c27880a905560e0408b94ce87030dec76a8f9107023d021d2c2f7023a1c7c1fa870b0d6613c42cd871f0b7d075e07781d687033f14958880e86bb063c3b8411d800e011c288811d0ee64e541039054823b016c1cf95811c1d011e1cf910c808709dc52580470086004c00b91d506ba1b3408e91be86bb3ed4b07849085cf38942cc42d78ada255a160d537174d0ade00294a308790a863328e9684eb15c455e426b957a01fc606421d951215c45ae41e1a3da141a00cc5d525be10a40b882751b35001e00c80071e1611120eac51123da422c6cd41718a2223420a9c58d091a46ba029c43921ae14ec285805282031d6c2e1405197fa15c4556402d8da244ec28f40079d4e0144003802d020210ac08ad1ed0ae5040671686f510621ccc3f8822d02e20b9c1608bee805b04040288e2d0dea20c441a87330f7604547538051000e040471686f510621ccc3f88171005a054c286851123da3cbc2148389004a07540f0826b043a195c150426b8dea20a482f88310e6620ac40591f327de197c7ee943307560ecc1da942d235a1a7413582df11b612cc3c288bd0e9d078651085451ab505c671686f510621ccc3f8882b101607842b88171295a387c5908011169905c615b8171079107865fa85710a8a2c6a016cd590a8a342a003c1010de2014475386f910621ccc0f08007085600b46b98b35195e4e4c43d93fb0cbe0b6c34e85a12a362e72016c1e11d4e014437c882b101620c43998d73005a2cd2160c2c120a9078608080510df220d43dd88310e66001c08ac42b0a3a47b4365954f0c021c1c1d7931b022a574a003c0510df220c43f88ea7000e07846ca8d911abe362c0088d1083c3001c00c8e2d02023a9c02886f91056202c414905f10621ccc3f8833b0702078428682d7104a3c6c9a942d79052417c415880b1b0e3f74972921d04d20eac16d83111ffa2e820f0ccb512ae36146ac8bf51b1a4f8421c930525ee199416b84e709b6110cabb8e1b03c20d72003ce2d1d4e014437c882b101620c439983a527a215c40038b4d1e262d5a1d2ce2d1d4e014437c882b101620c439987f10fa615c415b83a9094a49c434e865f168d0ade5a78a21163a4dc45a442a18a220e8c2188429056e0a841c988da845b369c68c4051874a3914753822d00a2357c2a28d1080a3505c2b4857100a22cba116c3a51c8a08b4753941700a2054a116cea7224220c43f88e45045a01448f643a5874a38b437988310fe2391475394170802105c1d68d90882f3a9c71686f310621fc4722822d08033a9c028c431071201421d2cea71c8a544c1d285f502ca504c46343a59c5a1bcc41487e510621fc411683ad074a1212116c3ad04590e260b28388874b36146b394c31ab10dee1bd85490a8a28b21bdcf23149d0ce60239230828b0db47f84101867204041768417079e0e941bd8ea7082e0e940808019088a0da417b868d09f60efc901934d27e60b1c00f802322964c64226816723a2051459a8d7317de197c22b43a58202105c2238149880215c41f64101803210d420b8149143e016c20b81491d4e0fb41d2810088971c841cf83bf269a0fd40df9059081b147c797931682933a9c0a4801886d30da42a0854b1a3d0da62068d3282930da40a444458dda08fc8ca941a88674d6489280d11079105e21982ed1d4e0064222841706630c441cf83bf24060b1c19844459d4e10cc22382d30de2111443d4447a6b25484892444585ee10ca21ec7210b8510ce00c8433086b195c1d382a9077e0d9c1f7900f0afa3bba219c0191d4e105c0a4438187024c6a12ec39f1c390526188839f077e480c16383310292097220bc3670031105611b8f5a82930da41f78149263110362a28dac88170f943864401887a15442a48aee87db11642a8898c800f2d345ab8aff16422c4426f8439000d0f9e0df893e860f0c1c6f04329a72e4b12141cc0d122a2fea11cc1c70d05006619480190cae35142c082ed1f0a4884700401986523a7c00c83391d4e0ca402d83e707da08e4141851123a247b479780ef08520e240b2802527da1b4c962931487db) (ReplayFast.packedGroup 6 0xec432d941110c62d7208bc01b00b631a42b885690316181437a882b0ff21e640eb85eb0d7e4374077811723a22cba08bc0ef0dea20d43dd88290f46417c2b48571000a474498d80f12ba6225408b41d7883200ca0c5c005001e2a9c55c8aa50db62af41d894110086087208bd54b05fe5294a6d947d076249dc854866b031616b44aa401b80b60014007801b28061bd44158799022e54dc35c81d7040e314c95b858883af1e6420c85e921a6208c17f804316d1045e60282b51112081a00dc05b003615c4a0186f510561e640198419040e2d32019c52323da075a00dc005001e010c00d400d800a003c836800d0066016c047c2c1181900ce007864d0e3a016c00d8fb3084a19fc06d827b0d5a0be4476808f038d006e11e817e801b0034002800f20da016c13a9537022d0036002800f20da193438e805b038e00cc00d84250cfe53bc06d848d0d5a0034047c58f02c61dc2019c05b210e448441587f900664f340478d24806700cc55a40db8c9a4942058c3111f45022e02d9390800b00140039395011600149c9408b8502022c003825d05da02c42a7854b050a036c14b92591a36076214bc56f13690a1604580b10daa001414080db050902c612e82ed000a022c14b925901620ab46824297800a022c14b80b1800a0f3c058429790fe28ca058c57101610a1659a859f0ade0dda140c005272625e412ec25d0daa016c09e40db800a036a045c0052726097400283cf219a20ac41888290e66417c045960d166a076c14082ed050a15bc448888d0696162c9df428585da0a040028b35219a20a482f88310e660f3c4a4894b0696162c6b941db871e1fe4142856f067e076c54842858ff22e746b081db8642076c220408b84ba00141e7960d12f2433441587f9000a0a1498a808b052e15bc548944516110a5e5ce94451ae10a169b1829684d754dc548425d80b600149c8422b8b02393c23b4149a5ee14a422140c585ee13cc9bc933705463e7ca6e89e8800b00147478005018a001c002836702920adc3908f8b1d8a4a8c73b82891f820bd41748331269a39b40a9893882930014062800501d608ac0a4823d8daa04f6890882b0ff2071c09e91d084570d9c15b822b02fe1bb469a81c684572d944f78c1504d61524760417f838e47b4a3d8ab4829354dc5d381178ae22a8a062c3670e420efc8cc408fa24220ac3fc93cd0ae257b454d408b85ee4aca019c5712bda2aa2002c005006602161be81c5224a4d642639515124d011e02d82b48067001c01994cb00b64e3c73b832924f500ce0038033008e52d402d8c691c1e0212023d537075e144463486f510561e64023857111f22a2a023c9cd16d2491c548403380b600cca5a80468067016c01982b5246a0adc3908511043a1bd4415808b0a3a100485d95030aea163c153916f1286196c174823d2511022e02d82b50a22001c79240338066534c02d8007296a383ca0182b5010b1bd441588290ff239dc078952d05fe108a023ce0f056900ce0198085008e07149ac8073124d011e0238005000e016c06286f10e420e7c08b4085808e00cc002814908660972023cff1006700cc32d837d000a001c02d84e1011e011c1b1869520fa0b2c04285750555021620080c4808f001401984e1011e500c32d837d000e016c39086f10de620ac41887990e660d8c34a907d01460b2c757822b0d3a135c2dd85c307ca045c2cd403386fa0014003805b0e421bc4a01803305a60f8c1f481170b86135c1af931a8067011c1be8005000e016c39083cf0de20b34019808507ca045c1684085859a001c02d87210b860b44a01805b0de247b48e886ef083211cc3ab8261297241442e2828502fe022a019ced5208a3f147c880af0566203c144803305c21e443a1808485a3001c062ce77038e128ca9b80c4838f448441583af2b2e0ad208bc70d0cb24744377875701be18dca5c40fb8d8e3c92023c37d000e016c0a48d1728061bcc415843101f6111a002c2f7008e00141d382f32a5213e4278868701520f0c08b4005a0ae011c00286850d0e19fc17b83a9070213cc7cf8117238e071c1684381800e196c02d8149056e31a4379882b0f320e7c08b83ab20c60e941c041178e420f9c1fa400585ee1ac427c84f107820bdc75c94650d62001439083a907ea06fc2da8116808f56ac02343a992f2415c02383a90cfe016c70743a980b6473c3268e0e869317947ad433f868e0d22004c33f00110e3e2b395da86d34b0c74641878d9e19f2049c187012504761c783f280c715d42d2400985720022023c05b000e047403183a90792196c1d6868f06d2011a1d6c05b27260eb421ad16f082f15d4200cbf923a10ea617b84010752018c08e865b05ee1c7c003814909e6204c16683632396450c2ba828522de2e9c5e08bc7176a141c20c84828753018c08e82f708021c7c094865b05ee052427991c7231e472c0e3857512760aae8b78285094503ee3fc845880c7018c08e800701f61a3c155939528061bcc41587f9082e10d2155c65b20c60eac02340fb80c6001c9ca80632726018ca01805b079e0ea407d4063a8061bcc4158799023a196c17b871f00b6001c03182ab09e61a3c1668813088e11141d2c3a513ba2dd4551924716c90e964059597050a303460e8ab704d241aa155c05b1cee500c379882b0ff210c422c4063a806)) (q (ReplayFast.packedGroup 6 0xbd682c8f248027007c009822885e7434405083671fe10bae8d7857285d33de47c0869b1ec5089e11384df10f105a60b48f4902d23a8c77142e18a3a10a448b42d995e60cd459b42d18d964b7c31242cd8dba5682162d1d90c4a52da160c575295d0ade82c957485671bacae042ada9da193c19842ab8bae14da153c5f10c5d03a637685d527d608fc9db84d301d20ba4349919522ed03a611f85d50dda4fac07493b709a6458c8f1840522ee17ec78a89e8805b14448f68f2f085221c401642a3835e2c5214bc31106b20e5a147c229205e4e2a035c5e3077201aa0edc6ed03b50906279871d0482471a146c6cf062a3cbc084851e850f384c3ec4285a4fe125a140d57b06b909d60a091ae84d707fc1a6425d8d961b3ca9c424192024cda11ed2e70ea101b611f86ed002601b421694df04c61b3c9c5423987661de2118c76f2859087618891a0840b2e5c0ff8bfa840343d43a841fb89c20b12064c0c91bbe199c6a541f99aba10e46c441f5809208a20f1c56f0ace150458941dba6ce0374a6f41d78daa4d020e3d599103506e605180a50d2d052640188410291062e00f8313046e537a0c0c0cd127105fe86d8fd082bf08a40f39152828307d4321413f895e523209eceb50c123b4205dc277064d00ce02d8032811f06fc11c4033809e00ca040c0810be500ce0198bcf0db600340fb92270103106405d40678a42014e0249157021101468ac902e806715c4019804f84620032019cabd001a07dc890882b0ff217cc20c879900650036003800d272a016c00680071b06003400380371cee014c6aa80051962253436a9121105620a4405905f00a235f409f85750b061614afd91af009e35fa028c053000e003401b8c0322420c4441487e50daa39dc6aa851100a2147c8a28f2f01de24bc10290dd082a443c3608d39051a341c2ba854521ad0146003800d000a00dc6588c0300a6448441588350f762c1c0288b9f0f321d9436a8e771aaa14444a8894d146a0ffc0d780f72a224c9489383db0d7e1b0404082d31afe05e4326815f05461594247813c80a700340038005006e32c46018c5100a6355201bc05b001a001c9ca800d000e00dc04780671cee15c444e8b17167e2d1436c9121105620a4405905f027e15d42c285832bf646bc5a0804f890250cc32f8fdd05be0b6c31681e3009d04fe1888e770a224e0438a910f0756422c99a80351e72263a033c00d000e360c01b8007001a4e3c0478571162e1b6437a88350f7620c4399882b0f12227444f862b00a22a640338b4105b6414ca1683db0e6212a427184d90cda060414991a70e9e07e48ba4067801a001c2b88037000a4e3c0478b170db2227444f8e770c9a560403389bb0a9204fc0778e1321ba4c9435f86c10a1e04f6003800d06762bd409e86d90dea20a43f288310fe210e496a90d70c1e130433d85850e1e1d04891873122220a1a09fc007001a14e209ed10f0bba53fa047c571011d02d618b8348811f001c006803715662b2c58b80539b06001c0068e7705fe0ec48e880ef1de64314029879680cf0c440a98511228a47b479782eb22b20d2412081b880a7417c3d18a5880a30c4408b4037800a001ca11800d80b600dc006805127261b546b992250832014c8f6855480a747b419f4051806e0034029953700860142029c00d2721014659c818a801b00dc006800500a2023c6069537062232ec5888ba70ad635b409f8d5f147e1b6482e854900a620ac419883506061fe43b287350f76019a047c051006e010c0474053a1ba15ac07791d11ad9014601b800d000a1b54890882b1052202c82f80510622014c2b5813d02fe08f41d193b3016a04fca96931b240e47cc1b693d71ac904fe188851123a245148f68f2f01de1064102820725c6361205ad3b30d72080c890882b0f3203d42b588350f7620cc39a88310e66202c3b287f91c1e54b498d81db1462197c033948d0d3a154425740678d7207f41019537035e03dca23813f07ae05041d580b5251e057c0bc807710021d1439f87290836019a0bfc6d5056a10bc55b413d8daa574c2178cb480a74484414905f1056202c3fc86d515b22c2c555888d0316490ca9b93b303fa2c34a27943323e6562c16f8b01031a160c0274051801a1b5401b800503ae010c10e813d038e14441888b5d00a24514797820502fd014646f9121106a1eec41487e50daa27940d7912307b60f5c1d98c0905a60b6438e864d0546036c5f683ed156a01442e3937325aa19e40fd82010e1e014a10ecbdd2a6e2de20ebc043031709ac5554117a34243642c5403780b6003418885710ad2045ca9b8037040e062c0eb81dbaa5a3b6c91241d7840e075c91286d90daa2c820ebcb53168e4484376882b2b7e3e8a0c5c31100862a5454d86ed0bba3e8a01bc6b9040654dc2b485710ada106420e84a1094a17a40c5804303ae4e4c1a38d73112e1b5489091d5105603bc40590dd060600da0ebd3b323da54b4597828f1655062e8f68a94822f15c455e82b52242144441587f90ee6081c2f58ab50b8a1bb47d1401b9e7234d2006c01b000a003402d800f27224c5436d86f51056010c0ed401b800a003402d800f272215b42b8953700862a5a006c00d022e016c00d818b000a003c02182c08317001400780430479006e00281170036016c0078bdd179e302436d8c0d294a) (ReplayFast.packedGroup 6 0x1c7435794190002194c0b6805783720722000c40707fe1c7432986af0d6e13e43418001011e0fd2004ce5d08be3ffa000c3ff0ca61c7435786b709f21a0c0bd85d72ada3a9c10594e91312113c8f591bd000219240f9838707160e3409a86250da2107404986ff20a21c7437f810b0ca61abc32d820b0d32427429e814b0b7e09640d28185020e12140048ecb26de117c055813302fa3ffa004c05705e2393472e8e2b015e0ac43a582e50a8e14ac0048e4285cb1eb415880af1cd61e3c3ca807f05ca2b14a3c8b2085e30bc425e8e8485e339bc25c8e68820f0c1409b810705e2382c0998e9a860b3b4422f8e0c85e314a41a1409389f21a0c09a844f0e3a167437785bf228e0c1403a805705e206141a883ad1fde3f7c7e68fbf1fca3d4478e8533056202bc04942f185e20cb20c2d00b1eaa3f1481a8ed51f5a3d048149041015e12dc1948184883b175c38e91eb0ca60004324838b07fe082ca7481f30c4a1b4435786b709f21a0c1c68135070e196c2fd85750b6a0a640cf86ef058a497c20e854d06a23fc220ec32d22de0dea20dcafd0a8e2c7a20aca3d25f2270a09ac58f0ac500061ff86530e3a1abc35b84f90d06175cab685fb00023b7c09a8d2c87ff0ffc329871d000247241c3891d0d021a9c16185c2880f175c32994eb1d4d0ffe85b86810fae42dc353871d2c2d0fd61e1929a87e7007c69743ed9f863e9479a8f751ffe38d473843e983ce0f9e13f93f325150f8e0c683ba87bf4b6c2e6801087af1a2c43142258bae3ed410882252aae123c01243c980062ada1e3d243078b07dc00643c1963e10e457e43b98876174430540178046005c11443ad84963b021d4c3b127cd00a687b802880c7018c80485a8874b16d4a6443819e8616421bbc20d05890dd62a9907486bf0bfc93090c481c70424071851c86bb154c94243598dca0ec433293e681d30d9c074430f85b63c1a15fd1b3104906c60d895d084771ef484a4235857e0a92113c6df0cbe4f620f7c23b123104d62638efe82430cec087813481ff114c07f948f089a549401081210ea904d60938453026a03fca47844d2a4a00840908374826b049c79989a1028e486c7ba8ef1026a39c20e0c23503de0c9a0b5d59f0739009e00a94e0800b154c2c84003873e0efc02d8367000600740364003a02207041b38d1b00b6480c13d827d2a8a4d341df800313d20fbc0b58005044e42dc3218229205e1b141ac8027007e3a9442685531fce3fac7ec8463095d089e1b383ef031e196c06284e11276072c71686f51052417c1878feb272641648d79471044e19c20b5d0d11aed000e8688d7706ba0d9c1cf83111a364044901827b2a8a0d7c71292010c822304268816b000a092412b8f9d0cc239647fb8fe300063b121afc3671fe90d760e08367269a0efc2ba835d04920d547d0855f26010d7686880051aed0d6636586c50abe3a920e0c3672022480c9a683bf21a2247c1ac87210b2e07047fa800d19ba3fdc3878fd083834d341ac872106ce016c901827b077e0d741f7806d038224e4246857286bb0d9c9a683bf049218841aa916d260212344604359a40618e493941418282157a1a6c10f217e24d43d385750f6e3caa1a5c5d50dd21d1a1a4c3352a950d1e0d79204867f086400342bdab2e0af219ac1f7000d0ca629485331e810bce37a91210dae350a0c0c22504220092026c86b0739000600086530e3a477c3569129099e18ec39e85fd250a0134179855d03024bb2179d42f0ac2083449840018ca60bcc753820d0ca60bcc8bb84c3250a144400082f990be1dc2179d339267e4f52000c4c322ee4a142eb91d1080e3a9c00086c905e622e42ae82f90b260e7217cd17705f23a9a190c32327210c3e388939285f3013475c886685e7130c8bb92850bae163ca93943c855b0abc3a042979026531a0d8c6030362107c66f428f8d72256a146c04d08560a02098c131026638ea005c463230a002a140c1e700b608a2100c20125ed09d6712859a84c746fc3668fb484bb07fc8b9425194d227ec1d88a0e847757c446a41f59416290a0edc5a7148506fe904844f2a4a493a0c8cfdb251d041e51689f328f2281a07fc44f089a026c85e40e5850e113206eca2d14f610e452740c589921a52036c06d220a01b48688367061e47bc156406d86ce01b4390859d05e64344229828d01ca041c12e81db1e5e0314084801f01ba0d541d583c5078e03fc276894307be16ec1b1857509a2097c0fa94b51fee37e47238f9d1f823fac4b684ea8317442c191410780da041c128844a820f01b417983bf047e08ec11b836701ca1c848cc81f5000a041c27681bf1c72434419640e58a3e148c3638515085a062ca39406d80da0d9c07282510c41039603683bf06ce0fbc529934c80db0bcc1b380e50dda08fc745818b05da098c036822881cb0d9c310828103220d9c9a683bf073e0a5c07286c506ce0bb419883bf269a44c4736870704ea058c4e8427585ee2304ac4848d04e90a0611b82f306ce0efc1cf82970d8e0e7c1df8521085a109c465857284bb1b1c12e4191877e0d9c1f781911f423b641aa419186ce0fbc0c882810ae506461798191074e0d9c4f483ef212e1fb4ae2419186ce0644abc8237051e099a0c8c36707de064417c4315a146147a17cd27d28010bce179872106ce39b417981bf269a)))) (q (q (q (ReplayFast.packedGroup 6 0xa1e143829303c60a9c0db807d00f618c440887f30ed22114a1882ab0ae2226ca498880855706dc03c80771122252c47d905b10ba016c0d78ef701ee05e2153c8a70ae2255a149c3a303c60a4c4a593b312b10a4e0db955f0ae222a2143c1e504cf221c131c571123507ae03b807b03d507160e2898a84bb15a4462422d90d2000443741eba34e518c1ed41e5a3f206de0db88ae83c715bc0eac56d112107162b788b0836f15c44ae41ad84ee19441f082631042191a045d393279a022a0d5c9c520e2148207fd50301fe3cca0c5c4052749060681a8ed5093e40ea098c6452bb21922097c7710ae5042e0978131021504f67de8fcb07a23d9a09cc5230082344a096c55b0819042e71581391e05041e3fe948f08c50416143844881fb5144083409381261be2050c5150a2606040034089886e10ac1bd407f9a52152409b402d80fe00b404486d90dea20ac3fc83c72a59022601681ad005a06aa03fc02d036e00b42a28485220a39da016c105005a2fd42a28b1b0ae23562016c105005a172409e837b23a247b404480ef08324b8c9749224805b041405091d123da012c096837b01fa062c003842900020b142fc8e1f03020794a768545176620e45908d5f00fe003c8f6842903aa00b470c868d021636ea0c5caf50a8a36d2096c10500b647440778511025a003c890882b10521e64405905f057e062c0ea81eb271d062e0c58af50a8a36ba0c5c00703ee0c8c55a412d8142041402d85110e4242ec096818b224a07149ac8575073e4d14977418b86ae0004186412d8daa197c21a8721224a071426b82c10b7d041609685490db2474428891ed01de012c20c8427085600341c4892d0d8a062c0f1922503d64e3c082929483d700340fb92f12241078e00681f7076e022455b86b90ba5062e6c18033244a05c41038dfa825b474428891ed00961064213842b001a0e24012892d03d61b4c3618033244a05c41038db6814302842a5854103c6097409b40a18ae61bc48e891ed01de106412e80a1045a04149c892d1187a4b8c0968007005a07dc369818a84bb47b420c851123a2109c2158d73001a0e249ca892d0da64892096cda515e9038600f80e1025906d68e393370a3e0d8c28887b081db03b44d589c9036a274a076c0ed08422a3211ac5d702aa0aac27082348477490c55b423980b60e12118c6bb0de9035e32f83b128620bfc3708841108e1e6440588230f764314316840301ae0f540b99154844b07dc060417da242197ca1988310ade418c8b782b10ae21ccc0be869c820f0cbc083420b8c9a09020f9d24904b9077e00183308397000c9af41bb819e0e92034c12700d1069603989768337016caf3418586ce0dca088c651066503e63738110805f559c57a924d01f200bc4ef8007043e0834242838927ed00be57a9567005e47f42ff402fa49a0614017800713bd00be2ea80f90d1a16cc9268219005e3fdc12a8fc6805f1a342d98a211fee0d9c12c824b03360bcc80d8e871f6220ac01788e5055e1e6439d81df21f1066e65382db172903e69268bef13be00045108003000e07dc10c821f041a04dc36c819b22ee000c00381f7026e1b6437a882b0f320c741818301064620d43dd882920be20c43f880011442366c16281a5116e22ec5bb8b9113964bdc33292db01f242c40c68583077208e20d2c00703ee000c0a589a8834315c456b419b9952052c5cb418580022fba0bec0bd096608ea0bdcc771bba0ec466d416d8b8e19944208843108a1fe43fd87330ea2110c22a869c81770e8c05d4161876208c20a5c6f5105620c43c48733013f413404f942c827b0f1496540c9819207fc16d8293027a05dc191413d8f321ed40ba83da819307fc3c5878d21721ee40b7832281830bb42c583a721a24d349018d1b20220efc1b3827313d20fc41f78d450e4203040c781cb0d1a4164a38800d09f603246fc8fec826b089419c41338f9205840bc410d8cca4f8a085c13d1dad030e3f1869c8157000c01940578856473402480e28003194ca7e80ab0ca6144400085652746504c1a940018ca64c2402b8001284a4ce497640afa9d617f2055c0ab00ae396a055c6530e3a4e8c00080c307ce015ca0994fd0b8644d40cd81a10099024e415879906460ad202bc6530e3a015c2da890080530cec7f58e591fe23b147db8f9d08ce00a202bd30d0126015c4838653261a024c02b84f10e3a0b0c35740938ca616e202bcee50002194c38e85bb09e2043405780572746575c1f3938512724c049b5405780ae0714000871d0b76043404980aa80af194c9638056820f0124084405780ae1c742dd8ee509e2000432993c326ca0fa449c839d0d9e0c52057c71d0b7613c4772809300ae0004329832b07ca02bc1c293a32bae0f9c9b28939270902be000871d0b7604341f2809300020db4055c00f0659024e32980ab00021c748a68093213a16d44b281bb0d5e06e429e94f28157194c38e89012619024e38e86c50df9015e329871d23ba016c02b408f8b9e0a9c3054057811e015c329871d1201023e9868057800216d40868057011e06f415b408f8002001c19685b52119015e02b8093011e0334000865309e217f436685db26ca0b0c49c80ac80af1c7475e808f01260334a0c800100ad024e17b808f8e3a023c049941723be41c413340938e3a0f94929408f8ca6) (ReplayFast.packedGroup 6 0xac40fb83bd006e1eac3b18743026503fe2d594772926368c6e8843914ba03ac639810f01fd03ae08880eb1baa0e0c84e8da30a7e372a088ca5d0a8e368a075c5451b45038e0198dd4819b016c60e40b18c36091a055c0cd10b5022614e828080fb109c46d40798dd60dc2024c32f085609642fc85f7004e00d4024810922f6384ca5c807909f60954125807d01121ff430c908922be190c70b8572811310ac5f7407d8c4a01f41a786ee80fb10ac07286ef06ce073400440798bf210ac2fb825904aa092c31292c704720734121834f1c32002201ac32f00ae09642f38027009218948bd90a31c26038c2fc8035241e08e4ac68079213225941ec83eb049604a4080810b0a9a15d48af94051a520c1432d841522de022201ac049065e042402b80e30bee52e42fc82590002179c013862522f6384c0fb80e500fa08e419d834f06a2095401a80090156267c20087b2815716d43fe802f1f050026085854d07da34a4004845f144a4b4a03ec06d0ddd00d606f8e1301de00d4196802d012501e611c958d081501de0bc8077105601e203dc231063901de03b817900f3448437a86d912d501de02d807901561e240bc807700f622cc1e2829080f302ac414905f00b64e441d1807d04ee194403c81792392238c9e088f10db20aac1d583b1043a235a055c7990f1201dc03d80ab0162061c0fb832301de4754148825d117d02c60558179001a10640bc878903ee03ac058842b045a22ec4618545008a01dc76a40eb8f320c7435f87f90bdd02c611288cc815701f43cc8179015620a482f80b1001a07dc9c6831d0d7e0bf435d91bf234205941d585590cb6498c834899a816301e441a87bb0f3201f405881f7022e1b3c17e86cd063e04449cc40b180fa1e6405581c50d7205e2055c33903ee0c7417e8135265501f60ea882b00fa02ac4ab817900f20f3c00787f901d6106410385eb114617142b486ed016225ca075c51d0156255c288856912e502ae0bc807d0156467203ec07d132203ac4d1800105ae2602075c17900fa26440038079134a4484415878900ee01ec8d38219119d01f60bc807d0157203441681b680fb05e403c83cf001e02ac451807d03ca46b4ae6899a80fb05e403c83cf001e02ac45186ed00fa01ec07581e312a218cc2e28569016225c20f1c17900f20f3c00786ed00fa01dc03d85d52832091418881e3050a3ee4769829b233d078e32985d5015e3604a0c817900f20f3c00786ed00fa01ec188920f081224dc47a913f03ce3ee2075c17900f20f3c00780ab114601f403d899512b2001c0fb86330d7e15a44ba8311241e00b447a92fd11d502ae03e807b0b9e18ca03cc0ab00f205e463486f4815701e413381790dea1b5c68d88a280f3099c415880b00f203ac055805b12f2078c4a88571113d078e405878902f201dc03d8033233a07ac8ad83c8838b25c42b48950815705e44ca80ab2a0903ae02d882b10161e64075956302f223ac149890c81d7000c80888eb134603ac0fb807d00f64c8c18e407984ce01e441581e3038a05e40198287132252d44bd856d12a10aae38992db0cb654fc4514235846a1a32149c33526ad08d613b8234850f05e419f81e2838b0e9c0bc8033101601f403d86311336479c39081c483c705e4019882b101601f403d81e30c62266c0bc800703ee202c03d807d0c62234c116c789044b01dc03d829083c705e401981e321fe22fc2b694ed1191078e415878900f601dc14881f7030f00340bc40eb800e05e203cc1791056202c13381e3233a01e4a9b805b079101e6133882b0ff2078c405919d03d601e40bc8003156e089435c407980f201f41b28361061203ac994820f03ee47fc2f688a30b8a1bb4368822d030e3d3a116c6ed2972104c01241eb82f202ac46741e3905607ac11681eb073e000c0f190ff050e41dc4c0428780060b5a131c2190181078e415878902f201dc03d81e2845b202c0bc807b243e46b4ae688a283d7000c4c8899b03cb05e403e807b233644820f1c335052107560bc81b7805a1be20bcc1e502f2098c143417983aa078c0bc805b116505e60f181d5050e05e42b788c882f3078c14381d5036e01e403b81eb10a206bc07b81790ece42e49239493116907aead781b683c70a1c0db807700f607ac11681e3234e1e1c82f856f2b8e228c4c58341249a240a0f1c1b7045a07ac0f1853d130908b60f58287045a0a4c2b78864852707ac02d9391050e06bc0f581b700f201dc07b81790ece42e4923856f130a4d84481422d83d60a1c03b807b234e1e343dc856f17e621920f5c1b703d656bc116949310ad08b60db8077052601ec0f5822d234e56bca3b88a30f0e417c1a08874845b0aac15795af04590abe03b807b22110aae155890d0a7a215a155d36120b621ba0f5c293050e06dc03c807700f606bc07b81eb25e605e43b390b9248e0aac9b0800112090aaea49890c8527016c77b428785260a1c15782ab11510abe15788950ad22242157c07703ca221c0ea887700f6469c3c387eb0f1642e40db807d0a22474407788b1218a18c444088a727124bcc2eb889e8557075443b81b700ee01ec000914d113e228c8ad81ff0b8e3d1c3c542a787464c3a0eac1d5054e15c44af42a783aa22c2143c1e311350756143856f03a90a4e02d887c83ab0754143c2870ca206dc1d1930f2479)) (q (ReplayFast.packedGroup 6 0x1dc03f803901ae28849b0864d0ada14f4694813701222e3464f8c3f020707fc40f40918072179c09b807f063601dc06c90ad01de1b1c28e841900a22d9c0ff939f1946310c17f809081af035c38380390ae21bfc03b8d2505b607fc7838ac081af01fc0d0407780ee2fba046c10f01ad01de03b9493007101de38580392abe2884328807f011a30ec6888d0b1256326417f865f0b9250c41d890c901ae2104423820303fa1e643dd89e700ed035ea1894bb29b50236046870b0072557c510807f0e0e387c32f8571026e2b0456b84850dbe161c1d890c923a20b4c97081f70466545a048c70707620d32046c651093501fe8fc803993be01fc02d8bef011a2bd4019801910561fe4048823b17f62adc9378039003220ac3fc882920be20c4399880b026e035c09d8a208123277c046809081af49bc32f9415044e04fa048c04f15e902364ef807f17de02342f38349005d02360008a2100b6236455b8aa902fa2fea03fc9df00fe2bd402d808d009e259a046c9df00fe035c0ec800300fe2bd406b89df00b60234328815d1a4a15c4a9b8bec811b277c0ec8019106a1eec02d8a2115ea0234694809102ba3494a9b8bf317b502460ec831100b609dc8df8bd505e902364ef81d90622023413b91bf07462f5415b91d123da01ac9d2408d93be076457a813700b60db40f1817902ba024438489291fc614b42948f211fea046c08185c31eda44d40ba91ed011a3b12081c14323a21212048c1370e1a02442db81bd03863fd40eb85291fc502467b68139020605d40488ec482bb2a3ca9b8aa8827347440ae815702724c040c841e393be05140ec41dd84fa0e520ebd089121e177498e40d780fe277c0eb807f13be035c4ef805b15ea07744b386b903ee41b49de41dda766349206bcaf50276022a03fc9df0bce016c03f833b03c600bc06b8a210002259a06bc01910621ccc415878901ae001c0fb809f03b9078e03f833b0bce00bc4ef805b067e2d6a0eec00317b501fe4ef805b00fe20ac3cc9567000e07dc9ab8f8280ff277cab3864f0db64e8c37b81d5058a01fa0ebc03315e9075610f800683230c5c9d6418da06a41042ab8f54830f0ad488b80f08247384c7e440098012194c38b91dd04aa1c12004c6530e2e1abc000914d00124a1c1b494cc821b037c097400986d21c5c37e86c52ada194c35b914d0e7a165435791dd0e0a092c12c91f90a7a4d8400094cd287a224ca488123001103a61d189e3227224e40e7819107960e5a05ec0bd0966061a041d307031a04349f082b105ba12cc04183ba81431b7433285c70fde1fc48ff82ad0c1901ee00c882b0f3201ec050800703ee3ea42ea8fc929fd028600c882b0f32001c0fb807b064603bc8e6407ba20a016c05093c100f6001c0fb801910621ccc0ea81d702962f6c0748bdc82971b5416d814b28662ada0ebc28317d507567c2805b01424f0400c88310e662d745ad80e9ab9a3a5a050c05b00024e4203dc05b00f6090c9e0407b8d3203a200cc05b22421bd436c8c1500f62ecc00c804f1b69006637a86d722421b646dd86f9005a0064050851c80f701ec89086f50db2370c37c802d2a6e36d406bc031000d020e3bb818680f71be437a86d70db2448401682711b7500c60fb807b0f16206c04f803104d20a4406b800303ee075c37a882b0f320c8c0bb808281af000c0fb807b10361a7432d93eb00f6206c0eb86f510561e64191817715c64f845754083800612a456c403183ee01ec3c5881b013e000c19d891d0cb61a7c34e82d505ba075c37a882b0f320c74191830101ae0a4425481770062020c3a29111045e3edc1258f9481af07dc03d878b1036027c8b2891d0cb6075434f82d501ad0756327930881af000c10f820d0bae18ac0fb807b10860cec0eb86f5105620c43cc87f1063a1afc180826d0f021e0c88887af03ba183406b926307c645ba06bcf9919e501ee85c882d00f501de03b80d682fb01dc0be41d380ee1daa0e5c0770f79019603b8064838b01dc94941b780ee1c9a0c4c0770e95061e03b874e82f31bb40e5817915ea061c0bc833b005d061e02d8a2117f62f6c5ad86d505b650cc55b8335029505e602d86ed03961814510823f26963e741d5817917f62f6c1098b5a82f301dc51095370d722e5c5bb86d520c6391c71491228277003402d81f702f2061c09d882b05e5061e0bc81f70e3a016c32681870d72016c8d58b5a830f54dc4a3417983ee09c402d813b105606da09dc7f90476490cacb93b3172504ce7ec81d31fc50316270868d018a1324aa3919282530b44170851e822f2124919411180c6580a07fc5790afe317a07ac6e304d503ae0ff924b26ad038e59285711ac50336169828a81832ffc2b88aae806f35e40608dd5006e34ac1b48dcf00b630740668c7328ee374485680d90d8e03bc28e90c508321e743f78750819b03049268dd48183033401b8d2b0182373c76d86f510561e6400392d72399030606095371769030602780f4806f00dc0608dd5070603ac7f840c181d600dc0a2805b183a1bc463980e32a960cd46e7403780b630740758a5d01fe375401b8cd7165e03dc37c882b0f32491c1918c7303ee0d9c06081de81eb0cfc6e7403780b6307407f8dd514ba03ac76d86f7105620cc41a87650f321cd43dd8b2f248e06bc07b80f5224e04ec1ea93250312) (ReplayFast.packedGroup 6 0xbc2a880f303ee552c07340bd811a287c03381f700b64d4201ac08d00ce07dc02d80350143287c9a8403580ce022c106821f011a016c37880a1017a00d43e040bd805e1cdc09984c502090286033808b0142003a05cc4490c32132c85b408d8116019c0468376814317e4a76408d80ce087c045407f8ad247b401b4067800e022a028c511001a014403340758ad600da027c03700fe45dc215864f2746193c02785d7015e4fdc8bb404f8a22007c02782f90abd013e2eb864f22ee0c9401787091d4e013c126866120f255aa027c5d70c9e02bc00f804f011a48042708265058a01d2046c08d0042007c38485d70c9e02bc00092331195013e8bb864f0bae0c94017804f2bf2229491685451fe10236246837880ff00dc753864f0bae02bca7e817123c61c24327886b2676059426682e71c4a41dc489407b83ba232a02fcfe306523fd2027d0830e12193c98780090bae02bc9d1893122ee050424788850e361c24465933b2712045a023c16d25ed00de027832d008e030c82d8037158e15c462640378186011c38c80c101d600dc02f806987621e5c3cc905f0f6a01fc93b405fa18a03bc28f83830d8e5702023c047137215c4518404f80b6013c0198019105600340fb95490569013e02d82b501863b6c0278b25000e00040fb8b2b017a1bd441588310f321f4c19180ef239a148c589807b005e10642a28b2720922c0a027cf4b009e00341088571008e04a4518404f8186000405c800d03ee013c00c882b106a1e643dd832301ae15c41d7816f1959013e1a4935a808f016c0938069005e017c023800d03ee015c0508b25182e189c00c4047808e013c02fc32d019203e404680b900b603245f080f700be2dec061832d28ee333c071c1ff1e11032607180c90186524c19640e381ca02340d780c3065a51dc01b805b27760ec407140e5811a06bc19680e500d200bc061803700b6306c9b084f317a250ac98640e5806e0234061832d0e324eec37f80c9a6b6023602f832d006e030c05c805b155e2b7454a808d165600049b08b25158e040c589408d806e030ca3b8b270dba02e456e866505b60ea4a498ac680bf0cb4072805b0172030c034802f1e3e2cac01b9477164e199408d8b250b8e2b74557871907462c0c02f8b1316521a34b08808d029203c40648ff281cb016c05c80c300d200bc78f94770e3200dc0728be11832306c0d7882707621bfc5e8411b8e32195c10c91dc81f301a401780b906d23332072c0b92ba6030c38c803727761bfc9ad406980d20cb4072804701ee3b6c2a883c5264903960728069165a016c55780bd00f6013c59240bd80b62abc05e80a081cb2c9c05c8453024e030c5898547037e03e2034c0691626151c05c80c308a6049c07281bf164e10e47ef81212bc50396a3b80c280d303ac061806908a6016c093947701ca524c01b93bb18ba31b42a380f9887240a2075c0b92ba501a60349493018501a602d8c0f17a2043c2a380c308a601a484e40e3904e306206bc5711ad103261b78b2c8173577c7108721017247e4196800d077e4d341cf93010309030602d80c08187577c71040b9a3f202e419640bd86922b1a05cc0f10142016c1a482b4814300cc071408b811600cc93d40918066360a045c05b067600cc1ad40779bae022c5db403988c200be0178077007101fe8d883d4805f00bc8804077a8ee2fba02ac3b10f4a1ed442090a9217e03e41e9927726160aec05c858303a500be70f802f00fe016c0488b5a805f00bc17f807f00ee00e404891f500aa2ddc51083b10682209c4208799063e05cc547409180ee00e41d1930f17dd00be03f8077007247d402a8a21005e2ddc8d5871912d1015601c871727863492017c665005e024402a80a1076a0ecc0618e8323fe0c043fb87f9045e417c40c90f325ee1a7405e869e8187030c1d983b500aa171c33286dd040607f43bf87750efa44443e7818905be1a7c40c881b102e1fe43fd905f0ea2110c97b83fb087e06dc29783030ec1030e2e386650dba0324ad2860b0966030a064c4b1097a4ae2050c5c70cca48dc4138ebf2b6221044218845017202842d787f90ff61df43a884430fc21294aa040918b8e199403f86dd00ee00e4166860d0766200c3f887fb0ff2211440d875125ee1a7434f84a50b4212cc16f84e90fba072c49982a7116d01fe03f80c91442199404880d700ee00e48fa80910192288403f8c29062200e4375802f06de07fc10a40d7857a00ba048c05b00fe02445e640c980fe00e49b0956680ff016c03f8af50b8e03ac7c1407f8dba00e40048a210cca058403f89a880ef016c03b409180720dbc159896680ef3e0c03f89a90e1601dc57a870723ce03242b88a8f01221c2c03b8af500724fa4510864f05b600bc1ac8587171e51dc69e40c981221c2c383807715ea479c01c93e91442193c6858b8705b6161c01740918e1600e403b8af527d2288438391e7172e024457f82db007215bc1a38d332b5e34a2048c02f00ef01dc0488b9700fe32a406b8a2101922bfa06bc07701222e5c06b8c4905fe0c6c102864d1a9217248ed8419026e4f9489740d78e0e035a048c07f012232640488039023628843268d0b027219bc8a68d088273024401c811b144201dc5c381ff2192149a08dc09100ee2e1c0ff830f01221c1c01c86ff1875035e37f80388123))) (q (q (ReplayFast.packedGroup 6 0x1ec0f0851f083203bc03e857100ea016c033806a80fb000c01a809f005a019c02d801280f7022c023871d013e000c00b8091006a00bc03d866f000e193494e80f50ae257b401680130ffe07fc03e40f5813e000c2e38091006a01d403581ff0bda1ffc03ec7a1278901ee017809f006a01ec03a805101ea016c035407b805e027c00b86dd0ae257b405083f6808f027c00180170122022c01480470a2200c41d5851d1e5e1064213886b0ea2080425587f70aea135c3f591af0b761204384926700f6001a01ac08b2766027c04880170dba00a4332803500fa00bc26f82a1215620642ba87f9101646bcaf6848100064d4c09a800680fb1444430851d00063cbc2138223006100d604593b3005202442888017013e00d41d580f9008e1474797807c808f000c04f802f27f2011a07cc08b013e024400b93b3005219941d188610cae08d4017809304f240c201ac5110062000c4308135005e001c1ef805080631dcc11e4029806215c401a4017802e15c401440f78a2e4cd2078c475068a00ba075c107005d039e7d78fa70aae3d32021d3490085039626e802e8007000c5a140c9800604aa05bc0030835028600183c0813f000c4524093800607e2048c0030659022e0018d768113000c45540818006316203ac003174901ae0018c0a80a3000c6ae4045800632e201ac0031b2500ce0018b0e8063000c5aa402d80062a82014c0031b2d00660018ae8802f000c5ac401380062aea007c003163d00360018ad2800f26b4001c00d0006004c003800100b600b401980170026001c0008003005e003c0a285450191005e0288e768007004c007805b005a001c000871d000613cc99b804528ea066c1408229034a08dc189802908fa09041b680fd09a21c2c8e88274801f000c00380350416003a009c033272a004c8e885728027004c00c882b0f3207dc02d80ef0641001e035800d03ee004c00c882b0f32016c03a8569006e144400393c122360c8a003c06b00260c44001801900ea001c2b480370a22483c00b800d10621ccc0188081169a2d4c05b811e806307dc003806b00260064418873310561e24001805b0062027c5534075802e00340fb800700d6004c00c88310e6620ac3c4800315b22c44586809f05b650cc585401780d600340fb8013003220ac3cc8017064603bc8e88074802f00340fb806b005a15c400b400780d6004c01680890116039400381d50c4a0b144e786f10a3e14740248ff0811701ac016805b001a08341d791ed071222b2044c02d2a3a0eba035c03300b600340fb808b003220ac3cc8e77278a4e3a016c02d00d6003410b820900b652c4a398d1303a2037c8df402d80d6003410b820903ee016c01686250a3a147ca3980ef0712024a035c3a3006a0c44017800d0432085c1048033011200b49818d1300d64762044c089028a00d2044c00d042e082431282190107016c79240578ac200da01fc511006d007618886d0802f000c02d93c117ba2d740a58c0c8027441401a40038026016c00b803506ce098c00183bf24064d340ef82c7000e0d54106829502324c04456819323a9005e009803308a60cfc003884b0856011400b837d00e646e47ec8ec5220e39641fe8fe6802f004c02d8057000d004e0199395002e404401a800d05ee016c82b8f1f26f2004ca3a81090369005e00b839f00b60074a5a94d32132003414e8217240600d40508c69005a527c37984271052226482f83ab007e47cc041403f802e00740069099053a480c048401d80664e5200bc033073e005c00c8003003a480c68d8311105620a4134880b20be376401f9207243e0c1a00bc033272a016c0068013002e00d41cf872124e651d432c8089045222640c88853078604b420081668103039c57188830101039e89088310e66044c16d9433168d00761b3801c81cb09f4a7d40c980661b0a005c00b005d028601985d2810700cc9fa4081803220c4399833b010656e2019c081006614440504033801a07dc0728032810300340fb86b900b600340fb80c90066006441587f9010208eca5a939081cb006441587f90ee617ca06bc79922390326064800f0032035c41587f9078d035e064800f003220ac3fc8311010200b40068b0b03ee38542f6828f0dda1714a358221041e1dea064c0d70192357a06bc6d9006602041d1827706224cb48df800d20b207dc47940c98102194413b8033062208748df83ab20c6196cb0291a50c8e1b2c42f40c38abe00da00ec3bf073e00740ef40c18ee200da05ed1d1006d01fe20c807e8103003401981f700b6006441587f9017a54dc04040bd83ee016c019801910561fe418893730bda1ae45b085c515121bb42b58fa3006d02e62888fa323da3cbc1c485de814315a401b408d9cc211dc01740778ad626dc28489af136e26ec4de82ff0dce12d2033c1ff03e500fe91680771bce4b646f4403580ce023401a81f700b6028201ac067011608340458067006a00fc162803500ce48acaa680cb0b86022c033803504ae0964915954d017200fc106862500b6048ca4891e30e1255cc43340b98e424a5a01ac08b006a193c05e94ed0116016c046812300ce03040fb80b9271a061a05cc08b00ce00d42eb864f0172030c8e881308187079c68940b9811a1bc411c808b00b600d42eb94690c9e00bc32580b903050306046806700b6) (ReplayFast.packedGroup 6 0x37c4564001802a000402d806e802b000405f80cb00aa005400f88c70136072c0b780970046112428f9059016201247f581670e0e5582024c2d901ca012458640b181aa1a84035816880ab456402a406f80de009a02ac09b0002032c011844901e100a60d784fa8017008c00a886b003e056413e80290729000602a800b0002005402d81cb012e007c07584fb01b2042407584fb013a050c058400b80aa008c8ac800a816301e472040558136008c22481c8808f02c40238e6f00d639fa023c04700aa409a0e5c0cf018e026c011844901d607260a094208193023428e84d10d9e104205dc0c901750716064961a80ff032403f401b8192006a074c0c901d10026064833c8003002400041c3a2fa00020e0c0c90eb1045e0648116835b03240d641bf819224920bdc0c902f503b606480ec8007032400141bd819250ea0dbc34b000106d606482508367032419b41b1819207d20d7c2b3000106a606481fa834f03244a741a5819224220d0c0c91091066e064826e833303241934197902a00020c9c0c90cd1064606489ea831303244cf41878192278a02cc0c900b1061606481b082fb560c000417981924d920bbc299000105d60648ce082e703243df41718192282a0b7c197000105b6064949082cf3b3c000416581920b220b1c0c924e90586857800082bb433c0004155a13a00020a9c7050001052e37e800082931c6400041458df600020a1c6eb000105063748000827f1c5c000413b8192336a09cc0c9034d04de06481ce826b0324673413381920bea098c0c9079904ae06481c8825303240e6412781922842091c0c9142d04860648a1a823f03245f4411d8192284a08dc0c919dd04660648c3482271c0c000410f8e020002083c0c9185d04160648cde8207032467e40fd819233ca06cc0d9000103ee06485a280f30e0c0004007800e0002014c70b0a6d008606480352722337c66c9393185e336cad286e10cca0bfc2e385250e91004e053801f0042005c009831910ce0134056802900f101ce00090830e0611f402e86c7242a030a003c0732106571404d80a5000d03e6841800081ef21ac1398ffc81af029404d80a7098e035a07ad48f081d0386818904500a23a1a019c0c9133e065401940db80020324a3b87191e09003600686ae81af23b403a40cdaa321482064d1f9000102ee1d180ec817302e4a5e8a68817315fc2bc8a42816f00041b4800909f502c6810903900a239e203bc07701e5027e1d1809e814300040048f250d8e433a04fc0010e32479c02d80fb013b42b4000408b80021c640cb93430115021e3ea879e808748b42bf913c803709dc32883a3013a1b3418c864901420e6404f8043012e021c9ed801b10d5027e13b86cd02aa583c8b58837049241f417786cd04ee194432483d7013e0072050c277013a1b340aa960f0ca21924a488391023a44ac060804322d620dc124809fa0f63aca04ec2770ca20e8c05d91a117aa026490b82a481270e841858092812b007c18b81e903ce06649ed409383324f6c1cd4091803e008c2f280908117022c2df4091804a09f41fc8649099e0272045c1010065006601f80c1005a147400c93f081131b2c366837f0059021606f93da81033a144178e2e80ff5244424850280fb4934000407b8986027203cc38d005901d601f80c2805f11ac017406d88aa00ba035c45b005d015622e802e80a3117c017404989ca00ba023c467005d01162a3802e806f10e401740358a7e00ba019c5530b3500b62b280368053123401b401d82c600da00dc48f006d00662c68036802f059401b40138a3200da008c32f01f9003e1f980e0800707b4001400d859e02c2003c0792319000e11b81c080030044048851100021bb4188801d0bba02e2000c0010ae2016c035808105fe01440458091002e004430280030192491c9dd8797008a1e8c85f83ab23a20e7c02d80910a2200a2001c08100a24744077800320ae0212001c06b0dbe01141d8835f0f3643140d981a90f2e1e6482f87a30f6a49dca6d83d30b0614c495781c48003016c04885110022000400686ed211603dc00d400180260004048851101160cec0018019010a0e7c00383ab001e00a670980271e5e232a007d1d10121001e00980030032022c007801701220cec00080850192043c17f84171269000e17f800f0112024428880170116167406b83b10f6a01541ea400180660244288801101164ecc016805b002600a400682ff0002000c0ff871d0fea1e2c03f91db000e3ecc06680da8053024404593b3005a0004001805b002607fc00880330a2209c4003807f22364e7a008c0910a22005c01a809f0116011c00080290cca439c0178011012601d401980490886200c3f887fb0f32211440d92db0d3e044c1d582d3008a016c04a806d00d603249238080809302448f6808b0122011c0008029013e005c332851121ce09e4008802f012600d403a85cf000e054c2e2864f06d600cc1718ea7274640c476882c520fa566c0bb8f2d00923bc2008c08b008e000401480910a22439c017809f002e199436e8571001e028426f82a121563bb440c881b0aea160c2c287db0fa21fec8d7807b0022184424085c5000e0ae403e8419209211ac25680b721d501f68d7848f0c9e4754300918323c501ee04f80a10885011e0238003011602442888035013e)) (q (ReplayFast.packedGroup 6 0x116000802f084e10b402d80310e1204fc4339317017a147c689809520b203dc00181a504c10106000802f084e10b403e805b0e12052402f813f04360f740988867113241640f8851f007b037ca39402f82920452000c149027e000427d8040800300c40178063027e03d4022872b007a062ca8c800111410106017804f0e0e015c384803100760aa403e813f01e225fc020809902da000402394fd1d4e09fc44c4047827e00c4017897f000201043128082805f01f40189503005e0124022804b021601640468149027e02cc03c804700e602e49d380bc80f3016c0a48005007e3c9202cc07d2a06052402f813f21120164059807323160322039c14900ea02e481e4059805e042a025c149027e13ea024c149027e0122017c031005d01163839105259e53f4039403380fa4882008c031025203642138035009600442288595230205f484b40118096011423980c700b200cc06081950255001e008800680e706dc003406f828e001a035d23b000d018e129800680c30544003405f828a001a02bc25b000d01561278006809f0964003404b829e001a022c0070086109c882814f008a1ad4067817300b20302022c043084e011403d847c808b001c0218427220a053c02586b5019e011436486c50312001c0a78059006a04a406d81c11dc2568a025c043084e441435a8007029e011436480cf00b6001c0a7805902f2009c0e080ac808b057404e81bc8087001c025805b0086424c0a78035008a03ac0dd83750045011601a80c102e603aa021c007029e4c5a019c129006605f2011c18d010201440114035800e01e40a0802f029500c603c8006805f05240944029827206c40b882a28047407481685571ea5005600a8dda80430e8c0b24015826a2d0463f8db32b8637ca003cff10042044c363807d02aa001c7f58023032e005428f851d0436121c8b484731eda3fd47258e4103b5005608986c700fa05540038feb002a065c28f851d1e5e086c24390fb22d2017a010c0071fd6065c0148031000e3fac07c819702720554b0094f1004204ec07e803502b500860038feb032e0554b008031027203e4a92802f002a016c01b804f0cca010c02280cb0a061324010902a8087065c0038feb02aa010a027c155272501160188139005e001c011801501f23904718811d024e048401b85c70cca071c34e4031832e00c40b680071fd6068427f4031804600c4a4a4043ac02049201cc1490b7d00c60038feb0046065c06884fb09fe0524080402f800e3fac0cb81552c0201fc01780f901ea04940188c8718ca00e463c4031800e3fac0cb960129e200c41d89392807300d401b8fde8063008c0cb8fcd1eca07bc7e785a71b5100be0038feb004603e40cb805b0236046408f80310292043ca9281390d8e00dc7ef8045024616fc28e851f124e10640778061218a021c0174031832e040c07c811b000e3facb00810501ea04e4a7880370af5001e03e84d7004600540cb803902aa001c08986c70086013c02a803102fe242a018ca5f14ca00c4534405589ae0154011806280ab01f40aa811700863f42027c0430072055403e84d7000e008c07c8055009e045c7e84055a1b600247b2404f8072135c0038155004603e448584d700c62982021c07d02aa008c07c8055000a013c0bd80431fde16c47b5404f809e0eac01c81130d92054c384807d01f2065c1ca905100ae11bc8a8826525ea03ea02bc07d01f241440a9870709ae00540cb805b266211f4038806b2bf21a3416581ad02be04cc12f4055809e0eac01c81130d921b1c0a9870900fa135c07c819700e611bc02a80c300ae0e54035d051123e57e202bc07d09ae01540aa802301f2018c0bd40559fe201f426b8039000e4afc0aa80231eda242c2d881b4809f4794089403981f200e4a478ff100d63f8a010c021027100e603e84d7004603e401c8fd500da3f7c227920909a606842de94d7272500e603e84d7004603e401c806b1fa6113c90481a10b7a01ac7e984d309a23e1c9c9404989f603aa011c15500fa054c38481130d92008c02786c701f24a3c1ca818f20a24bd40249532809f05b4074402380fa0554011816d0389008e01181130d92054c384807d002a03e40cb8395072e4144905818f009e097c07d80aa809f40541404049829a147a011c1550251005688281530e0e4e8c07c807d02261b243848dfd02aa065c01183972416005402a96011c4a063c024401580fa044c36481530e12008c1cb920b072a1c1c07c8183274637f436285fb2a6a17f40cb805b059603140d484e10d1a247c8f4948b002a054c027920b0e0e044c36280af25023f8c7f5815500d65894820818101fe316a02ac0f902aa065c02a81bf026e031c075405580fa044c36481530e12008c1cb920b0e0e4e8c07c8dfd0d8a17eca9a85fd032e0154053809b01f606cca45864302ae037c470405580fa044c36481530e12008c1cb920b0e0e4e8c07c8dfd0d8a54d40aa81970b3201240cd92dd0a0501260a987070306044c36285fd02aa3fac0758257009201acb1281108093055409e8139205200d4a9e81068047044c36481530e1201f4011819d24160592011c1530e0e044c36285fd01f205540cb807d00fe03ac2fd816d12fe54d40d0912b022e1c2436493a30d8e008c02b90a506ba190a011c05b072606640c3801582ae) (q (ReplayFast.packedGroup 5 0x3cbc0058061001a016c084838f0025003600f851d001a4fc41c082ea801b016c000814b02864414002800d0036007c28f804f0016005c037805700c203bc28e84190d923cbc0078011262e01c41ce827b0152068c2ba801d002a0ba40ba8201032100569e0801500ce2ec454f89d916e2150c5dc401d803e147c002804f0016003400b805700c2003c008800905d22cd200bc01f0a3a109c28f8f2f0d2a1a34acd82cf016a0134766803c801b015c000814b0d92003c0358f9f10265312005c01f0002052c0a181170a3e3cbc002806100b64c5c09740058062016c005801f1e5e147c0029317001a03d4006800b003e1474075803f00450036005801f0002052c28e851f02861b24213800d2b8a11f4052909b010a05948dd8016801b007c28f800b001a02942778085002f00040a5814303420294364801f0a3a00841ce80fb051a00ca006c011003e147c000814b028601bc28e810b00160dd400286c5002e007400681a3004a45841c391ea804b005c0058011003e147c000814b028601bc28e810b003a003405193c306ea11b436481b9004a066485386ab0065009600280111d72015401880e70172411c0048f7e801b00040a586c90286059438583a1006200049e1814b0286007c28f9105004e014c3eb800d04c1007600f851d083200040a586c90286441410d8165074200c403b4017803e147c00580df002e086c9ed4017803e3cbc28e84270a3e037c01280010296002c1ba86c527b6028c00b801d012600c498b401d80024f0c1c682c7233e1aac130401784fa4582005c01f000200bc0608075002e007490a803508f610b4213814b10be11f499c81590286035c005956d09ed002e28083dd02da002a01ac02f00ea007c07580350a3a00fe05b93a6806b007c28f402f805e035c02e80ea805f007c0088001005e0e8401a802d242a3f5c2cc9233033e00fc882847b02963cbc28f842727e2050c02680ef0c7e042c828803101e601040048bcb13fd010600896190322038c05d403f89fa03aa01ac01d0b3100be00082e70d92052a008c035003e147428f8011291e010a00fc00102cd003e000847323ca052a001c001006e037408e806913fd0006000802f085a016c018800f017a007c0018108803f003c01f805f000200bc213842d10d61b4405e805b00621c2498b8088801f05241c74003800200bc001846f00e2015c0278041085a1c24383801f1a26003c11595a680070104000802f084e10b403e814900be11f402281a1022e3b9c001851f10d604343b640038082000423e807d008a0684773802f084e10b4384813f0e0e1b2c28a803f004a02440018f150385) (ReplayFast.packedGroup 4 0x80030282052a001c00700020014008810102de002c27f80d10022001404e814301b201bc0b7801f0a3a00c4838810b001611b4003800901c2016c797810901a6009c01c812d01e603bc000810109fe3c940458b8902da00641238ea70a9a0fb40fb8051097e0c8c7158e3b1c9a39240018064801700c4003805b014100260088005003e00c4003805b01b2027c0138039025a384c04e81431e5e00040808163009a0b2c13f81772b35001e0188005013a1b240a180010022040401c91c70012001c0b1959b00b604b41ce4009800a00440b784f5238e0274364814302c2002400d81a70e16066a003d105002200140b7801f0a3a00c4838809d0d92050c0b080d90072002402d91a5025a009c0038261006605aa004c011000a05bc00f851d006241c48839105013a050c06c806f0216106401c805b025a01dc0164005803e001400480610a3d00260058005001a015c004400d803e06aa004c0050016013c01d800d089e0004007802900121b8c01b8f8d1da23f0c14480ed0176484c14f93c3032609a40c2865d011d003e002800b009e00ec006844f002200047bc8f751ec63d64756806d1ee225fc03180991ebe0a5c01586951f0100360058005003e026c018897f0199002e002801f0a3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30256 : (runProg 6 (evenMask 217) (s30256,get4 s30256 0) p30256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h69 h78 h84 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30256 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R Z7783 u108 108),(R u1 Z5 1)⟩,⟨Z883,Z4809,Z883,Z883⟩,⟨(R u1 Z1672 1),(R Z5366 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u122 122),Z5869,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z268,(R Z4063 u78 78),Z268,Z268⟩,⟨Z1076,(R Z4900 u127 127),Z1076,Z1076⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2854,(R (R (R Z6879 u52 52) u108 108) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z480,Z4342,Z480,Z480⟩,⟨(R u57 Z1244 57),(R (R (R Z5003 u78 78) u102 102) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u102 102),(R (R Z5654 u102 102) u107 107),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7199,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z713 7),Z4659,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1439,Z5244,Z1439,Z1439⟩,⟨Z2415,(R Z5741 u102 102),Z2415,Z2415⟩,⟨Z3521,(R (R Z7488 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7824,(R u65 Z32 65)⟩,⟨Z907,Z4841,Z907,Z907⟩,⟨Z1728,Z5405,Z1728,Z1728⟩,⟨(R Z2661 u116 116),(R Z6754 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4102 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1124,(R Z4935 u78 78),Z1124,Z1124⟩,⟨(R u46 Z1929 46),Z5592,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6926,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),Z4449,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5028 u78 78) u107 107) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5680,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4706 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5263 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u46 Z2456 46),(R Z5794 u107 107),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3570,(R (R Z7610 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R (R (R Z7849 u52 52) u108 108) u116 116),(R u65 Z65 65)⟩,⟨Z954,(R Z4868 u107 107),Z954,Z954⟩,⟨Z1788,Z5449,Z1788,Z1788⟩,⟨Z2764,(R Z6814 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),(R Z4218 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z4954 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R Z5620 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4503,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1361,(R Z5044 u78 78),Z1361,Z1361⟩,⟨Z2248,Z5700,Z2248,Z2248⟩,⟨Z3357,(R (R (R Z7288 u52 52) u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z801,(R Z4748 u78 78),Z801,Z801⟩,⟨(R u93 Z1581 93),(R Z5302 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2504 u110 110),(R Z5814 u107 107),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3635,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,⟨(R (R u84 Z1019 84) u116 116),Z4884,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1829,(R Z5475 u107 107),Z1829,Z1829⟩,⟨Z2828,Z6856,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z421 65),(R Z4278 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z4985 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,(R Z5637 u127 127),Z2044,Z2044⟩,⟨(R u57 Z3031 57),Z7061,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4590 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1421,Z5203,Z1421,Z1421⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5725 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3437,(R Z7440 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z827 1),Z4786,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1641,Z5344,Z1641,Z1641⟩,⟨(R u121 Z2548 121),(R Z5851 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,(R Z7751 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R Z7791 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R Z4827 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),(R Z5370 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6727 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4074 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1088,(R Z4921 u78 78),Z1088,Z1088⟩,⟨Z1908,Z5501,Z1908,Z1908⟩,⟨Z2863,Z6894,Z2863,Z2863⟩⟩,⟨⟨(R Z487 u78 78),Z4353,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1265 121),(R (R Z5007 u78 78) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),(R Z5658 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),(R Z7217 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4670 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1476 93),(R Z5249 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2425,(R Z5745 u102 102),Z2425,Z2425⟩,⟨Z3528,(R (R Z7520 u52 52) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R (R (R Z7828 u52 52) u108 108) u116 116),(R u1 Z36 1)⟩,⟨Z915,Z4846,Z915,Z915⟩,⟨(R u106 Z1746 106),Z5431,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,Z6761,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4111 u78 78),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1128,(R Z4940 u78 78),Z1128,Z1128⟩,⟨(R u46 Z1939 46),(R Z5597 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2920,Z6941,Z2920,Z2920⟩⟩,⟨⟨Z547,(R Z4465 u127 127),Z547,Z547⟩,⟨Z1322,(R Z5032 u78 78),Z1322,Z1322⟩,⟨Z2194,Z5685,Z2194,Z2194⟩,⟨Z3321,(R (R Z7263 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z761,(R Z4730 u127 127),Z761,Z761⟩,⟨(R u126 Z1544 126),(R Z5277 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,(R Z5799 u107 107),Z2463,Z2463⟩,⟨Z3579,(R (R Z7625 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3939 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R Z4872 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1813 u107 107),(R Z5453 u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2770 u125 125),Z6830,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4227,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z4959 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),(R (R Z5624 u107 107) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),(R Z7005 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z577,(R Z4525 u102 102),Z577,Z577⟩,⟨(R Z1365 u28 28),(R Z5048 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2252,(R Z5704 u127 127),Z2252,Z2252⟩,⟨Z3384,Z7302,Z3384,Z3384⟩⟩,⟨⟨(R Z805 u78 78),Z4771,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u93 Z1590 93),(R Z5312 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2512 57),Z5821,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7733 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4027,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1023,(R Z4888 u127 127),Z1023,Z1023⟩,⟨(R Z1839 u52 52),(R (R Z5480 u107 107) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2832,Z6863,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z428 65),Z4301,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),(R Z4989 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2052,Z5641,Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z7077,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z653,(R (R Z4618 u107 107) u127 127),Z653,Z653⟩,⟨Z1426,(R Z5211 u102 102),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5729 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3458,(R (R Z7449 u28 28) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z845 65),Z4791,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1649,Z5349,Z1649,Z1649⟩,⟨Z2570,(R Z5856 u127 127),Z2570,Z2570⟩,⟨Z3735,(R (R Z7759 u28 28) u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R Z7799 u108 108),(R u65 Z19 65)⟩,⟨Z897,Z4832,Z897,Z897⟩,⟨(R u65 Z1701 65),(R Z5384 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2638 u52 52),Z6733,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R (R Z4079 u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4926 u78 78) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z5505 u127 127),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2874,Z6909,Z2874,Z2874⟩⟩,⟨⟨Z512,(R Z4365 u127 127),Z512,Z512⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5011 u78 78) u102 102) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5662 u102 102) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7225 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4679,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1485 93),Z5253,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5749 u102 102) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3546,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R (R Z7832 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R Z4851 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z1758 106),Z5437,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6783 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4119 u78 78) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z4945 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z5602 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2927 u116 116),(R (R Z6957 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z553,Z4482,Z553,Z553⟩,⟨(R Z1336 u122 122),(R Z5036 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2202,Z5691,Z2202,Z2202⟩,⟨Z3333,(R (R Z7270 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z771,(R Z4738 u78 78),Z771,Z771⟩,⟨Z1560,(R Z5282 u107 107),Z1560,Z1560⟩,⟨Z2472,(R Z5803 u107 107),Z2472,Z2472⟩,⟨Z3611,(R (R Z7632 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z4876,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1817 u107 107),(R Z5458 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2807 126),(R Z6841 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4246,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z4963 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z5628,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7020 u52 52) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z586,(R Z4531 u102 102),Z586,Z586⟩,⟨Z1376,(R Z5052 u78 78),Z1376,Z1376⟩,⟨Z2262,(R (R Z5717 u102 102) u107 107),Z2262,Z2262⟩,⟨Z3410,(R (R Z7358 u28 28) u108 108),Z3410,Z3410⟩⟩,⟨⟨Z809,Z4776,Z809,Z809⟩,⟨Z1614,Z5319,Z1614,Z1614⟩,⟨(R u57 Z2521 57),(R Z5831 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3654,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4042,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1053,Z4892,Z1053,Z1053⟩,⟨Z1851,Z5486,Z1851,Z1851⟩,⟨Z2837,(R (R Z6867 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z441,(R Z4311 u127 127),Z441,Z441⟩,⟨(R u84 Z1221 84),(R Z4994 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2064,Z5645,Z2064,Z2064⟩,⟨Z3071,(R (R Z7156 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z663,Z4627,Z663,Z663⟩,⟨Z1430,Z5219,Z1430,Z1430⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5733 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3491,(R (R Z7466 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),Z4800,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1654,Z5355,Z1654,Z1654⟩,⟨(R (R Z2585 u54 54) u58 58),Z5860,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3756,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R (R (R Z7813 u52 52) u108 108) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),Z4836,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z5392,Z1712,Z1712⟩,⟨Z2656,Z6745,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),(R Z4094 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,(R Z4931 u78 78),Z1107,Z1107⟩,⟨(R Z1923 u69 69),(R Z5587 u102 102),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2878,(R Z6913 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z522,(R Z4426 u102 102),Z522,Z522⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5024 u78 78) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2128 121),(R Z5676 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),(R Z7248 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4690 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5259 u102 102) u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5789 u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3564,(R (R Z7593 u28 28) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7843 u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z4855 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,(R Z5442 u127 127),Z1773,Z1773⟩,⟨Z2755,Z6790,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z342 7),Z4206,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z4949 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z5606 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z6978 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨(R Z1340 u122 122),(R Z5040 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2213,Z5695,Z2213,Z2213⟩,⟨Z3341,(R Z7279 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z777,(R Z4743 u78 78),Z777,Z777⟩,⟨Z1572,Z5295,Z1572,Z1572⟩,⟨Z2500,(R Z5808 u107 107),Z2500,Z2500⟩,⟨Z3617,(R (R Z7676 u52 52) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),Z4880,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z5462 u102 102),Z1822,Z1822⟩,⟨(R Z2821 u102 102),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u1 Z398 1),Z4265,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R (R Z4980 u78 78) u102 102),Z1196,Z1196⟩,⟨Z2033,Z5632,Z2033,Z2033⟩,⟨(R u57 Z3021 57),Z7038,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4543 u102 102),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1390,(R (R Z5056 u78 78) u127 127),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R (R Z5721 u102 102) u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,(R (R Z7409 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),Z4781,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,(R Z5326 u127 127),Z1633,Z1633⟩,⟨(R u121 Z2541 121),Z5839,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4057 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),Z4896,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1867 u116 116),Z5491,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2842,Z6875,Z2842,Z2842⟩⟩,⟨⟨Z454,(R Z4326 u102 102),Z454,Z454⟩,⟨(R u84 Z1227 84),(R Z4998 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2076,(R Z5649 u127 127),Z2076,Z2076⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7192 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),Z4650,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1434 84),(R Z5236 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,(R (R Z5737 u102 102) u127 127),Z2404,Z2404⟩,⟨Z3503,(R (R Z7481 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z869,Z4805,Z869,Z869⟩,⟨Z1658,Z5361,Z1658,Z1658⟩,⟨Z2605,Z5864,Z2605,Z2605⟩,⟨Z3776,(R (R Z7774 u52 52) u116 116),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R (R Z7785 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z884,Z4810,Z884,Z884⟩,⟨(R u1 Z1677 1),(R Z5367 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5870 u127 127),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z269,(R Z4069 u78 78),Z269,Z269⟩,⟨Z1077,Z4901,Z1077,Z1077⟩,⟨Z1879,(R Z5498 u127 127),Z1879,Z1879⟩,⟨Z2855,(R Z6880 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u106 Z481 106),Z4343,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u57 Z1245 57),(R (R Z5004 u78 78) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2081,(R Z5655 u102 102),Z2081,Z2081⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7200 u52 52) u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z714 7),Z4662,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1440 84),Z5245,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2418,(R (R Z5742 u102 102) u127 127),Z2418,Z2418⟩,⟨Z3522,(R Z7508 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R (R Z7825 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z908,Z4842,Z908,Z908⟩,⟨(R Z1734 u42 42),(R Z5407 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2662 u116 116),Z6755,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4103 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1125,(R (R Z4936 u78 78) u127 127),Z1125,Z1125⟩,⟨Z1931,Z5594,Z1931,Z1931⟩,⟨Z2907,Z6927,Z2907,Z2907⟩⟩,⟨⟨(R Z544 u107 107),Z4453,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5029 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5682,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R Z3315 u127 127),Z7258,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z754,Z4711,Z754,Z754⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5264 u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u46 Z2458 46),(R (R Z5795 u107 107) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3572,Z7615,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7850 u108 108),(R u65 Z66 65)⟩,⟨Z958,(R Z4869 u107 107),Z958,Z958⟩,⟨Z1791,Z5450,Z1791,Z1791⟩,⟨(R Z2766 u125 125),Z6815,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4219 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z4955 u78 78) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),(R Z5621 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6998 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z573,Z4506,Z573,Z573⟩,⟨(R Z1362 u28 28),(R Z5045 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2249,(R Z5701 u127 127),Z2249,Z2249⟩,⟨Z3373,(R (R Z7290 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z802,(R Z4749 u78 78),Z802,Z802⟩,⟨(R u93 Z1582 93),Z5303,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z5815 u107 107) u127 127),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3641,(R (R Z7716 u52 52) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,Z4022,Z156,Z156⟩,⟨(R (R u84 Z1020 84) u116 116),Z4885,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1831,(R Z5477 u107 107),Z1831,Z1831⟩,⟨Z2829,Z6858,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z422 65),(R Z4279 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R Z4986 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2046,Z5638,Z2046,Z2046⟩,⟨(R u57 Z3032 57),Z7063,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4594 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1422 84),Z5205,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5726 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3443,(R (R Z7442 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z830 1),Z4787,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1643,Z5345,Z1643,Z1643⟩,⟨(R u121 Z2550 121),(R Z5852 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3703,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R (R (R Z7792 u52 52) u108 108) u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z4829 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),(R Z5371 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z6728,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R Z4075 u78 78),(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4922 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1909,(R Z5502 u127 127),Z1909,Z1909⟩,⟨Z2864,(R Z6897 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z497,Z4355,Z497,Z497⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5008 u78 78) u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2097 57),(R Z5659 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z7220,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4671 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1478 93),Z5250,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2426,(R (R Z5746 u102 102) u127 127),Z2426,Z2426⟩,⟨Z3530,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7829 u108 108),(R u1 Z37 1)⟩,⟨Z917,Z4847,Z917,Z917⟩,⟨(R u106 Z1752 106),(R Z5432 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2719,(R (R Z6762 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),(R Z4113 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R (R Z4941 u78 78) u102 102),Z1129,Z1129⟩,⟨(R u46 Z1942 46),(R (R Z5599 u102 102) u107 107),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2924,(R Z6942 u108 108),Z2924,Z2924⟩⟩,⟨⟨Z548,(R Z4469 u102 102),Z548,Z548⟩,⟨Z1325,(R Z5033 u78 78),Z1325,Z1325⟩,⟨Z2196,(R Z5686 u127 127),Z2196,Z2196⟩,⟨Z3323,Z7266,Z3323,Z3323⟩⟩,⟨⟨Z764,(R Z4734 u78 78),Z764,Z764⟩,⟨Z1553,(R Z5279 u107 107),Z1553,Z1553⟩,⟨(R u46 Z2465 46),(R Z5800 u107 107),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3608,(R Z7627 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R Z4873 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1814,(R (R Z5455 u102 102) u107 107),Z1814,Z1814⟩,⟨(R Z2771 u125 125),(R Z6835 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4230,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z4960 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z5625,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z7009,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z578,(R Z4527 u102 102),Z578,Z578⟩,⟨(R Z1366 u28 28),(R Z5049 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2259,Z5705,Z2259,Z2259⟩,⟨Z3385,(R Z7303 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z806 u78 78),Z4772,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u93 Z1591 93),Z5314,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2515 57),(R Z5822 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,(R Z7734 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4030,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1044 u29 29),Z4889,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1841 u52 52),Z5481,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2833,Z6864,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z431 65),Z4303,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),(R (R Z4990 u78 78) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2055,(R Z5642 u127 127),Z2055,Z2055⟩,⟨(R u121 Z3048 121),(R Z7078 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,(R (R Z4619 u107 107) u127 127),Z654,Z654⟩,⟨Z1427,Z5215,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5730 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3469,(R Z7450 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z847 65),Z4792,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1650,(R Z5351 u127 127),Z1650,Z1650⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5857,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3742,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R (R Z7801 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z899,Z4833,Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5385 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z6738 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4086 u78 78) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4928 u78 78) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1920 u69 69) u102 102),Z5506,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R Z2875 u127 127),Z6910,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z514,(R Z4366 u127 127),Z514,Z514⟩,⟨(R u121 Z1276 121),(R (R Z5021 u78 78) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5672 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7241,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4682,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1487 93),Z5254,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2449 u107 107),(R Z5750 u102 102),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3547,(R (R Z7566 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7837 u108 108),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z4852 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1761 u102 102),Z5439,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6784,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4191,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z4946 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R Z5603 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2928,Z6964,Z2928,Z2928⟩⟩,⟨⟨Z555,Z4485,Z555,Z555⟩,⟨(R Z1337 u122 122),(R Z5037 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2207,(R Z5692 u127 127),Z2207,Z2207⟩,⟨Z3335,(R Z7274 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z772,(R Z4739 u78 78),Z772,Z772⟩,⟨Z1562,(R (R Z5284 u107 107) u127 127),Z1562,Z1562⟩,⟨Z2488,(R Z5804 u107 107),Z2488,Z2488⟩,⟨Z3613,(R Z7639 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z4877,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,(R Z5459 u102 102),Z1818,Z1818⟩,⟨(R u126 Z2809 126),(R Z6843 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,(R Z4251 u127 127),Z387,Z387⟩,⟨Z1182,(R Z4964 u78 78),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z5629,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R (R Z7025 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z593,(R Z4534 u102 102),Z593,Z593⟩,⟨Z1385,(R (R Z5053 u78 78) u127 127),Z1385,Z1385⟩,⟨Z2295,(R (R Z5718 u102 102) u107 107),Z2295,Z2295⟩,⟨Z3417,(R (R Z7381 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z810 u78 78),Z4777,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5321,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),(R Z5836 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3656,(R Z7741 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4046 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1054 93),(R Z4893 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1857,(R Z5487 u127 127),Z1857,Z1857⟩,⟨Z2838,Z6868,Z2838,Z2838⟩⟩,⟨⟨Z443,Z4321,Z443,Z443⟩,⟨Z1223,(R Z4995 u78 78),Z1223,Z1223⟩,⟨Z2073,(R Z5646 u127 127),Z2073,Z2073⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7167 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),Z4635,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1431 84),Z5220,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5734 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3498,(R Z7470 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z856 65),Z4801,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1655,Z5356,Z1655,Z1655⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5861 u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3757,(R (R Z7765 u28 28) u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R (R Z7817 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R Z4837 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1715,Z5394,Z1715,Z1715⟩,⟨Z2657,(R (R Z6746 u52 52) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),(R Z4095 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z4932 u78 78),Z1108,Z1108⟩,⟨Z1925,(R Z5589 u107 107),Z1925,Z1925⟩,⟨Z2888,Z6914,Z2888,Z2888⟩⟩,⟨⟨Z525,(R Z4427 u102 102),Z525,Z525⟩,⟨Z1288,(R (R Z5025 u78 78) u107 107),Z1288,Z1288⟩,⟨(R u106 Z2171 106),(R Z5677 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3303 126),(R Z7250 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4691 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5260 u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5791 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3566,(R Z7594 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R (R (R Z7844 u52 52) u108 108) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R Z4856 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1779,(R Z5443 u102 102),Z1779,Z1779⟩,⟨Z2757,(R (R Z6791 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),Z4207,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z4950 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R (R Z5607 u102 102) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R (R Z6980 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4498,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1341,(R (R Z5041 u78 78) u127 127),Z1341,Z1341⟩,⟨Z2214,Z5696,Z2214,Z2214⟩,⟨Z3351,(R Z7283 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z780,(R Z4745 u78 78),Z780,Z780⟩,⟨(R Z1574 u29 29),Z5298,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5810 u107 107) u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3619,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4006 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),Z4881,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1823,(R (R Z5463 u102 102) u127 127),Z1823,Z1823⟩,⟨Z2825,Z6853,Z2825,Z2825⟩⟩,⟨⟨Z410,Z4266,Z410,Z410⟩,⟨Z1197,(R (R Z4982 u78 78) u107 107),Z1197,Z1197⟩,⟨Z2036,Z5633,Z2036,Z2036⟩,⟨(R u57 Z3022 57),(R Z7043 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4546 u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1391,Z5196,Z1391,Z1391⟩,⟨Z2334,(R (R Z5722 u102 102) u107 107),Z2334,Z2334⟩,⟨Z3428,(R Z7413 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z819 1),Z4782,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1638,Z5340,Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z5840,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R Z7747 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4058 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1064 93),(R Z4897 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5494,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2843,(R (R Z6876 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R Z462 u42 42),(R Z4327 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1232,(R Z4999 u78 78),Z1232,Z1232⟩,⟨(R Z2077 u102 102),Z5650,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3104,Z7193,Z3104,Z3104⟩⟩,⟨⟨Z705,Z4651,Z705,Z705⟩,⟨(R u84 Z1435 84),Z5239,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,(R Z5738 u102 102),Z2407,Z2407⟩,⟨Z3505,(R Z7483 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z871,Z4806,Z871,Z871⟩,⟨(R u1 Z1663 1),(R Z5362 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5865 u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3778,(R Z7778 u108 108),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R Z7787 u108 108),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z4811,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5368 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z5871 u127 127),Z2613,Z2613⟩⟩,⟨⟨Z270,(R Z4070 u78 78),Z270,Z270⟩,⟨Z1079,(R Z4902 u127 127),Z1079,Z1079⟩,⟨Z1893,Z5499,Z1893,Z1893⟩,⟨Z2857,(R (R Z6881 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u106 Z482 106),Z4347,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1250 57),(R (R Z5005 u78 78) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2082 u102 102),(R Z5656 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z7208,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z719 7),Z4663,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1443,(R Z5246 u127 127),Z1443,Z1443⟩,⟨Z2420,(R Z5743 u102 102),Z2420,Z2420⟩,⟨Z3524,(R (R Z7510 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3837,Z7826,(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z4843,Z909,Z909⟩,⟨Z1735,(R Z5411 u127 127),Z1735,Z1735⟩,⟨(R Z2663 u116 116),Z6757,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4105 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,(R Z4937 u78 78),Z1126,Z1126⟩,⟨(R u46 Z1935 46),Z5595,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2908,(R Z6928 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R Z545 u107 107),Z4455,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1316,(R Z5030 u78 78),Z1316,Z1316⟩,⟨Z2190,Z5683,Z2190,Z2190⟩,⟨Z3318,(R Z7261 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z758,(R Z4719 u127 127),Z758,Z758⟩,⟨(R u126 Z1539 126),(R Z5266 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2459,(R Z5796 u107 107),Z2459,Z2459⟩,⟨Z3574,(R (R Z7616 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R (R (R Z7851 u52 52) u108 108) u116 116),(R u65 Z67 65)⟩,⟨Z961,(R Z4870 u107 107),Z961,Z961⟩,⟨Z1792,Z5451,Z1792,Z1792⟩,⟨(R Z2767 u125 125),(R (R Z6816 u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4223,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R (R Z4957 u78 78) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),(R Z5622 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z574,(R Z4510 u127 127),Z574,Z574⟩,⟨(R Z1363 u28 28),(R (R Z5046 u78 78) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z5702,Z2250,Z2250⟩,⟨Z3375,(R (R Z7292 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z803,(R (R Z4750 u78 78) u127 127),Z803,Z803⟩,⟨Z1584,(R Z5306 u127 127),Z1584,Z1584⟩,⟨Z2507,(R (R Z5816 u107 107) u127 127),Z2507,Z2507⟩,⟨Z3642,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4023,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4886,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1833,(R Z5478 u107 107),Z1833,Z1833⟩,⟨Z2830,(R Z6859 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z424 65),Z4286,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z4987 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2047,Z5639,Z2047,Z2047⟩,⟨(R u57 Z3033 57),(R Z7064 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4602 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1423,(R Z5207 u127 127),Z1423,Z1423⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5727 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3452,(R Z7444 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),(R Z4788 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1644,Z5346,Z1644,Z1644⟩,⟨(R u121 Z2551 121),Z5853,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3716,(R (R Z7755 u28 28) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R (R Z7796 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z4830,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),(R (R Z5372 u102 102) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R (R Z6729 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4077 u78 78) u102 102),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1099 u54 54),(R Z4924 u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1911,Z5503,Z1911,Z1911⟩,⟨(R Z2872 u127 127),(R (R Z6899 u52 52) u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z500,Z4359,Z500,Z500⟩,⟨(R u121 Z1270 121),(R (R Z5009 u78 78) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),(R Z5660 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7223 u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4674,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1481 93),Z5251,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2429,(R Z5747 u102 102),Z2429,Z2429⟩,⟨Z3531,(R (R Z7550 u52 52) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R (R Z7830 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z935,(R Z4848 u127 127),Z935,Z935⟩,⟨(R u106 Z1753 106),Z5435,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6775 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4114 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R Z4943 u78 78) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1947 u54 54),(R Z5600 u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2925 u116 116),(R (R Z6944 u52 52) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z550,(R Z4470 u102 102),Z550,Z550⟩,⟨Z1326,(R Z5034 u78 78),Z1326,Z1326⟩,⟨Z2198,Z5688,Z2198,Z2198⟩,⟨Z3326,Z7267,Z3326,Z3326⟩⟩,⟨⟨Z769,(R Z4735 u78 78),Z769,Z769⟩,⟨Z1558,(R Z5280 u107 107),Z1558,Z1558⟩,⟨(R u46 Z2467 46),(R (R Z5801 u107 107) u127 127),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3609,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z4874 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1815 u107 107),(R Z5456 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2800 126),(R (R Z6837 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4231,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z4961 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5626,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z7018 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z583,(R Z4529 u102 102),Z583,Z583⟩,⟨Z1373,(R (R Z5050 u78 78) u127 127),Z1373,Z1373⟩,⟨Z2260,(R Z5706 u127 127),Z2260,Z2260⟩,⟨Z3386,(R (R Z7330 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z807 u78 78),(R Z4773 u102 102),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1604 u127 127),Z5315,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2516 57),Z5825,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,(R (R Z7737 u28 28) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4038,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1049 u29 29),Z4890,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1845,Z5483,Z1845,Z1845⟩,⟨Z2834,(R Z6865 u108 108),Z2834,Z2834⟩⟩,⟨⟨Z436,Z4306,Z436,Z436⟩,⟨(R u84 Z1219 84),(R (R Z4991 u78 78) u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2061,Z5643,Z2061,Z2061⟩,⟨(R u121 Z3059 121),(R (R Z7133 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4622,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1428 84),Z5216,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5731 u102 102) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3471,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),Z4794,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1652,(R Z5352 u102 102),Z1652,Z1652⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5858,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3750,(R Z7762 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R Z7808 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z4834,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R (R Z5389 u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6743,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),(R Z4091 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R Z4929 u78 78),Z1103,Z1103⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z5507 u127 127),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨(R Z2876 u127 127),Z6911,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z515,(R Z4367 u127 127),Z515,Z515⟩,⟨(R u121 Z1277 121),(R (R Z5022 u78 78) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5673 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7244 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4683,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5256,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5751 u102 102) u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3550,(R (R Z7576 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R (R (R Z7838 u52 52) u108 108) u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),(R Z4853 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1765,Z5440,Z1765,Z1765⟩,⟨Z2749,Z6786,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z340 7),Z4195,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z4947 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R Z5604 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2929 u116 116),(R (R Z6969 u52 52) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z557,Z4486,Z557,Z557⟩,⟨(R Z1338 u122 122),(R Z5038 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2210,Z5693,Z2210,Z2210⟩,⟨Z3337,(R (R Z7276 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z774,(R (R Z4740 u78 78) u102 102),Z774,Z774⟩,⟨Z1563,(R Z5291 u127 127),Z1563,Z1563⟩,⟨Z2489,(R (R Z5806 u107 107) u127 127),Z2489,Z2489⟩,⟨Z3615,(R (R Z7641 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z4878,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,(R Z5460 u102 102),Z1819,Z1819⟩,⟨(R u126 Z2813 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4254,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1186,(R (R Z4965 u78 78) u127 127),Z1186,Z1186⟩,⟨(R u71 Z2023 71),Z5630,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R (R (R Z7032 u52 52) u108 108) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4535 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1388,(R Z5054 u78 78),Z1388,Z1388⟩,⟨(R u46 Z2296 46),(R (R Z5719 u102 102) u107 107),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3422,(R (R (R Z7393 u52 52) u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z811,Z4778,Z811,Z811⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5322,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z5837 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,(R (R Z7744 u28 28) u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z189,(R Z4047 u127 127),Z189,Z189⟩,⟨Z1056,Z4894,Z1056,Z1056⟩,⟨(R (R Z1865 u108 108) u116 116),Z5488,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2839,(R (R Z6872 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z446,Z4322,Z446,Z446⟩,⟨(R u84 Z1225 84),(R Z4996 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2074,Z5647,Z2074,Z2074⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7168 u52 52) u108 108) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),Z4639,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1432,(R Z5221 u127 127),Z1432,Z1432⟩,⟨Z2401,(R Z5735 u102 102),Z2401,Z2401⟩,⟨Z3500,(R (R Z7472 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z859,(R Z4802 u102 102),Z859,Z859⟩,⟨Z1656,Z5358,Z1656,Z1656⟩,⟨Z2593,(R Z5862 u127 127),Z2593,Z2593⟩,⟨Z3763,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7821 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R Z4838 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1718,(R Z5396 u127 127),Z1718,Z1718⟩,⟨Z2659,Z6749,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),(R Z4097 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,(R Z4933 u78 78),Z1109,Z1109⟩,⟨(R u46 Z1926 46),Z5590,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6915 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z540,(R Z4434 u107 107),Z540,Z540⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5026 u78 78) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5678 u107 107),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3304 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4698,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5261 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,(R Z5792 u107 107),Z2454,Z2454⟩,⟨Z3568,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R (R Z7846 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z4857 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1782,(R Z5445 u107 107),Z1782,Z1782⟩,⟨Z2758,(R Z6802 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),(R Z4209 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z4951 u78 78) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R Z5617 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6988 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4501,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1355,(R Z5042 u78 78),Z1355,Z1355⟩,⟨Z2215,Z5698,Z2215,Z2215⟩,⟨Z3352,(R (R Z7285 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z791,(R Z4746 u78 78),Z791,Z791⟩,⟨(R Z1579 u29 29),Z5299,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5811 u107 107),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3620,(R Z7690 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4007 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R Z4882 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,(R Z5473 u107 107),Z1825,Z1825⟩,⟨Z2826,(R (R Z6854 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),(R Z4270 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R Z4983 u78 78),Z1198,Z1198⟩,⟨Z2041,Z5634,Z2041,Z2041⟩,⟨(R u57 Z3029 57),Z7046,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4547 u102 102),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1392,(R Z5197 u102 102),Z1392,Z1392⟩,⟨Z2336,(R (R Z5723 u102 102) u107 107),Z2336,Z2336⟩,⟨Z3430,(R Z7419 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z823 1),(R Z4783 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1639,(R Z5341 u102 102),Z1639,Z1639⟩,⟨(R u121 Z2544 121),(R Z5846 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,(R Z7749 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4059 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1067 93),Z4898,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5495,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2850,Z6877,Z2850,Z2850⟩⟩,⟨⟨(R u106 Z470 106),(R Z4334 u107 107),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1235,(R Z5000 u78 78),Z1235,Z1235⟩,⟨(R Z2078 u102 102),(R Z5651 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z7195,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4654,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1437 84),Z5240,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2412,(R Z5739 u102 102),Z2412,Z2412⟩,⟨Z3506,(R (R (R Z7484 u52 52) u108 108) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z873,Z4807,Z873,Z873⟩,⟨(R u1 Z1666 1),(R (R Z5364 u102 102) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5866,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3780,Z7779,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R (R Z7789 u52 52) u116 116),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z4826,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5369 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z5872 u127 127),Z2629,Z2629⟩⟩,⟨⟨Z285,(R Z4071 u78 78),Z285,Z285⟩,⟨Z1082,(R Z4903 u127 127),Z1082,Z1082⟩,⟨Z1897,Z5500,Z1897,Z1897⟩,⟨Z2858,(R (R Z6883 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u106 Z486 106),Z4350,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1251 57),(R (R Z5006 u78 78) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,(R Z5657 u102 102),Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R Z7211 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4666,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1475 93),(R Z5247 u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2423,(R Z5744 u102 102),Z2423,Z2423⟩,⟨Z3527,(R Z7518 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7827 u108 108),Z35⟩,⟨Z910,Z4845,Z910,Z910⟩,⟨(R u106 Z1740 106),(R Z5416 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2664 u116 116),(R Z6760 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4107 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1127,(R Z4939 u78 78),Z1127,Z1127⟩,⟨Z1937,Z5596,Z1937,Z1937⟩,⟨Z2914,Z6939,Z2914,Z2914⟩⟩,⟨⟨Z546,Z4457,Z546,Z546⟩,⟨Z1317,(R Z5031 u78 78),Z1317,Z1317⟩,⟨Z2191,Z5684,Z2191,Z2191⟩,⟨Z3319,Z7262,Z3319,Z3319⟩⟩,⟨⟨Z759,Z4722,Z759,Z759⟩,⟨(R u126 Z1541 126),(R (R Z5267 u102 102) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,(R Z5798 u107 107),Z2461,Z2461⟩,⟨Z3575,(R (R Z7621 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R (R Z7852 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z969,(R Z4871 u107 107),Z969,Z969⟩,⟨Z1794,Z5452,Z1794,Z1794⟩,⟨(R Z2769 u125 125),(R (R Z6827 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4226,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z4958 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z5623 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7002,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z575,(R (R Z4518 u102 102) u107 107),Z575,Z575⟩,⟨(R Z1364 u28 28),(R Z5047 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2251,Z5703,Z2251,Z2251⟩,⟨Z3382,Z7300,Z3382,Z3382⟩⟩,⟨⟨Z804,Z4768,Z804,Z804⟩,⟨Z1585,(R Z5309 u127 127),Z1585,Z1585⟩,⟨(R u57 Z2509 57),Z5820,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7732 u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4026,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4887,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1836,(R Z5479 u107 107),Z1836,Z1836⟩,⟨Z2831,(R (R Z6861 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z427 65),Z4294,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R Z4988 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2049,Z5640,Z2049,Z2049⟩,⟨(R u57 Z3034 57),Z7075,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4614 u107 107),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u84 Z1425 84),Z5210,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5728 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3454,(R Z7446 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),(R Z4790 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1646,Z5347,Z1646,Z1646⟩,⟨Z2560,Z5854,Z2560,Z2560⟩,⟨Z3719,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z7798,(R u1 Z18 1)⟩,⟨Z895,Z4831,Z895,Z895⟩,⟨(R u65 Z1700 65),(R Z5382 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z6731,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),(R (R Z4078 u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4925 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1914,Z5504,Z1914,Z1914⟩,⟨(R Z2873 u127 127),(R Z6907 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z503,Z4362,Z503,Z503⟩,⟨(R u121 Z1271 121),(R (R Z5010 u78 78) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2105 u42 42),(R Z5661 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3231,Z7224,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z733 71),Z4678,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1484 93),Z5252,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2431,(R Z5748 u102 102),Z2431,Z2431⟩,⟨Z3545,(R Z7561 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7831,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R Z4850 u102 102) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1754,Z5436,Z1754,Z1754⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6777 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4115 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z4944 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z5601 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2926 u116 116),(R Z6955 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z551,(R Z4478 u107 107),Z551,Z551⟩,⟨Z1328,(R (R Z5035 u78 78) u127 127),Z1328,Z1328⟩,⟨Z2200,Z5689,Z2200,Z2200⟩,⟨Z3327,(R Z7268 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z770,(R Z4736 u78 78),Z770,Z770⟩,⟨Z1559,(R Z5281 u107 107),Z1559,Z1559⟩,⟨(R u46 Z2469 46),(R Z5802 u107 107),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3610,(R (R Z7630 u52 52) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,⟨(R u84 Z1001 84),(R (R Z4875 u107 107) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1816 u107 107),(R Z5457 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2803 126),Z6838,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4239,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z4962 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5627,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z7019,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z584,(R Z4530 u102 102),Z584,Z584⟩,⟨Z1374,(R Z5051 u78 78),Z1374,Z1374⟩,⟨Z2261,(R Z5707 u127 127),Z2261,Z2261⟩,⟨Z3388,(R Z7356 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z808 u78 78),(R Z4775 u107 107),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1606,(R Z5316 u102 102),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z5827 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z7738 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4039,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1051 93),Z4891,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1848,Z5484,Z1848,Z1848⟩,⟨Z2836,Z6866,Z2836,Z2836⟩⟩,⟨⟨Z440,(R Z4310 u127 127),Z440,Z440⟩,⟨(R u84 Z1220 84),(R (R Z4993 u78 78) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2062,Z5644,Z2062,Z2062⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7154 u108 108),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z657,Z4626,Z657,Z657⟩,⟨(R u84 Z1429 84),Z5218,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5732 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3489,(R (R Z7459 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R Z4798 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1653,(R Z5354 u107 107),Z1653,Z1653⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5859 u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3754,(R (R Z7763 u28 28) u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R (R Z7810 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z4835,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,Z5391,Z1706,Z1706⟩,⟨Z2655,(R Z6744 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),(R Z4093 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,(R Z4930 u78 78),Z1106,Z1106⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5508 u127 127),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R Z2877 u127 127),Z6912,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z519,Z4422,Z519,Z519⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5023 u78 78) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2126 121),(R Z5674 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3301 126),(R (R Z7246 u52 52) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4686,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5257 u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2451 u127 127),(R (R Z5752 u102 102) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3563,(R Z7590 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R (R Z7842 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z4854 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z5441,Z1770,Z1770⟩,⟨Z2751,(R Z6789 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R u7 Z341 7),Z4205,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z4948 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z5605 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2930 u116 116),Z6975,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z561,Z4490,Z561,Z561⟩,⟨(R Z1339 u122 122),(R Z5039 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2212,Z5694,Z2212,Z2212⟩,⟨Z3339,Z7278,Z3339,Z3339⟩⟩,⟨⟨Z775,(R (R Z4742 u78 78) u107 107),Z775,Z775⟩,⟨Z1571,Z5293,Z1571,Z1571⟩,⟨Z2490,(R Z5807 u107 107),Z2490,Z2490⟩,⟨Z3616,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z4879,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1820,(R Z5461 u102 102),Z1820,Z1820⟩,⟨(R u126 Z2816 126),(R Z6845 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4255,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1191,(R Z4979 u78 78),Z1191,Z1191⟩,⟨Z2030,(R Z5631 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R (R Z7036 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4539 u102 102),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1389,(R (R Z5055 u78 78) u127 127),Z1389,Z1389⟩,⟨Z2310,(R (R Z5720 u102 102) u107 107),Z2310,Z2310⟩,⟨Z3425,(R Z7407 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),Z4780,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5324,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z5838,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3663,(R Z7745 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4055 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1058 93),Z4895,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1866 u108 108),Z5489,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2840,(R Z6874 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z452,Z4323,Z452,Z452⟩,⟨(R u84 Z1226 84),(R Z4997 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2075,Z5648,Z2075,Z2075⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7181,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),Z4642,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1433,Z5235,Z1433,Z1433⟩,⟨Z2402,(R Z5736 u102 102),Z2402,Z2402⟩,⟨Z3501,(R Z7475 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z864,(R Z4804 u107 107),Z864,Z864⟩,⟨Z1657,Z5360,Z1657,Z1657⟩,⟨Z2596,Z5863,Z2596,Z2596⟩,⟨Z3775,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7823 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z4840 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1724,Z5403,Z1724,Z1724⟩,⟨(R Z2660 u116 116),Z6753,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4099 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1123,(R Z4934 u78 78),Z1123,Z1123⟩,⟨Z1928,Z5591,Z1928,Z1928⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6925,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u107 107),Z4442,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5027 u78 78) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z5679 u107 107) u127 127),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3305 126),(R Z7254 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4702,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5262 u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u46 Z2455 46),(R Z5793 u107 107),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3569,Z7602,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R (R Z7848 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R (R Z4858 u102 102) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,Z5447,Z1787,Z1787⟩,⟨Z2761,(R Z6808 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),(R Z4211 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z4953 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z5619 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R (R Z6990 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4502,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1358,(R Z5043 u78 78),Z1358,Z1358⟩,⟨Z2247,Z5699,Z2247,Z2247⟩,⟨Z3353,(R Z7287 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z794,(R Z4747 u78 78),Z794,Z794⟩,⟨(R u93 Z1580 93),Z5301,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z5813 u107 107) u127 127),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3633,(R (R Z7693 u28 28) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4014 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4883,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1827,(R Z5474 u107 107),Z1827,Z1827⟩,⟨Z2827,Z6855,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z418 65),(R Z4271 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,(R Z4984 u78 78),Z1202,Z1202⟩,⟨Z2042,Z5635,Z2042,Z2042⟩,⟨(R u57 Z3030 57),(R Z7049 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z599,(R (R Z4551 u102 102) u127 127),Z599,Z599⟩,⟨Z1393,Z5201,Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5724 u102 102) u107 107) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3433,(R (R Z7421 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z825 1),Z4784,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1640,(R Z5343 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z5850,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3694,(R (R Z7750 u28 28) u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z267,(R Z4062 u78 78),Z267,Z267⟩,⟨(R Z1072 u69 69),Z4899,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5496,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2852,(R Z6878 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u106 Z476 106),Z4338,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1239 57),(R (R Z5001 u78 78) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u102 102),(R Z5652 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7198 u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4658,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1438 84),Z5243,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2413,(R Z5740 u102 102),Z2413,Z2413⟩,⟨Z3519,(R (R Z7486 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z882,Z4808,Z882,Z882⟩,⟨(R u1 Z1668 1),(R Z5365 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5868 u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3783,(R (R Z7780 u52 52) u116 116),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30256 ok30256)
