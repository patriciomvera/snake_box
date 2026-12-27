import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 10805829787) (lf 105564659515436) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 1103478675124649996) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941383) (lf 122055186694156) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9740205138888510980100) (lf 119858310512647) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 1035951071677956148) (lf 15369281669) (lf 15369281669)) (node (lf 1477229061188665412) (lf 1130507970812559392) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16175194289) (lf 8191246169420499304480) (lf 16175194289) (lf 16175194289))) (node (node (lf 1319057) (lf 1053928084913078296) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486540) (lf 125358687682646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 712787) (lf 1130514569895690302) (lf 712787) (lf 712787)) (lf 1153058959936815292)) (node (node (lf 18143619768329) (lf 864790094971142196) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 9150621006130030886998) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126021967331868826) (lf 6051252706886319079432) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211559))) (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 10625612834976808763408) (lf 1008923975818592300) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13356277955) (lf 1130496974890811412) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 104463537258516) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1206973497100812292) (lf 1785995) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282355879) (lf 7379562420672666271798) (lf 12282355879) (lf 12282355879)) (node (lf 12175328513094792527882) (lf 1130507971080994852) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023651) (lf 108862791794726) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 9150404799263056248856) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 1130522267014070342) (lf 1761367) (lf 1761367)) (lf 3219847)) (node (node (lf 14563877015) (lf 12886179904) (lf 14563877015) (lf 14563877015)) (node (lf 11437512780695877238806) (lf 8634112179761805312100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926440472734) (lf 7453232278088559411208) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 8412535051706494795828) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15369543875) (lf 1130493676490096662) (lf 15369543875) (lf 15369543875)) (node (lf 1941733) (lf 7969741119849947774998) (lf 1941733) (lf 1941733))) (node (node (lf 647199) (lf 123158188318784) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 1035947773277290550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129755929673868) (lf 1130514568285077542) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147479) (lf 118759067680816) (lf 8121147479) (lf 8121147479))) (node (node (lf 810731505810817156) (lf 8633941001194523066392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62126769446929) (lf 8855401031261475225664) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609976533143) (lf 1130534362850115672) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 87421711769747) (lf 1080973872201597000) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953493657) (lf 1103469878763061256) (lf 12953493657) (lf 12953493657)) (node (lf 15504023779) (lf 104462731952136) (lf 15504023779) (lf 15504023779)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 1035911486239457304) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1008911881727377460) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 1130494776270176282) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192090799) (lf 130851950936086) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695919) (lf 126458870685798) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458404) (lf 15033958464) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 16845717546) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 111063962566726) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118207768879251) (lf 8634103130781108699160) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686353) (lf 8634040106774604464200) (lf 16174686353) (lf 16174686353)) (node (lf 8120901657) (lf 7969624018563054534664) (lf 8120901657) (lf 8120901657)) (lf 3408153)) (node (node (lf 720662262378037388) (lf 1080990364876013670) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211759) (lf 1103500665089097736) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099008066820260036) (lf 7969669056758351577100) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490133)))) (node (node (node (node (lf 548869) (lf 3457387) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 15033794604) (lf 10671579287) (lf 10671579287)) (node (lf 12953575585) (lf 1130512367516958732) (lf 12953575585) (lf 12953575585)) (node (lf 1108016365720846534) (lf 82473304375316) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13490135177) (lf 963869285364187188) (lf 13490135177) (lf 13490135177)) (node (lf 8412526040113556504708) (lf 8855473082258443518004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270279) (lf 1130514567882424352) (lf 14564270279) (lf 14564270279)) (node (lf 974931) (lf 118757993938976) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 7084324427007554584600) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 1835226) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 16443228222) (lf 14430134467) (lf 14430134467)) (lf 210014640521278)) (node (node (lf 48929945329673) (lf 1053941279321047092) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170901) (lf 126458871365734) (lf 12148170901) (lf 12148170901)) (node (lf 6376054863) (lf 7969714090555602108424) (lf 6376054863) (lf 6376054863)) (lf 3162411))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 123159933452332) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 1130507970007253012) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023324234498250) (lf 8781541973183208931348) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293049477) (lf 1835147) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637157) (lf 8486367065097252634678) (lf 11879637157) (lf 11879637157)) (node (lf 15772246211) (lf 1130512369127571492) (lf 15772246211) (lf 15772246211)) (node (lf 2056403) (lf 7969786166841337839658) (lf 2056403) (lf 2056403))) (node (node (lf 3556941843) (lf 14630977560) (lf 3556941843) (lf 3556941843)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 16845946950) (lf 52232641470487) (lf 52232641470487)) (lf 3293443)) (node (node (lf 119307280490633) (lf 1835164) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292311) (lf 9150666049822886068324) (lf 12819292311) (lf 12819292311)) (node (lf 17248821471) (lf 6494019600652427411464) (lf 17248821471) (lf 17248821471)) (lf 3473717))) (node (node (node (lf 2483200005) (lf 117656804573195) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 105565196386356) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 1130507970141470742) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 8191210135125922136086) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 123159664713814) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 1117015865104990262) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 16845684774) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 111063425695806) (lf 974903) (lf 974903))) (node (node (lf 30238247673875) (lf 8633977029991542095896) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491191824) (lf 1053962172457893952) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076770979996205891734) (lf 16443621486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 711654513434574986) (lf 1053959971018719318) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581209) (lf 1103473177297993736) (lf 1581209) (lf 1581209)) (node (lf 15772475619) (lf 8781532959386884407304) (lf 15772475619) (lf 15772475619)) (lf 3162439))) (node (node (node (lf 188423) (lf 98966516621364) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 9150449850652492824628) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 1130511268944838682) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080995317913796814) (lf 7969732118148251156512) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2214731789) (lf 1080989262411497483) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 131954281152576) (lf 103915728511147) (lf 103915728511147)) (node (lf 1974479) (lf 1103490772168654896) (lf 1974479) (lf 1974479)) (node (lf 1153058410315284696) (lf 122059079008326) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 100615985488019) (lf 9150620972045170425880) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 8634112164368642523208) (lf 3557187619) (lf 3557187619)) (node (lf 123709622509721) (lf 7969660047360073564168) (lf 123709622509721) (lf 123709622509721)) (lf 3244315)) (node (node (lf 846764701413179532) (lf 6715425585324827770924) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228309023) (lf 16442785800) (lf 4228309023) (lf 4228309023)) (node (lf 1099008066820014244) (lf 8191075021639542636556) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 131952938975276) (lf 14966579351) (lf 14966579351)) (node (lf 12953460897) (lf 16845471756) (lf 12953460897) (lf 12953460897)) (node (lf 1108016365720617126) (lf 87970862596116) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 352267) (lf 864791188308672523) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 16442982432) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 104464611000356) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 8855211858086892765208) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 16107913328) (lf 3154468903) (lf 3154468903)) (node (lf 981902380672499858) (lf 1130512371275055172) (lf 981902380672499858) (lf 981902380672499858)) (lf 17249018049)) (node (node (lf 84122774184073) (lf 864791194482769974) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857884217955877012) (lf 1053967671760863332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195727) (lf 7305649318299359805448) (lf 123710025195727) (lf 123710025195727)) (lf 3375405))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 106113677893785) (lf 9150611975841031946284) (lf 106113677893785) (lf 106113677893785)) (node (lf 8338874188302428700867) (lf 1130514567077117972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444022773874507946) (lf 130851816718356) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 6346382602072256233604) (lf 16107044871) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450149) (lf 8486403093894271664182) (lf 1450149) (lf 1450149)) (node (lf 8634058124478159274122) (lf 16443015204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 108863060230186) (lf 1728691) (lf 1728691))) (node (node (lf 86321931657363) (lf 128653061865496) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110882003) (lf 16443326538) (lf 122610110882003) (lf 122610110882003)) (lf 3514795)) (node (node (lf 14563942553) (lf 16644276344) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 9150666053121420951658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821409) (lf 93467615510536) (lf 17248821409) (lf 17248821409)) (lf 3408183))) (node (node (node (lf 10000343173) (lf 85772108652568) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1103500666028621846) (lf 56629748359235) (lf 56629748359235)) (node (lf 7584211023) (lf 8781532967083465801750) (lf 7584211023) (lf 7584211023))) (node (node (lf 1302667) (lf 1035945568885194763) (lf 1302667) (lf 1302667)) (node (lf 1053937981860438154) (lf 9150611981338590085174) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695947) (lf 1130507971483648042) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 8191246189211708604484) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447049751) (lf 8486466127796380549144) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 1117015865776078912) (lf 12953460911) (lf 12953460911)) (node (lf 5973401673) (lf 5903588682303826657288) (lf 5973401673) (lf 5973401673)) (lf 3326223)) (node (node (lf 88521223397525) (lf 136354072854648) (lf 88521223397525) (lf 88521223397525)) (node (lf 1116998272919437464) (lf 1130500272620437512) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15772442787) (lf 8781541966586139164680) (lf 15772442787) (lf 15772442787)) (lf 3342663))) (node (node (node (lf 1237127) (lf 15033663627) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 9150485879449511854132) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 1130525562596212762) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080995317645164718) (lf 91270202834976) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288604689) (lf 1117021359777448042) (lf 3288604689) (lf 3288604689)) (node (lf 103915460059277) (lf 15034024008) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646737) (lf 1130522265537675312) (lf 1646737) (lf 1646737)) (node (lf 2056429) (lf 130856380121176) (lf 2056429) (lf 2056429))) (node (node (lf 7895918115861830975622) (lf 810742501396086828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 1080983771698561110) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454570696) (lf 7010438362724686807048) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3211553)) (node (node (lf 4228128799) (lf 100067101294636) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550622) (lf 1130485979237498892) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808136231) (lf 7969759128750899150860) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 8412580083304722071596) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294659) (lf 1130491477332590612) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 93468420816916) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 13422362631) (lf 1400971) (lf 1400971)) (node (lf 10847144912193109417990) (lf 126456051843126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 1103475378200330276) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 104464745218086) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 7379517368183718068248) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 15705309290) (lf 7449468967) (lf 7449468967)) (node (lf 729109) (lf 16443277380) (lf 729109) (lf 729109)) (lf 1157561459784024256)) (node (node (lf 10805780631) (lf 1026920781068402742) (lf 10805780631) (lf 10805780631)) (node (lf 65424633159703) (lf 1080992568060018794) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245099679) (lf 6272640657369000624136) (lf 122610245099679) (lf 122610245099679)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 123708011454621) (lf 9150666019036560490540) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778593349) (lf 16845537300) (lf 6778593349) (lf 6778593349)) (node (lf 15906726061) (lf 7969714098252183502870) (lf 15906726061) (lf 15906726061))) (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (node (lf 96768164659336) (lf 8486466144289054965814) (lf 96768164659336) (lf 96768164659336)) (node (lf 13624713357) (lf 1130500274633703462) (lf 13624713357) (lf 13624713357)) (node (lf 2007221) (lf 7969876242132420296752) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626117) (lf 7896071238244798824472) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446959) (lf 8633977051981774651456) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110881943) (lf 1130525566756962392) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 1270031589404983306) (lf 1026926278626541632) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953510041) (lf 1130484879457419272) (lf 12953510041) (lf 12953510041)) (node (lf 7181475939) (lf 96766150443016) (lf 7181475939) (lf 7181475939)) (lf 3244351))) (node (node (node (lf 11074117765) (lf 900803497418096664) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 136351522422836) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 16845553686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960495) (lf 8191327228716233981974) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433735) (lf 128657491288170) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 9150639002936354357302) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1103500667370799146) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 118760409858116) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279848181766) (lf 123159933288472) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16174686381) (lf 8855473088855513284672) (lf 16174686381) (lf 16174686381)) (node (lf 48934106505241) (lf 6493884492663606050824) (lf 48934106505241) (lf 48934106505241)) (lf 3227927)) (node (node (lf 103914386186389) (lf 136354475507832) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 1103490769484300296) (lf 12685058221) (lf 12685058221)) (node (lf 195719848542244) (lf 8781623031379431981064) (lf 195719848542244) (lf 195719848542244)) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 810742494416699403) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185285) (lf 9150548929844295155764) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 1130493677161185312) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713584) (lf 7969876233336327274528) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187981) (lf 900805697582202904) (lf 1187981) (lf 1187981)) (node (lf 130303739076749) (lf 131954818023496) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079625) (lf 1103512762401538096) (lf 16175079625) (lf 16175079625)) (lf 2105533)) (node (node (lf 1253401) (lf 1053936881274535980) (lf 1253401) (lf 1253401)) (node (lf 819754100241744018) (lf 8486529212276024311894) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9150593986187843141784) (lf 82472499068936) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195173)) (node (node (lf 6375596059) (lf 981884785868062764) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1130493675819008012) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 7969885229540465754124) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457381))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 109962706092076) (lf 10805829783) (lf 10805829783)) (node (lf 12953575613) (lf 1130500272888872972) (lf 12953575613) (lf 12953575613)) (node (lf 135805726941351) (lf 7010438369321756573716) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9740205143287027277830) (lf 1080958476085460999) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229502117) (lf 1117015864970772532) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460469257547055112) (lf 1130511269347491872) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175177905) (lf 108862389141536) (lf 16175177905) (lf 16175177905))) (node (node (lf 1450129) (lf 1080949682677350424) (lf 1450129) (lf 1450129)) (node (lf 8707709974640019669132) (lf 126458199326806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 679955) (lf 1103500668712976446) (lf 679955) (lf 679955)) (lf 7449862207)) (node (node (lf 48930482233367) (lf 900818891990171700) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347742228) (lf 8855491115348650704982) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331803290) (lf 6125039683181291503624) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3227943))) (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 88521357631641) (lf 8412679162496524402732) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624713411) (lf 1103478675661520916) (lf 13624713411) (lf 13624713411)) (node (lf 131407546245347) (lf 107762072190996) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 9887652990688889487364) (lf 1835015) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15503581351) (lf 7896071254737473241142) (lf 15503581351) (lf 15503581351)) (node (lf 14698537163) (lf 1103489671851704356) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 8191327237512327004198) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 1103503967784779846) (lf 52232775721031) (lf 52232775721031)) (lf 3227907)) (node (node (lf 88520954912905) (lf 13423050824) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503480342) (lf 8855473108646722584676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1004422578034032798) (lf 7969741112153366380552) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375413))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 8486322028001467220020) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 1130494776001740822) (lf 15369576645) (lf 15369576645)) (node (lf 15906676909) (lf 8191102048734865047574) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 123158725189704) (lf 647215) (lf 647215)) (node (lf 10994736874783047434250) (lf 1053962171786805302) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 1103500667102363686) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 107764890763326) (lf 8121147447) (lf 8121147447))) (node (node (lf 810733704834072708) (lf 9150449835259330035736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11215908654132681342992) (lf 9150548936441364922432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571270) (lf 16443490398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301)) (node (node (lf 120407194837147) (lf 1117002669220626504) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688373) (lf 1130491476527284232) (lf 16711688373) (lf 16711688373)) (node (lf 15772459235) (lf 7453367386077380771848) (lf 15772459235) (lf 15772459235)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 1053925882802143239) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275619) (lf 8412580087702768582708) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393167559) (lf 1130496975293464602) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507192058063) (lf 8191210137324945391642) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600842271574581133446) (lf 136354475335800) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 125357211287616) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 1130534359763107882) (lf 16040845519) (lf 16040845519)) (node (lf 25233924184) (lf 8191327255104513048646) (lf 25233924184) (lf 25233924184))) (node (node (lf 100615985504407) (lf 8855464059666025971736) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 9150548940839411433544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426767385) (lf 8190984947447971807240) (lf 66526426767385) (lf 66526426767385)) (lf 3424537)) (node (node (lf 846764701413228692) (lf 1080992563899269226) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356211743) (lf 1130522262853320712) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099008066820260004) (lf 82472767504396) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539285)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (node (lf 12953559217) (lf 1130514566540247052) (lf 12953559217) (lf 12953559217)) (node (lf 1108016365720846502) (lf 7305631310497920057364) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7379382255801213173892) (lf 1116991672963498036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 9150620987438333214772) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1103500666699710496) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 7969759141945038684196) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 7379472332187444281368) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 15302606948) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 16845881406) (lf 14430134419) (lf 14430134419)) (lf 210014103650366)) (node (node (lf 48930482233353) (lf 1080962877085319220) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058213) (lf 128657894621290) (lf 12685058213) (lf 12685058213)) (node (lf 6376054815) (lf 8191075019440519381000) (lf 6376054815) (lf 6376054815)) (lf 3195179))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 123705863954585) (lf 1053962171115716652) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161600707) (lf 1103489670777962516) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498218) (lf 111060607123476) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10537246853) (lf 15301640203) (lf 10537246853) (lf 10537246853)) (node (lf 1368229) (lf 8633941017687197483062) (lf 1368229) (lf 1368229)) (node (lf 15772377291) (lf 1130514568150859812) (lf 15772377291) (lf 15772377291)) (node (lf 2056371) (lf 7969849217236121141290) (lf 2056371) (lf 2056371))) (node (node (lf 3556974613) (lf 15033630744) (lf 3556974613) (lf 3556974613)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1130534361642156102) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 14563877013) (lf 15302099044) (lf 14563877013) (lf 14563877013)) (node (lf 16577454263) (lf 8855491124144743727206) (lf 16577454263) (lf 16577454263)) (node (lf 15101321377) (lf 7305676339897124077576) (lf 15101321377) (lf 15101321377)) (lf 3506485))) (node (node (node (lf 4630683653) (lf 15033491467) (lf 4630683653) (lf 4630683653)) (node (lf 3422871587) (lf 109963242962996) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 1103489670912180246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211051) (lf 104463671476246) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302673) (lf 123159664746582) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 8486529194683838267446) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989319) (lf 1130534359494672422) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 8191327250706466537534) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 9150485864056349065240) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124835161333678096) (lf 1080983770222166080) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061472918) (lf 16846274670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 981871590655615114) (lf 1080981568782991446) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2040001) (lf 1130494775062216712) (lf 2040001) (lf 2040001)) (node (lf 15504007363) (lf 7969885227341442498568) (lf 15504007363) (lf 15504007363)) (lf 3211591))) (node (node (node (lf 319495) (lf 1277963) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 7896107282434980642868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023109831) (lf 1130512368456482842) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080995317913796782) (lf 90170691190816) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473613) (lf 1117018061242564708) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 136352327729216) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101190345) (lf 1130512369932877872) (lf 15101190345) (lf 15101190345)) (node (lf 2056427) (lf 130855172161606) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 8855491081263790243864) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187603) (lf 8855473093253559795784) (lf 3557187603) (lf 3557187603)) (node (lf 136903762043081) (lf 8191020976244990836744) (lf 136903762043081) (lf 136903762043081)) (lf 3277083)) (node (node (lf 1302559) (lf 7896017206044386557996) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 16845438984) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 87970325725196) (lf 1892455) (lf 1892455)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 17248559281) (lf 1130534357749841932) (lf 17248559281) (lf 17248559281)) (node (lf 9076870067985174806694) (lf 7305658332095684329492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 963870384875814966) (lf 614411) (lf 614411)) (node (lf 10846928735012479320070) (lf 14631223350) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502109321) (lf 16845635616) (lf 119310502109321) (lf 119310502109321)) (node (lf 1666396739890462770) (lf 108862657576996) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 9150359763266782461976) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 16644784248) (lf 4228243499) (lf 4228243499)) (node (lf 680005) (lf 1103500669115629636) (lf 680005) (lf 680005)) (lf 17248952545)) (node (node (lf 10268893333) (lf 900819991501799478) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 1080989269525135460) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 7453223270889304653832) (lf 123710025195679) (lf 123710025195679)) (lf 3391789))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 8634112148975479734316) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 1103500665894404116) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 7010456384819777716246) (lf 16175177963) (lf 16175177963))) (node (node (lf 139271) (lf 16107044875) (lf 139271) (lf 139271)) (node (lf 11879620745) (lf 8855337975369133785142) (lf 11879620745) (lf 11879620745)) (node (lf 1663173) (lf 16845668388) (lf 1663173) (lf 1663173)) (node (lf 9224480056518695862450) (lf 118758665027626) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626131) (lf 131951596797976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 7896107289032050409536) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 16845979722) (lf 119311441748167) (lf 119311441748167)) (lf 3547567)) (node (node (lf 14563877001) (lf 900825489059938368) (lf 14563877001) (lf 14563877001)) (node (lf 1499317) (lf 1103458883646619656) (lf 1499317) (lf 1499317)) (node (lf 1153045214564909216) (lf 7010555456314998652936) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 819738704125280280) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1130522263792844822) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960551) (lf 7969885235038023893014) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433739) (lf 1117010364392734806) (lf 1433739) (lf 1433739)) (node (lf 1053936882281627786) (lf 8634112154473037873206) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695943) (lf 1130511270018580522) (lf 1695943) (lf 1695943)) (node (lf 16712130775) (lf 108864805060676) (lf 16712130775) (lf 16712130775))) (node (node (lf 84022336846697872777953286) (lf 8634040080386325397528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 8855464081656258527296) (lf 16174686383) (lf 16174686383)) (node (lf 8120901719) (lf 6051162634893771505672) (lf 8120901719) (lf 8120901719)) (lf 3195157)) (node (node (lf 88521223397517) (lf 126458870857830) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 1103486371437723656) (lf 12953559221) (lf 12953559221)) (node (lf 8634112179769926238370) (lf 111059801817096) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424585))) (node (node (node (lf 1368199) (lf 126454307012615) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 1008923976355463220) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 16442933274) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1076488969238724782) (lf 93469226123296) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731940489) (lf 774704908015599640) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 125357748158536) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974497) (lf 1130525564072607792) (lf 1974497) (lf 1974497)) (node (lf 2056381) (lf 130856782774366) (lf 2056381) (lf 2056381))) (node (node (lf 7896026202252887867526) (lf 819749700650844204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 1026943874704900182) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905540248) (lf 7305586267904576503816) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244321)) (node (node (lf 6375612447) (lf 7084369473998944649260) (lf 6375612447) (lf 6375612447)) (node (lf 105565935485086) (lf 1130488178260787212) (lf 105565935485086) (lf 105565935485086)) (node (lf 65427854647335) (lf 7969786150348663422988) (lf 65427854647335) (lf 65427854647335)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 35736342700049) (lf 8855301941074556616748) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730115) (lf 1103472078591655956) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 7010555462912068419604) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1663115) (lf 13422878792) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 128655075131446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1486230763019452426) (lf 1130496975964553252) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007251) (lf 7969876236634862157862) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 7896026202248525037592) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 16107962480) (lf 7449600047) (lf 7449600047)) (node (lf 5973254165) (lf 1130534361507938372) (lf 5973254165) (lf 5973254165)) (lf 3162371)) (node (node (lf 119307817394327) (lf 1035927980323160118) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579116744491030) (lf 1053968771675144294) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008928926708973774) (lf 6494001586253917896712) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211569))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 7084274890716363292816) (lf 100067638165556) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6778560517) (lf 1130534358286712852) (lf 6778560517) (lf 6778560517)) (node (lf 16175177957) (lf 8191075027137100775446) (lf 16175177957) (lf 16175177957))) (node (node (lf 385035) (lf 16643981323) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 8855401025763917086774) (lf 1400875) (lf 1400875)) (node (lf 1941701) (lf 1130507971215212582) (lf 1941701) (lf 1941701)) (node (lf 2023543) (lf 107763951239216) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 981890282084106264) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605713) (lf 8412679173491640680512) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415303) (lf 16443441240) (lf 135804250415303) (lf 135804250415303)) (lf 3227913)) (node (node (lf 1270031589404983306) (lf 1035933477881299008) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1499289) (lf 1103464381204840456) (lf 1499289) (lf 1499289)) (node (lf 7181492323) (lf 7305766411889671651336) (lf 7181492323) (lf 7181492323)) (lf 3309887))) (node (node (node (lf 13221601413) (lf 963853892201398296) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 7379562419573154644020) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1130534358420930582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 118757322850326) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695879) (lf 128657491320938) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 109964048269376) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1130522265135022122) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 122058944790596) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 1026943870544150552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 8855491103254022799424) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 7231754255613330292744) (lf 66526426882073) (lf 66526426882073)) (lf 3277079)) (node (node (lf 88521223348365) (lf 1080989265364385892) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 1130512367248523272) (lf 12685058205) (lf 12685058205)) (node (lf 1603336999258325028) (lf 122054918258696) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260747))) (node (node (node (lf 40133852274697) (lf 819749693805658123) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369347237) (lf 123159933517876) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 1130494776672829472) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713584) (lf 107762877497376) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805715081) (lf 119857237655576) (lf 10805715081) (lf 10805715081)) (node (lf 6936768500368374268044) (lf 136352864600136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101141137) (lf 1130534360165761072) (lf 15101141137) (lf 15101141137)) (lf 2007277)) (node (node (lf 18143619768341) (lf 1116987276057837612) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 8634103164865969160278) (lf 1482805) (lf 1482805)) (node (lf 1117015867454455960) (lf 7305604282303086018568) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3227941)) (node (node (lf 4228112407) (lf 8486322023603420708908) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1130494775330652172) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 108861046964236) (lf 131407143526599) (lf 131407143526599)) (lf 3539301))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 117659287601196) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421873) (lf 1130507969470382092) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 7969669061156398088212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13490004101) (lf 1116987274916986924) (lf 13490004101) (lf 13490004101)) (node (lf 125905692565637) (lf 8486529193584326639668) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188648968) (lf 1103490771094913056) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 17248952497) (lf 8781541979780278698016) (lf 17248952497) (lf 17248952497))) (node (node (lf 1204243) (lf 1116978479696379928) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 128657222615126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151171) (lf 1130522266477199422) (lf 5839151171) (lf 5839151171)) (lf 210014640652382)) (node (node (lf 48929945346057) (lf 963869286773473332) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058227) (lf 9150639020528540401750) (lf 12685058227) (lf 12685058227)) (node (lf 1126020317460381850) (lf 7010483398720960593928) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260711))) (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 8855401020266358947884) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 1130500273425743892) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962027) (lf 7969885233938512265236) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1206988890263601156) (lf 1835143) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15503646887) (lf 981890284097372214) (lf 15503646887) (lf 15503646887)) (node (lf 15772278987) (lf 1130511269615927332) (lf 15772278987) (lf 15772278987)) (node (lf 2023603) (lf 118758396592166) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1130525565549002822) (lf 52232775720983) (lf 52232775720983)) (lf 3252619)) (node (node (lf 10805780629) (lf 14362574934) (lf 10805780629) (lf 10805780629)) (node (lf 12282388631) (lf 8855491123045232099428) (lf 12282388631) (lf 12282388631)) (node (lf 15101321433) (lf 8191102041038283653128) (lf 15101321433) (lf 15101321433)) (lf 3391797))) (node (node (node (lf 2483134469) (lf 83571943604235) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 8855256909476329340980) (lf 2617548835) (lf 2617548835)) (node (lf 13490495621) (lf 1130496975025029142) (lf 13490495621) (lf 13490495621)) (node (lf 1941677) (lf 91269531746326) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590002182) (lf 1117002667811340360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96218878664867) (lf 1026943872557416502) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 1130525563401519142) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 7969885257028256448574) (lf 974951) (lf 974951))) (node (node (lf 810733705035423876) (lf 7896107267041817853976) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11216124835161333678124) (lf 123159933616192) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8191327264458147414166) (lf 16846143582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453)) (node (node (lf 120407060603027) (lf 1026938373254447190) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482905) (lf 1103472077786349576) (lf 1482905) (lf 1482905)) (node (lf 15369789635) (lf 8191237149027105013768) (lf 15369789635) (lf 15369789635)) (lf 3522881))) (node (node (node (lf 1105927) (lf 1053925882802143243) (lf 1105927) (lf 1105927)) (node (lf 29140078338053) (lf 8486367063997741006900) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023060679) (lf 1130500273828397082) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407411994831) (lf 108861986488346) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187857) (lf 136354475368568) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 126456722931776) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695945) (lf 1130507971886301232) (lf 1695945) (lf 1695945)) (node (lf 16712130777) (lf 118760544075846) (lf 16712130777) (lf 16712130777))) (node (node (lf 118208171548823) (lf 9150611964845915668504) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 1053962172994764872) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 76974940848136) (lf 123709622509769) (lf 123709622509769)) (lf 3490073)) (node (node (lf 846764701413228684) (lf 1117021360918298730) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592311) (lf 1103503963624030216) (lf 4362592311) (lf 4362592311)) (node (lf 1099004218327990436) (lf 6493974566855176880140) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359063)))) (node (node (node (node (lf 548871) (lf 3375473) (lf 548871) (lf 548871)) (node (lf 14966579355) (lf 126455380754476) (lf 14966579355) (lf 14966579355)) (node (lf 12953559201) (lf 1130525561656688652) (lf 12953559201) (lf 12953559201)) (node (lf 1071983720075411622) (lf 7969714097152671875092) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 106507) (lf 12214951990) (lf 106507) (lf 106507)) (node (lf 30239724199971) (lf 105565330604086) (lf 30239724199971) (lf 30239724199971)) (node (lf 119310502125705) (lf 1130522264463933472) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 7969786163542802956324) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 7895981166252251250712) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 15436824678) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1130534361105285182) (lf 14698569923) (lf 14698569923)) (lf 17249018097)) (node (node (lf 10330573015638421454868) (lf 1116991674104348724) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12685058197) (lf 131956429504624) (lf 12685058197) (lf 12685058197)) (node (lf 1576312102153994270) (lf 87970057289736) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3260715))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 123708011454623) (lf 1080983768879988780) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 1103490770289606676) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234301610) (lf 118757188632596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988677) (lf 15435874315) (lf 11610988677) (lf 11610988677)) (node (lf 1450151) (lf 8855301946572114755638) (lf 1450151) (lf 1450151)) (node (lf 129207314800843) (lf 1103500666968145956) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 104465013653546) (lf 1859795) (lf 1859795))) (node (node (lf 3556941829) (lf 125354526933016) (lf 3556941829) (lf 3556941829)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1130522267282505802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251)) (node (node (lf 10805780617) (lf 15704752234) (lf 10805780617) (lf 10805780617)) (node (lf 12282290327) (lf 9150639029324633423974) (lf 12282290327) (lf 12282290327)) (node (lf 17248821465) (lf 7453250292487068925960) (lf 17248821465) (lf 17248821465)) (lf 3522869))) (node (node (node (lf 4630814725) (lf 126452897726475) (lf 4630814725) (lf 4630814725)) (node (lf 6644097059) (lf 14631206964) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 7969876227838769135638) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433745) (lf 1026938371845161046) (lf 1433745) (lf 1433745)) (node (lf 783720904639398026) (lf 8634103147273783115830) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 1103478677137915946) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 118760007204926) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 1008923974476415000) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124835161333661712) (lf 1026943873228505152) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 981870491076804746) (lf 15034171548) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711688345) (lf 1130496974085505032) (lf 16711688345) (lf 16711688345)) (node (lf 15504007331) (lf 8191246156226359771144) (lf 15504007331) (lf 15504007331)) (lf 3227975))) (node (node (node (lf 581639) (lf 1278091) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 981894682009731124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7896134315035445444742) (lf 1130514567479771162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855513644349823500462) (lf 7305658338692754096160) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731785) (lf 1080992560946429959) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 117661166649416) (lf 103915460059301) (lf 103915460059301)) (node (lf 1843401) (lf 1130514568956166192) (lf 1843401) (lf 1843401)) (node (lf 2056411) (lf 118760812511306) (lf 2056411) (lf 2056411))) (node (node (lf 118209782210711) (lf 9150638986443679940632) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 8855491107652069310536) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930377) (lf 81372987424776) (lf 136904298930377) (lf 136904298930377)) (lf 3293467)) (node (node (lf 2214846491) (lf 8412526040109193527340) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 1130534357481406472) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365607) (lf 7969732107153134878732) (lf 61029808365607) (lf 61029808365607)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 8191210140627843104918) (lf 981890283426283564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595480224) (lf 1130485979774369812) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925227) (lf 8191102047635353419796) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 123157517230134) (lf 1155211) (lf 1155211)) (node (lf 10847144907794593103878) (lf 15033876534) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270217) (lf 1130534359092019232) (lf 14564270217) (lf 14564270217)) (node (lf 2023669) (lf 118758262374436) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 15302656100) (lf 7449468971) (lf 7449468971)) (node (lf 679957) (lf 1130522266879852612) (lf 679957) (lf 679957)) (lf 17248952513)) (node (node (lf 119307280507029) (lf 963870386285101110) (lf 119307280507029) (lf 119307280507029)) (node (lf 30239992635415) (lf 1053968771272491110) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025162911) (lf 7969732104954111623176) (lf 123710025162911) (lf 123710025162911)) (lf 3440941))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 8855473077860397006892) (lf 106113677893777) (lf 106113677893777)) (node (lf 4899512387) (lf 1130525562193559572) (lf 4899512387) (lf 4899512387)) (node (lf 15906726117) (lf 8191048005539336503318) (lf 15906726117) (lf 15906726117))) (node (node (lf 253969) (lf 16107266160) (lf 253969) (lf 253969)) (node (lf 1351817) (lf 1008923976489680950) (lf 1351817) (lf 1351817)) (node (lf 1941707) (lf 1130534359360454692) (lf 1941707) (lf 1941707)) (node (lf 2040053) (lf 7969849220534656024624) (lf 2040053) (lf 2040053))) (node (node (lf 86321931657349) (lf 136349643374616) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416622125) (lf 1008916280579260480) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441748119) (lf 1130534361910591562) (lf 119311441748119) (lf 119311441748119)) (lf 3383707)) (node (node (lf 7969714099905612644488) (lf 963875883843240000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711606453) (lf 1130480481410842632) (lf 16711606453) (lf 16711606453)) (node (lf 1859683) (lf 7231916385199915925512) (lf 1859683) (lf 1859683)) (lf 3522871))) (node (node (node (lf 13221568645) (lf 10201653272) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 128654940913716) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 1130525562327777302) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833839) (lf 8191246163922941165590) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 15034171531) (lf 1695883) (lf 1695883)) (node (lf 1053937981793255562) (lf 8855473083357955145782) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1827023) (lf 1130512369530224682) (lf 1827023) (lf 1827023)) (node (lf 16577781975) (lf 7969903274725300846660) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 8855401009271242670104) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 9150611986836148224064) (lf 12953460909) (lf 12953460909)) (node (lf 5973401625) (lf 6124949611188743929864) (lf 5973401625) (lf 5973401625)) (lf 3162391)) (node (node (lf 103914654638235) (lf 128657894113386) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 1130507969201946632) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 8191327221019652587528) (lf 1876069) (lf 1876069)) (lf 3457353))) (node (node (node (lf 1630343) (lf 126454307283046) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 8412679166894570913844) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 16845586458) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 96767761055776) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 819740904289386520) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511117) (lf 126457259802696) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843345) (lf 16443113520) (lf 1843345) (lf 1843345)) (lf 2105589)) (node (node (lf 7896026205551489900678) (lf 11544002604) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388643) (lf 1053965472469172310) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570648) (lf 7969669054559328321544) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3277089)) (node (node (lf 2080595991) (lf 7379517379178834346028) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 1130491476795719692) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 104463000387596) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 10625612834976808763408) (lf 1008916279237083180) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5570601027) (lf 1130494775867523092) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098538) (lf 96766955749396) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155085) (lf 1785991) (lf 1155085) (lf 1155085)) (node (lf 12282290339) (lf 131953610063926) (lf 12282290339) (lf 12282290339)) (node (lf 12175328513094792527882) (lf 1103478676735262756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007219) (lf 107763280150566) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1008906382290108440) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 16644833400) (lf 11879702699) (lf 11879702699)) (node (lf 565269) (lf 1130514570432561222) (lf 565269) (lf 565269)) (lf 3187075)) (node (node (lf 10268893321) (lf 1053942378832674870) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578662) (lf 1080990369439416422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708973726) (lf 7231871349203642138632) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 8264866511433774596240) (lf 7084369478396991160372) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13490495683) (lf 1130488178931875862) (lf 13490495683) (lf 13490495683)) (node (lf 1974509) (lf 87970996813846) (lf 1974509) (lf 1974509))) (node (node (lf 647175) (lf 16644137080) (lf 647175) (lf 647175)) (node (lf 58827026571307) (lf 9150548930943806783542) (lf 58827026571307) (lf 58827026571307)) (node (lf 1613965) (lf 1130511269750145062) (lf 1613965) (lf 1613965)) (node (lf 991351) (lf 7969885249331675054128) (lf 991351) (lf 991351))) (node (node (lf 702645114753925252) (lf 1008911879848329240) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62126769446957) (lf 8486466149786613104704) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 16846094424) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 155033153003530) (lf 119860190478408) (lf 155033153003530) (lf 155033153003530)) (node (lf 2039991) (lf 1130485978969063432) (lf 2039991) (lf 2039991)) (node (lf 7181459523) (lf 7969849198544423469064) (lf 7181459523) (lf 7181459523)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 123155503964184) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 7896071253637961613364) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 1130491477735243802) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 8781623039076013375510) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433759) (lf 131956025982983) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 117660629778496) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1130525563669954602) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 130855037943876) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 87421443301523) (lf 1117015863091724312) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460881) (lf 1008923977697640520) (lf 12953460881) (lf 12953460881)) (node (lf 8120901705) (lf 7305541231908302716936) (lf 8120901705) (lf 8120901705)) (lf 3293463)) (node (node (lf 103914654638229) (lf 1117018062383415396) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 1103492968507588616) (lf 12684992669) (lf 12684992669)) (node (lf 195719848296484) (lf 130851011411976) (lf 195719848296484) (lf 195719848296484)) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 11543085067) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 1026940573888315444) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 1130496975696117792) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696987696) (lf 8781532972581023940640) (lf 24696987696) (lf 24696987696))) (node (node (lf 1187977) (lf 1026906487148806168) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 14631485526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069697294480) (lf 1130511271360757822) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 2007229)) (node (node (lf 13745439023113) (lf 819754098697355316) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 8855464093750886432854) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066907) (lf 7969687068957837836296) (lf 122610245066907) (lf 122610245066907)) (lf 3309861)) (node (node (lf 6375596055) (lf 8633895976193365557292) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 1103475376589717516) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 111060070252556) (lf 131407143526567) (lf 131407143526567)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 14631141420) (lf 14966595743) (lf 14966595743)) (node (lf 12953575601) (lf 1103490769752735756) (lf 12953575601) (lf 12953575601)) (node (lf 135805189808295) (lf 8191029990041315360788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13490069641) (lf 12080021515) (lf 13490069641) (lf 13490069641)) (node (lf 125906229436549) (lf 8855464075059188760628) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 1130512368859136032) (lf 13490512069) (lf 13490512069)) (node (lf 1153054011731837104) (lf 8191327234213792120864) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1130525565012131902) (lf 14698602707) (lf 14698602707)) (lf 210014640652350)) (node (node (lf 18143619751945) (lf 1035926880811532340) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170917) (lf 9150666042126304673878) (lf 12148170917) (lf 12148170917)) (node (lf 1826911) (lf 7453205256490795139080) (lf 1826911) (lf 1826911)) (lf 3309863))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 9150548925446248644652) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 1103486372243030036) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 108861583835156) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10537279629) (lf 1835019) (lf 10537279629) (lf 10537279629)) (node (lf 8486322024707295297670) (lf 8412580088802280210486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 1103490771363348516) (lf 14698504387) (lf 14698504387)) (node (lf 2056419) (lf 122056931524646) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 128658296356966) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 16443293766) (lf 48934106488855) (lf 48934106488855)) (lf 3285391)) (node (node (lf 10268876937) (lf 1786012) (lf 10268876937) (lf 10268876937)) (node (lf 12819292327) (lf 9150639028225121796196) (lf 12819292327) (lf 12819292327)) (node (lf 123710025179297) (lf 91268592222216) (lf 123710025179297) (lf 123710025179297)) (lf 3424565))) (node (node (node (lf 4630618117) (lf 94567060045835) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 9150404814656219037748) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 1130500273559961622) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 7969849206241004863510) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 119861129830486) (lf 1187979) (lf 1187979)) (node (lf 129204361732267) (lf 1053965470321688630) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 16443031590) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 108864402407486) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 1008916277894905880) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 1035947773948379200) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571222) (lf 1130534363252768862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 120407194820755) (lf 1035945572509204566) (lf 120407194820755) (lf 120407194820755)) (node (lf 2039989) (lf 1130493675550572552) (lf 2039989) (lf 2039989)) (node (lf 15369789603) (lf 107761266884616) (lf 15369789603) (lf 15369789603)) (lf 3547567))) (node (node (node (lf 73735) (lf 1116976279532273688) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 8855301945472603127860) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 1130507970409906202) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407411994799) (lf 118757591285786) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1140957193) (lf 1080989262411497479) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 128655746220096) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843407) (lf 1130511270421233712) (lf 1843407) (lf 1843407)) (node (lf 17249018073) (lf 8781623065464292442182) (lf 17249018073) (lf 17249018073))) (node (node (lf 118209782161559) (lf 8634112137980363456536) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 1117015866312949832) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930391) (lf 7010429355525432049672) (lf 136904298930391) (lf 136904298930391)) (lf 3195163)) (node (node (lf 846763051944411276) (lf 1117024659453182064) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 1130525561388253192) (lf 4228309039) (lf 4228309039)) (node (lf 9003074083391570215076) (lf 7969714092754625363980) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 128654404042796) (lf 12819095703) (lf 12819095703)) (node (lf 106115557105825) (lf 16442818572) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108012517094375590) (lf 8191075026037589147668) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 221195) (lf 864791188308672519) (lf 221195) (lf 221195)) (node (lf 56628540137507) (lf 109963377180726) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270277) (lf 1130525562998865952) (lf 14564270277) (lf 14564270277)) (node (lf 811059) (lf 7969849213937586257956) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 1008900884731887640) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 15705260138) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1103490773510832196) (lf 14698569875) (lf 14698569875)) (lf 17249018081)) (node (node (lf 10330573011789929414664) (lf 12215091254) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148056213) (lf 136354476015736) (lf 12148056213) (lf 12148056213)) (node (lf 123710025195735) (lf 6272631650169745866760) (lf 123710025195735) (lf 123710025195735)) (lf 3309867))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 88521223381137) (lf 1117015864433901612) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235375299) (lf 1130512368053829652) (lf 15235375299) (lf 15235375299)) (node (lf 9224435015574619766954) (lf 122055723565076) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11611119757) (lf 15704342539) (lf 11611119757) (lf 11611119757)) (node (lf 1368201) (lf 1008916279908171830) (lf 1368201) (lf 1368201)) (node (lf 129207314768067) (lf 1130525563267301412) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 7969876238833885413418) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 126454038577176) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 1130525565817438282) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3482023)) (node (node (lf 119307817394313) (lf 16107405424) (lf 119307817394313) (lf 119307817394313)) (node (lf 16577388695) (lf 9150666050922397696102) (lf 16577388695) (lf 16577388695)) (node (lf 15101272225) (lf 7969759126551875895304) (lf 15101272225) (lf 15101272225)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 85772108619800) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 15033860148) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 1130514567211335702) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856897103) (lf 107762206408726) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695889) (lf 1035945571099918422) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 8855464076158700388406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 1130500274902138922) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 130854635290686) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 8412679151501408124952) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702701) (lf 1053965470992777280) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 5534653800828964536328) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 981871590588432522) (lf 128657491460202) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 2039961) (lf 1103478674856214536) (lf 2039961) (lf 2039961)) (node (lf 15772442819) (lf 108860778528776) (lf 15772442819) (lf 15772442819)) (lf 3293511))) (node (node (node (lf 1122439) (lf 117658214260822) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 1008916279773954100) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 1130522264061280282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080995317913600174) (lf 8191102054232423186464) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3288473609) (lf 1080992560946429963) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 14631370824) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974473) (lf 1103500667773452336) (lf 1974473) (lf 1974473)) (node (lf 2105595) (lf 122060286967896) (lf 2105595) (lf 2105595))) (node (node (lf 6715326495144419672198) (lf 9150666008041444212760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405331) (lf 1053962173934288982) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930329) (lf 6051207670890045292552) (lf 136904298930329) (lf 136904298930329)) (lf 3178785)) (node (node (lf 2214846487) (lf 9150395803058917769260) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550638) (lf 1130484879725854732) (lf 105565935550638) (lf 105565935550638)) (node (lf 56631493189671) (lf 6272640659568023879692) (lf 56631493189671) (lf 56631493189671)) (lf 3342687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1008911881190506540) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1103469879568367636) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 91269397528596) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1269899) (lf 12885426187) (lf 1269899) (lf 1269899)) (node (lf 10847144912192639614982) (lf 125356540198966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972888033719779464) (lf 1130494776941264932) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056437) (lf 7969849215037097885734) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 15436873830) (lf 4228243495) (lf 4228243495)) (node (lf 729157) (lf 1130525565414785092) (lf 729157) (lf 729157)) (lf 17248821441)) (node (node (lf 88520954929289) (lf 123157517402166) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 1080990369036763238) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245099727) (lf 90169080578056) (lf 122610245099727) (lf 122610245099727)) (lf 3457325))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 8855491092258906521644) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778560579) (lf 16442884116) (lf 6778560579) (lf 6778560579)) (node (lf 1941739) (lf 7010483406417541988374) (lf 1941739) (lf 1941739))) (node (node (lf 385041) (lf 16643981319) (lf 385041) (lf 385041)) (node (lf 1450121) (lf 8412679167994082541622) (lf 1450121) (lf 1450121)) (node (lf 1663117) (lf 1130496976098770982) (lf 1663117) (lf 1663117)) (node (lf 2007269) (lf 104465416306736) (lf 2007269) (lf 2007269))) (node (node (lf 99516339658901) (lf 7379562404179991855128) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688749) (lf 8486403099391829803072) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 1103503968992739416) (lf 122610110881991) (lf 122610110881991)) (lf 3178761)) (node (node (lf 1269787) (lf 123158188490816) (lf 1269787) (lf 1269787)) (node (lf 1581239) (lf 1103463281693196296) (lf 1581239) (lf 1581239)) (node (lf 6913040483) (lf 7453277314084833198088) (lf 6913040483) (lf 6913040483)) (lf 3211583))) (node (node (node (lf 10000375941) (lf 10200743947) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 16442900502) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960527) (lf 108861718052886) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302663) (lf 128657491050503) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 8855491097756464660534) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 1130514568553513002) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 8191327254005001420868) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181778) (lf 9150548914451132366872) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 11879686289) (lf 8634112159970596012096) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 6272523563778688778248) (lf 66526426882121) (lf 66526426882121)) (lf 3211543)) (node (node (lf 86322065875085) (lf 131956428996720) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 1103489669972656136) (lf 12953559197) (lf 12953559197)) (node (lf 195719848542276) (lf 118756383326216) (lf 195719848542276) (lf 195719848542276)) (lf 3162443))) (node (node (node (lf 1122313) (lf 128653330300935) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 8855401024664405458996) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 1130534358689366042) (lf 1646665) (lf 1646665)) (node (lf 24696987758) (lf 104464342564896) (lf 24696987758) (lf 24696987758))) (node (node (lf 11879456909) (lf 10470227992) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 128656283091016) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974417) (lf 16845766704) (lf 1974417) (lf 1974417)) (lf 2105581)) (node (node (lf 7896026205551422750854) (lf 963864888726962220) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 1117015867252473942) (lf 12282388627) (lf 12282388627)) (node (lf 1117012018962432152) (lf 8191029983444245594120) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178789)) (node (node (lf 4228112411) (lf 7896026213243641315372) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 1103472078054785036) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219110) (lf 7969876222341210996748) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (node (lf 1297054836638023696) (lf 981902378054369324) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5033746499) (lf 1103475377126588436) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 7969849205141493235732) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9887652990688889487364) (lf 1785867) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15503515811) (lf 136351656640566) (lf 15503515811) (lf 15503515811)) (node (lf 1486246156383641610) (lf 1130500274499485732) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2056439) (lf 7969885243834116915238) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 8633895965198249279512) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257321074708) (lf 1103500669249847366) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3195139)) (node (node (lf 119307280507017) (lf 1080963976596946998) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437512784544503578646) (lf 1080992568462671978) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926708908190) (lf 7305658325498614562824) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260721))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 7896026217641687826484) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571876035) (lf 1130491477466808342) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177901) (lf 7969732112650693017622) (lf 16175177901) (lf 16175177901))) (node (node (lf 385055) (lf 963875882702389312) (lf 385055) (lf 385055)) (node (lf 10994466657705893576714) (lf 123159933534262) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1941645) (lf 1130512369261789222) (lf 1941645) (lf 1941645)) (node (lf 8121147495) (lf 108863462883376) (lf 8121147495) (lf 8121147495))) (node (node (lf 810733705035423890) (lf 8486367048604578218008) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62125695672337) (lf 8634040102376557953088) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 1103512765085892696) (lf 118211661586583) (lf 118211661586583)) (lf 3178765)) (node (node (lf 1270031589404983306) (lf 1053952274437324872) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1581237) (lf 1130488177992351752) (lf 1581237) (lf 1581237)) (node (lf 7181459491) (lf 8191210127429340741640) (lf 7181459491) (lf 7181459491)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 1026904286984699928) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 981890283963154484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1130493676758532122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090855) (lf 122055857782806) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695903) (lf 131956025982987) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 14631305280) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 16443064362) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 7969903275824812474438) (lf 25233924214) (lf 25233924214))) (node (node (lf 100615582834835) (lf 8486529178191163850776) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174817457) (lf 8412679177889687191624) (lf 16174817457) (lf 16174817457)) (node (lf 5973286937) (lf 7453115184498247565320) (lf 5973286937) (lf 5973286937)) (lf 3326231)) (node (node (lf 103914386137229) (lf 1053968767111741542) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1130514566271811592) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 81373255860236) (lf 125909316706469) (lf 125909316706469)) (lf 3473749))) (node (node (node (lf 79791760533807327459983364) (lf 11543863340) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369412773) (lf 1080983769416859700) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 1130500274231050272) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248952559) (lf 7969885240535582031904) (lf 17248952559) (lf 17248952559))) (node (node (lf 11879587985) (lf 1035913686403563544) (lf 11879587985) (lf 11879587985)) (node (lf 8707655931444491223180) (lf 15034138710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1130512370872401982) (lf 1728595) (lf 1728595)) (lf 1941693)) (node (node (lf 48929945346069) (lf 12080873524) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347856916) (lf 8634112172065223917654) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126021967331868874) (lf 84671522357256) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162407)) (node (node (lf 6375858207) (lf 9150404810258172526636) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 1130496974353940492) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 118756651761676) (lf 127008828350631) (lf 127008828350631)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p29704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc353869f0c263fd43438b289fdf02445fd8bf3181a3fbc7f04ffb83da03140508ff98e8e20c439f4ff7812a013c0584ff58dd6192c5934ff380e21bcc7f9808b032e06440f14ff38de63fc6027805103cd28d63258a348e5713242668d1c80131dfc3c3871d0e561cdc3e780089fdf1e0c0fc87251fdb1d2c0624fe9841e3fa2004c00901013fae41087cc9fd30c9c1d4c3a907ed3f9e035806d197d3f9614a8fe384860b527f0c2490529127e30c849e9fbf107c295845e9fb31bb47ec4fdd80620b527edcfad18fd3f662a085a29fab1bb437584c9099a3ef66768f3d19d53dee04b8f7a801b0cac0068fbb83d602f61f983b707ed00366a58fd5001a0cac7cd831501223e9c7c0832b05560e9c15783ef07ee0fe4109820f017a3ef47dd8bf517e22fe46598bb49f7b31fc64f8bd11966311a7ddc09105b603ac7de40bd8dda1bac05e84c9099e13347dd8fd79e7a34927eac00d1f4e3f4e7c08ce09fa31d640a94fcf98d63cf46364fcd80fa00140a94349869203127e5c3430e823f26419879a9f8f026c26880e2801b0aac0064fc59f820312799cf3301893f0e410875896b31bac5ad865316b13f063ac8fbf90421d2a799c74d1e66054a1a4c74f06921e8639587a08013002422d4fbd861e1bb437583431ef21e64005806900da1c746228c4d0f123cf41608619189d3ee6047809118c50036195800d074e0fda7b8c09503b63dc27cbc7d909393dce4188754801b0cac04a8fb91a9607ac109820f040a33840488315001a327c6208c79195e03c42678f7303020abc5e3400d9a960cac04a8fb919c20c540488205041e084c0f5800d18fe311c67984cf19660abc5e84f7380d23e62659c069007e03b40c08a3780fa28ae0628f730e6d00366a5832b012a3ee40068ce1048e0c540488205041e084c0f586f30de20bf403986ed0dd61a9c34f82d914560e9c1f782a707f20d0c30487991e7a1c743c482c10c32313c0348fba945703c451584b7191128ae37686eb145500360188f7f006a1bcc378832b012a3ee417e8d4b0dde1bb4375829d053e0fbc1fb83f901be07ac109820f040a12c41578687001a28dc6238c41189e0b64515c619145528de37580691f7618646598a370c9a28ca659c4c91f2e0b646594f9798fe2f440c080ed1f2d00360068c44994b32945e3847b19513eee18a809119da32ac6448d2f05b203c42678f78801b31f46678c6319ba335c078830f011e0434267800c9f731bac12b82d49f6f17ac22f4fb5874e0fba7d9c30b00d603147bc874b07f21c941f7878307260a4a7d8cf7d07f20e4c1f74faf83ea054a7d6c1d31f413eae418877e9f5320cc3b34fa78de61bc43758301060a02641938fa584a20b523edc8310f911c9e4198748801b06ec3b3876b0e421c9c3a487db018a003424d4f9780d2024437686eb1f2e031415e8b0e9f4703147b9876e9f431bb47cfc09703953e7638e873700f93e6e102840907e53e660628f978e8e1c743b7821e9eff082c7b44d1b81e23dfc035821d0ede1dcc38e87250e8e1dfc39d80c5052a020c03e85eb08aa0104695859d1a353e563ad880b0f093e4e0a9807d1f231d5441887369f1f122c2a14f8d907220627c0c6eb01323e027c5c4b718253cbe04d8f2e9f131d7412482931f0f1cac3c34f859076201641a88049f071e1c062872b0e9d3dee3768f7a9f030c9c1684f7f83d61bb40f681ef18ee316c04b8f7a9efb09241494f7b8236073a7bcc3431eef03147bac7991ee720c43a34f7180ae02c27b7c6ed0dd6132c2638f6d9a563cf469a4813819603341fb472f8e5e204a7b5c6bd0e6a1c1a7b4c6ed1dfb025c0e747b58d7a3bf21f8c6a90d3e11bc23884df0a8d0fbe1f880dd07dd1cce39987b48e631cc441647358e6a20da7b3c6bf0db93d9635e87089ec71b847b0c37f1ebf20943d2c8350f491cb6413872d0f860ff239ac73510461b827aec3db0e013d6e10983f301c216827acc6b50e1a1ba27abc6bd0dc1094e12980369eab1b2438447bf8f7e1ebe41c87ae8f4f1e9c1ff872d0f853d4e41b88390f453d461b3837e9e9f05341cf481d903a1a4a3b2c7310ec93d3635a86e89e971cb43d9839e8fcb20e43f24f4990521e9a7a3c6a70d323c1a7a2c32705993d0e19282ce9e831c1433b88371072203279fc6c907ca0e72176c25105da0b3279ec09b09b210a42584f3b868e3ce63bf88310f313cde1ea87009e6b01d423786d508d9068e03780fb0346022a799c80b0eb5095606a80db006d094e12982550d65151636a854500ea13642374f3180ea13642364f2f89b612c2796c6d30b353cae0d8857a835f01bc08081af092a022a794c4e301c5144608c85109e4f1a8435685469e4b16ac26a84fc881f103c791c0ff06c53c8619186708a97152c35185449e3f16c43804f1d8b521c0278dc6b904fe17a22cec4d300ea121c210846e8b37167406f859a9e1f134c7874f19840e16ac78bc4d50b3d3c5603784d3091611ba789c06f01fa12440454f1189a6122c2364f0f891613f2786c6450d521a6c785c3dd0e013c26354869b1e0f0f5c3804f0586520b42781c25705993c0636f85d91dff20943fac8350fe913ee354869b0c8a1c02275c4eb09f6038a77ec6df0e0e208c77dc839106d3be636186e09def0cf433e4ef584ae0c9415342e1867a0b82240c4570901) (q (ReplayFast.packedGroup 6 0x413e18e82d4a08f1bac8234bef80ce03b40f7821d02a63f0c3b941cb8de6025c37681cb1ed204540f4809d1ef62fbc60a904d830e30fa3c7c78f0fda1d12825c09501ee0bcc7f95049904e1f0a823c257064a0b524c4c989208b04ac48050438fda1ca2820cf7b0dd6037c106866f18aa1c0c62d4c8d991a30fc0c58bbc991b06140c18bc298a7314c646818117c540fe340866e8e631cc43f0503d880e0fba81dc6bd0dbd209e41488268e9f1d3c062484198ce3dec62447e98fd21fc442047dd906a1f7281cc17b06fd1e6e67286f30dda1bbc37583f9082a08040e78fad006204546028c29011a03ac021809f0e8220cc3cd8343060e0c2481bc2d519a140d637686eb161d40c63759030a0671bac573503187ca2a6a7afcf5f06f940be1a586750cd140b63268ba4a05734042648d0ca053025c37582d305a200c406e8f68a04f08047d64f7b84123dea0ebc0970dda075a812c0970dda00ec01e8c051852075e08a81d703993dc6197832108113d9607a8f7097df06040be8c191f5a2fba41bc839106e3d923a9c75310661ce2811cc630c3231b2800c6a70d3e1bac7fbc60f0ce53eee26b80e296930c241858cb68753138c2cf434d9f020ccc3758b4908120cbc7cd83a9017a037c0f5820b042619cc3378fb90cea3eec15782a50c0a106c1f783f9069a1e74410873b200231145de8c3f18aa0c240338ff71eed400620d8069200231f46478c870612132c7bb500180d233841848f771a8a3fde26584c717b6408c68e4fbb8dda1a9c34f86eb188632dc63d8cc50c1e01a418480f11e7a3ddc2638cc09f2f132c2638f968753083c1d44fb381e63fda79dc1151efd2d268008fb300de3eec808832f1f360a2c7c086a70d3e1bac05e8f3b0196037c07580f10ce62fd45a4860e9f673eec808832f1f363e0420d8f3a87730fdc1dc83f29e770cbc185828b00d61a9c34f86eb017a037c10986730cde19d4105860f1f72113479d8f77203e131c66e4f3b865e0c2c03586eb04923ecc26186730cde17ac33a8f3b1fc13eee808832f1f75404619984088f1320c43c44bf9a0222fe45ff50238dda1bac79e871d189a00ec810c18100f9407e37686eb19ae3cf466a501d8e3a406e01d80a0a03320843c15017988a30845e6901582fa054a809c0ef01d62ed2808c2df05b6326a807c7731fd3208439d4fb180d63fa27d3c6ed0dd613242668f9799823cf465f415b80d203147e0815a98131bb4290852b0b463312204cf970812352c00686f10dde1a9c34f86870c1634cc37586ed1e7a40247fa8b288e4b04042d782408e43037c1fb471d8dda1bac79e8c08883703c40778bc2881333dc20d80f10e3a1024649471d88363e5c7d382491a961864035809319ee0c3c37886ef0dd60fbc1c98f7d0f021c843c582c106760cfc3438b5a8837352c7d3861908363e5c264809319ee0c3c39281eb03de07d438e82db192630447d68c7496b31bac5ab864d16b11c76124806b05821e243c5871d0e421e643c08fb1068540061e483bb07dd1c96035830f018a1d1c3a5871d0e4a1e643c18fe120023df27e9cf5f0dbd3e9e7e98ce11f4e025416b841b1f2e352c264809319ee1bac19382d51f3600c41218f7f201e3ecc0788c92a01f07bc0fa8c5c8837106c62c4bf985b22fe20d1c05103453fa601e807c9ec33d8436f441b9fd2106a806ccc10be2347220dc41b1f2d402e41987409eef3ddc1a34f97801a332220dc41b1f2e1bb4375900b1e7a34ca604c4b71811402e6a590098be234a2803c3931ef93ff637686eb18c231b42f88f3d18d53e5e6a58f970c32106c37886ef0dda1bac7fe50059df61fca7c6c6931f1a1fca7fec64d0d0e2e627cbc20f1ef63ee420d8d4b19ee0c3c00686ed0dd632dc631806b0be2335479e8fd91f2e335c66e84c903f203143a387490e961c7439087250f321f643c18ffd052640061c983ef07f219341a54ffd8dd61bb42f88cd51e7a335c26490009fe70164058441b841e3dec6a58cf7061e003437686eb1ffa3cf47ec841b1fd232dc66e8c6319ae133c0498f9700d6083c7ec8cdd03f23fcc0628f790e960fe439283ef0f060e4c14c4f9780e2039407880ef01d631f45e68f9717fd3fce1078fd919ba07e4049806b1ef60b5c80280c501ca03bc0758bcd17fe3fdc2458ff2a00b024c03587490e961c8439287d90f060a54800c01509353ffe048806b04923f841608fbf8f0220cc3c5441b9a96003467b8ffd041e106c7df86190dda1bac353869f1fdf182c5ca4fbf8122083c7ec86eb0dda3cf47bd807118da330469781f90492133c7d980e501e203bc0758c8917be302c7cbc1971693013c245808a883702447ec86eb0dda3cf47bd830f05ae0b6416d8fff067a0cfc20d8c6d198234bc0fc806b1fc2133c7c148d79f7e1e0a20dc6ed0dd6186446b84c90c32106c0488fef16921c943c18fe119912d2604a86ed0dd61d2c06281f903e6317c5c58c5d1692016407c82390161106e0488c0d198a01ac7f084bd0f02345c390841b1f2d3ffe7ff86192001400e0358fe0a0031bc437786870dda1bac5cc4fff85b60b5c04886eb0dda3cf41878c0b198201ac7f087810f061c8439287670e963ffa7ecc4df1fb13ffe37586ed1e7a3dec636830f01f2134c7ec8d2f099e07e406281b901e204246448f7118613ff66a5800d0de2) (ReplayFast.packedGroup 6 0x1d5441887371952300c01d807c996b0604076830b1f2532a6033818103d6415c3ad880b0f0a1d54418873701da037c06e86eb19523e4c03e8319000e00fc65a8297852e3e762f58672996b338c82f8cb4995306040f580ed08bb0c447c9424f829e1bcc10b80bb03ca075e033818103d6075c82b875510621cdc3ad880b0f0a060407681eb01be037403386eb1f2601f418583110632001c01f8fa5052e418c2f5867319c5075e0c080ed017607ac06e8f9306160c44632906318c5053e05d818103d6019c630808f021a419205dc6ab0d3e3dec10580bb20e6037c06e86eb20c2053c1278c7903ad093e048808d01262ffc25b8cd683af418405d907b0402082c0f5806703ae334463e80ed03021174062874b049e20840028fd088bb418406f80dd0dd60c6c1868ce3207e333a127d07b0402418463e818101da1f220ebd07b0402082c7bd81eb00ce1174127904d030232040eb8313007603143a388310e7e027c16d8ca8849f117405d907b041607ac033824f000a40940a983131f891176100807701da106c073845d18fd093e1008077049e41e4105824f183207ac64dc067146d3066189830919c9093e10581eb01be037403386eb049e11743e480c506260c5481f8d0c8f93019c7ce41d797ea075c60c445da06a080406f80dd0dd603b45fa84b719363222127d03503d6019c073824f057a28da127c0e7029e02ec83d820b03d6037c06b8067013e416c3a1874108ee208441987590e92056406285210a560c4c18a8cff1a1a1814239414fa0c241ec100820d041607ac0338d07191e337407680910626053c062874710621dbc82083fb055a33ca0a7d061041a3374048907b0402323c0c080df01ba034437686eb20fe34bc79e84b11a4a108c2668d171a8e010423d84b70cde3034340905b05b633ca05dd07b01760804106820b03d6037c06e80d701a2019c37686eb0726093c6628d07191e4184076818119ba024418982ab195e00fc1238cb300fa1cdc41887c90e3641fc6978f3d0962349401a841708460a9c00b8d170bd6053c23d845ca0ff037c06e86eb098a13246928d47204f181433943e18c3234ba127d07b0176080410581eb01be037406880670dda1bac1279027197631ec0c08f97204241fc65b902905aa0b5c01a84b11982024c1f088330e82027c5fd906319720fec1868f7887c31d243b880c507c2087283fc0bb20423e5c83d820118f606041058cbb204e07ac0338091062628da810c03b007a2fec0eb8c1c9f2f1bb43758f96849f037c06e86eb049e31e626784cb1ede19cc3028d28849f41ec100820b00ce093c3e488310e6e31e401f907f2042320283fcc79007e093c3e488310e6e418483d820100ce41fc63e902181da4082840c31b19c541fe12787cd10421d2c10081eb00ce01dc0488313018a03b420d8ca9855a31fa64dc619207e325263cc24f0f9a20843a58201041607ac03382ab1936328463c8091062603b40624ca587f60d2a127d07b049e41fc15580df01a2019c03b86ed0dd632ac79e84b11952105c211852b194a116264dd0610556326a83fd07b00ce082c1c9824f1f6e418483f8ce09f6f037c06e80d701a21bb43758d011e7a12c467f8035082e14ac7db82a6a0ff024483d820103d60c4c6598c92849f418483d90350402082c0f58093049e18646688c7d06360aac6598c9a849f0e4c83d806720fe093c2f58fdf210218141558ca8a1030aac65a424f81be037406b86eb054e19cc1278cb4a0ff024c830907b0402082c0f580df01ba1bac84086730126418403385eb1fbe181467f8c8720fe3352840cd0d192a338c83fc313196541f623d845aa0f73dec62c507981da106c63f507781ba03443758f7d05263f8e7f18c7c9f27019c7e687ed0f0e0a4c00880071f253f36033873d0eba3f3283ac4cf1edd235e46b8298817702ec7bd820b0d561a7c1459073876241b2838c73b104241be3b9821ea0db1bb4549506b99123cf4643504183d6060410e40bb817608041058f7b00ce1bcc3778c3f189203b418b906d082a41a41fd88971ef6080461f820b18920fec1068c5520d607ac06e80c50e8e20c43cc834b0cea4102836cf7b041a3154835820b18920c5c1008c3f01da07ac06e806720da03143a388310e7e41bc80d8bf09f3b3e743a3506f9ef6083462a906b0416312418b8201187e03b40f5806701ba41b4062874710621cdc0eb8c15007a061c03e506d81220234622906317e141ae37686eb098e132c6278f3d189902ee100820b01ba019c1cb9025190203b40c0807d0e6e1ce441888330e8e1d543a0906b01760c2c1888ce519a240a483182d7013e3012835c20b040232040c080ed041a341c0f580670dda1bac8358c29020e05542958cff1e7a340404984c7018941ae1058201190203b41068d0703d6019c0eb8c05011a031426384cb203a3402834cce5072e311a833c10d03ea02441cb90658372415c7e187688e4f005c06287270e3d3e963758c9f199e02647d2505f84a2417a3e8c7bd0fa1418e04a86eb05d60b427fccff901891d4e3a480c4825f00f403380ed00fe1d4c097502781da039c63d902717f5418604c9046a0bf1bac04c82e705a541360be904ca0bb403c10e4c53991a314a82dc06701ce027c03f90599fd21d0a82bc10d02a54156105905386420fca828c091057d))) (q (q (ReplayFast.packedGroup 6 0x32a406f80dd0dd6053c33985eb0cde3f8c10181eb00ce1bb40478d171f8a3f447c184c7099641aa7e8c0ef0d0231fa7e2c0dd01a21bac12182491f89345e04780031952037c06e86eb029e19cc2f5866f03d6034403386ed0d4e1a7c076860f089a3cf468b82430022092416a901f098e3dd6062874910661d9c0df4d178cea3e0c14a84c70efe20c43408799194a33b265ecf750695000e65480df01ba1bac0a786730bd63f8c101820f1a36000c0f58067108232047e88d07011e03b47c18caf8dda1bac26384cb1a023cf467f4ca981be1bac06e814f0cde3f8c10780d1195e0c5c185831119a232a46724caf81be1bac06e814f0cde3f8c10780d119760c4c1868cb7197232a61ac82d0829f3f8c107814f05870b0c18c831b19750b0e66583171a19053e6a590371a361bb4375814f198a0b0c26484cd09433f5c69742c38942337412480bb18e2023c0f580df01a2019c37686eb018a1d243a5883310421e2c3e682c30c3234bc79e84b11a4a105c21185f116b341f468b44a1817631c404781eb01be037406b80d100ce1bb437582d5006a090c12884b1195e34bc01f84c91f0603142f585f10e8e34944188ca8829f40dc7f1820f197a12845ac814f203a083c3818fd0a03b133c0f58067011e03143a388310f32083c7c1870301ba03443758cd119ca0b4416b864d068d2d667f1820f01761c0c63344a18dde1bcc7f1820f040632f420a84cf017607ac04884a118c2319c62e8c6504920fec5ac4cbd899e40dc05d81eb01be034403386ed0dd632f481a8c61203a3ee46319023018a186479e84b10e963ff463584170846208463487cd20f9407605d81eb01be037406b80d100ce1bac16a9063006a090c5f9808d007603147c187470bd617c44188c6b19531cdc6544cbd899e40dc0f58067011e0314250874710621cfc7f1820f0e06023c06e80d10dd63344168906305ae117460244a1899e40dc0f58067011e03143a588210f061d2441987d90ece1d1c418873f1fc6083c06f80d10dda1bac25084b1084612dc65e903d203932f60478cbd17f60104050503d80ce17c47f044a1811e133c0f587031a021864250501b8dda1bac80d50379fc6080c06e86ed0dd603b407780e7192a31fc5fa9063096e31f480dcc891fe718645874fe3800631627c1cf8305293ce60778681188d12862508013802606ea68dc003042231625f7c70319c5193e376859b045a2afa0ebc6ed0dd61324266906a8007075c32780031a152d6618c806701de03143a3874b106220843cc878306960a5433a86490bd62d623cfc30b01be037437586730cde17ac33a82951e720d2a001c0dd00061e7c0eb80bb01be1bac7cd8c5d17de346c1858311063231fc63e8c951f020d6c3374d1b81be037406880670dd6101c63f80ef1a363254339866f0bd619d41a5879d10421e0c14a8fe11fc53f1616a8c7c9a37191c204479f800602ec06e879f1a36319c7cd8c5c9f4b081c1098c809a371e7c1fc8bef1a1532a623784770101206e41a881b0d252fbe0eb800301be03743758f9b07de0e4c5f7830b06220c6463f8c7d192a3e041ac866e97df019c086808f03d641dc3c387ed0eda06ea3cfc1d70c9f051c355869f07be0ec4327473b98e2081c62e464f872e41b20ebc003028e0374355869f18f63e6c1d88cbb049e075a1a4c3e51521093e1f2906c83af000c63d8207198a3e5c06e8f9b197602ec630808f03d6037c06880670dd6075c665866f0cea093c65b82d105ae166c1ad8cb901de0c341a4459b8dda2b7a127c6ed15be03740018c7b1f3632ec18980df0dd6075c665866f0cea081c6628f97044a093c2088cb8849f02ec630808f03d6032c068806701de0d2416b82db05b22fec7f98c9683af000c63d8207198a03747cd814f8e0632ea001c14f049e3324109818101da019c0eb859b17de1dcc3ba882110161cec3ac87830e9a1e7c03e818103d6019c00281550a42060407680df01ba035c033808308ee000c7d28cf306223f8429585eb08e633aa001c007000603b40f580df01ba019c375830b0696031414a86750c9e19bc68d4bef830203b40f5821c8b37060407681eb20ba0a5a0ebc1d7072640f214bc0671951053e127818101760a5c0a7859b18cd053e0f58297029e060407683171f25053e14b814e8b3704345f742978b360a5a5a4cfe90f390a5e05d8c61030203b40f5810d011e2d240dc424f87f2093c1c983ef052e166e1cb859b0302406c01d80411f8a301280dc0ed03d6019c838807e9fa3037406886eb0486092481b459b842e051c05d82150dda11dc7e88cfd08f611fc67f8d050a6e16942cd4fd18176319c086808f042e051c10a818101da07ac0338fd102aa1d54418873f097a406c6024fd181be035c37685210b361694682852719fe10842364fc5897a33f25a4c76710661dc410f429787f2093c1c983ef07ca32ea127c18101da051c05d81eb00ce093c0eb8c61011e415c3aa875b1062202c39b874d052e03145a48c97195300fc03e4b4981da032c068806700fa00e401d8bfb209602c465c82ef1691117601d809e852f1aac34f8f97198a084c83941d7830203b405d81eb196a075c632829718be417c22e8c62852f060407680bb03d6037c06e80670dd609147c98fcd06321fb463b8787052d075e0f58cb503ae0604076806720ae) (ReplayFast.packedGroup 6 0x19c69590370a6e04340aa81851a8102ee03380baa06f34ac7ec8c5aa04f137c2718d2a9fef11f42d28d2c9f9f40347e74fe386463fda669c09b0dda1bac26d84b10846000c2cf849907be06dc37986ef203e334c266847b19c612dc68b8f1909da07941918c7d082a333c1fd89b29f3b137c08180e299b7019c7f1434b86961bb400184e30b4607dc8138fe51f3a40dc7ec8537191e32dc66d8c45207f061481ec3971f2540de80d800d19a9406e22684c5206d3f96186831719713e76001902709c607dc04780670dd603143a588210f9a1e0c81e901b19aa3f941948f9ca0371bb427185a30a4207dc0478fd9191e32dc80d8c44991f0ca46474fe580ce1bac65f8cd501320ca47f2503d8dda000c27185a30a42167c03386eb207a107c22f84590bd611f433983290b4a336a81ec44d206f003466b502789c640763758323207d406e086839702b53f8e2f88f829faf33146a386a70d3e1bac69286131f6f17c45934f8b863a418a7bac40707e52dbe04d86ed0dd613440818b6f0961345e04d84dd0dda1bac25880291a2e19ba650c0ef01ce300a43fc00309ae1bac3378681191e328443f80e300e601d4800487f99da1bcc378887e991f1bac04c82d5004e323a43fc09518160c0416d887e994333b466b83df0de61bbc378810101f2322420a8c0b06020b6c6504d1781362bf2647c6f30de21bac04c82d105aa038c12887689907116403f852102f205c25b7c02901c52bf627b80e28ed303e4182471d81321bac19482d5006a1bb426e84b0817717ac7c1400d89ae1a9c34f86eb0132411c1948ff680071bac06e80df0176003407780e7000631945f984b7207e345a001c00d01ce03bc00180df01ba1bb43758fb7040e2dbc38e8f39191e1da46978ff31a8d1da6647800d01ce2dbc38e8fb7040a1bb43758b0f0ed21c0c7ba47698dda037406f8003001a03bc5b78f391f6e080c62d876915fa14946a085af16111da60f580bb000641847dc8fb70406037406f800d01de2dbc79c8c830ed220843ac8c5b021a34ac10380670dda1a7c35485210a8e0554244807b15dd3ce6375866f029e1a046754b6f9f6e081c1028203001a039c00190610dda1a7c37586a9089a153479c8fdf16de2c3c57e8d0d0c323e2c7eb4d0d9a8e14ac62d4b6f8d521a7c226854d0dda1bac6838c491a1a301429584b71eea2dba7efccd117df2fbc66e4f8b9f161c0c25b8c0c9faf34d47e8c7031a5d3ce63548fb7040e1a7c101844d0a9a003407780df01ba1bb4375866f1e721a04679852b15f93ede00680ed01ce2fd425b800320c231f47db901b19293ede00680ed01be03743758fd10cdd320e6418c5a87c31c0c1f047518ea203127dacc5b0992313a7d2c8210e453db637686eb1ed93dd630c8d009edf03143a388310e6e0202694c17d02a9346e033818102a9003600182ad0019345e0019061017632f681a902318ed2d661899080893f04340aa414f8dd6409a006ccf70176000c8308fb903d6037c06e80d100ce1bb4375800d0ce617ac302849f061a053c101820716b203143a588210f9a32f46a28c591fbe14ac699845f082e12c265ec0bb000641847dc830d03d6019c062874910661d9c6358c4d190704340df4b599a52132c6a2414f829e324a24fc14f19260814685400d800641840068ca5029e02ec7dc81eb00ce127c63b8c950406081c62d8d47021a3dbc7ba449f80ce02ec001814f001a4184652849f1f7207ac81a8d170c3232f4062874b10421f3465e80df01a2019c37686eb0e06194c5ac820719123cf42588c87082e108c22d847b19052d6606f80d100ce1bb43758d2f1e7a12c4692841708462d6265ec6ed0dd6075c2678cbc9a2f31f4103870319b932f62668207094131e679e8d2e893f41847dc81eb1f4a32046338d0d19a2341c1018caf18920314086874910661f6424f81eb195e03143a588210f9a1bb43758d011f6e3cf41c98cff0a56056a0a7c00301be0374375814f0cde003463c83fb1a1531e60a7800301be1bac06e866f001a1bbc3798217082a166a0a7c6ef0de2053c343472b8e5634ac2628d34869b1d1c062414f869a323c16d800301be037437586730c0a19d405d90611f7207ac0338d29029e304426284b71a650d36378800301be037437586730c0a31e433a80bb20c23ee40f580670de60d3418084b7197a337466a8cd7042613146528f76997b1bc400186f320c20d3418084b718f219d41848d17042632f268bc00301be037437586730c0a02ec8308fb903d6019c6928d2f098a3dda65ec6ef0de6085c37684151a1632a61fd8ade869b085c37986ef069a10546858ca187f6280263cc00301be03743758c790cea02ec00190611f7207ac0338ca9194a0aac6504ca598320c346684ca1818a3ddc3a388310f32329466882d9194132a600180bb20c23ee40f580671f6a0fe46478309197a0312647c00306974184670414fa0c2338418480c50e8e20c43cc8ca50696342c1fc8fb48007332406e86eb029e3f8c1018d1b01a2019c0018ca9191e03b47eb8cf307f61e7c12182491a2d3f5e06f86eb01ba40fa68bc2d519b932a665480df01ba1bac0a786730bd63f8c10180bb03d6034403386ed1a2e31740768fc51fae0b5401a824309623e0c0498c6c9faf3ee46318fcf84923e0a7e2c6ed0dd6131c2658fce9a2f)) (q (ReplayFast.packedGroup 6 0x31fe30c8c4498a70e5c80a4c13992a3eb46094c4999c617c465b4c0d81062fd663b8b958e0631c246cc52b1a51228618b8cb6913b020c63a4785812e3e840e78025022a1e14071487f807a205e0be807c8f0b03dc07f81e88edf11643b6c7db0e6d19ee26b901c83af020c00186ed0dd6319c668809703ad0d2e04180030dda1bac6368cd703af3f740e740b783f607fc62a8f7b18e1020e04180ed01de02dc0eb8c7f081207b61978f9a83af41cc05bc08301de03b405b81d720823e720ebcd0b0006020c0f6831f16de075c07286ed0dd62c3c450904709aa0f8405b8d4a83db075c001808301ce02dc07286ed0d4e1a7c37581ed180a352c04a84b71a02186446c834b09a6038c1a98b990c9a3fba1a5ccbb1a961bb4353869f0dd6184c67f85f1172907b60eb82bb010602dc07686ed0dd62c3c0f6844d1e7a0d2c38186191a423c64644434b8dda000c04180e51142227407680b701de0d2c071835306a22c4456f867b102e1f1c3e2840083db1bb405b86eb161e1a9c34f81ec86971bb43758b0f0d4e1a7c26981ed8c262c343298d4a83af020c0778cf70106039c83b808301ce03b45fa80b7206e06de3818d44816f020c07780e500061bb426b901d1942339404a889d01c60cb465c81b719d602dc2cd8a9320d20f240ba892902de14f40898cf1031230920dbc4d7203a020c077800301ca328404a86ed19ca2274071832d197212dc67680b9016a023c033841f016e166c5499069079205d4494816f0a4201ec0828459037e3ea43e540b78006135c80e808301de323437680e51942025444e80e3065a32e405a80b7036d06f63078b0c81071dbc0418409017a020e0f6876f0de61bb437786eb010641d466981bd161e195c6a38f19082a32a464a41bd83da020c83a86ed0dd640ac6a58d071e7a1334688408383da020c039832d0dd6130c33780030dda228457e408383ae07b406080c30986000c03380770dda020c0de8caf1976341c67f85a320ca3c642a085370a423124629810d1a361d543ad883110161cdc3c2807d1fc201042f58cfc837b020c1a5876f00061bcc37686ab0d3e1bbc0de8f19082a166c56f83b107f63f6464341bd8eda1bb40eb889d010607b40018cc51a4a06f4549859b072e31541e48175125205bc29e81131a72062461a41bd837a33123b6c1d70dda07b45848f970ede1bcc37781bd0b36105411c89a6837b030406181b7811e019c1c98f7d0f0e1fb43b681bc81070d2c0eb81ed098606dc00186f30dda131426580831a0e34042cf8f19096e12cc2d284ed03ca34544de408383da132c262876f181a21fc0414c0d85761bcc37686f11a5e12dc1808c0d19e70b6c503434b83da130c3b7800306960cb479c8d17098a33b21a5c76f19ca075c0f680030de61bb4355869f0dde0d2c6758fb5098e33cc78c8fd9082a406e1d8859b849e166a1a5c1ed0ede13142658ced10fe33ca0ebc1ed0ede1bcc37686ef0dd60d2c83a8cd31a96133426484a11e32344420a81d71e7a34047eac3fb0b35128637686eb0941334e7ea8cfa869707b43b78003204e3344669901f0932131c1a58cdc99a7132c80d8cd319b9409e2618c8e991b323c66741ed8ede07b420480bd03db07b40478067204e1dbc6469061194a41e267ec59d19f932360f6808f00ce323416190789f4f0b4c16b8f76991b07b43b790831919338603380c50e9620843c1874710621e643758f7d01760f948174c8d89ae1dbc7d38ce083db07dc0f690651919420e60c808f00ce41e6062874910661d9c0de50278ede33da7dec39715253ed637686eb1f793e9e0018c8e9f3b339467d870319e53dd6679852b188d34ae26b84d31a5535062698cd49a431bb43758d2519ba351c79e8ff31a5d32360fb81f91a0d1dbe15680031eea1dba46bc8d7018931e61888f7c8edf342c00186ed0d561a7c37581f72106130c63c85a31f3a41e46888f3d1fb214dc1d88fb5049e1dbc7d383970cae2b0a3b7c0770dda409c6a08f190eaa323464a88310edd344637684c30006167c0db86f30e5612dc2598f190b4a13b40f28d111a4211fc4de50798dda130c001859f089a1cac25985a509da34545774c798dda1bac84290751a8e13342648c7920f14216261901ca10707dc04780672106407416180c50e9220cc3b381f7011e06f2841c4d7058607dc0478067018a1d2441987d90ece134469980138026126a840c7cb20ff20cc3ec507d81320c740714f9d8dda3f8c191807511423e7283dc067018a1d1c41887370102001c7c150799a4a1c0c6954bfb996e3e2c5fd5077980a3e2c668476f8ede0882839c0031ee902f6197800301793dd61908f74a0d703147e08154a0cb1bb48315001889a4002831cf191901416e37686eb20af026c258504d872e412e30c8a9aa08f01cc18f80e2a0831bb478c8c7e97eb1bb478c8c7d1f162fd281bcce31f16304a7f1c6a70d3e1bac7f14d2d865a345a43fc09b0dda1bac26d84b1084600a4001859f05760f7c37986ef0de221fc25b8f190b4a13cc2768301082a34b468a8af914060cf456d4d1588fa11ec68a4d2d8de606dc0f28ce708f6268a0a7c32d029d21fe353869f0dd60c8c3398f9d0c1d020e37680030986167c0fb8067089a13143958ff71e32169443f8c891a5a0c8c0c58ced07f6417404150278dda000c81385a30a42) (ReplayFast.packedGroup 6 0x73c08a8105182a3dec03380c50e8e1d2c41888210e6e1d64646854105324084621881718390a660498067018a1d2c41087830e8e20c43cc873f05ae40d41a386491f060a640038245072e028c62082ef17e115060338c47184a314c65c444d8dda025c00181cf022a04147bd875b18250d2e041800318ee336c6328c6d18d6318404984c9069607ec05b8fd918790d2e0778099010640d403386eb018a1d2c4108783069630f41cb88d7052619241218fa68697020c0018fd91729072e05d81d7206a0d2c8308cdb1ef630546438cdb0dda025c00181cf022a3dec5ac844d0e56019c2a081cb19ae313c6188091007a05f4062874710621cdc03f8ff71e2d072e37680970006073c0828f7b16b2113481a80670d3e1aa4049889d018a1d2c410875909aa168c2cf85210a92169c0e581548a83336c37680970006073c08a81051ef61134395903500ce150404980c50e9620843ac889d11a218646868d29187523460338c2111b2337244ecc7f18b515060338cd7189e30c4697809102fa14ac83543e199da333c30c8cfa86971134041889d1ef60d2c05b84d518310d2e0eb80bb0586227437680970006073c08a810500621a7c7bd8c15089a1aa41a583e10b4633f42cf43e181760b0c0eb889d012e3dec60a86ed0006073c0188105022a0d2c226872b00ce2344062874b10421d6460480bb03ae0b0c44e8f7b11a21bb404b8003039e041460a844d0e560f842a0902905ae2fba468c6a90d3e11342a686a70c26024c69a8c4f1a5e403429588d097df113434f86a70c26019c6758f770be23fd22a0cced20d2311c7ba809302b50f8644e80971ef630543768003039e00c4082811506961134395806707c22fbc5fa80911f9d0d2e37580e105aa0d2a05dc08300061bb426b8caf017601cc196814f18d6025c7d081cf01c6045464740bb995e135c0eb80830dda15047bd80bb08eb07ec0f880b71e3230fa05dc4d70176075c65785411ef61aac34f83b103ae1bcc37686ef0b363c6420a40bb83ae135c6578541012e3dec0018fa1182a1bb40e78025022a31f41948fe500ce02ec65b902118863074662809102fa3e5c51b40bb83ae135c6578541012e3dec0018fa1182a1bb40e78025022a31f419480331fca31bc61784750176328223ac69f0d5211bc23a84890a8d02ee124809100ce17ac05d8fe1098e1e1c62a8c350fda0e5c0be8fcc98fb000c64780e2985f313463e8c2e991f1bcc6654c6f984231f462245419fca020c00186ed18ca31b46358c6101de323c2d185410a6e30f463781fb207d323e0418003191e318c124809318ca03bc05b8c711f8a3382657c4d700061bcc376889d012e3e840e78025022a32bc19680e31997040407c81e8995f135c226889d1ef630640eb8c150dda025c00181cf022a3f94800832907c232966608ca1989e30c463ec39702fa3e4a60cc08300061bb434f86a903f607c405b8c3f0b46167c2d38548982b000c07680ef1fb632821f0c41f098a024c7f286ed012e000c0e78115020a3dec03380c50e8e1d243a588311066208439b871f0eb21e0c1f08c151813310c60e8c091a51305637680970006073c08a81051ef6019c1248017007a30541cb8f7c87c31bb404b8003039e04547bd8c21188a0f8465b4b6f9832329466743e182fa3ec20ebc083206a000c37686eb0cf60f846338d4b012e073c01981d70c321f3e680878589a212c20ebc3e103ae0c7466843e18cf6000c66983e120c20c7c3c28b6e87c3334c04180030dda1bac1f087cf01363cf42588c6b0066073a3e7c3e10cf60b0c669903500061bb43e780971ef6073c3c28105022a0c746098caf1ef6335c62281fb0eb5304e0338c5b19c6332c0fd83971f1232323adc6ed012e000c0e78115020a3dec81a80670126132430c8cb7184231140be839702a61d6c405874d018a03b40738c7d1f5a2ffa5fac083016e1bb404b8003039e04540828f7b00ce338c6a38c8d012241d43ad880b0e9a304c06247cf8106000c3758c6b19b601d404c831d05a20d5c07143e18cf60b0c66980830006019c37686eb07c2168c2908bf50932026c25880350066105c7b48c7718c23ff4266845f0f9e1fb43c3904f0106019c7f08c6297eb334c376800307c2168c290859f089a19ec161869f0d522fd47bd8cfd8b4a15225fac44d0e56020c0338c7718c231b466d85f1083e417c22f8c5f0f9e09143f6878705290f8633d8cd30106000c37686eb07c2026c25880331ed22fd21f0c67b089a0b0c669903500061cac6068785063a2fbc04883e119d71bb404b8003039e04147bd8083016e316c6868ccb072e056c609c0ed01ce304a3c2c6f30dda1e1266dc0831979334e1568cd296df020c81a800318ee2dbc8114cd38106135407080d5206a000c37686eb19a634ac66d81cf00620b546a0861916de134c68e4cdb89a631aa669c0e100062dbc04180b70cf60b0c07080d5206a000c37686eb19a63dec0e78031020a045416a834b01da039c5f78c130c3232247d68c0a99a7130c07080d5010640d43758c7718c231b481180931f160b545f9824301ce336a657c6191a650d2e261903500ce0d2c04880c50e9620843ac8c8d0c3233046278c53186132360338c5b1876314c665434b8986038406a806700ee0d2c65b8c4501260e5c0628fc1202d321e0fd8c5b189e)))) (q (q (q (ReplayFast.packedGroup 6 0xafc78c800317be013c6608fe503ee02d441987b7037206b426b80fb00de022c0dd82408373000c5ef81af01f601bc0fb869f0d520fe41f581ad07260e5c04581bf189d02d604787670f1602d416b8f65037230c215fccd719da1bcc37686f1060233cc60541cb99da1bcc37784151faa32220ddc6a70d3e1bac24584f9039502ee03780ba8027020c353869f0dd6135c1618101037611640a7801300de013c0d6844c837f3e3c0ba40138dda3c640418fe503ee023c0018bcb01822f9c0358249098e004c0cc88330f021edc0df90070b3506fe03881f7011e000c34b86a70de20fe41f5839302de00c400e8105037e1dac405878d057e0b5c16c8bc7097a0efc2f08288829f020c37986ed0de20c0423a8cf3029d11d600186ed19e62ed222cc6ed00061bcc3788bd1035a0ad417e8c9f140e0b74601804f1eca3c4c0d78c2519ce146c67841bb82021bb478c84d71fca07dc00186a70d3e1bac5e68ccf196e3374037806b098e06b40dd804f089b022c245860f09de19a20ddc003179a023c5ff80eb018a1d1c3a4883110661cfc3b380eb011e06ec15a800517f2027a0ebc6ed03ad0c4e3a680c48587020c67b86ef0de610543768adf07f6324a0ebcca91785072e3078668837304240dc414f8de61bc418086ed1806281c05ec2b517f102ee2b485650115020e37580bb01a203740f5808318ce31b4630809300d60c5c33d8cbd18ee417c7c582d10992317c5f982d7008a028c07487030e75020e04180bd0cf60b0c0a780bb01ba0344353869f0dd6072c10381d720be3e2c16a80350626023c0018bcb17da2f0c5e38bb500d61324204c045053303a47fd41d783ae19ec14c43e180d6419a14cc6ab0d3e0ec415b829883971aac34f81d7076202ec0e582148627182c78a41d78176084423a414f81061a7c05d80df1fc61a9c30986ab029e330469a900d07c2037c7f18d3504223f420a7c0bb01be3f8c161869f0d4e184c3958fe7011e07ac06e80d10d561bac22c83b1029e081c6a581d70576417c7c582d105aa0b5c1218313089a32fc6218c7b17f6325c20f810d008a03a400b8409013d11361cb8c4d187e2fc42f880e91f050c4e66490091531075e34f86a70c26075c1898cc8829f1aac34f8459076202ec06f8fe301ba0344375814f1fbe113416844598176037c7f1821108b10f861d883e1189d075e375904b03ad0a660018299179902ee05d8d0a8963040c26980e2817702ec3758099063a0b5401384750206128626a80e288eb19ec22cc2b700062fb43818be6889b0d542cd44099f4a1d0a051cff901450f861cb8a988697263c1f289a086271bac1cb8c4d18b622747db429980061bac5e58bbd209a2fb20ebc6ed0d4e1a7c66a861318922b020e5c4110b350306355869f0762000c3768bcb177a3ef45ea40bb817619ec060414f829e18643818fd6829f053c6a340c1856e03020a7c7031a95030600186ed0dd62f7c7f98bec817b000c15b8bde80271f643b380128177000c15b8bcc816f02dc1898311197502de4508cd0816b0afc00881be8107000c15b8bd48007020c0018409017a000a041d0730007020c00186ed0dd602d46338097039e00cc3e78083016a210463386ed012e000c0e78115185205f40eb8c15204a40d404980b7197641846688b6f0c32352c05d8c9b03fa07bc8318d068177130c262814f19fd02de0498083016a210463386ed012e000c0e78115185205f40eb8c15204a3ec439c88330e8202dc0f78c811f5a028460240b783ae02d467280831082319c37680970006073c08a8c2902fa30547d8873710621d543a3830b0126041403380c502aa130c26385210b46341a05ac1d70106000c37686eb01763cf405a807320c22dbc69680c103e202dc26d859f18323dec2d58c5c81831bac3768f3d01361264041800301823db463581cf006612c426d87030941030637586ed0136000c060834b0106000c03386ed18ca30f47dc8c7701de1334062874b10421f3414c905b082e108c634847b08b2148429585a318e10306041800300ce3dec6328fb918ee03bc26680c50e8e1d2c41888210e6e1f3414c905b0066105c2118c69008211ec64140b58dd61bb405d8f3d0106000c03381cb016a030405b84db0b46416c60c8521082e108c7bd853918d231ac68a80410ede02020e5c1d71fca1bac37680bb1e7a026c24c80830006072c7da8c6b197e03bc7bd81cf022a30ba0e5c1d701761bac376809b0006072c1a5c1cf00661e120e5cfe503961264041806718ee31946308ffd099a03bc14c905b084631a423d907b0012003c14a429989b630320e5c0830006137482d80331ed231d205dd03501760a648308cdb1ef6321c05d829920c2336c37680970006073c08a81d7182a3dec81a8b590396019c1a58f6d189e30c466b803d02fa02443e4865701890d2e05d829920c2336c37680970006073c08a81d7182a3dec81a83e116b2019c03b86f30dde024c44e834b018a130c39584c7099230ec6a3817d0b463c6429b8415192a06d41fd893a869740d4830889d00ce1d1c41887370696186443f8c2086971d1c418873700ce21fc61d4299839602ec0eb80830dda0b0c1a58f7b08ea075c05d81cb05860d2c37680970006073c08a8c151ef6329405d82c303ae072c1a5844d053213246a54299a052024c37680970006) (ReplayFast.packedGroup 6 0x1f3c03e480989a611b2401c37d0f4a1f041fe42f9819a032c1f942f785f20bdc38048018726056a3ffc4e1084211ba3fec6b90d6a0f423fcc32f0ce11fde31c82fc85ff044c0b742fb85fe1bfc17d47f1865e0fca3f7c6370e011fb67f4807c8fd718e4180478f808a091c04f878f05811f9e7c8807c8fc31e5c1ff47d9884e1094359475980fa3e443ac47d7873a1f563d787a28fa701740a047cf8e72402c05047cd81d60c2c022824505be0a4c3c0900b013d028e04680a28f9301ac7c1400980da00223e3c1ef196515162a28546825f042409743f180ea0fc20ddc1ef037512c603a84b08f8b07bc68d47bd83de32d222ec08d08b91eee1888ffe8103019c040407d80ce01f203fc06700fd0a4e0358292814b023405242c181220b0222dc06d08b5027e046809e893b024c24e445f80da117a0aac06902a90566034815882a701a40a9449b8126126a050c08d01411ee6414881c8f6f20a43ff47b390521f9a3d6c8290fa51e7e41487b28ec720a43b1479b90521fda3c9c8350f251c8e41087228ef720843bd434d90620d3238dc8310e351e6641887d68f2f1f1c3e2478d8f8e1eb23c5c7f10fc11e1e40a88088f0b20544004783902a1f523bfc8150ff11ca641c87288efb20e4401477990721ff23bac7bd0fdd1dbe3f6877c8ed7202c3f5476790161dd238fc8330e3d1d7641987788d27207c349472990321a4a00bc729002d1c8e39180168e3f1c7c00b471b8e36005a14dc0ed00ce0a6a3adc06b18f11d6608680691f5d1d5681890328e9b02647a1474b81323d12176c09905d91d2607e8f0e8e8f040479245e38d6e178a1c8c6b9072118ae375862a854f01cc15342d581320b52166c09905990b3e04c82ce85a30264168474581323c0a169c09905a5160637685808c5f1bac31745838dda160a2c2c6ed0b0915fe376857e88df01d4237416f80e205ba0bac07102e905de0388176811701bc04540b1812a02c20b9c07102e505c603881708bc31adc2f045e98d6e17a22f2c6b70bc9179e35b85e68c5b1bac31646318dd618c2314c6eb0c51072604b81c8839b025c0e6447180ea11c2239c07508e511b603a846c837302640dc47418da23d6239dc4291e611cae0398ef48ddf000c5f346e980062f8a33dc00317bd193e0018bda8b4f000c5e8454180062f2a261c0031785127e0018bbc88eb000c5dc445980062efa226c00317a90d1625f87008587190438042bf8226050214dd05d00f90a562e78036849f1ea440a8796848703bc7d8419780e2080c0cb816e84530f640ebc64505f9074618680f107f60d0a0e7cfc90f15072e2cf85a10a0e1612062c7ed0f7502de3c188210f71004e0db80131ef6000c05b8bdf1a0233b462782af056a3f940348cc119560e5c12282930f0e1fb43a280c504023eb460581af811a03ac16f8045013d031600981b7016e000c5ef82af198234047bd8c4f072e1aac34f83b119da1bcc377841519120fec54640b79ef6025c37986970dda1aac34f86f1018a01bc15782b5076206bc0e582011f5a03ec0d68fa1039e0c140e8801d20520e4404580b718b2075c5fc822907f208e43cd80930dda07ec1218f790986131c2cf8cc5072e27e2121c0eb182108a634b869f0dde09041e8856d0dd1075e05b81af012632e46128c03193e333c834804905ba091414987870fda1d1405241cb9a161bbc37984151ef61aac34f901a837f005c8218786818b000c37986ef17aa2f44062841503ad031604982011f4207447d68f7b00061bb45e88bbd20262ed45dc830d00d207ec02181bf013e1d044198749018a131c78c8be6837f000c16b82db20522f320ddc10702f6054a0dcc6eb209d06de15b814e835f01a40358c4282cb1084225401380260abc0a7415788ca15220a7c00317d5030604c8f048027004c63a40bd80aa3c4a009cd0b0dda0b0c78c8012816b137c3094013802606dc6a5408380d60a52009c0830de61bc4375801301320ca416882d5004e094418280b501ea3eec375801301320ca416a80b5006a009c00f86ab0d4e1a7c35480df0406081c33983b1017a183c0d785471e2102f6101800317962ef412783970c9d02d600983290dd6026416a824305a20b5c0418fe503ee023c05a8cc119da322403583fb01e23de43cf9026816b020c375801301320ca416882d5048600d4013801f05ae3f94353869f016a032c06f86730cde17ac33a80bd042203040a7860f09163c44045852102f233240fb806b052a1e1c3bf87ed10621d743cc834507f6127c61f414f80062f2c5e1841b00d60fec3cf40c18bd6090c01a8027003e3f940fb80030d4e1a7c5e88cb9188e41a4035810d0536183c3c3848b1e221fb404585210eba05e40ab40bd81961bbc3798415006a009c00f8fe503ee023c353869f042a02f4060860f09163c440b2808a8183000c5f384c7018102f601a802700061a9c34f8bd10c1e166c0b68f10816b1bc437986eb01320ca416882d504a20c1401382d7204e3f940fb808f017a02d4060c00317962f0c20d806b07f63de205ec00317a202d60798fba80271bac00980df01ba19cc06580d70d561a9c34f82c304060ec405a80c1009e183c245808b0452166a05ac083016a053c22c40b58de61bc418086ab0d3e0ec400186ed179a333c65b8c45072e02f44fc401381061bb40098cd70396)) (q (ReplayFast.packedGroup 6 0x34e444a80711b7e381c0c3817d1c79381e6a583b51a7205e444a8d6b1b7e34bc7084dbf82f235ac0378d6d02f222540378d8d00e201bc0bd8d789ad7009400c838d028134e606d80d70b3e1bb435a86e707961c0406c863d019219141b1807300de0f1c69c82b8912b035c064824107ae08f21e1c0db019218f427e43b5876a352c0bc806f0dde1ad406d80c9004a006437383c31ad6225427e813d028218f47ae4d6b82f2009400c8dbf1c6635aa6dfc0711cbd35ae0be81811c1d2256038806f1aee35ac6c543c382f2035c06483c2876b352c0bc80db01ae03242b585a1076a390c1e1c3cb04810ed606b80db0b4205e401280191b7e05041e183b5112936fe038806f1b7e35dc6b5c17b1ad536fe0388e35030e381a44ac0d701b6168470a817901b201c4012801907ea22546df8e35030e38cc7034dbf80e201bc6bb83971b7d390e038806f1b1638ec71ac17901ae0324012801902fa06041e582411c1e38ce1e381409c2b05e406b80c900e601c4037802500323694721817d030238547378141078609026f7cea71dd217c47794d4b879e21726a3c3e51eaa35161fe8d418f2e210a69cc019004e19043228288987b0f7461e4d358f4a0dfa699c333057134be0388d2d8302061c7044d2b9a4a112a694c86110b2115c42d4d2580ea01cc2e0860e9a430c2c3e440098012020a68ec121022e078a68dc2451a2f0c64041404f809e03cc0454d1589c211ba318c5c90c61344633285c90c11343606780cd0ce5341e2be8efc9a03128c5e34cff83b2051267ec8250fea175a60ec6d90d651f7e38b8f368d1b10e43ef851f0d1a1a442ed8ccf06fd1f7e3ef87e30efe1e3460e43818d1e0e0267dc43919ef16e42eb4cf38a0e15fc612854c99e3186c7c2870485db170c40a82ed0c5133b625584c099d717042f04ce78db2150a608cf490f3630441bf4ce58c9216ec30d444787ba19140578300887f10fc2238036982b0f941ff481d8136026440e47fb982a1fea671c0950132190c141830299c309dc17d4cdd8136025c2c14cdb9df61c1a668c09b0132205404a802f003618dc6684cd78c5e18c4319867099ab09fc2f14cd38ac204ac7b14cd1898213b42254ccf8efe1ea2665c8250dbd332604a809703cd21a61eb8095012e21a20abc6d502ad319e06a80d10136025c65d85a10b0521b6633886c998b16e42ec486984720792428c851025621a2660c6cf1e9d319e1eb80950056006c04b83c9077e319a65fc3d904ee0c0a65ecf4b10790f4e35c83d29977026c04b8cb98a0e161265bc6b91eb932d604a809704660792659c095012e06640c981e0995f025404b81e4915300ac068816f032600ac068816f10da025404b81e1046622a23dcc7b91079096e12d825d0d6532ae03582450e3532a6264841f0be2117a652c10d1891328604984c70699327e07580f11aa1325e10581c8992b1b143834c9381fe08140714c8f81fe323610380e2991313842394c8784a20b32029c053011520de41b882299073bc475285f11dc9320677f86de874701c41d14c7f8b72176a63ec061103131ee403861c98f319e463ac72f105531c65ef8ef8988f1b4c62343a380ea152a1cdc39b0d160e8a637c309061637ba634c605054d319e0a081e6988f159c6234c658fda1d0a62fd059013d317632085e098b7039c01d80a098b3026419380e298ab18dc3154c5386420fb2627c1211df9313638f8738989301a48354c478e1e3d32622c0cf019a19ba0e7c3090686073c8284c438612091c16c82c09883082408d81768a6f14dc26f8472984b13646124c3f84160c9c1f64c3d815e07a261dc32107ed1fce2db85d88ef31de43f947118e221c0261ac5070b01051608a81c8827f051400e813e9863192c38342ed86520bb2617c5d70b6a18a2614c6330e013096214846e98431c343804c1d8702306634785da982b1e341be4c1389562e52608c68f0bad3036141839097f71af42e184ab0afe2fec314416782ce302636c854c980b1c541af868698071c4c3804bfb8c8e161c3824bf986ce0f941cf43d387a61c025fac4ab0b09187e325861e97e7170c3144bf1895615fa5f7c5c7006d2fb619383f297d71adc1614be78e2a1c025f1c5c70b8a00da5efd04907fd2f6e11b822701c50b8e19e82e297ab024c04881f8900f209c40341f98b721882007cfed001e020a0fbc1f703ea07e20fbc1f71c6607f473141f783f607dc0ff8e349043040441041f983f207dc724476d88b61db404044a1840e04042504bd19ee61cfa5e6c5c90c5103163a780c507d52f2e23d847d1d712f1e2cb85070afd2f0e104811b03912efe32284c0977b04840e44bb987f607c414d4bb583f60e5c0a94b958a0e163c2bf48158c6a20525b7c1c91f3e048c2bf43a58a7a12240b983a510112d6605781e4958300fc04042958ba20a522fdc5fb0c021aca1d2c3a5075e24ee216842b0d6523663b7801691af0e5c083875b1f2a054a468c3bb07d92286269846e913b135424a84fc90ff122423948418226064409e4839891a022a41ac40b0e0120ce108816e906318dc31748298f7e0ff23e7c5c30bc11a1601d87ce8d071a143418700904316ac11f48178426205a40fc6710cde20762e4862e8ee3087c050900b0ee120663ec844a902f0cbc79448158b8618ba405c6330c5d1e3e16e878e8f9f) (ReplayFast.packedGroup 6 0x217e769847f1dc9102623b807510be3cc42048bcb1a3e11fc6874bcb88f611f476c485f836e161c23b870110be16cc1e1485f836e1c0406c80c908221a0c126c64506c508861268e0f10be08846918bcb08ee11ec23e8d131aa2000c76c84bb0e0207746be4d81804a00641ec83dd027535f603882b11d2a3a2472d8d7b807e35be076818103de3576838807c97970934707885f0442348c23e8bcb03ba036406b807300e23a247528e5b1d8203b40c081ef0f7a0c2c81e83931c2a3b326a9c2670706333c2ee4bcb88ee11ec23e8d131aa22f2a689cf311a252f2e23e847b00060364039807100ca009c38084bb1dae393474d8bcb0b5612d4077830b1cf23b540f786450c6e12fc26282cf1bee354c7574d2390be01d46918ee49aaf0c448014d23844211fc707824d10be348c2d58d51000601d47418ed31a4e355c25d87011aba38cc7634d5d80e201d472b81ef030203b40398f031d41355e03880751cae07bc0c080ed1a4e01cc750800301b20324012801907261ef475f83bb1aae12ec380838d081604ec1ee83629aaf01d40388e5700e63a843408eeb06323e4a6a9c03b1d95348e6a8800300ea3b8c691847f1da216cc0ee8f249aa301d46a885a91dd1354623e85a91ddd353e41b903a83bb06940128019071a077409d4d338be221825f0cbe11b9d33fe31f87008443217c03782211bad1156185824505be11520efc0c90032077a22ac0a3013e11543a19019010508861108ca580ea01bc6e78c6f80de2f8623c8dc6881301d40378be117b211e45eb42219c1e093442f8f290b5616a46a88477004a006425984bd09763cc478e838d044210241588d330292050c06c802707ba0764166806f193e036406b807300e205e41dd83ed1a9e31bc6ba8da31afa36bc1f08dbc88130934707885f1e5212cc25e84bb08ee3cc41108d511e3a0e3427985ab01b2035c06480250032329467f8d3306c60ba41ee813b01b2035c0bc83bb07da10246a7c07500e601c40378d731b3e35ec6d583e11b751026039806f00ca369c6c68dd31aca365c6bf8dc1062e1022699c06f1b713296039806f1a65102604984c5081131be039807100de35e46d38d8d1ba635fc293830b03de024c2628ca4844316ac6a88c6f1a9e08826a8c0db01ae01d403886a90d3e1bb42a485a29a9f0e3c01280191e3a0f5c1e4813a98df01bc4238f1d081636e2423c06f036e169a110c3f9066608841ea83048443354c0378c9f01b201d40388065004e0b344238c6f1a9e35446c88d6f1b2a36046c981ef044213147d14d51808a3f2c04f4221830607bc1104d4f80e601bc18583091b3131be0378c9f00ea01cc03880651aba35446af8d4f18de07bc2628f789aa70364037802705ae0b346c78d5305b2355a6c7c2db05be363a798c02900321adc2254f2980de376a792c4bb0e01217e707806f10be16946ed4ecb85b6028a751ceb902913a0601280190d72050272acd6b0e01217e707824d1d4611ec001807500e216942d785ad1caa3a0469181ab030235ac380843910bd3a8e1268e0f0b4a3a8a42fc64110bd3ae601480190c82112a751c4770b5a3b6c00180290032112c32081ab029138fe7218e7a9c1f383c75c824c9c1f0ed4471806f0aba375c1da88e30aba38fc4258e0f049a11dc06d80c900ea01cc032802900323a1c22586b70c823a9477a88e109fa12f464184551bfe19fc340803b02921c0476081a51d460c2c74482991ccd3a1e23d8ed89c7f0ed4471824d08ee15747248e869c5f2094697c7a51ea10936308806f08ea11dc06d80c900e601c400a847b08fa3b2c7168e231c2e382471785a5109613f41e184b3097a38ac6ef84c51c7e00ec07388e10be234bc718424b849a092c3944f198dba3c5e39488229e27060c293885a9e2301bc6eb4d21834a390a3a7c5c10bc517ce35686a10a9105260128019028232dc09e410f861601943a9874f1a421c7c7c385f30bde043c08882930e52052441186dd10cd3c3e83f87809e0b024c3e34f03862e40f277ac47b08fa3b6477784b31c7e3bb275cc477076a3922721ce43112a2f9a697c6810cfe3874380830b146e3ae47084a3780ca34bc0f78a369de71e941c14e3f883e131406d80d70bd616842908e3f08bd184603a8e268c1b1844350860c9c87035c0648e429d9700a400c86b7089630aa75cc1b111293a9e1da857083bf077c0584ea381ae33fa743c0751dc939be35e87049cd312ac3144e638a4215c272cc2451a4139260d5857a9c8706c41204e3fa102126a71dc41f093538d606b80251df938ce06c80d71c2b100c1fa4e0f81b6035c03786ed0b3e1bba703c7a506f937662db85d68edb099c2ee401580de35b2003c015000e1db26eac07100de35e26a5c06f1b1905260a581490e4d34e6321870090070d9c40147fb8ff61fca429c07500de37642f88dca876b214c6a583b501b6035c03a80710b4234e42cf4dcd9c7e36540c08e689aef217446485591185352e06d80d70da61682429c3cb076a01cc6a58ea300e239647038d7701b2035c06483cf04823a1c0c083bd10a60e5c1fa8eca9a970ed47038d4b07960f3c6bb807101ae03241208e3b031621726a5ce07076a35dc0c28d4a9aef01d4038806f1baa35dc2938dcc9c0f01c41da80750a9623226dfc6c50c9a3d0269cc5070a910ed66a58179076a))) (q (q (ReplayFast.packedGroup 6 0x32478f868309f90f8603a841100de193c06c80d7019201cc038802706c61a0c27981d5112a05e41dd82cd07da3a8472b8eb11cca0f84763449d897a217a161c0751a4d05260a482c2868b07ec78142c380ea3a0a14cc1ef053505260a481ef044301c403a8e5683bb319402341498c2200140c380ed007a05243f6877282931844002818701da087a09dc09104921c7a087c043008f03a405040158c7a178a002c22103ba0054002810f0c2201bc6e384770ade132c16180db01920f0c27e807300de019401280191ada06ac6908d8d1b4e0d14340867f1b720c2c380838d029204ec6b281d9011a011c14c8d7e868b01d4039806f0c1a37742f888e0821f00140ee810f00de16bc6c6410f800a01d4037810f1b9d077e2d68344829336040ef410f800a20d40378149097e043c6a64149800a0884038806f029214ac6bc414988ee07740d58015000a12740a48577004a006409e8217106a035c25f84b503ca2e5477e46e7842e01bc03286e70ea2327c0748d588dcf0c2c373445f8996036c06c806f0fa2117c2f585f10ce2377241ac2210ade0774002849d05861f8e2d687008adf161c03a807100de1aa434f86ed093e153429588c6858701bc01280190d722edc0d5814082b731d433b414980de1ad42b3870f1b8e053c21c82c31199043e00281dd00de009400c810f0ade0f1c0a08d6c821f0054002806f1b8e03a4046822103ba00140a481f31baa14ac265854f00de019420c80470fc60ac46dc8d6d061606ac3a8810f0fa2056a3f1c04701d2127426581f301b201bc032802717d2053c6cb85ad0e02191431b82cf1b620c4416e80a28dcf0c446d4449d80de35b40d58d6a82930014039806f1b4d001624e8041000a07741108835029216bc2d686e703e603b403a80710fc6395a373c00300ea382c64281ab1ca9052623b8835000a077403a8e27000606ac72486e7029120d624e8041000a0774110847700ea01c472b81fd0f963a0c07687e3830235723e5c5af0785140e31d8cea893b005400280751da5001623d80150732077423d8015093a16bc00281811cf51276002817908f6000c00a81dd08ee01c4711849d0302393a24ece8101b6032427e83c31c7d00160ee801508f600140d58e22800b088400a847b073214ac0fe84cb093a211403a807300ca3a740028ebb0d0218346998edc893b005423d80db019211dc11081dd09960e6429584fd10b607f42a7856710ce1b8c41287dd0a3e140c0aa84758b1a1dd43af439980e2393a00ac1dd0442161c23b8029004a006400a8eb90356112c0a0838f0bc606ac35385251d461b9c2bb401583ba11d424e8015097a16bc6ef83991c2112760388e0888eb1f8c110807108ea14ac704447584421f8c23b847503b901e618580ef00ca00147f6817900f23fac087815b88be0044147815a8827104c41a4475802a01bc23a84cb1e62036c064807300e2019470b8e09097612cc25e84fd03fa38ac6ef8093083e00ec073849d195238c43408e1d0616001451b81791c86384224ec0e7012601cc70b80d900ca009c3e58feb20fe402c7f6849d08ba0c4430a82d7059e38623f1c0750fc6389a424c24505251f8e03a806f0c9e0774110858708ee00a401280191d7206ac2258ea302821b9c1c785770a4a178a398c64d0be91a1639886e28a4b01d403886ad0d421532291c64d07ca32521ccc181073110263f1878d07050e66076868483bb01c4291839908fa396c23b82210812148c0018853073211ec23e85251a26161c1d18ed91c5a3b0425d81dd10923c7c0c08e888a4b01cc752439980ea01cc750807500e2395c20480751d7e0884204852310a6000c2c38075073206140c08e251a3e39fc0ee88cf1e3d0e66185852301de08840fe840910a6161c1d18f93207a0e4c1cc83951126149442d83cf078a234c7b088889127000c03a8e251a3e3b140ee88930e02233e25d885e9127036406b871707e92126265806503fa14ac424800581de0c2c1a68c490e6e001403e48538b0e0e8c429807300e201944678bcb1d823a9472d84b3097a03bc18581fd1dda224c6ff48cf8b0e0e8c429807500e601c40328ebd1ca63a7c42f80ef03fa0c2c25984bd1dbe37e4449cca100761cfc050485388ee35dc4648557079e238a291c2210b0e0e8c4498f110a4601d4038806f10a5224e0378dd70442161c00a81dd074611dc0378ca51e6212ec308814f0e023c7c38788928c2301d40378dce8b63036c06c802920b63e6c00941dd8df207742d9440980de10246b684090c2211f47164409844210242d886f90b0e0e8c23b80db019201d40398071056207742d984fd0d021834691847d1d4a396c778852b0be2233a691c07510be12cc03a807300e23bac7498ea11cae3a0c77084cf06323c122d8c6f90b0e0e8c23b80db019201d4038806f03ba16cc27e86810b62372c429cd730a4a23222d8c07300ea18342c383a300e201bc2918d751b46214c29588ce8a47148c46444098442102420986f5036e11dc06d80d9019201c434184fd05620d8c38785b105ae35446be8bcb08fa12f47448e5b1d2a348c6ff4d7d8442161c1d1806f1bae224e110807100de148c4698d8d1af240ec7898825078a0eec3d288891ea2224a6a8c07500de373c03a885f097a01d40388e831d26395c6fd8d2381da060401f8c5f052d) (ReplayFast.packedGroup 6 0x52423d801900f2041c23b80db019201cc03280e9018613f4290857b076a39ec74e81fd099603b40078c491d760c643408edc81d3001405f817d029211ec00c80790b4a39ec07682c2817f010c03c800508ee01bc05f817b02a606dc2d78bc101d1077e34d86950a9906de23b857b02a611dc35a80e88187030c2bc401988ee01e40028019017e05f40a98f3101d1054e03785b1098503a6037824d1b19030e11083b4817f010c42a4019800a05ec0218079029211dc014801910ba02fc37285671a5634a205fc00502f6010c23b81ef00f2041c0a480290032219c22585770a4205543af8775018602fc265858c81871aec35f8d2510c102fe23b804300f200140bd88670aee148442281ef0866153c08381490dc220ac41187831df61c2438284cd06363124076848481731cd438240478f02020a021c005029201e405f80b902a606c40bc804300e601bc0238d8303de03a43b8404780de01946c68043011a041c0f780e90186011a0a9c06f097a3592061c74320163f0c0fb81550186113c0a940b9817e01e40d88179000a041c0a4807300de01940db828d03be352c0f783b9096e02e46ce8db51ab60c2c078810f201607da05cc477096e07bc083806f00ca106402583e10b0e0ed412180c3017207dc80580471ac9090e25b81ef00e601bc1f68d551ab20c2c078824287db01cc037806502a6369a1f0c04b083201cc037806507c214ac2298d6302a636921f0c1ef020e01cc03781550eae402c0238d551ab2358c18584cb07450ee60bc81b1051a352c08385a50772106402581ef00de12dc1f080b909961dc46b143e180e601bc03283e11b36054c6ac43e183de041c039806f01e21dc46aa83e11ac50ee60f7807300de36746da8dc5061603c429584cb1891077e0a48079017e0a340db81b102f200140ef83b9098a01bc6c6806f1b7201cc0378da701e207bc083806f00ca0c2c79983971b810ee60378dd283bf052403c80bf051a06dc0d88179000a041c06c807300de019401381df1b0e36846e18db703de106402580f1061607dc805871f027609146d68d93059a0b5c177809f1abd077e06c80d703be100c46843a383de03c462441df82920e8c03c80bf051a06dc0d88179000a11dc0ef83b9078613021dcc3a3051a06c40bc806f0b4a16b41dc81ef03fa362a1dcc3b90e0203640378027177e13cc31b82cf1b1a01cc0378da7083e1314037806502a61b9c6b1852b08bd0ee637d84c083bf1314083807300de0ee42d281df17ca2f045e48bcf07c307f429580f1061631221dcc06f1a9607bc1f083b901e236e21f0c07300de36e41858da6877311dc2628c490a4214ac75343a381b2035c1dc8012851b0a34049806f096e374a146c08d00de35920fbc75703ee1d4a121c1071cc631220fbc45302a906de05f8079029200140378be9036e1a046ee807300ea1834037810700e601941588da71b8e365c2f884190096091442681bf1a3506de23b80db019213f40fb85a50b5a15a432281b683ef036406483c906c506de0db80d9019201bc209870106c60f74437852b1bb502fe03c81b1029211ec14680bf097a39ea05fc28d00f206c40398e71051a0524002803d00f2041c0fb81b102f201946f580e7017e0ac473541f7851a01e40d88149000a07dc07380ef1bc907de23b81b102f2041c06d80c91cea090c39b8f7303ee0e8c1f08de90cea169427e43a384861ce4805803d0746027a1f0c24306161cf43d083471bd60e8e16b810704861cdc7b98bb5004e0b6c73b874b1ce50a360a4847b000a05e403c828d01da00f43f38477020e07dc3e283b51cc50a360f780ed007a05e408385a507461dc414681f71c010b0e0f7810705863f0c83743a381da12f43f382c383ee3b6a146c0ed0fcd003e0f780ed020e090c18587371fd23dcc7d587c508ae114c00740bf811a091405f8297089e313205fc245011a039c14b87371ee63eac655815508a202fc041407982920014146807908fa3a2401e8d6e80f3001403c85ab02920a340be8107058607f4265852b08ea07da161c14908fa3bba03cc005051a05f40a480790586161c29583a307da216a161c079076a22e203cc149058601bc002812700e20a340be885d036a085c23b80db019211f474384b3109613f436d800300ea01cc01480191d4a3bb4262841f1dea238422b8c830d7e112c340867f0dba2fac760882f081a01e43cb88c103f60ffa161c5870a560e8c464428d800a3c440bf81490a4e0a3416183e10b5608cc1d1886e87c30f8446443ed879e234a1f0c07500e2152c2c383b50aba238a161c07500e2216c2a585ab10b90a360bf8527024e01d4038806f036a216c2a5885d0b1e31bc25e8e35024e078442741538086023408381ef008e03a43a1873f1f861c8c1a6828d02a50886295885a83ef07f4295815482930524002807503ee3afc16180050c22088403a849c844308840be807500e637ec75082430e72402c62d42c388ee0b0c798814900ea01bc327824c85870524308807500de193c23b82c310be093606d80c903621f2c2d78e4309f907de12682c303ed093620880d9019218f4126423f8562178a0fbc41100ea01bc327847701b2035c064807300e2009434183e1047e08ec41084f302f2103c17483bb03920fb40fb8ea11cae3ac446b8ec687c30f741f0468381b6)) (q (ReplayFast.packedGroup 6 0x12e40f34d258daa1acc0a9c5cb02a531ee2e68c7a8fd31fa42964d2388b22e7224fc6bd093d1e66138827d006d1cfe3cc873e9a4309f41c8485f8d86217a66dc6dd1dfe33124a6c5610aa62532406ccdb1019213e1f2864b109d346e189876b0b19345e19e8d449a2702ac0f44d0786ce04ac1bf47fb84ce1fea2b5c6d30ad63d6267fc10d1ea620da51fc6c70d9228fa67ec5b90c39184e133861305c91d5e272875699d704ac133868c8ff70d9c3fd4ce58a8e152426f859e99c7078c0f28ccf80ae0502657c0cf0b4132a608f81728bcb09fc2f24ca58a121aca650c64b16d10a1e09c82870721327e02d81e69927192c3a24c85867a19e219ac33b066a0c4a63fc64d0cf131c636a8c7098f70a7c3074bcb84a22f2a63bc63b0bd131c6232860e98df18ec41a4c6d8256252a635c64b0ced31a602a82b898cb0a042f44c638882179a5b3cb6712b9251e2ae8561128d318663d86de98bf16ec329861c96cf157c5b346858d0a147a541c3670d860e72537ca830aba29ba62dc55d155d312e26d85a096bb312c2a9855d16b9312e5b3855116ed31262e385e0984316ec324861c9833183c30482a30cdd149606b859f0a492fee158841497e7031c0688241195d2fbe36186c1154503d60f181e701ea09023e5c7cb09812f2e18e82ce97931af47b14b9d8c9639ba5b9c15b1ead2db636b82a50b82182a5b5cd450e0d2da663c903a946f193433b48f98c1e182c471c4e108d91bbe32086ee91c31d141f28d448c27184c3ca48d784ce234e35e88d290070cf4133880291a740ec78088250d1e381a468c16f0a99233e36b85cd0d65233602b80f70161232677f86dc918f171c13985e2918b1b5435948c3853e173412f48c181e2396238ec63b0e3922e632988071f0a325244ac26711270f944014889990233da423c333108d1146228880690eb201c7c2886090df04ac2d1486780c2112a430c6530d8a1c1242fc3671e31217634a86990c1117d622b85570dc220ac3c285f490b70d9c366872890ab16ec329849c90a717a42f1844917dd0e0e6678382909f35143a2484d8b8233ca3d4c5b906ce1b2441b87a90f461dfc394851318fd212e3fa87a507060df428e8c188fa31f4477c4847842e1002422c6bf0dbd2106133883786ce0df241ac2610e9d20862a98b72900f16ec329861a90031dec13545d3854a183a217c42f0ba51fb636a86088fc31f8442147e78006230a3e8c3671ebd134626884fc88eb0f5423a45a38b461b823e5c4d120ad115607584548f8b000c462477587ca31c23b8c03100660b5407090568e23037406f87108ebf082c1f9475d806600840a0475789e2038a3a9c6b50e1e1c023a8c509006d1d361ac83048e8b1b241f287068e6b088c0714731885e415a38fc6d50a85003e2dd86bf001d1c7621784230bc11c4616a803520ad0e6635f839919c9116622c883c8ddf110c67546e78c9a3daa341c10109f919ee26e866e8cd72014334c80f0ced193e36886088c273d241c146118c96194c5b545b18c96194c5ce45a39de620922bcc50b0d6515be2a6854302c215ea2a0c6b51841149e34a870081b304ac4984027804e036416a44c38d6a1c4224fc8370dc1127622b85f488eb0d54182407d80fa2db222fc64b1ed511767178ef8850b112414285e688b3209c81d44538c9a3252228c8071ecd113e13d85e8883709ec2f14325900e187a12bc257064a0b52209c6531511103e194866e881b18dc5fd43a583420e921dcc6c50e6108f6360823c827701ac09d43219796217a176c6ff05d907d61908c92825f061c09741bb865a31a2086c3e51ea9039e03481ba81b7039c22e408f811e1bac376809318da3cf4635809118c64184630871d18ee1a9c34f83b880e71bb40e680330dd63e7c06f90570416004a014c0270dd6036416a802501ae3da47dc807100de127c22c810d00ea193c01486ed01b6415c33d84c5108e01cc2a0830b0ade1bbc2d1852103ea004c7cd841b10020fda201c63517e507de10681f687db0f6467143e1864a1d121e1c4e30652038a1dcc5f10c2622b21dac26705c90e6640386e086371abc30742c38b8618d42f1428d83de0604781424d8cfa31d4371424385b20742004c4dd0652189c3364007800e002211ec5530a0214ba110c8f90aba241203ec64d0c962da201dc03b00f907de0918d0682b33e540ac41dd848a0c5c14941b780a221020a9c5cd006d02e635e80b88293108440440e984ae1d3203ec0e718be01f2061c6370b9e12a431440bf87ba1c4c67f40798cd2038433540658eba1e02021c23d0fbe08ea00cc6bf0b6e33f436f400f9e2e1b7a002c5f11a2d000e0388149000600146ea847d1cb500160018149000a375423b847b008601c4037849f049a38f2002c0650032000c0a48005024e11dc10b800f08f6010c03c81e900e201bc24f80db019201d403983c309fa1c0433f8e451cc218342f8887480f311ec03884bd1c9d0196001814900e201bc032847b1af101960018005001e1bf4038806f093e11dc12683991c7a01c425e803d01da061c0ee8de28033000c0028019001d010e0388f31189500662d285af00e2006402181f31cbd010e0388e3c803316bc0388e3d030e03b401e8d5c801f01c40378d79000702fc001804300f211dc007824d0b5e1ad42bd400f8086001405f817d108a) (ReplayFast.packedGroup 6 0x178c2bd86b709720be402986e9075512e631d85e30d6e1c7400986b30d7609846c48b8e87e318ec4638e1703da0574220815f0af60fc4211c16b07a10fc6285802b0d6e0f441bb86d907e236aa0e5c3771b55048e0ae8123036b35d45b341238c76231c0b38e1703da0574220815f022a048c090811b038200ac0e5857b036a0cc66f183d0836b18ec46382d30bc61adc1e88331036a1d7c7b883ab87561aca0dac2b103690cc66868053048235a44ac41b5836a2bf20e5c123023607042bd8ce50db20f420b3c63b1809057e01b8e0d012e025406380d11b0d05763f38e170c76231c21185e10d5a1a9c35785c502ba2d1c01b8255012e026c06881cb19b9057631d84230bc2171435786ad118e36d40f68e170f96025405380370262365c0b3812502be05741f7863b0bc217143e580950bd2231c1698b8f1eae208c77d84e901c60d4c64181b585560cc20b3c1310c7617842e287cb0bd2385c0e0811b03a6059c2b881b482cf171428184e91142167c0b344239c2e18ec463844109721ab435788d5168e108c01b80970b092d1e0988d83038a04942c2816102ba128c2d048d591aa12e42ef84410c76214c6cb8b468a9b3cf4797854c9b2f04c435086af0d5a153c5ae816119ca07040924b478c7612e42ef844110a617044638db505a6385c25e84e909ee16746d080e30b3e0d4c0b385711bda282225cc63b03da178c25c8b470df222f46ba83bb1eae208c77d82b10d0e320e3238d9715c12d1e0688097013637a404a802b1b3606940f2466388d6198c3f6456f99062d1a25cce170c76231c22080370bc607b435b84b90ade363e28781c5096616122b7c6f90ade2d741dd82b10d0e191c6c78b8e8adf09842b784bd02620584712850b1b4207840d88ce48adf142c37986f9038204846d586b309d213dc35d80e31e6a0d4c2b786870c8e36ba25cce170c76231c22080370262386428781c509721612712c6a30d4a049270cce170c76231c22085e31b6a07b435b8e19077600dc16983ef00261c0409882b1055612f47124daf9b5e2e3a712c1e909d219fc198822e9c3336d438e4e178c7611246324db58c76170c2f08c058bc612cc6da41ed8c761adc1eb8715180a3d1c38085e1097a12cc01481ed0025378e36b82a511f136be6d78de28b8f171c139829d06ea097a70ac2ad0761383e14e825e96a3180c3594ac98b0e16ca2b7ca6f16a22b2467f87d50b0e051c2b74bc78afe16145e3820d01c5316e36b860e9593316c5644bed97da081410581e484eb171c13a85e28403080477e47d383d2079408a87d29c1b017c0a04afd89d22bf2705c5090861329636c8ca49bf70f6c0f481e5026637ea0eac58f1c0a07542d94e078aa615745994e058b1e30d2700c65f0c5515e636a85789bf7025c01b4df987c2376a6f9c6f903d1149609a80628847026c21141678d5a1a842e381670a9a22a42924df18df21a1a38ec71d09d2415a6f5c6ed1bd537b66f68ea91be60b747464ded9bda0b6416f8df09bdb37b416d8e8a9bef0f944f84deb86ee30726f4ccb90b06379626a85a09bc729243e88a8c9bbb18ec25985e89bb718344a5873a9b0707146c14ce7863a0b4260ec5071839059e0b38ce69bab0c74191862a9ba70c74166420987be1ed20b8c20902e1373e03085e09b9709441694dc78412046c0b748599ad221626c4ca7b10de2562014c02903ca07a404b8dc5022a3cec02f80130847108c01b4d758aba2bc26b4cd751c1a35a40c08e0482ab041c0aa4d759b1235d40c38e389b1305ec0be8d8887e30fc42a44dc5806a00c43768efd1efe037c6e1d05b00251e9e3d3837c9897312c2c24dbb89be11ba3dece891bae3b0472d87bd1d4936e60e081e3040604925fcc6c917f115be2a7854b16b9149635086ad0ade14926dbc2130b3e03841f94db58b8618ec201862f04a236a2292c2550a4a00da3eac8370faa2fe210ac1c30b01058e0b182149b2b36545754db1863e182a6d7c6bd0dc2208c77d8d969b1f363c56f4dad9d6a3a3c16c8eaa9b571b642bc4da98c5e19841664da78bc61abc2e285c70722369609980369b470dc41b9803686ef0dd41bb80369b17362c07a4d7d838a16125a1cd7d168536860e08131044607826cec6d90a160ddc3594d9b83d2079c1118efc9b33161c22c4d978e8a2a520b3c57b02ce15c25a8cb510aba2cd26cac3e5153d364e0e185849b231e7c41e4d8f9afe2a4a08bc11702321aca6a6c6bd1a991cd610385a0845f08bc39a4d8b840e078a6c3c24103c1106e2e186390835360e28785809b0316540b6854c88b311647374d7f87ca3daa6bec5530ac224e2258c4b10c1d2d8e2a9856112a515462a8855f0aaa2d8a5c3c96f0aaa2e1a5a1cb430aaa250a6bbc3e50f6935ce28b8888921715742b0890a9ab700ac6ad490d8aa6158448644b5896a1c024a5c6d50c1515464a5855112ad35be5138555122535ae0a689fe90671524419854295572aac4a0814d167d188615d84990c410fd606680cb07e9359621084709ac716e430d41b5856a06d26afc4650aca125a6aec3e507f931e63258c791ead356e00d81411991225619e8894893b192424e46698fea19a26acc6c91aab0f943258d51867a2daa6a6c6c70d922af26a5c3e50fc21d126a2c6d11a671c3c2b68f4c9a5713d427380e29a531534232857a8973))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c1e383cb077a076431986870cc2108c3ec4b3587ba26a23eccae10b3e24ac527812b1c41167e1f28a948a63167c63380e283b30ef438688cb1e9a06ac1e6838d0dd61ad40ec805f1c1a1f6408b85c308950f3607e820483b318cc38688cb1e9a06ac37583cd071a04fc0ec85a50ae614c426a86b5197e007c00e805d06f22cd43594cbf8c661f3c38688cb1e9a06ac37583cd071a04fc0ec83dd0b4a15cc29884d50d6a0504018811705122cd62e48b3517ea167a59ac58701ba166415382b906662b8455fcd47157d2abe59a8d47155d21c61f28a8e879b0f3443848cb89e61b4c35184d51e5a16841068bf490e30f4c1eb813e857f017c15f480b8136026440541e18aa6232a06bc64101ad025e04a8099197d008e04a809700460784279887091d7006c0168e3e805723ac086402380460254017802b003600b409e8dfb028138fe1ac82888def025404c86f70df20c0a71cc3590d0d38d631c881c9c6719147854631813602643184e318d4a1abc304481f903e18b2717c4bb1e3d38ae320874e86371a9418d4cd781aa034c04d809919ad214e32088529c4f00d401983788a8318fc2a0402786060c14013907c97a300cc286858517a215fa70cc8c919ed164625185910afd380604c809b102937c61ec827705f9174e34c869508ca174a6f6d0470c1537763618fd3106d36ee422882b0e5e19f23e6ccf51962303c3e68cc69b6f08e42d945d79f1a175a6dac47f1a311da6081876899f30c641858cf89b5f0c2c0414dab897a125a6d0c4871a31366e2db885a9b2f1adc35a89dc84571bd4115874d8b2a16ca091c6c3024501c653c80710d2a1a6c3a680e295171adc0b24a798d2a1a6c10382030a8d118e095898c80eb1a5434d846309aa150a038c6950d3601c403a854892af29e4095895692d325a40958a8a9b1f1b5c1d84d8d8b9218aa630c5bb0c9231826c4c3330971361e08b8036852f03bc14b4d6f84f6190c2f141cb839600da6b5c4e309b62f321b4c36906fd0d0e1a182969ad31bb438047e98d8e1fa43844d4199f6157446443f18b920fc2686c781035f402c0d745e98c8217a2676c65f1799339604c832902b92e065c0855512d133562538430997b1b5463d890f006d305619482d488e7134c23947b38f3e1ecc1cf86910a5d23ae6a08c14911704042d9454d8a9a19f2442c8eb110a099c4454c8387ae079263ac25b05992d261fc829a843b07bc0c0821c8e97096c3a5434396920d0a626c4870291301620f84c508b52f7e24c857e97a308340e44211842205d20e7c24705b2073a023c311008d289e4898d6b144d1f6601a803306f21f623a9c3dd0c721d4a0b8c0f50406078a08dc11b02e12d9e028814096bb05d40b980cb003a022a38ec6350e3904ee034806b0741011e09d8046968f3f0c391850502a92bf60c98959822605ca107c20f02e9251e0958d34921f172c234860e8f731ee438448d58dda150244dc6b10d4a151a42cc561121d1f9e4868d6e89871bac31b84c28f0f192c3348cc48eff0a9436b85c90c1512be257857e8cd7181424b44b98b721dfc3c384b90bb108263258209082a0ccc5b4461b8cd6186a3eac6c90fa91d7e3648cbd1ea91d3625084d30a8509760338f6e821f0b44166825d0c51039e0878bd101cd1cb6313840e8e3b170c315467381de02022f0c2910bed177e36d83d0843b03b410e900f00fd15be33c854d98ea1b7a288c17d02f63632281cc4d010112e667e826105760bf222ac63f0e2a0d6c343442384260fda1f9c25b05a906fe12281bf03b90fc63198e00875f02bc5df428787b60a1a142c64505090eae31b8cec84eb190c13a433180da1152102c051011507b62f088c7087d057e1ec870082bb04047dd412397be1b7a06bc5c119a9032606e80df0cdd009635b863b004a0f6c13f85e3077e0f1435386af18060a1c5f987e71b4d009631d802507ba02bc13d874c8007000c44d402589e60092029c09501361302012c15d03da385c2bd8053004a01bc03880c901ae050412087c50006251c42c405382ba07b470b863b118e014c28185e90bc21ab435786a10b8a2284091815f02d200dc6c184d50b4208441e88f5b075505a604b809b0b09057e2bd8cbb0be6108c01b41238c76014c28185e902ba07b470b812302bd059e1908dd682bf09845ae8b8f0d7a3622091c8c70bc217142e187cb012a00dc450857b02ce0f42029c15d03da385c31d88c70882057c02986ad0b8617042ef8123038a37742c2416782d617ca091c3d105a61a8435786ad02be15ec091847102ce08140898169097a13dc6c342058af608141ef82f9074e022c15c833306a60fcc06f867316ba2e3c35e86e10e5a15ba102cb5d0af60ec415684bd1bda28a20b3c6a10d5e00ac0e0811b02ce0ec417c875f01160d4c15c416785422bf2091c3d102d615246dd854680a70574029863b118e385c0f684411b1e057a029c15d036a18ec46381671c2e07b40ae844102be15ec35b805306621b54211850b005615342a38db700261acc1bb83d080a718ec46381231c2e07b40ae844102be1adc029811f022604741e8816901ea1bcc1d786b280a711041f8863b118e059c09185e31c2e07b40ae815f00560f441bb80530d4614441d582b1040a03741978df101e908161f980df040a19cc6f881e287570aac1d840538c76) (ReplayFast.packedGroup 6 0x1ddc13647c584f60d6463b868704ea0b0c25e8e6a8db3165449e468d9ace0614701425387fe412481d404387ba1bf437986ff01f6010a0ccc5b30332080c12944058cce2f3217cc26f04f200da129c88b047616ca0e4c217159102ee05d83dd134d02ee59a8bd10ad20f741ec80bb1ce225fa05dc3d907ba25fc1ee8b351c0a2f442a780bb178615942c786fd1eae2f24412869106ca0d9c4d187dd0a3e263c21c86d9128a21344d540bb87ba38f459a8bd10ad20f6423185650f8a153c7028bc30b1e0f541e886d919e60a9472182530762101417c820b0392007405d82b904c226344ee868d1385118e231890484a72cd42b483d90a0e1bf437983dd1c0a2f0c2c785650db233cc1298b95181210a409f8169177a0ddc06e8279096e12cc0318c13056e37da5e8cb3507ba2f4270ac3e5147510162028e149ceb02b403147bb9d321eec7564e3d87ba311c4d44e119c22144471e45458a0e1512738c12b11ed15162a2857e97a32f445ca858f09da151271dc3330d0d37de16a82fa986b091468682928a8b141c61a8bc30a8936de247859d0be536a6352869d0d561ac41f9425b8d5e1a9435586b104b6095c60a860a9b4f1b147384293862e0a4a5e8c4a717a136062628e3a880b101482a4ced8e2e36da227c645089d0e6e322839a8c131b543044839835220e2487c1031bed1d4e3758752845715a4115472d8daa243a26ec4dd0e59303624a8c0c8f9f18d43e74c1d8c6633b25e3c3db1b4d2ed62838bc68df318cc6d445f58d8217d2014c6f30051075637c81d4928b1bb460e48cf8db236022a8c9450aa1094e1ba88ce80bb017412943cd834e0f32008cfc3203200445da4c598416316233ec3330cf91c760a6871c8a830f742a04d3989c619ba227c443089d2ec636885c10e9e0aac47c480190021d0a5d7c6b71a712eb65d68baf0ca62ec25d6c64b0c9a2eb2739c641094e11042604e718b76194c2fb4e6f83e607c424f4b6f96de160a2ccc599042939b62e485cd05a939ae60a82fa9cd315d427c85768cd3192c3348cf69ccb18bc3148e63865219c21e9c71707a520364068676928b15742b085531289397e02f844a9cbb0eec1d9813e81ff03fc12043a18a92044c4194383829a0e82195c3830fe50a9e19582a6808f092402347bf8f7e0e7271cc267109535860c081831ac132fe0f7821e8533060414c45398a720842177c70d1c7101662e18e450c8232fc1d5805905de03e2726c4430bd107360e481cd041a15fa724c05f0eba112a720c01f006204f2714c031006a214c2254e13827204cc0a94dd180be20626e1c64b19f91d460f2805703c5046608c87509b3f0dcc0b94ccb8d72368c6e186b2991b164c10a4c658c6e39a2614c8c90bb90b4e01a82cd05a60ca40614c0d83520f321c0c7f50f4a0e042ec4b778c7a300a57fc6eb185107b60f688c717c610fc6324a83906e3d4c3a2495d87b2368c1c8494d82720e4238ec6e3031a1d9441646098b9611a430446bb87b23032301c12b131517fe2b085fe89b7026c26d8c8c8bff15545bb43c1929a25721cdc6ed02bd093e127837c82bf1ae40af421d8c9219da0bbc6430bcd04b6323871c81731a8c57f8e4d16122c5436885531eae208c77d812d01721bbc0128b1b0c96332a096ce4d0aa63d5c41187af0d461b5c36a8e4915fe2c2458a86d10d76161c6c1821502ee0e6c1f2821d0c02180c09683970dde15c472d412d95c217fc1e08231149e0d9c1d0852b1cda3a7c0d585710366384c23b812d1b3d17fe2ba892b029a390210ec58707361c0c72483e50daa2c246c186d70d4608540bb857f1c9a154c7ab88230f5e1a9457f8b150da21aec35086950d3e397c14585ff043a15d4495814d1cb9087657083c10462293c1b383a10a563a1477381ab0ae206cc71484771ba204b6096821c87372c24351857f1c9a154c7ab88230f5e392457f8b150d423dac3238e5f05162a0c1cd8a4f029a0f144954e5f8dde376a665c40d16312bfe35d8aff1995394e0788f7695ff394c57f8b089cab10cc24c83ae95ff392436a8aff0aa614046b58b190b72217c1e28a4e9ca71b544028b0915fe140436a894d1eae208c3f28e490d761a8c4958d6b029a2c642968d410b0e2bc42bf84991ac613bc3258b1a9c9b1b5457f4e498dae2a526b5c6370daa1a8c5fa8bf1038635aa370c6e1104a1e9441a837c9ad735ac2d04e2582ea3892722c4ab106103e607c80b09c87190c13d874e97cf0f5c5f34ceb81e233aa71fc91707ca248a6fdc3d7082920e602888389bef0c8c34083629a3f01e433884dd0c5d11b62528b50884310842364ceb861e3fb265fc5c30bcd30b631c83048c0f040c6164293872e0a4a2ffc5ff0c0e1aca5a8c637179917f62fe8b50985b0c8c7dd407f81da062c03f4abf8042022a557c0dd05a92a662e486270c152a2e29e8576802300441494a618c7e0d646f84a179b2a261c00c8a0195c60f9454b498795ca0f9454c453b8a7614cc35949719bee280242cc859145d24f60b686d90a8d232e479812b12e11f666a48d270be2331a2b9cd1f0a3230b2298c05b1515108e47f812b130d076635a870d0dd618cc380870d11963d342d283cf0ae60f1c1e583bd0a9e13542c3800303b20ccc08182b106b20d4c29882c30b322abc55f8a17127a29846758b4c83b31c344658f4d0b4a)) (q (ReplayFast.packedGroup 6 0x31ec765826104fa3c042da85b918122e2a011c0c701a2090401141fb9d120fec76640f5878a0ecc07a81fb077e1af44aa86dd104a20144748b23153a2cb42cbc6dd105e1e5c41188890b1e10ec21b836d06de2ba445887231afe1dd46ae86571cde33aa2c7c5b91112144c39441fb81ea1af436a86db163626bc5918b110b1e11943738d411659073e0be8e5a81eb0ecc07a86db0dce0efc2ae81cf153615740e786bd0dba20bc3cb8ae71a22283a0e7cf57104a201435e845f0c9631e4500897119fa0cfc66d833d039d05c637683db17e61ae435985cb1c260e440b881fb0f3103d61d980f4825f399c7168e89025e375a07ac3bf078a1b6c07a8597124230644b8845f13f9306654d86db12422a34486c33d18f1165e2cb8971121a117c50745978d7a165c5b186dd105e1e5c6888ae68b2f1af477586db1aaa2d0a07acee709da2c241ed8bf30daa119463d85991da2165c60c8cd50d5e384c07a8391038a1e62775c6c30dba3ba6415872f18d53b9e27689a89dc7192c6424ee18d7a222276fc0370f320a7c12f80c10c1501be2b284650daa01ba76ec4610635357e15188d1819234e44684cd58b96118421e850d19a901be1d086ad0a1204640378d5e9db7192c6bf4ed794aa324c5324ba5974a2e8c477c6531afd163e2c78ed091d323bc5ea88e88bcb071470244138826295221fc6af06e20dcc21f85e49dab09fc7264d5f80be357a4aac5530ac22552769c553132929ce2a98a72956b1a8c3568c188cff135c337415f88ca32f2006c63f06b209dc53082fd04ae122c306800d0cfe057a360c55315690bf617e82b88d7f1afc360491d8ac224724adc56112b52f9e31d86b717cd3b462cc85071b062342765c3db078a20cc1c8813902320e82419c6b106e620ca764c4610e39359e1b88d669d8b17a42248bc69d7f0f6431f8a6104ee0d64395830505720f1402746c18d821b0c55c47c58c7e1f12751c27b19e511762dd8ea308b93af636d80250dcd3ae636d80249d6303241fb4eaf87ca30c22a2c58f0a893aa61308e2a805312f40148e9c9d4f1e8c3d78f3e9ca73be441787971afe133c3ba8d5d03e6394a669c6c306ce334a751c51510bd3a8632b8d1a98bb1b6c37345c58b8a110462e4e9f845e07a21d3c3a705713a7638b8f069d37190c3ef4281850209cc01b4e938e9e231c140803697bf161c5ef4c0387b6300a657c6b70dd6170c6ce49518ac2154c4a845998a0e1662087c10f0c59316e0658cae81eb1c7407a4b5f8aa62d7a29fc6ad0a7e316a634c06118d13a3e3ce834683f707140fd415382a63022462c11911893a362848d249bf73d4452a4af18f4a2102373c6e709e62bc26bac3dd16b12bbe38b82391bf51b9e57d86e715e62a3c52586c906ce235c7b08a031346049c0958af1187a08cc49246e795f61b9c4d149459c0a163c5ca8545178610a42a546e787b62bbc35c8af91aea1bb457886e7128a21c2745c64b1b1135d62b085531aea24945768233026e2e5457bc4b703d1251611c871704121fbc57b46e788be3dac3738af70c8e251457a4d11867a35725e6c6650cce038a438c87115b513663328d1109b22f32743c34f06ae038a742c20302e9080610081e69cf30be47204847906e3d441308127187a211c6794e4187ba39e20b8cdc702e1359e7208390878709846b3400380060f0a604c00318112f460018bd08397000c0e5405d8006017217cc00305f131660018c5892bb000c4ae44db8006136a714c0031c510466001811882a7000c0a94d2580063492709c0031c25332e0018cca9d07000c7e346078006181a5f1c00317c532f60018cbc99cb000c672415d800605720f6c00303d908be001822e976b000c5da4bc780062f1a6f5c0031bd5368e0018da29a57000c695437780060dda3abc0030ead1e66001879890a7000c429443f800610fa647c003191d07d600181f497b7000c5ed44a18006128240bc003102d038e00180e289d7000c2754037800600da740c0ad060539fe15d8333088d39ee1de8a8e89870f5c2614e798c8a02bc1814d898e5e362433c4e71815e079a177c63f05dd39ae2db85d69c7b03dc1b14e0f901e3212257c00317a212bc01b429580060a52096c2bb0259369631c8700840308040f441db83b604fa38ec0030272369224ec5bb0939156e2ad871c87a718dc1e94df78c923212339cfab0e6e19ca6c3c27f058534d61f2814d1c95229635f8d34800722940014d6786b233ca69ac6490add33ce1ee80af0c8a0c120d5c1ab1879229627688a4994b31943568bf0993f017c64f4c77975a3b3a221c44318b928867678ec90c323ab22ffc55314410bf612b82fc824b1a6c34e8124839732940e543c18bfe0f02630c4611c61302637686b317a3143c286803683331c3c28386d30b1e06642a348458b8610162028e648c3b1b7c41288050ade0b6430e43118c92056c42242c18d7e3182008c39703a20c34008879c8493092418882c0973f16c45cf41fb8a1e04920acc1fb072e056414943c381320f0a55ec0cb01be13f250ec55d143901be03780511b0d180e301890292432af4490855312352af62aa856115791f863f0845297931a94357860a977b10cc0bbc27b02ed2cd61ee89b095930b242e88e0e93bb0b2412f494589562d4249ec64718c91efe3df83fe91171a2c69a484d8e36) (ReplayFast.packedGroup 6 0x3c6c2f184330d5e1aec093851f0a0226921b6c3ed0c863b1210cc3ed0c8609fc76240658bbe003424e83110d861b6c0fd857718ba3504032821912be24e45bc421998ba3be450e882a80cb0dec77c882b04ee019410c893906d9019674a8cf300ca0ab4281c2451d49127636d81fb093a0094114449d8d8607ec24e8c5d1a8226aa24ec5df001a3be441187e510561e1436181fb1d7a350458f8acd160110ee0b9817500622aba114c4f31351080e32985f483f70c440fd85df001a1afc36e882b0e5e13bc1018229133625cc6fb899e8453080c27785df001a1afc36e882b03f60f643228ed51336267c1148998840713bc18885df001a07ec101843a887f2aec55c8df713ed10ee35f86dd10561cbc4f8843b121a2b5221dcdf71539080e2ef84ef001a1afc36e8825100a07ec13b82031c82083c15d8acf18422b2a1b7c4f3132d083e66d85b9100238620fdc1fb0622177c277820f1daa003477c882b0e5e0db44e389cb1bee25da1b6c3d90c8a272c4e389c5045319246c4420f862207ec2ef800d09de3b54107420384fe0fb43218202841f3be4415872f041e2df45bc89531329083e77c882b0e5e209440286c319b616e470c8261086618845838b031bee28120fdc3110bbe00340fd84ef041e3b5410ccef910561cbc361890311fe23f46fb82c1114a336c47982bb06660984114420f9daa24bc49685bb1df220ac3978825100a1b0c66d8e1908661da44998df7120d080e21f828683f7177c23b81fb1daa0c4400688ad041e2c7a0fdc1fb0bbe11dc76a8202841f140477c88250d8616e470c843b103614741b7836d0a05080e36183111df200344158785104a20142f0849d11d22e94361814d1df2208c3f285010a5a08f4265882d0eca386421d851d043104be0a6855b025e367c72d412f829a0dec1ed855b1cb605d46208afd04060e4415a812e83f705342ef837b062211dc2ad8e5b02ea31041078afd040607ec09782b71d81156e36d8e68893b3be410ec82b0e5e0872188cbef0db61b7441287f50622156c5508cfb13222a9c32a8aa115462fbc36e882b0f0a1b6c554849d004a2ab22adc6db0caa2fbc36e8825062220ac39787f5126e2ccc59e8cfb1676156c45f821d168122fe13f88bf0c7600543578287136924de5f786dd0622208c3f2882b0f0a2adc49f8937159b14042fcc5bb001e115c2fc839504792ade18886db0aee24e60a685579cb605d457e8b5d040638b46eb81871d110a1e1438bc68623155c1884655801a0f42188c4ef15ca0c44574455b9272334c52e411f8d72300a08ec17302ea2bf408e811f1b71086e2dc8ab6843305342ad818f0432086c12e45e18b7619542f045038dba20b43b288230fca05342ad852f031e086c20c8502956f200467b4a2f8c9a3212511ca031bee2be250ec72f0f0a265424e8b22932b288c6fb8b7c92a70b0473f88a492a3267c4ca849d1335253e5678acb159a127455b48538dda1fba0ccc5670331096e34e825a805b00b44a746f38b8a214a1e9c6eb07a506e637986f1060a06e4181411182222d1a0dfc06b037d140e03385028f671b3c3d94331808a0cc24a7c01f1c5124864a88b80868703bc1a1474b9f021d2a038c10100e122c650e8a2e893b1b2c24e4839998a2006219876984c218867208621075d155e00685de8863260476d898a862f29045438edb14c500361e2800c82e319143b440f59a523c9a05cc4310d46183a04bcec71b8211ec761406f860a0c0c1a782d4801b0efc05c83b304ee0f6435c80f50c8a025c458800d0e5a155c36a8465072231ec307871d0d4e01bc4d4406585ae02bc6ff804510020292006c0b901ea09dc1ec8645012e22c42ab8391001a0ecc4ac8e4305ae0dec2f588390d7a0fbc36f88231df60c5c032843302e120e607a867b8db618fe27685748aaf3b744a7400d87b2003218bc6bd0db625544908b631d5e2d0a149cc150c1903d605c8e4304ee22c4322809705261cb42ab83b30db61b9c16b837b0bd60fbc07a855d00c90bf681d8e8b105501967528ecd1d2a3b641228317009a09ac032808281eb0f6413b80f51162390c39685570c8a025c4a783910cf6359c2bd863f182a0b5430680cd069e20e417e467b8c8a025c13b8cf3075e384c1a7867b1bb518fe13b83d90c8a1ae411482b70c7d253e32283d90d72096c7408da28aaf19141ec86b9089602b402f830304b60e42149c3b31c861b6c373827707b20b5c1bd85510aee3a5475282450aae3b644a7804d072209ac4ac87771cb63eac14983ef1d99155e36d85510aee09dc1d98e430dce10cc35e855702e200740198afd12b9253e02686b906f60dcc12d838902e63acc7168e5b0122091c083806904d61ddc21a871a916309dc32bc257055a08a231fc14f0fc5155e0b986bd02e2158c2ab894f1112254a0b8c3ef1cb63a9476683971402386454d40f58c7e0d6417e804f060902e606b83b3078a0efc07a84f301ea1b6c4d48657078215d435e83ef0dba3b344128a010fea02e40b888b10dcd05c60118b0919aa05c46d18389070e02144adc445129b02ac031417187b605c4356850f0f32253476f465780461b6c1f7865709de15ec3738ecd14021b8c41287f5116333ec5a783e5158d1dd635c8dd11a422062391c43d088a332a32bc6d50d721b6c2a781b5123a256c23286c31066))) (q (q (ReplayFast.packedGroup 6 0x1e5c41287a5108e0a1c4118efb19262a1a114c3650db60194114436d81320254181436584520db41ed800d026e13cc58a86c30dbe208c41287f5198a09841c883650b1d0db62798b150d8635cc1cf428583e63a82141c2830c8a0e4414286af18c50a1614183ed072225743578284825f00341e2812f0d861b7c7748ae8862335042768c5c83f716e441c8888825f0c441b686c309e61b7c09788230b1e2d32094c4b71729042677d8c92801f00341e2800f021229cc276855d0aa629aa084c00f008f1b0c36f88250f4a008e28c8f50802f0424023400f8826005c00784f30861003e00b81fb0c82104c0118ddd04c20e54276874f0d861b7c41287a51ea23774007843f07c5003e09480490d861b7c41187af06ce04ec2ea851510be003c2de85bf115a21321f1c6c30dbe208c3f2882b0f0a272c4e0855b13c10e562798412802f104c0fd80230db6005c0128394843b1b0c36f88231df608744a98ed6804b13e4012401783f619042ea86c300461b7c41287a506ce37747a8826107c604a428a885f001e16f42df874f0d861b7c41287a51ea2377402488230f5e0d9c09d88ad002e1dbc1368b29087f1b0c36f882b08771cbc77b4413949e07ec3208ddd04c2104c3a78b1688271b0c36f88250f4a3d4441185bb0a2a216a1f1c1fb06db1b6c03243179c9a00920fdc1fb062e0db42a98a7486db1b0c6b9431786da2084276855d16bd07ee0fd841307c613cc18b441383f60f8c011841309f20e52209c6c31a8231720fdc02303f6104c76d8b22882713cc1f1cb15073f07ec527415187c605441cf402386de008a101c0c701a60d8a011c43f0826008c36186df104a1e94276843b0c82080c3a7443b8d861b7c41187e510561e1421d443f86de008c4dc86c30dbe2094444851d1a5e260221dc9b3136a156c4dd4413936e008e00683c515c2104c36184ed1c0e1b7441287a51d7219040978ae90876003c0118a490d861b8221dc5150a023d4452e441395c21b6c27686c31c0e1b7441287f50dce33ec571436f878a0036006841306de158448f436f88260dbc36189410dbe20bc3cb88231df6218c43283e50e8a04342678d5d024603c418781f31f31104e006841306de157448c84ed1239104e1b786c3001a1b7c41287a50826157428c8f51124a3b5448a4413801a0dbc36186df104a1fd428b8cf712590dbe2b0800c86db1b0c36f88250f4a3d4428d8888850f1b7c41288050b7222244008f00825f0d9c524411f941e3444596406589de009200ac67d19e5003600a8a9b002a177c006812f023e01944cd8a93172a1264228412f802a265c08fc015023e04bc546820f953a24344b8845e825f177c00a827706da3d5c41288050d7a083c54b411f802a177c08f83db0d7241b45bb411f952a00560978015023e1b0c36e88231df6177c0068b2d0a462c9a08fc4f3002a275400a811f16320f6c35c8b7707de1d54685412f802a2b9a08fc6c3002a1b7441287a514aa341c4984015802a177c0068287025e1b0c143811e825f3b6c09742878bbe003400a828709e623bc4e94287802a0c42101c261106e260200ac2031db6005410185df001a23bc594423da0722fe210ec4130e89080e3618015023f1b742ef800d15d20874011c98708bd0056101863b0bbe09fc00a86a70d5e047c0118286840708f41b78ae308760034101443b8d861b7441287a5062e341c76d896286df08f41b78ef9104a20145ea8edb0d86165a1cacedb14ad0dbe11e8eeb15d10c4627989b6847b08f42798b14847b1b0c36e88250fea33ec2778c5c84073b6c5d241fb9df2208c36183670b1d04be47789e080cb177c0978065133a0f6c0068ad30d7e1ae40fd89fd15862b1c3768b7718322b5a0fdc27719e60ccc1ac8ad70c9a15ba097c5df001a1afc03286db0dba208c77d812f03f62dfc59f823d139200941ca41fb8bbe04bc00686bf00ca1b7441187e51df61b6c0fd820312ce08f4480802506dd08f62ef8ed5025d080e36d814d1daa15dc2ab41fb801a2aac5ab823d08ae3b5459c412f8bbe00340328b05025e10ec36d857712722c12097c065126201942ef800d03f62b9c09786bf0dba20ac3978a0f1dee2cb2097c5df00ca11dc09789ac83f7177c006806503f6080c5bf8b6106222dea101c0650bbe00340fd8203087725244b38961062310e400c420380ca177c0fd86db0aee053410141fb80ca177c00686bf0dba2b9c4118efb03f60c445bf83958a462e0a188c0650bbe003435f86dd15ce07ec4118efb0622259c1b7c52312d50c4603285df029a19ec101c9ad04ee390421d8e5a83f71afc36e88250db62984276872b0aea3a9421d8e5b072a2dd4280814d1036259c2db896080cb0c440fd80650bbe003435f86dd10561cbc24e85e106de086435f86dd10561cbc21f820315aa24344fd42038b76080a1b7c6db004a0dba2f0c49d0bbe003435f86dd10561e14412880500ca07ec3218ebf0bc209fc1b689508bc32ac455988a518420ccc15d8df0893b177c00686bf0dba20ac3c288250fea01940fd849d18ba33ec2798ac4893b1afc62e8d41129d086655889f51bee2aca032c1fb062212742ef800d00ca08642f08edb160d178677c88230fca20ac3c2855b1db62ca22adc5010d8617e210ccef910561cbc5118af480cb177c032827f1df220943ee86430432) (ReplayFast.packedGroup 6 0x10ac21485fa8a130e241c785c90dd60efc35c86d50d66142435d829f19a21c7235dc2b9121e252a12dc25b072116b65aa83e515a114ee74382b888d328844e740c7878e031c4d843858b5a3b3218bc5771012059a110c31712de250c489833d1d75031e1e383bf0dce0f141f7834b044217841df83c7078a1b9c1f7834b0442003406386370aae1bac35c8469070a1f8c76644698daa172437586b90eea20641ec801f09660a12063c6bf077e0f1c37383c50d720fbc1a585e50a761ac41b88387077e0fbc1a5809708d211ac36a800d0b921aec156894b0646031c1b18e351cea2572063c0c701ee018c66546bb812e11a423586d5077e00342e482b9037618c4665806318aa02b41f0453b87de025c00685c90dd614ec35d46e18572243c30645fb8bf62d4235fc3bf06961ae41e383bf0dce00341c685570b5a0fbc35dc55d1d990dbe1b7857688bf117c5d445ad8b5a15ba342cad9029a2e1233dc6370fc5197e4b6896f12ca0c5c3344083848a343404143178872259210eca210af1080610e83171ad9016e1ed849d00b608022abc3c7077e1c641e286b907de155c1ed856f001a36543044557836a15ec1f7834b1d99154e6128557006a154a32cca01087217464c38d951c7e28046ec86bd0ac6232212ac5d104a919566ea83628c930d2c1f78096850701e400683ef050518ae1f7834b1d863b1c04b8479181a3b32312c00d1179086610c896c8af315e43dd46238aa23b3230ec81908961a84169461187562732268c4d1098118262bd81b51d990a0e6ca8c7684ab0a5412a80990505119e6128557085a119c73245f999ba2f442c045f5988a169a2f2c5510bc315dc76645b181aa034c006866f0b61177e1f78e3f1d990f8e017846907c516c604d809907de23c46ca8a2088a32e7c2d884508b7f15c476644138b9e0b4e16984128b7b0334067867084ab01e414a86250c46034c12a45538b9e154a05cc5cb0171169e19183628b2f1404735434986922b722c7c3e10c190a1631b8831050a18a22c5c7190add15e67568eb705b637d22b7c6eb0fdd156e6e08ec708fa3b3224ecda305a612722abc46f1a2a3094070810e87e30fc42e48c1d0cbe37e22a9c6330df218a228bc0dd01960d8a288c7190fdd127635784131b45117e3258ba688a319345cd443f8f361a3c2ec41e183c22392218c5cf08250b3616682868397335c0e542558b9e0a0c12a8670882712a441843ed989616021f1c119197a1b541ca8d5f0c11086610c896e873f18dc14342298dd62bbc2d382292021073e71681cf1bad08766968e1082cf08740b342218abe08821cac6eb0b920d921b7c6eb0daa172429d860e86cb15e47468036867f1b2410743379216157c48943219bc235846f343178a2235e203ec61100f90b9e38a8afe82fb05f46eb42879a3e18aa142c32905990a0e315862d01360a520bec17d1c59094e239816682fb05f42ab424d85ce2f2a114c32f1d6108761908be084333534107c64b101905de1228d0d1b5d05863638854827b03843904137887214042eb413180be397c019813c823f1bb45d740c58d7a192c30e405d99e6390418e83f2804b201c5ef8860801f129c0e28036801b00340078a9a801b003c006805d004a15a410c80c5128a2a4a062c05d001a009410c800f018a047c0988569046619042e2903b10561cbc09b874f05560ac415a87bd02c232cc74941318262017400680250ad2086400780c50d7a01e436f882b0e5e083c778864b0ca62b5209bcc6b02ed04c602e800d0466009405d8c3d026a04c465a8137023d0866276805c841f157410c8aa082ef1574559413797c605dc2208275006d04be13082e4804b003c0128991025e03144cf8ed312e60cf4126412f801e009408f805d018a3b4c371882b09da390c3c2895113250316279805c804b047c02e800f001a04bc01286bd0dbe20ac39780c5154627dc7718aba818b1b7c4118efb001e154c107888f11222ab44f98b9d186231e42c58589066e0cfc062402580ba047c36d8024825f08cc61e83dd024e04c409a8cb517c62a442a98501177a1a1208fc11f001e2a5a08fc05d09da317421c8ee080bb003c54a402784c2234a007c00d078a04bc013800f0d86295436f882f0f2e017408f813712f234444f1411f8d861b7c41287a5106e09844178797023e1b6c18b413789e6003c58c412f86de003c0138a55164204a646b8a0e80bb003c5734027804e003c4d64027801e1b0c00686df104a1e940138c3d04662c62013c127026e37ea007c6c3025e1b7c4118efb192608a44d7800d078a003c02e800d0ad208cc01382290d8604bc36f88231df620943d28521043a075409481e9024e3d446498a56843b1b0c36f88231df6324c36186df105e1e5c4118efb145a237c46e83e51aba094c3a2810d0cb20cec142405d825e1b0c36f88231df608a46498b1a804f009c11486c3025e1b7c4118efb192626ba013c287001e02ec0068027026e0a0a013c12f0d861b7c4178797104a1e9442380af001a003c14386b70c8a02ec11483650dda16646808507197639cc1ca82330bca30f410e86d509ea0174013439581761bb45d786db0e310d9636186df105e1e5c41287a5108e208c77d8c9314fd0a1e114812f050e1b0c36f88231df626a41888c9313b50a1e114812f001a0f1436186df105e)) (q (ReplayFast.packedGroup 6 0x36140c28e3680c711940ab854b0be61fb42718ab480af1ae403183db077e00141e3805681073234071406380c618e41ec86eb078e0f1435c8083013e1f8c2ba409f8106018c00283d9077e0f1c35c85650b15020e0318277000a027c04182ad055e18146d580c68107018c13b808307b20e441b980050c721a9426c8371077e0fbc71a85c90636118401b808507b20e4435286b10e4639d2052c6a508ca20ca04fc06304ee020c1ec839106e60dc43528e350b9200143058c61055a00dc05680c6812f172462a83e10c15018e0028097078e0f14041863f0b921b542328c7b0c1e0a1415582af013e111425b8062813f18dc40e86b9093a0e5204bc09f0cce191c1df85c9000a0f1c0528097190e0d2c72280ce807b3a5c70f8eb51b7a3aac01e86731aad033e3da89d0814b172414f82af0c0a0a142598496812f00142e483bf09da025c3708fb30922184204fc631010617241e282d318ca2d4462a83e1153218344a5809f190e1e6406e8f9f1c49027e00283bf012f18dc24584f10caa0ae2041c3c7077e0e34002805b8d72015e37584ed0a2100664aa8b86800b0f1c1df805b0506155c00283db078a006402782b5079a07a40f38391044e08dc627808b00aa0eaa00cc557000a0f1c02d83bf078a006402b86e70dd60f6c35c850907de10cc2e880a50ab612f42d781e880af00141ed855700320efc1e3805b0dce0f1402b83ef0cb2228404b40578b9e015c0b385770b5e2bdc70540578b9e309426986371cc900661e3805b0dce006472f8427095218dc061804b89ae399200cc00507b60f1c02d8557078a0efc35c83ef0cb23704761847f070900161e3805b077e0a0c1e3805b078a0efc1bd80570dce006402782b7056a0abc1f780c7009610cc02a80a50ba2022c7638e911bea3adc74c85bd048a34340028ece80970fbc1a58e911c4237d475b8e991d86012c16f80eb048a09ac3bd8743013d00661df83c700b6015c37386eb0aae1ae40418433003209dc1ec863907220fbc35780cf142e1f8c2ad40cf984a1ffc3144019877e0f1c02d80570dce020c2ab83c508661b9c1f785d11b823884052855b0b5e39dc0c388ff120a006447e40a59aca18dc233408380ae016c1df808304ee0f6431c839107de1abc1a58097184a134c73240838106016c2ab83bf01f2139c010846f0c91020e1e386e700b6155c1df86b9014a0f6404140a587de02941a58096814b228421682d280af0f341c683c700b6155c1e280cf055a1cac052805701f218e46f840cf871e0f1c02d83c5077e0ae406788cd05d60d3c1cf86e70b9e04c4450862a819f0f1c02d838d0aae0f14052c6b90dce04c4041c6eb0c6e19ec2608c2502cd016e2ab83c5078e0efc2f5805b009e0adc15a82af014a0f6c067800d079a0e441f78d9517920c6c270866f060e3a6475b8e91010637d2067c3db009e0f340f483911992089c11b8bcd1791029602d82af056a0adc1e2804f078e0efc05280cf028a0f6412d8ce0828b0efc1e383c500b60adc15a82af014a00340678d9507de05f41c8837317920324622823b02de0514482417d878a016c05e805b056a033c1df83c7078a155c15b82af014a00346ca83ef1386013c0be800d0432157c2f0417d801a36541f789c304421cb437f87cb1c0a15145e185af028b3884725817b1ced033e1df83c7078a155c02d82b7056a0abc052804f00a20e3404580cd0196033c1fa8c4502e2183400685eb1b2a0514168817d0e7608720bec00d1b2a252c702873108d1029602780a5018f0f6461640a58dd61ae41e680a50d621a945e4866718ea013c2f583ef0c2a0d2c2bc40a58dd6013c35c83910dfe029402a861c814b02941f7836f0696188a052c3ef0c2a17ac36a834b09822a642bc405b8d72031c1ed805b04ee02941c886b10d561a9402e805b04ee031c1ed80a507221a942ab8cc90c7213646798c3d044e3a1a052c05b04ee0b5c0be8557018e0f6c1e283c7077e1ae41bd83890272397c01a802f0b9633cc32280af03720d941568f1f0fc615444ac85df1b9a0c8402280a50e861dec281826a80b710940be80c707b6155c1e383bf0d72016c0068d9507de1134215405b82fa109406383db0b920b4c02d8d21089510960be80c7078a0f1c1df86b9071e0e2409c81331cbe00b41f185770aa2109400683ef1b2a3b32212c3c5078e031c35c813902660e241c7817d005a397c1f185770aa21ba42128165077e030c2fe86e0885712f425d8f1f03d1016e1b983710d5e0f6c66482850956016a0bec0c707b6155c35c817d04ee10ac1c886b10d561a9402e83db07221aac35c85098c723c7c61e442b82fa09dc0638557078a0f1c1df86b9071204e4215800d07de1b9c2d88d95089a384c04b85e509a6231414f825f081e252a215c38904ee0f6c1e386b90dd6172431c8e350dce1f8c0b3842b0e3a24ec21486010c5110ae2e4829f13b905f606383db0aae0f141e383bf0d7205f4006842b07de1b9c6ca844d0cbe157c76685af0fc612fe25f81e88857031c1df817d001a0f141e386b9071204e409983ef0dce18946ca844d0cbe025c2af85e51d9a14cc692417d818e0f6c1e283c7077e1ae42158cc90a1209c413e82ab070e0e541b7855102fa177a284c3db072233244a6849c88570f1c06386e70dd6155c1e286b9071214242bb831702ce) (ReplayFast.packedGroup 6 0x48c0538225046204f413e85c90d5a2fc45fa81d31b8e0eac3a38db71bc904f6091822502fa09f46328ce51c89029e436817d04be18dc053813d1026084c35686990d4217243a587f904fe18b2109c213027a048c13e80cb8c6e12ac6328293179a3992053c12304d609dc06580a7079209c213bc12304d621b413b83c902fa048c13e86ad09562fd46c981c504e202ac14a427784ee048c0be83d70792048c13e84ab18ca39141428003006208346714277879205f4091828304ee09f4149c4ab0386160a141c6ad17e209f613e8a7a84ef048c135827110da097c13b427f895629ec255827d91ae28a213bc637096e20c414286290596135c5e6867084e337cc64181151c1a0eac77e426b87ae0fe42b7841517f60adc1e48c91196234245f481f1007e0a6c14c818718ae30dc6e3811319c5097e0be812307ae0b9c36d84ef079204e412dc57b1a7505f6091817d049302bc322823904770f5c1e487d308e905f62ea817d043313b42ae8c5c82fb13cc0be82190dc6209471c8237141d08660be85d50d7a0c4452a417d82fa1b8c4128e390246086409187170c6e3c245f88a0682fb048c35e86dd10561cbc10c817c8427084c1fb8327065e315210cc71707ae15bc2d28d3a82fb048c38b86371e123d1c279823907ae13d45f884e714fe153433b83330c8e2bbc62a862918b212dc0f240579ed6015c24f4123800a048a0b9cec70be23a62091c17d12fe263c0b986c30dbe20bc3cb88230f5e3bec4d089af10d6148c091417d89e6273427986bd0dbe208c77d8173001a05f44cb81858e8a015c086417d936e05ce002903b030a05f41ea882b0c8a3a2c0b9821913ad05ce1ea864506b605cc25c4219830a05f41ea903b1056191474588250f4a13cc1e48218830b00140c28a55207620943d2899d1ea20f248224237a07620ac3978c6b1421031681d88250fea235c52a85b9198a031452b417d800a05f2110c0ad088a0eaa0c2c18513510876429869b03731a640dc41858dd618dc0c287df0d321c5c1ea84fb03720f4c1e48a9312fe334c47d42199316267c3018f50837331945f881b78c8e36620c2c3d302fb25fc46b8974824737741b38d7717f235741f2810d1e7e19440fe88c1024505ce323845482df27a40a689ea82d30d741a8886d01c5055e31a8156822301a4088416799923a7a0afccdd095d055e0708844810721a42c88082828b17743f98a812076209428d838082731b6c53788d7116104ce1eb8d68823f0f7408f41318152149208cc4ab18ca399427180df16dd03e638081e904661c6207acbe3181103a63ad8fbf0491035e6eb803b1bfd014e2258052819f0a7415082cc818f00dc08c81130a8d00f601e880a81832f3462a40a58b6e17da04fc4e31cc900f63568168800b0ecc00284f3077e0f1c01e827f058600346ca83ef078a3b54304403d800a13cc1df83c7007a003458e403d877e02141e38b1d077e001401e8ae105ae19d4052809e8173060c1ff40a5878a1584495409f893e3dac7ab882f0f2e0ff41878a951146229c72940858b3e2b8201ec00509de00f2031c4b3185d00f601e83bf078e1b9c1f783c50cb2182201ec00509de0fc2002c3bf07de0f1c031800d1b2a00f406b800480c7361c002405b9a0212ac732403d975a016a002c03d077e001400683c7175a0fbc6ca805b80f23b3a002c3c7000a0efc03183db00b5018e06789a70696353c3da80578b0e191c652403d800a13b41e383bf00ae03e401e83c5001a36541f780630d721c642ba83c11a0a38ca03bc2570525018e01e83d904ee015c00283c7077e1b542328c7b00ee0e4403185b1010901de23286d5078a1ac41b9831b1abe38c2031c00500ae00f413b83d900c615942328657078e0efc38c86d5078a183c30686ad01920bfc07a839b0751018e23286d518f60f1403180a511520e440db8144807b0efc02b800d000a0f1c1e2807707de365404f8935077e0f1c1e284770bd60e3c15a82b10556372c31f80b90079027e07c83bf078e015c0068d9500ee0ad41f7844d0c4a0e1c1c582ab04fa09c41c78261018e00141e286b908ca057c1b2860d0a1616d432380c9188a027c2b28719048212fc65b40b98fce2d0c00c833d02de386a04fc4650e3e125c2c384330e1640142ed4077877e0f1c02b8005078a189407c809f00ee0a7c151863f07b60f1436a8465010a0e44358837311a238c2042c3c50d720e2409c813307c61c7203bc3bf078e015c04f854f01f20f6c0068d950c4a031c00283c5010a0e440ab8127027204cc70982b902be01dc249848d126a3534306864701821c1c12f80e90e3a126405c40e9907620f440287631ac61a140c7409f81f20f6c1df83c700ae00346ca862507de00141e28167053e0ab415780e9013e0e441b980a502e624d409887e716860064346833d02df06246d9409f889a0f6c35c81330e3a05140b98461126a04c424b83c11c5e027a0b3c3bf078a0f1c07c83db00ae00346ca862507de00140428391027204cc0af81571d9a1f9c5a18019067a3ada0abc3db0722384c67385f504be3b243064085877e2f2418d8c4508c2169c6d180850571051636a84650742125c02f8118826336b45138e4681f30efc1e38057000a0034067c4ed13b1031e006845f0b5a2ea45188ad116aa345c3a2409f813e062c0c18d70813f)))) (q (q (q (ReplayFast.packedGroup 6 0x11941e78241042501763768d8305f20172042c60b0c1e1384207406398ce014c1de80051352018c6c180851c4e39e2042c9a9077a014c0318d8318ce1b4435a80a9010a09e40a940859c8226a2031c063010a02a613788c2810b319c36886b5010a172c05a81c5038600dc17c80a905f60d3c7438d3909be0ab430640b58d5a0f745ac8585088e081c13f408587ba1bb43598c0903ee02a413c8c9f1fe21d4417d8131040e03fa031cc670da200141ee86ed0d6a1abc0318379038a045c73840638d5e1b4400f826f04b231ec30580b50192311474385a1057211941e7808a80a70ef44d486b50c72106c63380630da2172426c80531c8a18e400283dd0dda0b1c16480cb181209e404240cb86f2048468e8117045e362a042c3dd003a02a41bc83050d66323c0fb81e480a7018c2e48c671352035c02983570195018e4d48063010a014c06bc27904de0572029c63907ba0c143fb80a900a5021663389a906ae02143568ca509ae032a042c57f042a12b474340638c7226a41ee80af09560eac04284d50d5a035c11086830b9e018a141c6b513521c3414182850a821bb45844285945218f46b4428393520f745044247867a224a094c5c505021bca02cc0590b863914164840d08922f42082c28304ea190c35b80051c861f1413d844f05863cdc142829f020a0ef403c800507de04fc094821d06963b3a094c3ef06963882082c275027e17a405d8d6505860b5c2ea85770aa23b9474a8e2d00da04a4428829d0c06108c4c480490de60244123839904da041420f88d8853f0a1435b864305063cdc1e7827b05860eec0068b34853b180c23184230582262214cc4a509ae100a14ac17900750a1635b86430e020a0e3538d6e84ff128c7434275883602bc1ee864304f609d4037427d8e223da204ac2950129083635b820c84ef1adc2f386f10d6507563768b9503aa12d2138cc4715d909ae364839d1b223d52124c3330491097e71c8e0e84ab1cec327411583d2079408a8b6684a3029c00642498c661a1a11dc3bf0491046631b811882af20540ab8c86839f099c0e7401387de004a11bc3d7046b1c5c5f542339c86170c7228c65058e08c20e7c005148d0626163830282ff073c0bf81891af104a6094896908ae255a118c4d70ce108961aa8ea2816b138c05a421d8c0619342114219896637a2109c0af0c8a027c3e9817109a1083637586351d3902de6d38c21041a02dc3ad420d98420af41f541d38c76231c70b85c5006d06c6323816708a104e62538138835717042e28de282cf170c6324149968a0cf45144145888211241bb41398a1a37942bf41358cd2395430d412998da29c2007c447015e33cc1d7825103ce09e400740d986ea036206bc637026a04a406b41358c6e016c094cbf5038a0952091c6cb19f61de442a410f8e76052426040d984de2b2206bcbf118ca39145fa8c5b041a000a055cd811e1e1d6a04ac63717e212ac042405385920572023c099012a0c02017c6eb1b49006e00d802f00a500f6091803d015e0f7402380a7001a1b6c002835919e6111c13082c709e613a481d882507a2059c0938ef3149d00f602384ef09e6001409c80a7001a011c27783f10baa317427986db207620ac3c184f70246035c01e84ab015619845da83ef028a16fa055c4ab007a18dc632810f0c5a1ab41a9872b0b0a071414a80ab18d20eaa06bc005008e13cc13e40c3800a0f42031c44b1cbe344a023c063008e175410c409f815e0f7461e80d903c9018e00280a70db60f440918063008e08cc61e81a701ad018e05386db000a0f4402380a7001a048c09a80630956334427384f5013e17245a880cb0b262f3204fc0470baa029c006812318263174371882b0f06027c1f781451d99027e2738cd1095618dc2d28bf105261ab42028d2a80c7029c00680630dc620ac3978005013e19dc32380c30daa025a061c0a7001a001409a8063013e1b8c415872f0cee191c06185c9101204a2031c00500c61af436e882514fe38e451640638baa04d462e80a7001a18dc371882510561fd439781ab0cee191c0d8843300c506c621c8ed88357029c2ea813518ba1af4371882b0f06011c09182330ad211cc1f781451cee3b1c0d98dc1034211ec7258d7b185105161a489870872120209ac4ed008d027e51688d714fd021604f8628808f00140234057895200da023c0a70db60f4402b808502460f7405386db001a011c38c821c808f2a4c0238a7a810b015c053800d024640ec09c8825011209f43d284ab010a04d42e484651ad631ec14241358246029c35e827d207620943d28085001a12ac65c81c518ce320409c814500b6098409a8294810b29cc36088410bfd015e053800d0dd6048c36d871900ae38cc0d58d3a80af09f4053800d010a015a09ac13512b5035e05782d702f2035c0d5c1b10355029e00280a682bb360c0af413d855a182a014c4bb0051016e31b805a8253163c62a40d9822a3832053c5d50246029c094813d04621914057847504c240ec41287f5198a295406c8ef2827b0f5c1188d5b046a089432280af06aa11d422382c701c612941d784e502ba030c43341298246029c05786450475031600f806e814f029c094813d018a08da094c12914a905f634f8526827b048c0be87150c7a0f5c36d84ef079204e42bd8d3d1a761c02053c17d04be) (ReplayFast.packedGroup 6 0x8840398076811f21f43c9808d012204ba03bc149116501ce44b808f00ee029c455822500e604d4007422580ee029c4128225115620140488c21115a19041df88350f4a1e4c120822f10f50906046809105c90896457822510f908be41b8878844b227c412879301220234172826100ee029c45586750b8638ac06b408f876e225a039c6eb011e01ca111c07701260244192903a844340ec03bc07710d5085612a862880ef22ec00786b50e1e01dc3a98e33011f024c04680910dda023c0578bff042a302a03bc221000a0f3c4438093011a024442b889f10fa225c11184f311660b8c3c8877d00ee187c4574223811a02440958613115508563b8821480e701cc0474221879622ea108c0990136034c06a881e80af026c02b41d78aca003a0eace85042216ca0b0c8f5025625f2058c0b10176075a09bc00514ad048e7288dc9030239f208fccc514a904161b387d71ea1010e00782210796010c08284f91265041611080431a8a24bc32686c5077a38fc406404384421c3c35a8925000a245411789311252010c32088f70266248c08289270246047c483412389e624cc3258c850246204413087b70e9e0584497412389e624cc11082470445010e0028915045e24c44948925044224b42dc804304ce23dc0918567124e1b1c09b83670445048e110870f0d6a07543c389271266048c112422f845e24b447b8275120e13cc16b8077125108be00289150086249421c822e808708842798043126508be002891504421db43fa880f11ee130c49184f31dee24ca017c3dd005d08963a0892e84470ef448b422184460524499815b0c9a24bc2e4864718ca24a20adc1491266056c1104223844220ac3978149126631ac4984221a07624d2107c68b0dbd010e02183cb077a0fba021c9070796311c35a870f0c8a0ef41118701008638fc6e0803b1bea0bc417a82f71d5a3adc7488309052e0d0c39b8789188616e410782210d8e246a021c6450e1e1ad41e583bd04461c04492804f056a0adc5ae82af021e38fc7488ec71d6e37d47258e99066207ac0f780431ced088e71f8d0a8443324c1b386c910761e9440d85151ea10866774903a842b1bb413e41898c7206220d5c6ef035501fe23f807e8427199423641cb8dd6072a103c47704a503d635b80f483ef18cc2a9419988ee0cda0a8c6cf02a1041635a870f0ace07540cc407d95e601661de8afb040e07dc082827b0dee390c0a4903b10463bec415872f15f226f402c807d0ced081e13a81f7876e052457c903b10561cbc56d8a03067a32146dd864716da2bd20f3d03b10561cbc51b41d38f6a073e323877e83731b3432683e51aa106c636f882510561e4c397812d85c204b464241a997d20656693847b1a310646489812b13dd0616204851e82a7054c4ff41719b9e178a0abc195057d054e0e78ad0829313cc00741418e26003a029c64b00a504e60278114826b1adc74d4131876e00f2090c64b16e5045e01a80210511042606683231bd903fe39f849a8197019c23f80ed145601fa062c4ed001d01fe020807e80c7044c028819100c502d60d4820481530d9c7538f5080cb0b7c01d4063800a050202ecc39186e1c02029c5b90269003e0548b1b001e2c54032839300c6014c00689a9163a1714584863d11aa0f6c5278b1915c2319c0e988c71c2e360c02e8587093221d467f8c6f162d003e03289a9001e014c58480a9163618f41c98063001a2c7446a83db149e2c6413387a8815302a4007806315c20cf40328367016a1904062837d04c21d3c0428b16818b0194031805315c22c6408487a2816b0194007806315c2225458a40539612319c4d48053016a003c16b8b1503a601da05acb0900ca018c0078ae1030a001441d8af1149d019654a806516360314065800f05ae001403b83bd0169035e255863700963192065c06315c2003c19e8b1919420ef458e40c5971a03141de8b8e818b018c00782d70292001453d8b6911ae191c3268b1516da2e2203bc077058501961de800500ca02d605a8b1480cb01944d440b5963a003c46b8a4e810b1b341f2864d16d5018e1db806280ef12ac0ab406380c6029c58a8a9500ee0efc0318a4f1d52377203bc9a91612021403186ed17ce0edc03b4085816a0edc04240b580c602d458481b10d861b7c415872f0cee2c6a05ac3b7152902160318077814e2c52031c3cb1639003e03b8063001e02140538b1c810b003c4d48a09044a2c5203bc3b7001d018e1e5800f801e2c740078a0900c626a403b80850153001452740858786234a03bcb090dda018c32289a907ba2c6c38c82fd1c663c340dc8b1880c726a413a8b1480bb2f446be8036801f003c5044053838a143c5fa400f96120a0c02e805300c626a40578c67000a0f74272800f01ba070c2cc8b5903ce1cd4111875d1b060be40a08e41003e0b52007c4e50eae3a1c2238cf3058a003c10c843d038a0be2007ccf304f22f4413a83dd0dda1ad41d7800f094e10bc17c81c5022e1b4c1f64063935202bc3228c6700a60f7435a8063157a37946c1807709a204e417c817080ef02bc322827507ba1bb4259857f0d461ac463e80c51031018e4d48c6700a61bb435a85990a0e34043698e87088e0fcc06684fc80bb1b44029800513520f7435a8c6700c6095c04286ad0b9a172c7368077019a038402e80dd0b42)) (q (ReplayFast.packedGroup 6 0xdc15b8be90073031400d807508e6313401186b5008202340bc8db51a7615c42d285af1a86324427981f3169200e2046c0c500361ad42a885771a750106020803f194501d615b80c50046303c25e81a8806f01d416b8037013a031400d86fb021e349a01bc0c5004600dc23d8d19018a00b46e9407599620b7466f40738dfa1bd437d86b917d2324469d8187030201740ab8c5680e32cc43258b2e806f0adc5f4401b855a01c434c869500ea006c0b4801b07921a640388c71003600dc1168073056e006c03886990d2a2fa43078cc7192214f420380ed18ae0a3468440378d6a06d412d401b80e21a6400d803706a60d84331821501c61ff4115800e806f00dc03880398a2e080c34c86950206181c6d88362806f006c03886990d2a0ab415887fd0c1e31c4046846b1d0e08ac55e401b803605b406f80dd01a20e4c03886990d3a0a946c782b703ea082c396894b0d02243c33f8d7501b239740928037007202b404c8c57192203b40c0875918e502665d98bc11776039c5db401b80e21a6434a801b01a60384084407588d6183a00dc071054a174c35b86fb00361a6434a84b080e71bd453c874c80e301cc03886b70dfa1bd435a86fb0d72101c2088d0919220d541db8271055a0adc1e48153198e2fa40218397030e315c02e81131b8e0882039c00f0a421bf437a86fb04e20ab4663824500e605e41dd8569045634ec62985191a1201740ac819318ad01ce15b8be905620ab4038814901321a6435a86fb0d36010c06180730aca34ec03a86d903163c8429d8c911a92095479140738d6a030c15b82ad04e201c40a486990df61a6c03980df119e3c846128d491cca2eb2039c6b500862fa4011807b01860e4c01f8cc70d2a1a7437e86f50df6414c68483b103ba05ac3c0900b00e6017428c81871a761c9464840738d72333c0508c0e80e3052406a80710d3201cc06b8b9680e740ec415872f0cf901c634c814901aa1bec6ea82870132039426e8d49055a331c18c85f11a4e309421481031d0636842448f1500e207ac69d8be91922196c03940e582921a6437d80d51baa08c431440d582921adc35c80791a920354126831d1962039407482510726194c52a8267055a0edc15b8cc717d20c6442487812016036c60782eb1c7903a6329902c81cb01e46a486b701ca03a45d040e5849a32c418e82bb0df6094481d882510561fd4402872f01ca33dc0fc84330932130417580f7076e0d8a072c6b914aa2eac1338a33002a277a06ac14900f2352404c833319be03540728bab0d7a1532072c6b701ca03a63258ba281cb1ae40728617207620943fa85d904c233dc21988050c4228d446b8a5281cb192c4f040d58ca6337c35b902d207620943fa829701d2039468080d481d3094435c8a5511ae0e4c66f831f01d2331a072c0e301ca03dc6074297852e166406a42978c9a278a072c31501c603943c787f281ab19345cc40998d321bec04c809b01a6035465d862f19be34c43368d490c32236a138c2b11961085634c880b001a0d6435b86b50d7223ac4428cb0811b1bf437d836d040501f61638dd50fd5008e002807d15b6008c007808d124a09c4525812b004622640a88e7a840b04ac0a8c3e506ce0dfc3d287c1025a0ffa099c5c9042904b61f287b10f8220ec79f8cc102a20ff40868745063203c42c482be811b0f3c011407d8796008e57d8023000a01f4579903b104a1fd4402808d14aa1af44c181fb0259023657d8023001e01f4579808d11a604b4130903b10561cbc279801515f101f61028afb0046003c2798af90d6e1754320813300fa0032099c71707ae08e4099820916c9081657d8023001e02364df84f3207620ac3978c6b15f1008e0028a4b15f6008c0a489a3025a2bcc57c88d304c240ec415872f00290166027820503d1008e02c814915f600140118a8f0d862be436f8823105e3bec5258523052d008e57d8005011a209441187a51df6003c5478af90c6a008c1648a5b106e09843a78b3710e2114a164c6350b860834164874f01ae26f2164c2610fa2260a011c5c30c6a05c40118c651c8a0b2426b8e6304e638aa011c02314d9023657d808d151d0b267008bd108190b1604c809b10610a5e3a2810d099e0f941b387970f1a1ccc1fe83ff106e3cfc07881f3052d0a061408e2a85831a84221420f854a0eec08d8d8e825b280c0028afb15e6235c52540cb84c2032c3ca8811025a0edc13080cb102219dc3238b6d0196204451b8ae481973d24413820f06f901ce03980ca857f01cc7cc42bd80e6326a150c0731a3504460398110837f01cc0df429f80e61c9a12ec07304b90a760398334852f01cc72c428980e60e8a142c07319550a0e039871a84ff01cc189427d80e60d32137c0730f9109660398f7684af01cc3e342559baa2eb2129c5a5001d093e12782e0848312cc14c8e64845f14d46544225844a0b7416f8ccc844b326416d8c9c84471bd437e84150ff90886671813e826b0684244853d026a00cc1d286b50aed04d6244853d11c504be0d08dc681271a443f44091914203f455f408f93ce192c4f2408d8d861b7a039c073104a088203bc637094a135c314407380e6227c03b8093011a12ac43580af1bf901ce039808f025d01ce455879300e60234048887d001e0ed4171800509e6295a097c2c300ef22bc111807680e7) (ReplayFast.packedGroup 6 0x1f9c1138ce50011000e00880070dfa1ae404382af16ce044c018813f1ab604543ae80510df6005c182854f0d2a1a7435a80c714f2205c00183b100121ff45778858803f006402180070dfa1bd437d86b900ba017c0318c910306315a00cc03f0023001c37e86f50df601040d3805d0082001c01086fb002e1bf400c8305055e03cc02382d7033a06cc0bc801f0dea14646458cef18a2330c00880371a05008615a80068033001c02081a70366008c00c86b70d6a01140108a3108720154033c5191a75015625e8c2a8043007c0038041034e1bf40228fb303c60f241dd8019002e015460d8c23182e008416c83fb183e30fc6134055803e001c02081a70dfa01147d981e307920eec0d980191962008428c801719de019c16c8c3f19b101160038041034e06cc00f80190dfa07a4022805500ea146465640758dfa001c02081a7003e07a400c8d97008a1ad435c82671319015600b8c1b18460b7c6ef40458d6a25ea020c01f0032001c37e86b50d7204e42318044803f006400380170dfa1ad437d86b901f606b415a81a30116013c00f8055060a01840c8800906520b3c31384c0803300640208073800e125469d40418c8e00647b5800700820ad40d680fb0116013c00e82af00e6065c00b8c0f19ea32c46638c3518ad01ce00b83930f9900660db8007008206b432386fd0dea1bec81d882b0e5e003c00c83cd007100662a780070d2a1ad434d84f90916150c33b80188083191c6cc804080cf005c6818cef07f6322a022c04500c10196031805c80c31bd437d86fd00b9012e0d38c32808b001c35c81a7027d01060078007002e1bf437a86fb0d7216cc07e8495036602d415a804f00b202f418284f30982137400488cb00b900fe04480078292001a016c68f128d008635b86b50d72012c5aa4009802e08946008bf705b22ff2003c00f09da001c0048be9196234ec010806080132fa40118009000e005c01f83a705720a9c01a802d1142065201fc045007e2fa400d8007002e33d46588c9110ba3524020830f099e095c62b404580122fa400d854f000e005c1d384d70046005c67a8cb1057201140ca84bd00e6019460740458c0a06ec01a846e807f094c6a1401b8d6a006a004c00917d1006e2d78075033615ea004c01b001217ac00b86990d2a011401f84770912123c3078d2710ba346467a832d083203bc56087370e7a1f6c3d0845b180a132c6988d43013612840338c90807f011400d8009000e005c35a82b9054a00fc2d78f2a807f005c67a8d09007e324411181f107f605e414d40758d6a04043a385af09fa15c426981de80db1ad42bd85770b4a077a022c0071961010635a81a11515006e0038cb117d20104693803f001201040228d3b08ee17ac00b86990d2a01d467a8d090c1e2174077830d00360cb4040806d02021cdc6a187db09b6301469840758082125c022406d83fe01d202fc1a503b5011602080070046017c69d8023000e005c0308bcf17a62f64186806d08f22f5c25984bd17ba2ecc262804501d60b7c05181f103fe2f043a38be480c3008c00b86fd0d6a1bec23f847d1a1e33a425e8305180e0b7c01d81790331017e5e28ca708fa32b2020c009000e005c35a8be919ea32c46848d3b007e008423b848708ca13b40f082b900c20a8c3358c9109420102010c6fd0dea1bec0118db50042017c01cc51900b9002600380170072003c5f48cf5196234246a180ef061a00fc0ff84ed0046002469d80751b6a1674693400989da005c67a8be9000e32c418685af192200242398c250a7a34c462b84c704ad00266488be9000e32c401f8d270036002203ac47d09960972020c01717d233d46588d091a863524077803f061a07fc267825c807300e42d5800e8073005c67a8be9000e32c40778d09007234640208c91001201d439e87a100ce0ae203ac08100fe11dc29b8d3a80cf005c67a8d090486074466f82d707c100260f8801719ea0c340778d27032a020412e873d099a13143d08d491a62090c0048cde80c3062c5dc404b84ce29a2020c04117ae01345e240398b3a001c00b8be919ea32c46848d2701de00fc00d874708ee020425e8739035e303a00dcbe9007e005c67a830d192207c400d84c5096634c200dcbe9002e33d4077825d057a11f4039400780360aac34a869900c2008430784b3002e1adc35c803900f2349c6988be919ea331c6a48cf9098a107c07785f1000e11dc43384bd022e303c16b80ff01b500e634c86fb009618a200dc0c5003500de40b85b3001d006e01181a9004634645f48db51a76005c67a80ef00ce134c01186b70d321a5437d86b90556331c18580371a92182c612887f114214dc3148d310a7a045c6a184c918ae0b5c0fe82590872006a01bc6970d6a04d462b80370af616bc6488181008500de00b8cf5198e03bc0bc83bb07920d141f78d0880431adc2438164803703a43258ba0802f0adc5f480c500361a6434a803708e604f4062803700361bec39d810f0a622024019869b00720ebc17581cd05e6010401086b90286105c23985eb0dfa1bd43028cc700ba31cc00b8cde807300dc062801b0df6043c404809d0d6e1ae408b8038806f00dc062802300361ad40ca8d2708fa12f469d8c0f052a15da01bc0c50046006c35b86990d2a1ae416b8037022e0acc43382a911f211c40d4403785ae))) (q (q (ReplayFast.packedGroup 6 0x98400180151645004e0068013077600a2009c3bb018a004a006c00f001240ec41287a50076003431a85c302e213cc01380250b0e00f40198041003e098400e4033806a00cc0af4041801a00ec279803d0c6a170c0b88e01009606ac08c4025807600342e1893d08b1003601d8027004a007c00682611bba00244c786ed046d00961db903b10561cbc01d84f3001201040128a1118d6283a012c6ed2076208c77d8825100a011c45a8b2d0c82015c594802518be1a8c35686b10a1e0aec0b885c701e9015e2e08051835601440944047a07620ac3978a2f067a3214650864716da2c9a020d03b10561cbc5738c6b15d1007e726801e8077003c01d84ed002500ee0078003141600ec2798b22807740ec415872f00060edc77b8ae2804f009c03c4029889e00a2013c009004e00140a48a570076161c6918a550b8624f40138d99007500f66c18cdd04ea18d42e1820d03da05c40ae803504e63124140801f028a025402d80cf02ce12ac14986a30b061fc41d883bb023500ee6c18cdd0251009e002800314a1007641b898e8023172416280cd01ba0b1c0604003800640ec41287f5018a33ec011400380fe40ec415872f003a000c46980571359000e00e8027007a0eec03f81490c8a0844001800f09ea031401e86db01b2004403b82c71a56011c020803a808f1bac32280bb02da1654182804711363c9c056806100c900ee36d807f007a03140a48003001e0074008837b027e008c81d882b0f060b5c2a8857700fa2efc21980bd090a37fc71682b9075a05fc01d407d818a008c01e804f097a0ae4152820680ef008c21882fb015a013c05884bd062d004603f864509ce0d3c00882e9103e010625589a6802301fc32284e70dd6011403f834f01b219141088009095600446528c1317e2160c64b8f210d62083a001c07f0c8a052410881310db60f74057800303121c640208d2b0b520a4c588405784c233cc1ac801516590076002903b003a2954415872f029231ac52b401d800a015c4bf4011803a0044695405780fe1bac0988041026e017c007404180fe00f406c903b10561cbc41287f50cea01fc37580550c8a1b6c1088719008202bc1ee86450bb217742da843300fa0054260807717b634ac13c805703820792040c3d700c501fe0988005010201fc0a4903b11ae20ac21d8a568103001452488d700ff052401e903b10463bec415872f142231ac50781e7141a1af403f81cf0e0901fe0a4803d20762844415872f18d6283c0f38a0d03a6052481d8a1110561cbc381867680f300144bf406f8de21bac0378dc503c901d643481c309d501ce4148cc080db0f743e9402f80121bb402a4003800600ba033c00301f1019600181ca80c7000c2b7406180060e5202fc003017d01760018f2480ab000c719405180063672025c0031bd5011e00187e2808b000c78e403f80061aca01cc6cf070500de095888b0b4500a613d801f806e004c00f800f000600343208e9d04721aa434f86a70d5600a413b40378586004a00fc013058626b40028149002638ac011855d0242295c4f1899f08ba2782009c03d0026008c006855d1402127c7b585870c8e329400440138046004c1e480a7125a15740538f57104a1e946838a9680270efc0538a508023164c0e385f88013002456f83cb0021002601b8009079e0042004c01f15260044007870f0086004c1f2812b1a0e02a43d2801b00d61f042b3815107fa0cf40044013801e004c00f89f91102010c0088c47040a287a009c01f0006004438789a7005e0f741fc86451c6605f4353859b00260fbc58784991e7a113445c82af0379008607882a0803f0ef4008c01f0cea004200fc9a7004209d401f80211626007c81d8825100a1fd44d3800514aa00e410d8a7c807f269c0108b13003e40ec41288050fea1af401f8b9903f62e4a01fcb13134e008400f903b10561cbc01f8b9111a601061308014807f08645894021803e2c445898b0f19422c44503833d004100e608f8a7c8063133c150401f96222c4c00f803711ae281c589903b10561cbc0188015134d00de0028a4c803f007c585403184c2001400f8a4d1626234c585401f800a007c58989a704ea00c45a58a5f142a0b0c13080cb1bba2a92018cb110062098458986bd0362269c13a8a068063269c13a8e2b140e2c4c19e8dbb1619008656f801f803e2c2c0988b12803f269c00f8011001e2c4c4d383d70e2e08e41048b0e803f0834007401b87ca1e8c3d28efb0f8204340e483fe803310e4011401781e20962008c149162100260a48b70800f03c40f9825880071a6c37d86f50dfa1a5400380090a9e004424580190022001c001848b10ba022400b40198a921464032401780121ad449082af0fb1004600383cd00121bf437a86fb0071002600180170dea1bec34380730012000c00386fd0dea1ad437d86b91a76067c02785770a7a21746a48c0d003601740f4821c801334ec0048003000e005c37a86fb0d0e03f42d2889c8013000c00386990d6a002469d849500da15dc157894b0121002600180170df61bd4343800702f206cc0d681a7001234fc6778c511a6e322c2d98107061e133c3a482890a5615ca001c007056a0044003849500ce000c69d8007092a0042004c0070366012a001c007002e1bf435a86fb0d72006400f830500c204fc08a80030782) (ReplayFast.packedGroup 6 0x6329864d0c8e00040058051010200f2005c1490082106c01b400186ce193432e86c507ca008c0348001001602cc09d87d50f3e09b43e1877b1d1e0ff2011c64d0ca6028404f805907ca0d9c32d865d0d8a001c79f8bf90bda0a3c2f881470056161c0fe80170f821f0c3d2881b0f5a0dfc41b84ff0216012413685470eee153c0eb8f7304fa0a140aa807b083a008a00bc3ff002e0ff2050c3670ca6196c326865d0d8a0524050402b8056005c6a340a187ca00c405180a50836244444180a0814b00c41f288e70142258a051c03107ca25ac47680a1800e330204fc1491706289420d8b7c813b19340a48b06802f07bc00b40078e661e7c42187c30e120ffc00383fc80c301842d7800e81373a646fa8e9102ee3ada04cc6410007171400140958b6e0254131826901e2026413383e506ce1b2404d806b027604143d885151035026e078809503e60d9c12c827f0a461d9c41d883d043e1e943cf823c813307cc1b386c9099e1d1441d883d0f4a206c3cf8f5117f205ec0888773197d02562db83e506ce1b2467f810d04d61d7c3dc802b04c6099c134883b052207bc07887a51ea240e4088879d1b7e0d1a049c12b1485022e02f85b280c3015c030805f001d005600a808a80072ec4001408f802a145a044c01506950206177800280ef0764001406f9a66000a036c56b0005019e2b6800280c33d34001405f8e1e000a02ec6e500050166369800280af1b440014053802a2b72028c01516a5013600a8a64809700545334045802a298a020c01516b500fe00a8a3c807b005450c403b802a242201bc015143500d600a8a8c806700545744031879e000a014c0151c2a2922013cc470005004e00183bd079e04bc29c8012804b00541f7401f8266000a00ec3bd0005005600a800e8007003c00a80028023140436387288007007c002803d029200a4012803b002200d40188057003a009c12f8002804f1704013807100a1007600e803d0726012c2dd8a2f101e204440287b718be201c1dc80ab1b4d00c62098035007a00ec0188637004e01340308002806318dc025864d04be000c2e1829900f23992008c03b007a0524014802507260f743228275015e000c008804b0d8a1934029801d0dd600c4195826104d233cc199867916d6203c40887a50f6e30441bf80a5086e0dac0df4031824e04ac0338042802309d4001802700520094018800f0022014c00e4011815e00441098bdb077601b2018c025007609d4001803310961f0405783dd004e00f47208bed006100ce13a8003015e19141ee8027007a00a4012826119e639041a782bb17da00c43e088051b86003c00e807100f2084c1d78d2b17b6027c022807702c500c6679834f1c8239b419980af0802085c6ba806f006236a410980771d0d00c615286d7041e363c29f803e80530524019402581260524019803d0052009402f8041006e00d402c833306720d04679826106fa1e9c67f87d515061e940f7812d00610166427808511c200740258647011100de4018247067a35640018261010a007431a8036809b06ac6578e92802b0f2400a404786ce1b243df40378e9e012a009c22f0025005602387170102005457783df076e0f5c11c803707961c5c00e84f3006613d4276805904522fac001833f009a1e1a01bc3cb0476007a00ac03706be0f2c0218717011e08b404c84ed0b2a16cc15682b70816053c031823500ba032400a80030c1a14f404a40998796007c047822d01be00dc1af83cb00861c5c1eb808101920edc15682b7023a18340a78235000613b42108057012b0064091408f86a20f2c6958869003d011e1e5801e806f00dc02386350b8608fa023c35f0796011c025808f06be0ccc3628705013620fa047c08f101e0d7c19983cb0131023e1e5801d06be0254199808f01371cbc04c408f87960d7c199808f0f6e204404cc6790065023e41f83cb011e0d541af83f9192a07fc04d80990065026e1e58034813320143d28f51016d02561e58093800a00ea01bc3cb06aa0d7c1998005011e13b402580030032000c6ec87f5101e024c6a98c7f006d024e63f8a568123024c3af408f87960f240218005025600ea046c7b31079022e0028a64811301e45a840238906008a043c47b004501ee03d80228107157c011407f8ab2008a03ec457004500262c2800880f312ac00440778386002203ac50f001101c6376800880df0f74037406589a621fa030c26704be191c6c682bb05c2093c21f879480bf0d9c014405b838a0022001c0031649015e0018070809b000c0a9404b80062caa023c003175901060018d94807b000c575403b8006296201bc003147100d60018a128067000c598402980062a7a013c0031179009600188b6803f000c4d8401d80062cba00ac3c906be003c1a8835d0006001400a8009011e0f5c04182390a0e143c67180750aed005600180050012023c1eb8083079208e4676850f0afa338a009c581001100366c180088007003400a844f0046004c2b1903b10561e1441287dd0f4a09d40a48e4305ae009c001812b006e0024119837f06d21a441b5851f009a10d4136877705060a1443b8da710e5004e00e800d002a09d472180130db623fc326815a803b005400682750292004c48140158026000c49680031356009c35e80090dda003c006805f0ac23d5c415872f10de)) (q (ReplayFast.packedGroup 5 0x295451f8a3b0c960f9440640038f9e18d42e180030481005e0078001003a00fc0bc802700a60534006801101320132008c5eb000e01f47308c891cad002609b8001803a002400080348013003c0008009003a263a006c05f00260752004c01d0016000454885550002002c008801b00be2a4428080091536018c2768079002e2a5c133801903090026363888d0c96097c54b812900ea003402d80090b0e12643828cf1005a20ea00dc01b000200744f8401b80be00bc00e817906f604fc01280891c410046000801d1539000600087a31a0d0006364800106ce1ebc3f2801b001e009c0298011029a330401c8501128e14b41f483e7049614bc3b085890bde06340c780ed04dd006e0008555004500067a887a30f4a1ebc3e0800117f20f9405c40019ea21eac3c587a30f5e0d9c000851f0d12140409d8f510f4a1f043d187af1df62fe4054810d0e8a0f940a584cf06320ff401083fe8003003c0138f510f463bec3c683670a26006c02e8067005602a4364874505161a4c32380010b6a182c581402b8f561d943d187e5029a1b3c2978087031d006e007805f00363d4200bc2ed0585001e000801d0c9a052454e4001800a001c000864d009613bc00380010c9a012c3298a550c6605041c985eb0c8e01dc3438037055a37bc381802502e5001e0058001000a00c448a800707ca19342f5814914ee003c0a6807f00fa02443d985870f860ffc10b808b0026019472b4007800200143268031001613bc007806707262454007805f14ee05341f2855503aa009472340018002001c01d85b706ce1b146cd85d70f4614747a84007806601ac01e80010b6e0d9c32d864d0cba1b141f2800717f200ac00b87c1103614a4005809c806700041b3865d00660f9479f80470f621e7c3d287c3106e02541fe403380020d9c3628033004600642cb403b8a02008a019c001007a16dc1b3864d0d8a191c019806d00a6140440d87b100720204018803a807b1fec000403789a63094237842d0c51008e029800b804e003a000c0010c9a052401940018ca61934005803100460d9c3d18f490f5e000479f4023829220dc13082c31a0e25aa000c6c50cba196c000806b0bda0a3c0118bf907ca1f0c41e83ff07fa043419d81f306ce00dc7a887a30e5214a4150403782f60afa011c3e506ce1ec4399879f0f4a206c42187c3106e3d44085810d07fe0ff413281f306760a7414f876b0a0a1632005c3e506ce194c326864700163cfc3cf87c316462c841fe81410491002e018804300020a2c1c9802507ca0b5c1b386530c9a191c5918b21001605043198e3b00e5002e2f58b2316422c0403681f702e5) (ReplayFast.packedGroup 4 0xa4803100860014001812b0001000e001801d0051000e00784ed0006001c0a6800f004e05e41c9800d004a392a003c00f004e020c003817900060e4c000812714ee2614004800d02f2080415b82b5055e013c012809a8013014c1c98179037227ac1ee8139023a0802003c003001e009c03080090016001c529400b80c2085c0058d4b0029002e0bc83931d0a085c00587e100a5002e0a6801080132a2453b800700fa05340468c948007003c0008027000600744f48a45007e28fc19e8b6b0c8e001c325809314aa015c04b4003800205e402f802f003a0582000c00100060074002800f00be0024017897c8013003c0138005003a00040018029000a007402f817900e200340048055130900260388179029a017c02a8025027e380a001c009018a003c00e800b011e30ec0028003000205e40138175002601145208d3514e9004e0008179003200a47618e491c41002e0018005003a00040058045148227b436483e51ab20cf45b58a55010a003c3238a85004e18dc00f400b81060004002801d000605e40058e491c3a38b40078013004e005c704400b803200047118ebb0016001400e8afd1c9e005e00b833d02dd005e002801d007e05340294003800a000c00782c100dd000e0008009003a005c00780270006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29704 : (runProg 6 (evenMask 217) (s29704,get4 s29704 0) p29704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s29704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z733 71),(R (R Z5222 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6058,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R (R Z7034 u52 52) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R Z164 u20 20),(R Z4221 u45 45),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z906 84),(R Z5398 u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6316,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u104 Z2914 104),Z7471,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4747 u14 14),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1126,(R (R Z5553 u29 29) u93 93),Z1126,Z1126⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6580,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨Z551,(R Z4939 u14 14),Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),Z5809,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u110 110),Z6779,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u48 48),(R Z5278 u48 48),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1689 65),Z6124,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7143 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z4392 u29 29) u45 45) u93 93),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z948 84),Z5431,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1897 u45 45),Z6368,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2955 121),(R (R Z7616 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4811,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R Z5573 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z6640,Z2189,Z2189⟩,Z3320⟩,⟨⟨(R u92 Z582 92),(R (R (R Z4966 u14 14) u29 29) u93 93),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R Z1365 u28 28),Z5853,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2452 u127 127),Z6812,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z5321,Z809,Z809⟩,⟨(R u102 Z1744 102),Z6180,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7223,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4442 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R Z5483 u45 45),Z1046,Z1046⟩,⟨(R (R u102 Z1975 102) u110 110),Z6428,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3021 57),(R (R Z7728 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4834,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1202,Z5622,Z1202,Z1202⟩,⟨Z2233,Z6700,Z2233,Z2233⟩,Z3373⟩,⟨⟨Z626,(R Z4999 u14 14),Z626,Z626⟩,⟨(R u92 Z1432 92),Z5970,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u121 Z2535 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R Z5345 u48 48),Z864,Z864⟩,⟨Z1794,Z6244,Z1794,Z1794⟩,⟨Z2855,(R (R Z7292 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z332 71),(R Z4654 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5514 u29 29) u48 48) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R (R Z6488 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7821 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z523,Z4890,Z523,Z523⟩,⟨(R u84 Z1227 84),Z5676,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u42 Z2258 42),Z6727,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3433⟩,⟨⟨(R Z700 u110 110),(R Z5048 u14 14),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1558,Z6014,Z1558,Z1558⟩,⟨(R Z2607 u116 116),Z6913,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R (R (R Z5228 u29 29) u48 48) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u92 Z1638 92),Z6076,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2660 u116 116),(R (R Z7051 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u84 Z187 84),Z4278,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z915,Z5409,Z915,Z915⟩,⟨(R u104 Z1849 104),Z6328,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2940 57),(R (R Z7484 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4771,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5559 u29 29) u45 45) u48 48) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R (R Z6594 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z561,(R Z4948 u14 14),Z561,Z561⟩,⟨(R u92 Z1317 92),(R (R Z5818 u45 45) u48 48),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u63 Z2418 63),Z6789,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,(R (R Z5285 u45 45) u48 48),Z790,Z790⟩,⟨(R u65 Z1698 65),Z6136,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2766,Z7157,Z2766,Z2766⟩⟩,⟨⟨Z290,(R (R (R Z4396 u29 29) u48 48) u93 93),Z290,Z290⟩,⟨(R u84 Z997 84),Z5438,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1903 102),Z6376,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2959 121),Z7639,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u42 Z450 42),(R (R (R Z4818 u29 29) u45 45) u93 93),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u71 Z1171 71),(R (R Z5578 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,(R (R Z6648 u52 52) u116 116),Z2202,Z2202⟩,Z3325⟩,⟨⟨Z587,(R (R (R (R Z4972 u14 14) u29 29) u48 48) u93 93),Z587,Z587⟩,⟨(R u92 Z1373 92),Z5860,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u104 Z2488 104),Z6818,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3939,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R (R Z5327 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),Z6200,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2826,Z7262,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),(R Z4594 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,(R Z5492 u48 48),Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R (R Z6444 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7785 u52 52) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z496,Z4845,Z496,Z496⟩,⟨Z1206,(R Z5628 u45 45),Z1206,Z1206⟩,⟨Z2239,(R (R Z6710 u52 52) u116 116),Z2239,Z2239⟩,Z3384⟩,⟨⟨(R Z646 u93 93),(R Z5025 u14 14),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5978,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u121 Z2544 121),Z6862,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z5350,Z884,Z884⟩,⟨Z1805,Z6264,Z1805,Z1805⟩,⟨(R Z2872 u127 127),Z7407,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4683,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,(R (R Z5518 u29 29) u93 93),Z1104,Z1104⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6506,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3118 u116 116),(R (R Z7830 u52 52) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z531,Z4896,Z531,Z531⟩,⟨(R u57 Z1244 57),Z5698,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2275,Z6744,Z2275,Z2275⟩,Z3445⟩,⟨⟨(R Z704 u110 110),Z5193,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1572 63),(R (R Z6022 u52 52) u116 116),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2612 u116 116),Z6943,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R (R Z5232 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u92 Z1649 92),(R (R Z6096 u52 52) u116 116),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2664 u116 116),(R (R Z7080 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R (R Z5422 u29 29) u93 93),Z935,Z935⟩,⟨(R u104 Z1857 104),(R (R Z6342 u52 52) u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2947 57),(R (R Z7537 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4781,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5563 u29 29) u45 45) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u106 106),Z6604,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3303 126)⟩,⟨⟨Z574,(R Z4953 u14 14),Z574,Z574⟩,⟨Z1339,(R Z5824 u45 45),Z1339,Z1339⟩,⟨Z2429,Z6799,Z2429,Z2429⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z796,Z5301,Z796,Z796⟩,⟨Z1706,Z6148,Z1706,Z1706⟩,⟨Z2771,(R (R Z7172 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨Z294,(R (R Z4409 u29 29) u93 93),Z294,Z294⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5449,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1923,(R (R Z6394 u52 52) u116 116),Z1923,Z1923⟩,⟨(R u121 Z2963 121),(R (R Z7671 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z467,(R (R Z4822 u29 29) u93 93),Z467,Z467⟩,⟨Z1177,(R (R Z5584 u29 29) u93 93),Z1177,Z1177⟩,⟨Z2216,(R (R Z6666 u52 52) u116 116),Z2216,Z2216⟩,Z3337⟩,⟨⟨(R u92 Z591 92),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1393,Z5869,Z1393,Z1393⟩,⟨(R u104 Z2500 104),(R (R Z6827 u52 52) u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R (R Z5334 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,Z6218,Z1768,Z1768⟩,⟨(R u63 Z2833 63),Z7271,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4603,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1073 u93 93),Z5497,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6460,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3046 121),Z7800,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z512,Z4871,Z512,Z512⟩,⟨(R u84 Z1213 84),(R Z5636 u48 48),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u42 Z2244 42),Z6716,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3390⟩,⟨⟨Z679,(R (R Z5034 u14 14) u45 45),Z679,Z679⟩,⟨(R u92 Z1443 92),Z5988,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u121 Z2551 121),Z6868,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4096 u14 14) u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),Z5361,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1815,Z6284,Z1815,Z1815⟩,⟨(R Z2876 u127 127),(R (R Z7421 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4716,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1110,(R (R (R Z5525 u29 29) u48 48) u93 93),Z1110,Z1110⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6520,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u126 Z3197 126),(R (R Z7851 u52 52) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z541,(R Z4921 u14 14),Z541,Z541⟩,⟨(R u121 Z1270 121),(R Z5793 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u106 106),Z6755,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3470⟩,⟨⟨(R u7 Z713 7),(R (R Z5208 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6036,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2632,Z6978,Z2632,Z2632⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z764,Z5241,Z764,Z764⟩,⟨(R u1 Z1663 1),Z6112,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R (R Z7116 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4373 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5426 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R (R Z7603 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4801,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5568 u29 29) u48 48) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6622 u52 52) u116 116),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u92 Z578 92),(R Z4960 u14 14),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1361,(R Z5832 u45 45),Z1361,Z1361⟩,⟨Z2440,Z6806,Z2440,Z2440⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z800,Z5310,Z800,Z800⟩,⟨(R u42 Z1726 42),(R (R Z6164 u52 52) u116 116),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u126 Z2807 126),Z7198,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4414 u29 29) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5476,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1957 102),Z6408,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7708,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z483,Z4829,Z483,Z483⟩,⟨Z1191,Z5594,Z1191,Z1191⟩,⟨Z2222,Z6692,Z2222,Z2222⟩,Z3352⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4985 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u92 Z1426 92),Z5960,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u57 Z2512 57),(R (R Z6837 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),(R (R Z5338 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R (R Z6228 u52 52) u116 116),Z1787,Z1787⟩,⟨(R u63 Z2840 63),Z7287,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4634 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z5504,Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6478,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3060 121),(R (R Z7813 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z518,(R (R Z4876 u45 45) u48 48),Z518,Z518⟩,⟨(R u84 Z1221 84),Z5644,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2251,Z6720,Z2251,Z2251⟩,Z3425⟩,⟨⟨Z684,(R (R Z5040 u14 14) u48 48),Z684,Z684⟩,⟨(R u126 Z1544 126),Z6002,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6880,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨Z156,Z4191,Z156,Z156⟩,⟨(R u84 Z902 84),Z5388,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,Z6296,Z1820,Z1820⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7464,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4739 u14 14),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1121,(R (R Z5529 u29 29) u93 93),Z1121,Z1121⟩,⟨(R u104 Z2073 104),Z6530,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u126 Z3203 126)⟩,⟨⟨Z546,(R Z4933 u14 14),Z546,Z546⟩,⟨(R Z1282 u93 93),Z5802,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2293,(R (R Z6762 u52 52) u116 116),Z2293,Z2293⟩,Z3489⟩,⟨⟨(R u7 Z720 7),(R Z5214 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨(R Z2637 u52 52),Z7018,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R (R Z5223 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u92 Z1633 92),Z6060,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2657,Z7044,Z2657,Z2657⟩⟩,⟨⟨(R Z166 u20 20),Z4241,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z908,(R Z5401 u48 48),Z908,Z908⟩,⟨(R Z1842 u52 52),Z6320,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u104 Z2920 104),(R (R Z7472 u52 52) u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4748 u14 14),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1127,(R (R Z5554 u29 29) u93 93),Z1127,Z1127⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6586,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u63 Z3231 63)⟩,⟨⟨Z553,(R Z4940 u14 14),Z553,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5811,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u110 110),Z6780,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z785,Z5279,Z785,Z785⟩,⟨(R u65 Z1692 65),Z6126,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2746,(R (R Z7150 u52 52) u116 116),Z2746,Z2746⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4393 u29 29) u48 48) u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z950 84),Z5434,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1899 102),Z6370,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2956 121),Z7627,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4813 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R Z5574 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z6642,Z2194,Z2194⟩,Z3321⟩,⟨⟨Z583,(R (R (R Z4967 u14 14) u29 29) u93 93),Z583,Z583⟩,⟨(R Z1366 u28 28),Z5854,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2453 u127 127),Z6814,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z5322,Z811,Z811⟩,⟨(R u102 Z1750 102),Z6184,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 Z2816 126),Z7224,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4486 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1049 u29 29),(R Z5484 u45 45),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1977,Z6434,Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R (R Z7774 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z491 u106 106),Z4836,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1203 u20 20),Z5623,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2236,(R (R Z6702 u52 52) u116 116),Z2236,Z2236⟩,Z3375⟩,⟨⟨Z629,(R Z5000 u14 14),Z629,Z629⟩,⟨(R u92 Z1433 92),Z5972,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u121 Z2538 121),Z6857,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z4033,Z87,Z87⟩,⟨Z873,Z5346,Z873,Z873⟩,⟨Z1796,Z6248,Z1796,Z1796⟩,⟨Z2857,Z7367,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z333 71),(R Z4666 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5515 u29 29) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6492,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7827,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z525,Z4891,Z525,Z525⟩,⟨Z1232,Z5678,Z1232,Z1232⟩,⟨Z2262,Z6728,Z2262,Z2262⟩,Z3434⟩,⟨⟨(R Z701 u110 110),(R Z5051 u14 14),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1559,Z6016,Z1559,Z1559⟩,⟨(R Z2608 u116 116),(R (R Z6915 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z745 71),(R (R Z5229 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u92 Z1643 92),Z6080,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2661 u116 116),Z7075,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z189,Z4308,Z189,Z189⟩,⟨Z917,Z5410,Z917,Z917⟩,⟨(R u104 Z1851 104),Z6334,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2941 57),Z7508,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4772,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5560 u29 29) u45 45) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R (R Z6596 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z564,(R Z4949 u14 14),Z564,Z564⟩,⟨(R u92 Z1325 92),(R (R Z5819 u45 45) u48 48),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u63 Z2420 63),Z6790,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z791,(R Z5288 u45 45),Z791,Z791⟩,⟨(R u65 Z1700 65),Z6138,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2767,(R (R Z7161 u52 52) u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4399 u29 29) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5439,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u102 Z1905 102),Z6380,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2960 121),Z7656,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u42 Z456 42),(R (R (R Z4819 u29 29) u48 48) u93 93),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u71 Z1172 71),(R (R Z5579 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6652,Z2207,Z2207⟩,Z3326⟩,⟨⟨(R u92 Z588 92),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 Z1374 92),Z5863,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u104 Z2489 104),Z6822,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3947 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),(R (R Z5328 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u106 106),Z6202,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2827 63),(R (R Z7263 u52 52) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4596 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1062,Z5494,Z1062,Z1062⟩,⟨(R u7 Z1995 7),Z6448,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z7791,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z499,Z4847,Z499,Z499⟩,⟨(R Z1207 u20 20),(R Z5629 u45 45),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2240,(R (R Z6712 u52 52) u116 116),Z2240,Z2240⟩,Z3385⟩,⟨⟨(R Z649 u93 93),(R Z5026 u14 14),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5980,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u121 Z2547 121),Z6865,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4067 u14 14) u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),Z5354,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1808,Z6268,Z1808,Z1808⟩,⟨(R Z2873 u127 127),(R (R Z7409 u52 52) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4688,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R (R Z5519 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u104 Z2061 104),Z6508,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7832 u52 52) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z535,Z4898,Z535,Z535⟩,⟨(R u57 Z1245 57),Z5699,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2276,Z6745,Z2276,Z2276⟩,Z3446⟩,⟨⟨Z705,Z5199,Z705,Z705⟩,⟨(R Z1574 u29 29),(R (R Z6024 u52 52) u116 116),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,(R (R Z6944 u52 52) u116 116),Z2613,Z2613⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R (R Z5233 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u92 Z1650 92),Z6100,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2665,Z7100,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4334,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),(R (R (R Z5423 u29 29) u45 45) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1859,(R (R Z6344 u52 52) u116 116),Z1859,Z1859⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7550 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4782,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5564 u29 29) u45 45) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6614,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u92 Z575 92),(R Z4954 u14 14),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1341,(R Z5825 u45 45),Z1341,Z1341⟩,⟨Z2431,Z6800,Z2431,Z2431⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,Z5303,Z797,Z797⟩,⟨Z1712,Z6154,Z1712,Z1712⟩,⟨(R u126 Z2800 126),Z7179,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4411 u29 29) u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1008 84),Z5451,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6396 u52 52) u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2964 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z472,(R (R Z4823 u29 29) u93 93),Z472,Z472⟩,⟨Z1182,Z5589,Z1182,Z1182⟩,⟨Z2217,(R (R Z6668 u52 52) u116 116),Z2217,Z2217⟩,Z3339⟩,⟨⟨(R u92 Z592 92),(R Z4979 u14 14),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5954,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2503 u110 110),Z6830,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R (R Z5335 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z6220,Z1770,Z1770⟩,⟨(R u63 Z2836 63),Z7274,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4614,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1074 u93 93),Z5499,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6464,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3047 121),(R (R Z7801 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z514,Z4872,Z514,Z514⟩,⟨(R u84 Z1215 84),Z5640,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u42 Z2245 42),Z6717,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3413⟩,⟨⟨Z680,(R (R Z5037 u14 14) u48 48),Z680,Z680⟩,⟨(R u126 Z1539 126),Z5994,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2556,(R (R Z6872 u52 52) u116 116),Z2556,Z2556⟩,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4101 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z894 84),(R Z5383 u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1816,(R (R Z6286 u52 52) u116 116),Z1816,Z1816⟩,⟨(R Z2877 u127 127),(R (R Z7432 u52 52) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4734 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R (R Z5526 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6524,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u126 Z3199 126),(R (R Z7852 u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z543,(R Z4922 u14 14),Z543,Z543⟩,⟨(R u121 Z1271 121),(R Z5796 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2290 u106 106),Z6757,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3471⟩,⟨⟨(R u7 Z714 7),Z5209,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6040,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2633,Z6988,Z2633,Z2633⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z775,Z5244,Z775,Z775⟩,⟨(R u1 Z1666 1),Z6114,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7119,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4374 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,(R (R Z5427 u29 29) u93 93),Z943,Z943⟩,⟨(R (R Z1893 u38 38) u45 45),Z6356,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2952 121),Z7608,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4804,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5569 u29 29) u48 48) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z2151 42),Z6628,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3317⟩,⟨⟨Z579,(R Z4961 u14 14),Z579,Z579⟩,⟨(R Z1362 u28 28),(R Z5843 u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2448 u127 127),Z6807,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z805,(R (R Z5313 u29 29) u93 93),Z805,Z805⟩,⟨(R u42 Z1732 42),Z6168,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u126 Z2809 126),Z7199,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4415 u29 29) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,Z5478,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6416,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3018,(R (R Z7710 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z487,(R Z4830 u45 45),Z487,Z487⟩,⟨Z1196,Z5619,Z1196,Z1196⟩,⟨Z2223,(R (R Z6694 u52 52) u116 116),Z2223,Z2223⟩,Z3353⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4986 u14 14),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5962,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u57 Z2518 57),Z6849,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),Z5340,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6232,Z1788,Z1788⟩,⟨(R u63 Z2842 63),(R (R Z7288 u52 52) u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4636 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R (R Z5509 u29 29) u93 93),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6480,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R (R Z7815 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4883 u48 48),Z519,Z519⟩,⟨Z1223,Z5647,Z1223,Z1223⟩,⟨Z2252,Z6723,Z2252,Z2252⟩,Z3427⟩,⟨⟨Z689,(R Z5044 u14 14),Z689,Z689⟩,⟨(R u126 Z1545 126),Z6004,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6881 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3666⟩⟩,⟨⟨⟨Z159,Z4195,Z159,Z159⟩,⟨(R u84 Z903 84),(R (R Z5390 u45 45) u48 48),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z6300,Z1822,Z1822⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z7466 u52 52) u116 116),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4743 u14 14) u45 45),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1123,(R (R Z5530 u29 29) u93 93),Z1123,Z1123⟩,⟨(R u104 Z2074 104),Z6532,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u126 Z3204 126)⟩,⟨⟨Z547,(R Z4935 u14 14),Z547,Z547⟩,⟨Z1288,Z5803,Z1288,Z1288⟩,⟨(R Z2294 u106 106),Z6772,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3491⟩,⟨⟨(R u7 Z722 7),Z5217,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z6052,Z1614,Z1614⟩,⟨Z2651,(R (R Z7020 u52 52) u116 116),Z2651,Z2651⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R (R Z5226 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1634,Z6068,Z1634,Z1634⟩,⟨Z2658,Z7049,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z183 84),Z4248,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z909,Z5403,Z909,Z909⟩,⟨(R (R Z1844 u40 40) u52 52),Z6322,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u104 Z2924 104),Z7473,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z387,(R Z4749 u14 14),Z387,Z387⟩,⟨Z1128,(R (R Z5555 u29 29) u93 93),Z1128,Z1128⟩,⟨(R u57 Z2097 57),Z6588,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z555,(R Z4943 u14 14),Z555,Z555⟩,⟨(R u92 Z1315 92),Z5812,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2346 u110 110),Z6784,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,Z5282,Z787,Z787⟩,⟨(R u65 Z1694 65),Z6128,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2758,Z7154,Z2758,Z2758⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R (R Z4394 u29 29) u48 48) u93 93),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u84 Z952 84),(R Z5435 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1900 102),Z6372,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2957 121),(R (R Z7628 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R (R Z4814 u29 29) u93 93),Z436,Z436⟩,⟨(R u71 Z1167 71),(R (R Z5575 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6644,Z2196,Z2196⟩,Z3322⟩,⟨⟨(R u92 Z584 92),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1370 92),Z5857,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u104 Z2485 104),Z6815,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z5324,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1751 102),Z6188,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7225 u52 52) u116 116),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4506,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1050,(R Z5488 u48 48),Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z6440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7778,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z492 u106 106),Z4840,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1204 u20 20),(R (R Z5625 u45 45) u48 48),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2237,(R (R Z6704 u52 52) u116 116),Z2237,Z2237⟩,Z3378⟩,⟨⟨Z632,(R Z5023 u14 14),Z632,Z632⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5974,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2541 121),Z6860,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,⟨Z881,Z5347,Z881,Z881⟩,⟨Z1799,Z6252,Z1799,Z1799⟩,⟨Z2863,(R (R Z7381 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z334,(R Z4668 u48 48),Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5516 u29 29) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6500,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u92 Z3107 92),(R (R Z7828 u52 52) u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z526,Z4892,Z526,Z526⟩,⟨Z1235,(R Z5683 u45 45),Z1235,Z1235⟩,⟨Z2273,(R (R Z6729 u52 52) u116 116),Z2273,Z2273⟩,Z3437⟩,⟨⟨(R Z702 u110 110),(R Z5052 u14 14),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u63 Z1560 63),Z6018,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2610 u116 116),Z6935,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z746 71),(R (R Z5230 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u92 Z1644 92),Z6092,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2662 u116 116),Z7078,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4316 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z928,(R (R Z5418 u29 29) u93 93),Z928,Z928⟩,⟨Z1853,Z6336,Z1853,Z1853⟩,⟨(R u57 Z2945 57),Z7518,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4775,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5561 u29 29) u45 45) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6600,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z569 u28 28),(R Z4950 u14 14),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1326 92),(R (R Z5820 u45 45) u48 48),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6791 u52 52) u116 116),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z794,(R Z5289 u45 45),Z794,Z794⟩,⟨(R u65 Z1701 65),Z6142,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2769,(R (R Z7168 u52 52) u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4403 u29 29) u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5440,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1911,Z6386,Z1911,Z1911⟩,⟨(R u121 Z2961 121),(R (R Z7658 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u42 Z460 42),(R (R Z4820 u29 29) u93 93),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u71 Z1174 71),(R (R Z5581 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z6660,Z2212,Z2212⟩,Z3333⟩,⟨⟨(R u92 Z589 92),(R (R (R Z4975 u14 14) u29 29) u93 93),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1375 92),Z5864,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u104 Z2497 104),Z6823,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5332 u29 29) u45 45) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,⟨(R u63 Z2830 63),Z7268,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4598,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u93 93),Z5495,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1996 7),Z6450,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R (R Z7792 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,(R Z4869 u48 48),Z503,Z503⟩,⟨(R Z1208 u20 20),(R Z5632 u48 48),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,Z3386⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5029 u14 14) u45 45) u48 48),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u92 Z1439 92),Z5984,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u121 Z2548 121),Z6866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4068 u14 14) u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),(R Z5355 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1813,Z6272,Z1813,Z1813⟩,⟨Z2874,Z7416,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z339 7),Z4709,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1107,(R (R Z5523 u29 29) u93 93),Z1107,Z1107⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6512,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7838 u52 52) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z538,Z4899,Z538,Z538⟩,⟨(R u57 Z1250 57),Z5702,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2285,(R (R Z6746 u52 52) u116 116),Z2285,Z2285⟩,Z3447⟩,⟨⟨(R u7 Z707 7),Z5202,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u93 93),Z6028,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2626,Z6955,Z2626,Z2626⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z754,(R Z5239 u45 45),Z754,Z754⟩,⟨Z1656,Z6104,Z1656,Z1656⟩,⟨Z2719,Z7104,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4342 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),(R (R (R Z5424 u29 29) u48 48) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1862 104),Z6348,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2949 121),(R (R Z7562 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4785 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5566 u29 29) u48 48) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6616,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u126 Z3305 126)⟩,⟨⟨Z576,(R Z4957 u14 14),Z576,Z576⟩,⟨Z1355,(R Z5828 u45 45),Z1355,Z1355⟩,⟨Z2434,Z6802,Z2434,Z2434⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z798,Z5304,Z798,Z798⟩,⟨(R u42 Z1714 42),Z6160,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u126 Z2803 126),Z7185,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4412 u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5474 u48 48),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6400,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7701,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z477,(R (R Z4824 u29 29) u93 93),Z477,Z477⟩,⟨Z1184,(R Z5591 u48 48),Z1184,Z1184⟩,⟨Z2219,Z6672,Z2219,Z2219⟩,Z3341⟩,⟨⟨Z594,(R Z4982 u14 14),Z594,Z594⟩,⟨(R u92 Z1424 92),Z5956,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2507,Z6831,Z2507,Z2507⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3994 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),(R (R Z5336 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z6224,Z1771,Z1771⟩,⟨Z2838,Z7275,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4624 u45 45) u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1075 u93 93),Z5500,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6468,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3058 121),Z7804,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z515,Z4873,Z515,Z515⟩,⟨(R u84 Z1219 84),Z5641,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u42 Z2246 42),Z6718,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3422⟩,⟨⟨Z681,(R (R Z5038 u14 14) u48 48),Z681,Z681⟩,⟨(R u126 Z1541 126),Z5996,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,Z6878,Z2560,Z2560⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4102 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z5384,Z897,Z897⟩,⟨Z1817,(R (R Z6288 u52 52) u116 116),Z1817,Z1817⟩,⟨Z2878,(R (R Z7442 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R Z4736 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1116,(R (R Z5527 u29 29) u93 93),Z1116,Z1116⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z6526 u52 52) u116 116),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u126 Z3200 126)⟩,⟨⟨Z544,(R (R (R Z4923 u14 14) u29 29) u93 93),Z544,Z544⟩,⟨(R u121 Z1276 121),(R Z5798 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2291 u106 106),Z6760,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3472⟩,⟨⟨(R u7 Z716 7),Z5210,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),Z6044,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u52 52),(R (R Z7007 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u14 14),(R Z5251 u48 48),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1668 1),Z6120,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7126 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R (R (R Z4390 u29 29) u45 45) u93 93),Z247,Z247⟩,⟨(R u84 Z945 84),(R (R Z5428 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1894 u38 38),Z6358,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2953 121),(R (R Z7610 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4806 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5570 u29 29) u48 48) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6632,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3318⟩,⟨⟨(R u92 Z580 92),(R Z4962 u14 14),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R Z1363 u28 28),(R Z5844 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2450 u127 127),Z6810,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z806,Z5314,Z806,Z806⟩,⟨(R u102 Z1739 102),Z6172,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7200 u52 52) u116 116),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4416 u29 29) u93 93),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1027,Z5479,Z1027,Z1027⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6420,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7714,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4831 u48 48),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1197,Z5620,Z1197,Z1197⟩,⟨Z2224,(R (R Z6696 u52 52) u116 116),Z2224,Z2224⟩,Z3357⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),(R (R Z4994 u14 14) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5964,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u57 Z2524 57),Z6852,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4022 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z5343,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,Z6236,Z1789,Z1789⟩,⟨(R u63 Z2843 63),Z7289,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4637 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R (R Z5512 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6484,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7817 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z520,(R Z4887 u48 48),Z520,Z520⟩,⟨(R u84 Z1225 84),(R Z5673 u48 48),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u42 Z2256 42),Z6724,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3428⟩,⟨⟨Z690,(R Z5045 u14 14),Z690,Z690⟩,⟨(R u126 Z1546 126),Z6006,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6883 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4199 u29 29) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),(R Z5391 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1827,Z6304,Z1827,Z1827⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7467,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4745 u14 14),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1124,(R (R (R Z5551 u29 29) u45 45) u93 93),Z1124,Z1124⟩,⟨(R u104 Z2081 104),Z6572,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u126 Z3206 126)⟩,⟨⟨Z548,(R Z4937 u14 14),Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5804,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6775,Z2334,Z2334⟩,Z3495⟩,⟨⟨(R u7 Z723 7),Z5218,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6054,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R (R Z7025 u52 52) u116 116),Z2652,Z2652⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R (R (R Z5227 u29 29) u45 45) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u92 Z1637 92),Z6074,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2659,Z7050,Z2659,Z2659⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4259 u29 29) u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z910,Z5405,Z910,Z910⟩,⟨(R u104 Z1845 104),Z6324,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2926 u116 116),Z7483,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4770 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R (R Z5556 u29 29) u93 93),Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z6592,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z557,(R Z4947 u14 14),Z557,Z557⟩,⟨(R u92 Z1316 92),Z5814,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z788,Z5283,Z788,Z788⟩,⟨(R u65 Z1695 65),Z6134,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,(R (R Z7156 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4395 u29 29) u48 48) u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z969,Z5437,Z969,Z969⟩,⟨(R u102 Z1902 102),Z6374,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2958 121),(R (R Z7630 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,(R (R Z4817 u29 29) u93 93),Z440,Z440⟩,⟨(R u71 Z1169 71),(R (R Z5577 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R (R Z6646 u52 52) u116 116),Z2198,Z2198⟩,Z3324⟩,⟨⟨(R u92 Z586 92),(R (R (R (R Z4971 u14 14) u29 29) u45 45) u93 93),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1372 92),Z5858,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2487,(R (R Z6816 u52 52) u116 116),Z2487,Z2487⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3907,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z5325,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z6192,Z1754,Z1754⟩,⟨Z2825,Z7261,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4590 u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1053,(R Z5490 u48 48),Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R (R Z6442 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7780 u52 52) u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z493,(R Z4842 u48 48),Z493,Z493⟩,⟨(R Z1205 u20 20),(R Z5627 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2238,Z6708,Z2238,Z2238⟩,Z3382⟩,⟨⟨Z638,(R Z5024 u14 14),Z638,Z638⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5976,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2542 121),(R (R Z6861 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z5349,Z882,Z882⟩,⟨Z1802,Z6260,Z1802,Z1802⟩,⟨Z2864,(R (R Z7393 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z335 7),Z4681,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R (R Z5517 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6504,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u92 Z3116 92),Z7829,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z529,Z4894,Z529,Z529⟩,⟨(R u57 Z1239 57),(R Z5691 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2274,Z6739,Z2274,Z2274⟩,Z3443⟩,⟨⟨(R Z703 u110 110),(R Z5054 u14 14),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1571 63),Z6020,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2611,Z6942,Z2611,Z2611⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R (R Z5231 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1646,(R (R Z6094 u52 52) u116 116),Z1646,Z1646⟩,⟨(R Z2663 u116 116),Z7079,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4317,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z932,(R (R Z5419 u29 29) u93 93),Z932,Z932⟩,⟨(R u104 Z1855 104),Z6340,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2946 57),Z7535,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4777 u48 48),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5562 u29 29) u45 45) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6602,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4952 u14 14) u29 29) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 Z1328 92),(R (R Z5821 u45 45) u48 48),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2428,Z6794,Z2428,Z2428⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z795,(R Z5296 u48 48),Z795,Z795⟩,⟨(R u65 Z1704 65),Z6144,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2770,(R (R Z7170 u52 52) u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4407 u29 29) u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5447 u48 48),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1914,Z6392,Z1914,Z1914⟩,⟨(R u121 Z2962 121),Z7663,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4821 u29 29) u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1175 71),(R (R Z5582 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,Z6664,Z2213,Z2213⟩,Z3335⟩,⟨⟨Z590,(R (R (R Z4976 u14 14) u29 29) u93 93),Z590,Z590⟩,⟨(R u92 Z1377 92),Z5866,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u104 Z2498 104),Z6825,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5333 u29 29) u48 48) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,Z6212,Z1767,Z1767⟩,⟨Z2831,(R (R Z7270 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z322 71),Z4602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,Z5496,Z1072,Z1072⟩,⟨(R u7 Z1997 7),Z6452,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R (R Z7796 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z509,Z4870,Z509,Z509⟩,⟨(R u84 Z1209 84),(R Z5634 u48 48),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,Z6714,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R Z651 u93 93),(R (R Z5032 u14 14) u45 45),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5986,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u121 Z2550 121),(R (R Z6867 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4086 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),(R Z5356 u48 48),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1814,Z6280,Z1814,Z1814⟩,⟨(R Z2875 u127 127),Z7420,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4711,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R (R (R Z5524 u29 29) u45 45) u93 93),Z1108,Z1108⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6518,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u126 Z3195 126),(R (R Z7849 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z540,Z4901,Z540,Z540⟩,⟨(R u57 Z1251 57),(R Z5792 u45 45),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2287,Z6750,Z2287,Z2287⟩,Z3469⟩,⟨⟨(R u7 Z710 7),Z5206,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6032,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2629,Z6959,Z2629,Z2629⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R Z5240 u48 48),Z758,Z758⟩,⟨Z1659,Z6110,Z1659,Z1659⟩,⟨Z2732,(R (R Z7105 u52 52) u116 116),Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4371 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z5425 u29 29) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1868 u116 116),Z6352,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2950 121),Z7601,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4799 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5567 u29 29) u48 48) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6620,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u126 Z3306 126)⟩,⟨⟨Z577,(R (R Z4959 u14 14) u48 48),Z577,Z577⟩,⟨Z1358,(R Z5829 u45 45),Z1358,Z1358⟩,⟨Z2438,(R (R Z6804 u52 52) u116 116),Z2438,Z2438⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z799,Z5307,Z799,Z799⟩,⟨(R u42 Z1720 42),(R (R Z6162 u52 52) u116 116),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7193,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4413 u29 29) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5475,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6404,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7703 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z478,Z4826,Z478,Z478⟩,⟨Z1186,Z5593,Z1186,Z1186⟩,⟨Z2220,Z6690,Z2220,Z2220⟩,Z3351⟩,⟨⟨Z599,(R (R Z4984 u14 14) u48 48),Z599,Z599⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5958,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u57 Z2509 57),Z6833,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3995 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R (R Z5337 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R (R Z6226 u52 52) u116 116),Z1773,Z1773⟩,⟨(R u63 Z2839 63),(R (R Z7276 u52 52) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4633 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,Z5503,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6472,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3059 121),Z7812,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z516,Z4874,Z516,Z516⟩,⟨(R u84 Z1220 84),Z5643,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2250,Z6719,Z2250,Z2250⟩,Z3424⟩,⟨⟨Z683,(R (R Z5039 u14 14) u48 48),Z683,Z683⟩,⟨(R u126 Z1542 126),Z5998,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6879 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨Z141,(R Z4105 u14 14),Z141,Z141⟩,⟨(R u84 Z901 84),Z5387,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,Z6292,Z1818,Z1818⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7459 u52 52) u116 116),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4737 u14 14) u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1119,(R (R Z5528 u29 29) u93 93),Z1119,Z1119⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6528 u52 52) u116 116),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u126 Z3201 126)⟩,⟨⟨Z545,(R Z4928 u14 14),Z545,Z545⟩,⟨(R u121 Z1277 121),(R Z5800 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2292 u106 106),Z6761,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3488⟩,⟨⟨(R u7 Z719 7),Z5213,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6046,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2635 u52 52),Z7012,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z5277 u45 45),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u1 Z1672 1),Z6122,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7141,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4391 u29 29) u45 45) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z947 84),(R (R Z5429 u29 29) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1895 u38 38) u45 45),Z6360,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2954 121),Z7614,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4809,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R (R Z5572 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6638,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3319⟩,⟨⟨Z581,(R Z4963 u14 14),Z581,Z581⟩,⟨(R Z1364 u28 28),(R Z5847 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2451 u127 127),Z6811,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z5318,Z808,Z808⟩,⟨Z1741,Z6176,Z1741,Z1741⟩,⟨(R u126 Z2813 126),Z7211,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4436,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1044 u29 29),(R (R Z5481 u45 45) u48 48),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6424,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u57 Z3020 57),(R (R Z7716 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z489 u106 106),Z4833,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1198,Z5621,Z1198,Z1198⟩,⟨Z2230,Z6698,Z2230,Z2230⟩,Z3372⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4998 u14 14),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5968,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u57 Z2525 57),Z6853,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R Z5344 u45 45),Z859,Z859⟩,⟨Z1791,Z6240,Z1791,Z1791⟩,⟨Z2852,(R (R Z7290 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z331 71),(R Z4639 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R (R (R Z5513 u29 29) u45 45) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R (R Z6486 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7819,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4889,Z522,Z522⟩,⟨(R u84 Z1226 84),Z5674,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u42 Z2257 42),Z6725,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3430⟩,⟨⟨Z695,(R Z5047 u14 14),Z695,Z695⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨Z2596,(R (R Z6899 u52 52) u116 116),Z2596,Z2596⟩,Z3712⟩⟩,⟨⟨⟨Z163,(R (R Z4200 u29 29) u93 93),Z163,Z163⟩,⟨(R u84 Z905 84),(R Z5394 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,Z6308,Z1833,Z1833⟩,⟨(R u104 Z2912 104),Z7470,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4746 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1125,(R (R (R Z5552 u29 29) u48 48) u93 93),Z1125,Z1125⟩,⟨Z2083,Z6576,Z2083,Z2083⟩,(R u126 Z3208 126)⟩,⟨⟨Z550,(R (R (R Z4938 u14 14) u29 29) u93 93),Z550,Z550⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5807,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),(R (R Z6777 u52 52) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3498⟩,⟨⟨(R u7 Z725 7),Z5220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6056,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R (R Z7032 u52 52) u116 116),Z2655,Z2655⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29704 ok29704)
