import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38028 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7969876220142187741192) (lf 90117)) (node (lf 6375596055) (lf 8855392002071987912728) (lf 6375596055) (lf 6375596055)) (node (lf 12953567416) (lf 8412724203990356328502) (lf 12953567416) (lf 12953567416)) (node (lf 15101296856) (lf 1130496974085505032) (lf 15101296856) (lf 15101296856))) (node (node (lf 221195) (lf 3416479) (lf 999900282278887444) (lf 221195)) (node (lf 10847144912192639614982) (lf 1053928081825677340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50032947060803) (lf 1035953265466703930) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 1130534358420930582) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 105557411708939) (lf 972868784883023904) (lf 10403094675)) (node (lf 12819226795) (lf 8486322028001467220020) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1116998269160849472) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346057) (lf 8412417942723020161048) (lf 7969876242132420296752) (lf 48929945346057)) (node (lf 105015642742935) (lf 9150593965840568942644) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930329) (lf 1053967664244621398) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260681) (lf 7231790284410349322248) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3391829) (lf 8781316788803793485836) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 9150593950447406153752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 918839882200645690) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 1130525561388253192) (lf 15772442787) (lf 15772442787))) (node (node (lf 10537246853) (lf 83566776221703) (lf 891795194289324054) (lf 10537246853)) (node (lf 1515687) (lf 918820091662532636) (lf 1515687) (lf 1515687)) (node (lf 8634058124478159274122) (lf 918839882871832640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941733) (lf 138000118136864) (lf 1941733) (lf 1941733))) (node (node (lf 46732801155093) (lf 1026926277485690944) (lf 891820483057057824) (lf 46732801155093)) (node (lf 12953460911) (lf 7527136372163099492404) (lf 12953460911) (lf 12953460911)) (node (lf 121510330785989) (lf 8855464088253328293964) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 134703463465030) (lf 8523800663) (lf 8523800663))) (node (node (lf 119307280490633) (lf 8855247886883911794712) (lf 999907981276201030) (lf 119307280490633)) (node (lf 16711622837) (lf 918834384642457654) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 8634103167064992415834) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 828747002958528520) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 7969849200743446724620) (lf 2483134469)) (node (lf 11476983971) (lf 7084360458003596869660) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1053954470104891450) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365607) (lf 1130514566540247052) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302663) (lf 1008892084880637959) (lf 909828289865531414) (lf 1302663)) (node (lf 10994736874783047434250) (lf 1035913683047989276) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472097415308) (lf 954868682575216704) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110621361578709332299202606) (lf 1130507971080994852) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516339626117) (lf 119855827861590) (lf 7305793448880598712356) (lf 99516339626117)) (node (lf 3691405347) (lf 8486421107193269551156) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 1035944469373567060) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521802424) (lf 1130525565414785092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590957989897410068490) (lf 83568655548440) (lf 8191327254005001420868) (lf 85232590957989897410068490)) (node (lf 434205) (lf 8412580088802280210486) (lf 434205) (lf 434205)) (node (lf 1826911) (lf 8855491120846208843872) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 7305649318299359805448) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3457393) (lf 891794094777696276) (lf 1105927)) (node (lf 125906229436579) (lf 819740899860201500) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 131948912230458) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 1130525562193559572) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 270353) (lf 1053941278180196404) (lf 7305703371390492999706) (lf 270353)) (node (lf 1433647) (lf 8634112140179386712092) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8634085138372831739968) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 1103489671985922086) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517438318590189256710) (lf 1117015861950873696) (lf 7969876236634862157862) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 1035926877187522612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901719) (lf 9150621005030519259220) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 5682227753418909384712) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 8633941001194523066392) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 8265096208204882935862) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708908190) (lf 9150666053121420951658) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211569) (lf 7305703361494888349704) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 7969885227341442498568) (lf 286731)) (node (lf 14966579355) (lf 1008889885857857560) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1008906380545622070) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 138001058430984) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 3441023) (lf 7969849205141493235732) (lf 1269899)) (node (lf 12282355879) (lf 7527136358968959959068) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 125352782102586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234498218) (lf 1130496975293464602) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 12013723795) (lf 123154631229498) (lf 855780690384781344) (lf 12013723795)) (node (lf 16040583343) (lf 864790088797077556) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1130507971886301232) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 9150287705672744402968) (lf 891817192172601406) (lf 48930482233353)) (node (lf 9076653869361651925142) (lf 9150611980239078457396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006204568) (lf 126452293746774) (lf 136354006204568) (lf 136354006204568)) (node (lf 3244301) (lf 8191020976244990836744) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3408215) (lf 7305604284502109274124) (lf 1335435)) (node (lf 1335331) (lf 8855464059666025971736) (lf 1335331) (lf 1335331)) (node (lf 5704818755) (lf 1008911876090232890) (lf 5704818755) (lf 5704818755)) (node (lf 195719848542276) (lf 1130488178260787212) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 253969) (lf 1008889888475185176) (lf 7969732112650693017622) (lf 253969)) (node (lf 1450149) (lf 8633995046589074866204) (lf 1450149) (lf 1450149)) (node (lf 5167947789) (lf 8486421113790339317824) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574827) (lf 138001460477984) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 83418980840616371454885892) (lf 1080969472745799744) (lf 972886377069330464) (lf 83418980840616371454885892)) (node (lf 1450129) (lf 8265006135112823734324) (lf 1450129) (lf 1450129)) (node (lf 119311307415701) (lf 8855473095452583051340) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 138003206307928) (lf 16712130791) (lf 16712130791))) (node (node (lf 972861642219094152) (lf 7084369463003828371480) (lf 1071978769453793374) (lf 972861642219094152)) (node (lf 9150449853405433594008) (lf 1008906378532044854) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9224371956382669815962) (lf 1035947769519194202) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 747672307484590088) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 6493929535256949604372) (lf 4630814725)) (node (lf 1351717) (lf 8043591149838238384156) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 116554004594746) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65427854647335) (lf 1130485979774369812) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695903) (lf 1080949681536499740) (lf 7305766419586253045782) (lf 1695903)) (node (lf 15771984035) (lf 8265123215508996046876) (lf 15771984035) (lf 15771984035)) (node (lf 778319) (lf 1035933474257289280) (lf 778319) (lf 778319)) (node (lf 131407411994831) (lf 1130512369127571492) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6641530511650192507012) (lf 125353654517846) (lf 828755801064947750) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 918833288486420532) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 116556688965716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056413) (lf 1103500669249847366) (lf 2056413) (lf 2056413))) (node (node (lf 8043492070650799079562) (lf 1035911484024504344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956091) (lf 9150449851752004452406) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 8634112179761805312100) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309861) (lf 7010510420318724866056) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3424627) (lf 7969732111551181389844) (lf 581639)) (node (lf 12148056197) (lf 8486322014807327686684) (lf 12148056197) (lf 12148056197)) (node (lf 581701) (lf 1026940568519524410) (lf 581701) (lf 581701)) (node (lf 16712081639) (lf 1103472078725873686) (lf 16712081639) (lf 16712081639))) (node (node (lf 11879456905) (lf 100064886734902) (lf 999900282681540634) (lf 11879456905)) (node (lf 7449485359) (lf 8855491083462813499420) (lf 7449485359) (lf 7449485359)) (node (lf 925775) (lf 8486529200181396406336) (lf 925775) (lf 925775)) (node (lf 811091) (lf 1130514568285077542) (lf 811091) (lf 811091))) (node (node (lf 100615985504407) (lf 1053968763756265483) (lf 972878685991010346) (lf 100615985504407)) (node (lf 30239992635415) (lf 98964502921268) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 1080980467258097748) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 828739306377019400) (lf 3293443) (lf 3293443))) (node (node (lf 120956816408716) (lf 7822338305145354944536) (lf 120956816408716) (lf 120956816408716)) (node (lf 105565935550622) (lf 8855392018564662329398) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610177917086) (lf 1130480481410842632) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391797) (lf 891813890416492552) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 6124985642184786214924) (lf 548899)) (node (lf 999903581552459926) (lf 1116976278525362200) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5570650179) (lf 1026920779055136822) (lf 5570650179) (lf 5570650179)) (node (lf 15504023779) (lf 1130511267736879112) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887580933094851559428) (lf 105562176487435) (lf 7969885233938512265236) (lf 9887580933094851559428)) (node (lf 11879637157) (lf 8265006121918684200988) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 126452293746746) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177963) (lf 1130511268944838682) (lf 16175177963) (lf 16175177963))) (node (node (lf 7748434236364146507923) (lf 136347495383051) (lf 107764488110112) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 981883680853540916) (lf 62126769446929) (lf 62126769446929)) (node (lf 981901281160872082) (lf 1053954470104973388) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007269) (lf 1130514568956166192) (lf 2007269) (lf 2007269))) (node (node (lf 10330573015638421438472) (lf 7084360455804573614104) (lf 1071961177267748926) (lf 10330573015638421438472)) (node (lf 106115288719541) (lf 9150620987438333214772) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 131949851967574) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3440987) (lf 7969732107153134878732) (lf 1597603)) (node (lf 6644080675) (lf 9150620972045170425880) (lf 6644080675) (lf 6644080675)) (node (lf 6778626117) (lf 1080969471201902650) (lf 6778626117) (lf 6778626117)) (node (lf 195719848296484) (lf 1103473177566429196) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187979) (lf 1080947482513244184) (lf 8781397859094644441110) (lf 1187979)) (node (lf 12416589961) (lf 8265096193911231774748) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 918839885556187200) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 138003608223776) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626131) (lf 105561572507659) (lf 7010555471708161441828) (lf 99516339626131)) (node (lf 16174686353) (lf 8855301945472603127860) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 9150639015030982262860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 1103490773108179006) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 8412535036313332006936) (lf 7969885257028256448574) (lf 1269787)) (node (lf 34638576050203) (lf 1080963973643714614) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 9150666044325327929434) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 891787497707929608) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 7969669061156398088212) (lf 13221568645)) (node (lf 1315106070263537698) (lf 8633886960198017777692) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1630279) (lf 1080980466318344250) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 1130494775867523092) (lf 16040911075) (lf 16040911075))) (node (node (lf 1140957193) (lf 98961818288135) (lf 7969885235038023893014) (lf 1140957193)) (node (lf 11476967565) (lf 8412724189696705167388) (lf 11476967565) (lf 11476967565)) (node (lf 7449731147) (lf 105561572687936) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 1130525563267301412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230220957683957892) (lf 1008926172358901850) (lf 891813892429758502) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 8412724220483030745172) (lf 1777753) (lf 1777753)) (node (lf 137455329968348) (lf 1130534361910591562) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1286173) (lf 83571339903000) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 8043699250522946633782) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 1053967665586847844) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 7969741112153366380552) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3408249) (lf 8781397857995132813332) (lf 1630343)) (node (lf 15369412773) (lf 864776894657544220) (lf 15369412773) (lf 15369412773)) (node (lf 581641) (lf 1117012562409111610) (lf 581641) (lf 581641)) (node (lf 1974501) (lf 1130500273559961622) (lf 1974501) (lf 1974501))) (node (node (lf 1812111379) (lf 100064886964278) (lf 7969876230037792391194) (lf 1812111379)) (node (lf 4228243495) (lf 1116978477951549468) (lf 4228243495) (lf 4228243495)) (node (lf 6510190609) (lf 8634112159970596012096) (lf 6510190609) (lf 6510190609)) (node (lf 2023669) (lf 1130534359494672422) (lf 2023669) (lf 2023669))) (node (node (lf 819742003801809030) (lf 131950456062064) (lf 891813893100847152) (lf 819742003801809030)) (node (lf 11437512784544503578646) (lf 8634058110177997701172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865689) (lf 1117012562409111638) (lf 66526426865689) (lf 66526426865689)) (node (lf 3449251) (lf 8190984947447971807240) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 8633995044390051610648) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1026920777310191670) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 1130485978969063432) (lf 6510338081) (lf 6510338081)) (node (lf 3391803) (lf 1071957875511640072) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 7231790286609372577804) (lf 1204357)) (node (lf 53330676293661) (lf 8412724187497681911832) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 1053942376819408950) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 1130514566271811592) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887797112474035109892) (lf 131950455947275) (lf 828747003898052630) (lf 9887797112474035109892)) (node (lf 12416589991) (lf 8855301932278463594524) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 1117024657037197370) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177957) (lf 1130525562596212762) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004497941) (lf 981890277923356679) (lf 130854232637472) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 1053941275965210676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531270608053633044) (lf 8412724216084984234060) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 134702926594110) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 8043591147639215128600) (lf 999906881764573252) (lf 101715094462601)) (node (lf 12416639129) (lf 1053941277307781172) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 8634085152666482901082) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 7305586267904576503816) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 891813890684928012) (lf 1409359877)) (node (lf 11208532131) (lf 1080947481909264408) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 112155958018106) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 138001058463756) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695889) (lf 85765799510023) (lf 7969786155846221561878) (lf 1695889)) (node (lf 828759099600830600) (lf 9150539909450900865052) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990904631520952460) (lf 8486457142587358347328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324303) (lf 1130496975964553252) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525703317) (lf 1008918475777507404) (lf 999900283352629284) (lf 117108525703317)) (node (lf 1466419) (lf 918833285802065972) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1117004866230616140) (lf 52232775721031) (lf 52232775721031)) (node (lf 25233924184) (lf 1130534361105285182) (lf 25233924184) (lf 25233924184))) (node (node (lf 50031738707987) (lf 819738703521300504) (lf 8191327250706466537534) (lf 50031738707987)) (node (lf 483381) (lf 7822284278442500816950) (lf 483381) (lf 483381)) (node (lf 14832804045) (lf 1026943868799320160) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 6125057697579801018376) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 792714901499150356) (lf 11074183301)) (node (lf 12148056227) (lf 819740897981153308) (lf 12148056227) (lf 12148056227)) (node (lf 6912860231) (lf 123151745466426) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 1103490770289606676) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214731785) (lf 1008905281906409524) (lf 855768595756744730) (lf 2214731785)) (node (lf 129754184630436) (lf 9150593952646429409308) (lf 129754184630436) (lf 129754184630436)) (node (lf 13893198023) (lf 8855419045659984740416) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 1130500274633703462) (lf 1974385) (lf 1974385))) (node (node (lf 47830433718291) (lf 1026943869403299936) (lf 1071957877524906022) (lf 47830433718291)) (node (lf 101716973740181) (lf 954862085505450036) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 8855464092651374805076) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563509310) (lf 1130534362850115672) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15944730714125) (lf 8043645190834743672856) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672799) (lf 8855355989767643299894) (lf 69823216672799) (lf 69823216672799)) (node (lf 105785658228184424395685918) (lf 1053968765098475622) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195179) (lf 8781415865796572561416) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1677860873) (lf 3506553) (lf 855785094202769428) (lf 1677860873)) (node (lf 30239724199971) (lf 981870486714007580) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973254153) (lf 1053965465221333050) (lf 5973254153) (lf 5973254153)) (node (lf 1925227) (lf 1130511268676403222) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 100064618856502) (lf 891802890870751264) (lf 5570224147)) (node (lf 11879702695) (lf 7822239241346715402292) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473472877428752) (lf 9150639008433912496192) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2056439) (lf 1130511270018580522) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 7084252369413516525592) (lf 7231979457584931782704) (lf 13745439023113)) (node (lf 105015777091735) (lf 8412724202890844700724) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901657) (lf 1080987063388209238) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 6051198663690790535176) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 8265096191712208519192) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 1116992771199778870) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709958095064) (lf 1103472077786349576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277119) (lf 8191210127429340741640) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8191237149027105013768) (lf 155653)) (node (lf 6375858207) (lf 9150539907251877609496) (lf 6375858207) (lf 6375858207)) (node (lf 12953567408) (lf 8634085132875273601078) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 1103478674856214536) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3359103) (lf 1071957876316946452) (lf 352267)) (node (lf 10847144912193109417990) (lf 1080949679992553500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 1053967664244621370) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 137999044313114) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013707411) (lf 112159514787898) (lf 1071947978161569824) (lf 12013707411)) (node (lf 16040452267) (lf 8633895980591412068404) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 954875276960628812) (lf 5839151171) (lf 5839151171)) (node (lf 2056403) (lf 1130534359763107882) (lf 2056403) (lf 2056403))) (node (node (lf 18143619751945) (lf 8486204919017992585240) (lf 7969885249331675054128) (lf 18143619751945)) (node (lf 135801968320663) (lf 1008905281033994292) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007636) (lf 1080989262411497558) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293449) (lf 7305577260705321746440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3473749) (lf 828744804203675660) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 1008889887871205400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 954868679756480570) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 1103512759717183496) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 13758472325) (lf 83572212318232) (lf 972859988789952534) (lf 13758472325)) (node (lf 1368201) (lf 8043699236229295472668) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 8043699256020504772672) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 138000520839200) (lf 1941709) (lf 1941709))) (node (node (lf 46732801187861) (lf 1053947873035026439) (lf 972885277557686304) (lf 46732801187861)) (node (lf 16174686383) (lf 7822284277342989189172) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 9150611993433217990732) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 138001998348358) (lf 8523800631) (lf 8523800631))) (node (node (lf 119309428007061) (lf 9150395792063801491480) (lf 1071965575314260038) (lf 119309428007061)) (node (lf 12953526425) (lf 954863182198292534) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 1026940570264436826) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 7231817306008113594376) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 7969876222341210996748) (lf 4630618117)) (node (lf 12013887651) (lf 7527082315773431414812) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 1080976068271767610) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 1103500665357533196) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433735) (lf 1008892087498440732) (lf 972878684648833046) (lf 1433735)) (node (lf 10994736881380318601226) (lf 1053928081825906716) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1695823) (lf 981890277923536960) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 1103489671851704356) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670533) (lf 123154362794070) (lf 7969876235535350530084) (lf 117108525670533)) (node (lf 3691405331) (lf 8633995059783214399540) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 1053958868151484500) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056427) (lf 1130534361507938372) (lf 2056427) (lf 2056427))) (node (node (lf 120407194837147) (lf 981868287690752024) (lf 8781623064364780814404) (lf 120407194837147)) (node (lf 1423172670513905692) (lf 8486367065097252634678) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 53332690034775) (lf 9150666047623862812768) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 7969732104954111623176) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3482023) (lf 972858889278324756) (lf 73735)) (node (lf 1482917) (lf 8043600157037493141532) (lf 1482917) (lf 1482917)) (node (lf 126457193447558) (lf 136347495612474) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175128805) (lf 1130534358286712852) (lf 16175128805) (lf 16175128805))) (node (node (lf 401425) (lf 1080962875676033076) (lf 855785094605422618) (lf 401425)) (node (lf 3288719403) (lf 8855473069064303984668) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 8855446067257749012544) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990128) (lf 1130511269750145062) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84023517546408279848181766) (lf 1080989263955099748) (lf 7969885243834116915238) (lf 84023517546408279848181766)) (node (lf 1098977826827436180) (lf 1053941275965440052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401625) (lf 1035944470984310868) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 630578716770140168) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 8855301930079440338968) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372703) (lf 8412670160794827784246) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373598) (lf 1117021358905032810) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244337) (lf 7969786148149640167432) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 8191246156226359771144) (lf 548875)) (node (lf 12819095703) (lf 1026904284635775000) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 8486529194683838267446) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1103486371437723656) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 3473791) (lf 7305793440084505690132) (lf 1400971)) (node (lf 15503581351) (lf 7822284264148849655836) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 1053968763756265530) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 1130500273828397082) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 125351036928011) (lf 891809487940616224) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 918833285130829876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 981896874993303628) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1103489672657010736) (lf 1728691) (lf 1728691))) (node (node (lf 10330573015638421454868) (lf 702645113209454616) (lf 909831590682116158) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 1026919679543509044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007576) (lf 1080992560946430038) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260685) (lf 8781316786604770230280) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3424599) (lf 101164465258508) (lf 1597579)) (node (lf 2617548835) (lf 9150611964845915668504) (lf 2617548835) (lf 2617548835)) (node (lf 6778560579) (lf 1026926274868150330) (lf 6778560579) (lf 6778560579)) (node (lf 195719848542244) (lf 137998104789004) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385035) (lf 1026904286984699928) (lf 828753600967917590) (lf 385035)) (node (lf 12416491657) (lf 8855355975473992138780) (lf 12416491657) (lf 12416491657)) (node (lf 1495237412451287052) (lf 8633995066380284166208) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929871) (lf 134703462531104) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 86321931657363) (lf 1080969471201902603) (lf 999907975236206624) (lf 86321931657363)) (node (lf 1974449) (lf 8412580087702768582708) (lf 1974449) (lf 1974449)) (node (lf 121510330671253) (lf 9150621000632472748108) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 138003608961118) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684850667668) (lf 7822239225953552613400) (lf 7305793463174249873470) (lf 972878684850667668)) (node (lf 4228341803) (lf 1026920777309962294) (lf 4228341803) (lf 4228341803)) (node (lf 15101305051) (lf 8855491117547673960538) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 792708304429383688) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 828744804740546580) (lf 9463472261)) (node (lf 55528894275619) (lf 8264952078723155656732) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 1008922871206674490) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219142) (lf 1130488178797658132) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695919) (lf 85770967695388) (lf 7969849206241004863510) (lf 1695919)) (node (lf 1053937981793255562) (lf 8486484144393913319452) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 909391) (lf 1053947873035206720) (lf 909391) (lf 909391)) (node (lf 131407411994799) (lf 1130514568150859812) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822122132367603810436) (lf 131950455947350) (lf 828759099599880230) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 954862082821095476) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 8265123246295321624660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 1130525565549002822) (lf 2007277) (lf 2007277))) (node (node (lf 981871590655615114) (lf 1053925882802421784) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356211759) (lf 864791192469504054) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 8855473108646722584676) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 7231871349203642138632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3506547) (lf 828753600833699860) (lf 1122439)) (node (lf 15369412773) (lf 8633895967397272535068) (lf 15369412773) (lf 15369412773)) (node (lf 5973270597) (lf 1035947767908483130) (lf 5973270597) (lf 5973270597)) (node (lf 1974503) (lf 1130493676490096662) (lf 1974503) (lf 1974503))) (node (node (lf 96766755176584) (lf 864791188308672523) (lf 7231979445490303877146) (lf 96766755176584)) (node (lf 3154468903) (lf 1053928083168247836) (lf 3154468903) (lf 3154468903)) (node (lf 794701) (lf 8634103152771341254720) (lf 794701) (lf 794701)) (node (lf 811059) (lf 1130522264866586662) (lf 811059) (lf 811059))) (node (node (lf 6715326495144419672198) (lf 126452897923174) (lf 7231979454286396899370) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 8265123228703135580212) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 1026940568519524438) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 7231754255613330292744) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 918817892639277080) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105565935485086) (lf 9150539923744552026166) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 1103463281693196296) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 909828288926007304) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 6493920523659648335884) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 83571340132376) (lf 53328528793625) (lf 53328528793625)) (node (lf 13356277955) (lf 8634112154473037873206) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 1103490769484300296) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000833945388945089052676) (lf 9060401163) (lf 8191246162823429537812) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 8412580074508629049372) (lf 12416508069) (lf 12416508069)) (node (lf 129206375243971) (lf 1080992560946430010) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726117) (lf 1130512368456482842) (lf 15906726117) (lf 15906726117))) (node (node (lf 1220629) (lf 9329164346) (lf 108863999754272) (lf 1220629)) (node (lf 1369129474381430800) (lf 1008905279020417076) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 8265123241897275113548) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 1103500667773452336) (lf 2007253) (lf 2007253))) (node (node (lf 84122774184073) (lf 7527082313574408159256) (lf 891820490707484740) (lf 84122774184073)) (node (lf 12416639157) (lf 1035926878798266420) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 136347898544214) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 6493929528659879837704) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 828753600296828940) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1035911485635477528) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 1116998268757737530) (lf 6778691653) (lf 6778691653)) (node (lf 15369789637) (lf 1130494775330652172) (lf 15369789637) (lf 15369789637))) (node (node (lf 1187975) (lf 1116976279532273688) (lf 8781415873493153955862) (lf 1187975)) (node (lf 1515697) (lf 8412670146501176623132) (lf 1515697) (lf 1515697)) (node (lf 121509793800333) (lf 954868679890862144) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324327) (lf 138004682096672) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525670547) (lf 105562445430848) (lf 882806693040783396) (lf 117108525670547)) (node (lf 12953460881) (lf 9150449850652492824628) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 1053954471447314508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 1130512370872401982) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50029725442067) (lf 8486322012608304431128) (lf 8191246185913173721150) (lf 50029725442067)) (node (lf 32439015923739) (lf 1116992771199549494) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 1080983765792981082) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 909801896485847048) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 828747003763834900) (lf 10000375941)) (node (lf 1315106069256880132) (lf 8855247889082935050268) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5839052867) (lf 1117009263874179130) (lf 5839052867) (lf 5839052867)) (node (lf 15504007367) (lf 1130496974890811412) (lf 15504007367) (lf 15504007367))) (node (node (lf 2214731789) (lf 1008905279020367879) (lf 8191246163922941165590) (lf 2214731789)) (node (lf 15906201741) (lf 8486511165991677591580) (lf 15906201741) (lf 15906201741)) (node (lf 6375989319) (lf 8265123235300205346880) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913600174) (lf 1103512761596231716) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7822230220957885309060) (lf 1008926172627337306) (lf 909828290939273254) (lf 7822230220957885309060)) (node (lf 3557187621) (lf 8634031088580233429044) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348821) (lf 9150593983432754987092) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 1103503968992739416) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 7527136356769936703512) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 8412634131997808754742) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418591) (lf 1080989263351119972) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309863) (lf 8191102041038283653128) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3424633) (lf 828759098391920660) (lf 1122313)) (node (lf 15369281669) (lf 918820090991296540) (lf 15369281669) (lf 15369281669)) (node (lf 5973270537) (lf 119855223881786) (lf 5973270537) (lf 5973270537)) (node (lf 2040037) (lf 134702523662358) (lf 2040037) (lf 2040037))) (node (node (lf 3422724115) (lf 981884783653765174) (lf 7453376403172240179226) (lf 3422724115)) (node (lf 7449468967) (lf 819754092120686644) (lf 7449468967) (lf 7449468967)) (node (lf 925793) (lf 8855473088855513284672) (lf 925793) (lf 925793)) (node (lf 2007267) (lf 1130500274902138922) (lf 2007267) (lf 2007267))) (node (node (lf 819742003734659206) (lf 6641530511643681980440) (lf 972878686393663536) (lf 819742003734659206)) (node (lf 11437512780695877238806) (lf 8855419039062914973748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967257) (lf 1026943867054456918) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 5534689829625983565832) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 8855355973274968883224) (lf 2214846487) (lf 2214846487)) (node (lf 4362592305) (lf 1035927976699150390) (lf 4362592305) (lf 4362592305)) (node (lf 6510288929) (lf 1130488177992351752) (lf 6510288929) (lf 6510288929)) (node (lf 3178813) (lf 7231979435594699227144) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 7305577262904345001996) (lf 1335429)) (node (lf 35736342700049) (lf 8486511163792654336024) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624729795) (lf 9150666024534118629430) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1103500665089097736) (lf 15504007363) (lf 15504007363))) (node (node (lf 10537279629) (lf 136348502523915) (lf 7305604289999667413014) (lf 10537279629)) (node (lf 11879637129) (lf 9150449837458353291292) (lf 11879637129) (lf 11879637129)) (node (lf 8634004080183119200394) (lf 131949851967546) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177933) (lf 1130534358689366042) (lf 16175177933) (lf 16175177933))) (node (node (lf 46731190542357) (lf 1008911878707740736) (lf 882809985133166624) (lf 46731190542357)) (node (lf 11216124835161333678096) (lf 1080962874132086836) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531272257522401300) (lf 9150593979034708475980) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147479) (lf 138001461477438) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280507017) (lf 8264952076524132401176) (lf 1071964475802632260) (lf 119307280507017)) (node (lf 16711622839) (lf 9150666023434607001652) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 8855446081551400173658) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 7969669054559328321544) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 909828289194442764) (lf 2483101701)) (node (lf 11476967587) (lf 1116976278928293912) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 981896874993221690) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1130507969470382092) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302667) (lf 85765799510027) (lf 855785094336987158) (lf 1302667)) (node (lf 1400875) (lf 954848891365916700) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 8634031095177303195712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438324271) (lf 1130500274499485732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516071190661) (lf 1080976069815566412) (lf 1071957877390688292) (lf 99516071190661)) (node (lf 3691421747) (lf 8043699249423435006004) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 981901273039814740) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130777) (lf 1103490773510832196) (lf 16712130777) (lf 16712130777))) (node (node (lf 85231410240267290920763402) (lf 864774695634288664) (lf 8781623061066245931070) (lf 85231410240267290920763402)) (node (lf 483357) (lf 864791189785149494) (lf 483357) (lf 483357)) (node (lf 14832803997) (lf 8634112177562782056544) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 6493992579054663139336) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 101165002129428) (lf 13221666949)) (node (lf 15369281699) (lf 7084369465202851627036) (lf 15369281699) (lf 15369281699)) (node (lf 6912925767) (lf 125351037157434) (lf 6912925767) (lf 6912925767)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473609) (lf 1026919677798285319) (lf 891797393312579610) (lf 3288473609)) (node (lf 129754184630412) (lf 1008892086894460956) (lf 129754184630412) (lf 129754184630412)) (node (lf 14966972619) (lf 981890280339488832) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 134702523793446) (lf 7584210993) (lf 7584210993))) (node (node (lf 30238650343447) (lf 1035951068658057312) (lf 7231979452087373643814) (lf 30238650343447)) (node (lf 101716973625493) (lf 981883680853770292) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 9150611997831264501844) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 1130534363252768862) (lf 3162371) (lf 3162371))) (node (node (lf 1946378253) (lf 8265006119719660945432) (lf 1946378253) (lf 1946378253)) (node (lf 96111964126363120197550110) (lf 9150503894947532996662) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 9150666050922397696102) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 828759097586614280) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 882806691967041556) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 1008892084880883740) (lf 56628540203047) (lf 56628540203047)) (node (lf 729097) (lf 1080987063388209210) (lf 729097) (lf 729097)) (node (lf 61030076604459) (lf 1130512368188047382) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3422773267) (lf 100064014286859) (lf 972867685371379744) (lf 3422773267)) (node (lf 12819243183) (lf 819754093999734836) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1053947874377547840) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1130512369530224682) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346069) (lf 7822122132363240767512) (lf 7305766433879904206896) (lf 48929945346069)) (node (lf 105015642841255) (lf 8486511179185817124916) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 1117015860944044118) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178761) (lf 6124985639985762959368) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 8412670144302153367576) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 100064014549046) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095064) (lf 1130493675550572552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309887) (lf 8781505937789120135176) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 8781532959386884407304) (lf 286725)) (node (lf 10671579287) (lf 954846692342661144) (lf 10671579287) (lf 10671579287)) (node (lf 12953518256) (lf 8855446061760190873654) (lf 12953518256) (lf 12953518256)) (node (lf 6913040483) (lf 1130500272620437512) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3383707) (lf 7231979442191768993812) (lf 614411)) (node (lf 88859811120685952352403462) (lf 1116978477548388380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1080989262411497530) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 1130493676758532122) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161191059) (lf 5771837451) (lf 1071950177184858144) (lf 14161191059)) (node (lf 12819226791) (lf 8855256909476329340980) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 8265096220299510841420) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 134702523875376) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233365) (lf 8633778871607937433624) (lf 8191246178216592326704) (lf 48930482233365)) (node (lf 7010591510958326464662) (lf 8634103146174271488052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866671256) (lf 125352782102614) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178765) (lf 7453151213295266594824) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3490133) (lf 828747003226963980) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 8486529178191163850776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 105558888153146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069))) (node (node (lf 13758603405) (lf 918817895927611416) (lf 828752501456273430) (lf 13758603405)) (node (lf 12416589989) (lf 8265060165114212745244) (lf 12416589989) (lf 12416589989)) (node (lf 5167996997) (lf 8265060184905422045248) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 16443179040) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 1053947873035026443) (lf 999906875724562464) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 864790090273521716) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237829) (lf 1026932873683042380) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 138002266783818) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007049) (lf 810731504266543128) (lf 999917876880851032) (lf 119309428007049)) (node (lf 16711688377) (lf 100061329965110) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 8634112174264247173210) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 7305604282303086018568) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 8191246158425383026700) (lf 2483200005)) (node (lf 15235113123) (lf 7822230220953321111580) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 1117004865827602490) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391780391) (lf 1130525561656688652) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1695879) (lf 1008892084880637963) (lf 999900282413105174) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 1080949679992782876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 647243) (lf 1008911876090413120) (lf 647243) (lf 647243)) (node (lf 132507192090831) (lf 1130511269615927332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136348821) (lf 123151745466379) (lf 7969885242734605287460) (lf 117110136348821)) (node (lf 12282405043) (lf 8855355988668131672116) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907479) (lf 1080980466318360660) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056411) (lf 1103492972668338246) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 1008889885857628184) (lf 8191327255104513048646) (lf 120407060603027)) (node (lf 1564735) (lf 8633941017687197483062) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1080987064327864416) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 6494001586253917896712) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3359091) (lf 828752501322055700) (lf 188423)) (node (lf 1351813) (lf 8264961085922410414108) (lf 1351813) (lf 1351813)) (node (lf 126457663250566) (lf 8456421434) (lf 126457663250566) (lf 126457663250566)) (node (lf 16711999717) (lf 1130488178931875862) (lf 16711999717) (lf 16711999717))) (node (node (lf 9731940489) (lf 1116991671687872523) (lf 891813891624452122) (lf 9731940489)) (node (lf 3288719399) (lf 9150620974244193681436) (lf 3288719399) (lf 3288719399)) (node (lf 1071978770998051014) (lf 9150593972437638709312) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974947) (lf 1103490771497566246) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 1117018060974129252) (lf 8191246172719034187814) (lf 84023517546408279781031942)) (node (lf 1098979476296204436) (lf 1080962874132316212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882073) (lf 8855491114249139077204) (lf 66526426882073) (lf 66526426882073)) (node (lf 3252619) (lf 6124949611188743929864) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 9150449835259330035736) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144030826654) (lf 8486457137089800208438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1117024657439916144) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260721) (lf 855785093397463048) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 8191327221019652587528) (lf 286739)) (node (lf 14966579351) (lf 1053925882802651160) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 8634103147273783115830) (lf 5570617411) (lf 5570617411)) (node (lf 7181459523) (lf 1130507969201946632) (lf 7181459523) (lf 7181459523))) (node (node (lf 1663115) (lf 3506559) (lf 7969876226739257507860) (lf 1663115)) (node (lf 15503646887) (lf 864776896133988380) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385855918090) (lf 1080990361923141690) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224435015574619766954) (lf 138001058578458) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013756563) (lf 128649974464519) (lf 972874282441244704) (lf 12013756563)) (node (lf 1450033) (lf 954862082686664756) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1026932871938097228) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 1103490772168654896) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330573011789929414664) (lf 6715425574329711493144) (lf 972881985465417790) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 8634112153373526245428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554264) (lf 128651317035094) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293453) (lf 675614713043927048) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3490135) (lf 855760899175350284) (lf 1335443)) (node (lf 2885984291) (lf 1026904286380720152) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 1035933474257109050) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 1103472078054785036) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385055) (lf 1026904287253135384) (lf 7305658333195195957270) (lf 385055)) (node (lf 1515685) (lf 918820094346887196) (lf 1515685) (lf 1515685)) (node (lf 121509793849541) (lf 8855355995265201438784) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929839) (lf 138001997414432) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516071190675) (lf 1116998269764829248) (lf 999917870841004064) (lf 99516071190675)) (node (lf 12953460881) (lf 8486367063997741006900) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406084) (lf 1035940072937799756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 138004682702958) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684850667656) (lf 819738700836945944) (lf 7969876249829001691198) (lf 972878684850667656)) (node (lf 4228341787) (lf 1035927976698921014) (lf 4228341787) (lf 4228341787)) (node (lf 14832853205) (lf 9150639022727563657306) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 101164196823048) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 7231799298206673846292) (lf 10000343173)) (node (lf 55528894275589) (lf 8412526031313100505116) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276495052932) (lf 1026937269984591930) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219110) (lf 137998641659924) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7600842271574581133446) (lf 98959939239947) (lf 7305793441184017317910) (lf 7600842271574581133446)) (node (lf 11879669925) (lf 8855419025868775440412) (lf 11879669925) (lf 11879669925)) (node (lf 5302214727) (lf 1080969471202082880) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796814) (lf 1103500666968145956) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7822230220957885309074) (lf 136348502523990) (lf 855785095410728998) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 8265096207105371308084) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 8486484175180238897236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007261) (lf 1130534361642156102) (lf 2007261) (lf 2007261))) (node (node (lf 981870491076804746) (lf 1080947480969297944) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956087) (lf 7822338321638029361206) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1035953267077333092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 7305658325498614562824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3252619) (lf 7305658332095684329492) (lf 1237127)) (node (lf 15369281669) (lf 8855256896282189807644) (lf 15369281669) (lf 15369281669)) (node (lf 4765294601) (lf 1053962166686400570) (lf 4765294601) (lf 4765294601)) (node (lf 2040039) (lf 1130494776001740822) (lf 2040039) (lf 2040039))) (node (node (lf 1204243) (lf 864791193341919286) (lf 7969849208440028119066) (lf 1204243)) (node (lf 4228243499) (lf 9150666010240467468316) (lf 4228243499) (lf 4228243499)) (node (lf 925773) (lf 8855464081656258527296) (lf 925773) (lf 925773)) (node (lf 679987) (lf 1130525563401519142) (lf 679987) (lf 679987))) (node (node (lf 711652314142883974) (lf 1080992562489983082) (lf 7969876238833885413418) (lf 711652314142883974)) (node (lf 65424633159703) (lf 8412697181293080428596) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 1035947767908483158) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 7305541231908302716936) (lf 3326211) (lf 3326211))) (node (node (lf 120956816359564) (lf 8265060162915189489688) (lf 120956816359564) (lf 120956816359564)) (node (lf 864796144030826654) (lf 954863185017077814) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338137) (lf 1130484879457419272) (lf 6510338137) (lf 6510338137)) (node (lf 3424567) (lf 972878683709308936) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 828743704692031500) (lf 1106053)) (node (lf 35736342732825) (lf 8265123213309972791320) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 1035927978309894198) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1130512367248523272) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887797105876965343236) (lf 123154362793995) (lf 8781541973183208931348) (lf 9887797105876965343236)) (node (lf 11208532105) (lf 8486367050803601473564) (lf 11208532105) (lf 11208532105)) (node (lf 129207314784459) (lf 1117021358502264890) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 1130514567479771162) (lf 15906726093) (lf 15906726093))) (node (node (lf 29138736029715) (lf 918839882200645639) (lf 118759604551712) (lf 29138736029715)) (node (lf 1369155863667154990) (lf 1026919677798334516) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1531272257522516036) (lf 8486484170782192386124) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007221) (lf 1130525564072607792) (lf 2007221) (lf 2007221))) (node (node (lf 101715094462613) (lf 7822230218754297856024) (lf 909834889216999492) (lf 101715094462613)) (node (lf 12953526455) (lf 8855491096656953032756) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 8412724223781565628506) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 828744803935240200) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3318163) (lf 828759097855049740) (lf 1089541)) (node (lf 3422871587) (lf 9150638986443679940632) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 105561572507706) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1130500272888872972) (lf 15906676933) (lf 15906676933))) (node (node (lf 1302673) (lf 83571944439832) (lf 828759098526138390) (lf 1302673)) (node (lf 1450121) (lf 8486457122796149047324) (lf 1450121) (lf 1450121)) (node (lf 130305886822541) (lf 8265096213702441074752) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833871) (lf 1103473179177041956) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117110136283283) (lf 112159246434380) (lf 891813892295540772) (lf 117110136283283)) (node (lf 16174817457) (lf 864790092957876276) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834291348) (lf 9150666036628746534988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924214) (lf 1130514569895690302) (lf 25233924214) (lf 25233924214))) (node (node (lf 50031738724379) (lf 8633895965198249279512) (lf 8781541996272953114686) (lf 50031738724379)) (node (lf 11584834533905444192282) (lf 100064014319670) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305037) (lf 1117012562812010586) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 972852292208558088) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 7010456383720266088468) (lf 11074117765)) (node (lf 1315106070263537668) (lf 9150395794262824747036) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 6912794691) (lf 116556688949306) (lf 6912794691) (lf 6912794691)) (node (lf 16577847527) (lf 1130500273425743892) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473613) (lf 1008905281637974068) (lf 8191327228716233981974) (lf 3288473613)) (node (lf 11879620749) (lf 8634085118581622439964) (lf 11879620749) (lf 11879620749)) (node (lf 7449731143) (lf 8412697187890150195264) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317645164718) (lf 1130534359360454692) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1237015) (lf 1053962166686400519) (lf 972878685722574886) (lf 1237015)) (node (lf 3557072917) (lf 8855392017465150701620) (lf 3557072917) (lf 3557072917)) (node (lf 5973401685) (lf 1008922873220038740) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884563640414) (lf 1130525566756962392) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236557) (lf 7822284261949826400280) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705567) (lf 8486421108292781178934) (lf 69823216705567) (lf 69823216705567)) (node (lf 105784551419033653416149022) (lf 8855491124144743727206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 7231889363602151653384) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 7305703368091958116372) (lf 13745036271621)) (node (lf 125906229436549) (lf 954848888547131420) (lf 125906229436549) (lf 125906229436549)) (node (lf 729157) (lf 1026943867054456890) (lf 729157) (lf 729157)) (node (lf 2040049) (lf 138001058545686) (lf 2040049) (lf 2040049))) (node (node (lf 1812127763) (lf 1053942377691824182) (lf 8191246166121964421146) (lf 1812127763)) (node (lf 7449600047) (lf 7084369478396991160372) (lf 7449600047) (lf 7449600047)) (node (lf 794641) (lf 1035933475868033088) (lf 794641) (lf 794641)) (node (lf 2007251) (lf 138001058709546) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 6715317487938654404632) (lf 999900284157935664) (lf 1253401)) (node (lf 101717107957911) (lf 9150566944242804670516) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288921) (lf 1035951066443415638) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 5682263782215928414216) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 954846689658306584) (lf 4228128799) (lf 4228128799)) (node (lf 4362592289) (lf 1053942375477067830) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457315872) (lf 134699301470216) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277117) (lf 7305766411889671651336) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 7453151215494289850380) (lf 1597573)) (node (lf 53328528744465) (lf 8634085116382599184408) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161600707) (lf 1080963974583681078) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1130522262853320712) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 702645114081869848) (lf 792716001010778134) (lf 112710479126669)) (node (lf 1450151) (lf 864776898818342940) (lf 1450151) (lf 1450151)) (node (lf 8634058124478226456714) (lf 136347898544186) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1974509) (lf 137999715434528) (lf 1974509) (lf 1974509))) (node (node (lf 29138736029701) (lf 1026926274868150279) (lf 972881979022753824) (lf 29138736029701)) (node (lf 1450159) (lf 1116991671687921716) (lf 1450159) (lf 1450159)) (node (lf 119311307530437) (lf 8486529206778466173004) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 134703329247300) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428007063) (lf 8412526029114077249560) (lf 909835988728627270) (lf 119309428007063)) (node (lf 12953526453) (lf 1080962875072053300) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066907) (lf 9150593986731289870426) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 693629111553441800) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 972878683977744396) (lf 4630585349)) (node (lf 12013838499) (lf 6715425576528734748700) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 1008918473160097850) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1103490769752735756) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 864776894657298439) (lf 882806692101259286) (lf 1433739)) (node (lf 58827831894059) (lf 1008892084881113116) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097464460) (lf 8855392024062220468288) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291535) (lf 134702523777060) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235077) (lf 1008922873824018516) (lf 7231979450987862016036) (lf 117108257235077)) (node (lf 3557187619) (lf 8265060178308352278580) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1008922871206690900) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130745) (lf 1130512371275055172) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590831888008332066826) (lf 918817891968040984) (lf 7969885260326791331908) (lf 85232590831888008332066826)) (node (lf 532533) (lf 8043645207327418089526) (lf 532533) (lf 532533)) (node (lf 14832738461) (lf 8855473106447699329120) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 828752500516749320) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 855765297221861396) (lf 13221798021)) (node (lf 12148056227) (lf 7527091322972686172188) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 126450683002938) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1130514567077117972) (lf 15503777959) (lf 15503777959))) (node (node (lf 139273) (lf 1026919677798285323) (lf 828753601236353050) (lf 139273)) (node (lf 129753781928076) (lf 8634103132980131954716) (lf 129753781928076) (lf 129753781928076)) (node (lf 16040714443) (lf 8412724209487914467392) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713584) (lf 138001058676774) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47832447000599) (lf 1080987063388209159) (lf 7969849215037097885734) (lf 47832447000599)) (node (lf 1098979476296319140) (lf 1008905279020646452) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769431) (lf 8634112170965712289876) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 5460866824533992112136) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 8412580072309605793816) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608856825886) (lf 954863182332723254) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195679) (lf 1080990362862747750) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 7010555456314998652936) (lf 3309867) (lf 3309867)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 891813891221798932) (lf 684626317392527492)) (node (lf 10846928735012479320070) (lf 1026906483658801180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477229060987322376) (lf 1117015860944044090) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 58830516477995) (lf 1130514567211335702) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5570256915) (lf 100064887291958) (lf 101166210138144) (lf 5570256915)) (node (lf 16040468655) (lf 8264961099116549947444) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 9150666030031676768320) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1130514568553513002) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 702645110525100056) (lf 7969849220534656024624) (lf 18143619768329)) (node (lf 105015642841239) (lf 8634085131775761973300) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622493337) (lf 123153758814294) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211529) (lf 6493920521460625080328) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 8486457120597125791768) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 8855419040162426601526) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313244) (lf 1103473177297993736) (lf 15101313244) (lf 15101313244)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 7453376393276635529224) (lf 548869)) (node (lf 12819095707) (lf 981868287690981400) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 134702523547656) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3408255) (lf 7305766418486741418004) (lf 1155211)) (node (lf 12282290339) (lf 85770363158556) (lf 12282290339) (lf 12282290339)) (node (lf 58829979607107) (lf 1117018059967332410) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234498250) (lf 1130494776270176282) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10403111059) (lf 119856096297018) (lf 101166881308704) (lf 10403111059)) (node (lf 16040452263) (lf 819754096684089396) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 8412670172889455689804) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 138001058758704) (lf 1859795) (lf 1859795))) (node (node (lf 48929945329673) (lf 8855139800492854706200) (lf 882809992917844030) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 8855464075059188760628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554264) (lf 1053968763756265558) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195149) (lf 7969660047360073564168) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3359063) (lf 7010456379322219577356) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 8634103130781108699160) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 981890277923356730) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 1130485979237498892) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7526974222789667537028) (lf 83571944112152) (lf 7305649325995941199894) (lf 7526974222789667537028)) (node (lf 11879620745) (lf 8412634117704157593628) (lf 11879620745) (lf 11879620745)) (node (lf 5167996941) (lf 8412634137495366893632) (lf 5167996941) (lf 5167996941)) (node (lf 62129856929895) (lf 16845832224) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980732527781374738436) (lf 1080969471201902599) (lf 1071964470836232224) (lf 83418980732527781374738436)) (node (lf 1581233) (lf 8043645206227906461748) (lf 1581233) (lf 1581233)) (node (lf 121510599237781) (lf 8634112166567665778764) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 134704671424600) (lf 7986667575) (lf 7986667575))) (node (node (lf 828746454143238280) (lf 819738698957897752) (lf 1071975470918910040) (lf 828746454143238280)) (node (lf 16711622809) (lf 981884780365168694) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 8855473103149164445786) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 738665108095631368) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 675621310113693716) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 810733700605444124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839618) (lf 112158642372666) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029808136231) (lf 1130534357749841932) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 1008892087766876188) (lf 1071957876451164182) (lf 1433759)) (node (lf 15772016811) (lf 1116978477548617756) (lf 15772016811) (lf 15772016811)) (node (lf 647239) (lf 1026926274868330560) (lf 647239) (lf 647239)) (node (lf 132507192090799) (lf 1103490771363348516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 123154631229526) (lf 8191246171619522560036) (lf 117110136283269)) (node (lf 12148170915) (lf 9150503893848021368884) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 1117009263874195540) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056429) (lf 1130514570432561222) (lf 2056429) (lf 2056429))) (node (node (lf 711654513434574986) (lf 1026904284635545624) (lf 8781623065464292442182) (lf 711654513434574986)) (node (lf 35738356244535) (lf 8855301946572114755638) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 1117015861346893920) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 828753600028393480) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3391859) (lf 7305649324896429572116) (lf 319495)) (node (lf 1876133) (lf 8412535038512355262492) (lf 1876133) (lf 1876133)) (node (lf 1035941177349128326) (lf 1008926169741606970) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 137998775877654) (lf 1892581) (lf 1892581))) (node (node (lf 11879456909) (lf 98965107228724) (lf 972878684917268506) (lf 11879456909)) (node (lf 4228259887) (lf 1035913684658733084) (lf 4228259887) (lf 4228259887)) (node (lf 794703) (lf 1008911878103760960) (lf 794703) (lf 794703)) (node (lf 974931) (lf 1130512369261789222) (lf 974931) (lf 974931))) (node (node (lf 100615582834835) (lf 125353654730852) (lf 891813892698193962) (lf 100615582834835)) (node (lf 1499191) (lf 1116991671688151092) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1053958869493825620) (lf 6510288981) (lf 6510288981)) (node (lf 3260675) (lf 6493884492663606050824) (lf 3260675) (lf 3260675))) (node (node (lf 120956816408724) (lf 864774699795087384) (lf 120956816408724) (lf 120956816408724)) (node (lf 105565935550638) (lf 8634031089679745056822) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269275294) (lf 1103458883646619656) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309873) (lf 882806691161735176) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 666609712812425228) (lf 548883)) (node (lf 14966841503) (lf 1080947480969527320) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 8855464076158700388406) (lf 6644359235) (lf 6644359235)) (node (lf 7181459491) (lf 1103489669972656136) (lf 7181459491) (lf 7181459491))) (node (node (lf 1155085) (lf 83571943604235) (lf 7453376399873705295892) (lf 1155085)) (node (lf 8486322024707295297670) (lf 8043645193033766928412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 1117019159478976570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444022773874507946) (lf 1130507970409906202) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161240211) (lf 128652189450298) (lf 104465953177632) (lf 14161240211)) (node (lf 62126769446959) (lf 98961818337332) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1035940071327055948) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 1130512369932877872) (lf 2040053) (lf 2040053))) (node (node (lf 10330573015638421454856) (lf 810731499703140376) (lf 999903583229689918) (lf 10330573015638421454856)) (node (lf 9076653868811560468630) (lf 8855473082258443518004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1117024657037197398) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 6051207670890045292552) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3391835) (lf 891789696731185164) (lf 1597587)) (node (lf 3422855203) (lf 8634112137980363456536) (lf 3422855203) (lf 3422855203)) (node (lf 5704884293) (lf 1053947873035026490) (lf 5704884293) (lf 5704884293)) (node (lf 1603336999258325028) (lf 1130493675819008012) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81605370723245044590002182) (lf 1035911486239457304) (lf 7969741119849947774998) (lf 81605370723245044590002182)) (node (lf 1351817) (lf 954848888681562140) (lf 1351817) (lf 1351817)) (node (lf 130305886871749) (lf 9150503900445091135552) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574823) (lf 138002265882656) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235091) (lf 105562176995392) (lf 828753601907441700) (lf 117108257235091)) (node (lf 16174817457) (lf 8633941016587685855284) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406036) (lf 8855491109851092566092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136356019617974) (lf 1130511271360757822) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 972878684850651272) (lf 8264961083723387158552) (lf 8781532989073698357310) (lf 972878684850651272)) (node (lf 3959775259) (lf 1053942375476838454) (lf 3959775259) (lf 3959775259)) (node (lf 14832853197) (lf 1053962168028708954) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 882780298318970888) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 7305586274501646270484) (lf 11074084997)) (node (lf 1315079680977813508) (lf 8486313007608072929308) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1026937276964839556) (lf 1053958868151468090) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400238163494748198) (lf 1103472078591655956) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187857) (lf 864790088797028363) (lf 8781532967083465801750) (lf 1187857)) (node (lf 11879669901) (lf 981870489130188828) (lf 11879669901) (lf 11879669901)) (node (lf 6375989323) (lf 1116998268757917760) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317913796782) (lf 1103503965503078436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230218758660702340) (lf 9060728918) (lf 882806693175001126) (lf 7822230218758660702340)) (node (lf 819754100241744018) (lf 8412670159695316156468) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511432038939215052822) (lf 981901275455766612) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1941725) (lf 1130525565817438282) (lf 1941725) (lf 1941725))) (node (node (lf 981871590588432522) (lf 1116976278525132824) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576148527) (lf 918834385313693750) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938719) (lf 8855491123045232099428) (lf 52232909938719) (lf 52232909938719)) (node (lf 3227943) (lf 7453232278088559411208) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3375481) (lf 7969741118750436147220) (lf 1368199)) (node (lf 12148056197) (lf 819740902544556060) (lf 12148056197) (lf 12148056197)) (node (lf 729159) (lf 1080983764853276730) (lf 729159) (lf 729159)) (node (lf 16712081637) (lf 1130496975025029142) (lf 16712081637) (lf 16712081637))) (node (node (lf 1543675923) (lf 918834388870463542) (lf 7305793443383040573466) (lf 1543675923)) (node (lf 7449468971) (lf 1080949680932519964) (lf 7449468971) (lf 7449468971)) (node (lf 7584096333) (lf 1026926276613275712) (lf 7584096333) (lf 7584096333)) (node (lf 1666396739890462770) (lf 1103512761730449446) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 819738705199775878) (lf 1117024658043895920) (lf 882806693846089776) (lf 819738705199775878)) (node (lf 11437512784544503578662) (lf 8486484157588052852788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385241) (lf 1080983764853276758) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 7969624018563054534664) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 8412634115505134338072) (lf 1302559) (lf 1302559)) (node (lf 105015575691422) (lf 981884780365398070) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018337) (lf 1103464381204840456) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 999900281473581064) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 7010429357724455305228) (lf 1138821)) (node (lf 53328528777241) (lf 981868290106933272) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 8855491097756464660534) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1103492968507588616) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887797112474236461066) (lf 126452897726475) (lf 8191327227616722354196) (lf 9887797112474236461066)) (node (lf 1368229) (lf 8633941003393546321948) (lf 1368229) (lf 1368229)) (node (lf 129207314768067) (lf 128651317035066) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941739) (lf 1130522264061280282) (lf 1941739) (lf 1941739))) (node (node (lf 46730922074131) (lf 954868679756480519) (lf 122058139484192) (lf 46730922074131)) (node (lf 1369155862660497424) (lf 1035926877187293236) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1531272257522515988) (lf 981896877409255500) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523817079) (lf 1130534360165761072) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307280507029) (lf 810731501582188568) (lf 972885284000301124) (lf 119307280507029)) (node (lf 106115288719513) (lf 9150639001836842729524) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558297154224275482) (lf 8486511200076538052698) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 7231799291609604079624) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3342687) (lf 882806691430170636) (lf 872488965)) (node (lf 6644097059) (lf 9150666008041444212760) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 954875276826345530) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 134702523580428) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433745) (lf 810733698323546119) (lf 7305703369191469744150) (lf 1433745)) (node (lf 1515657) (lf 8855392004271011168284) (lf 1515657) (lf 1515657)) (node (lf 1062970472097464516) (lf 8412670166292385923136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076833839) (lf 1130494776941264932) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339658901) (lf 981896878281670732) (lf 972878685588357156) (lf 99516339658901)) (node (lf 132504104607889) (lf 7822338320538517733428) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721043) (lf 1080976069211586636) (lf 52232775721043) (lf 52232775721043)) (node (lf 206716307161176) (lf 1130525565012131902) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50031738740763) (lf 9150404799263056248856) (lf 7969903271426765963326) (lf 50031738740763)) (node (lf 532539) (lf 7527136373262611120182) (lf 532539) (lf 532539)) (node (lf 15101304989) (lf 8855464099248444571744) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 999873890375434248) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 7305604288900155785236) (lf 13221601413)) (node (lf 1351843) (lf 810733703289798684) (lf 1351843) (lf 1351843)) (node (lf 5839118407) (lf 119852807929914) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 1130507970007253012) (lf 16040911047) (lf 16040911047))) (node (node (lf 139277) (lf 1008905279020367883) (lf 101165404782618) (lf 139277)) (node (lf 96768433094796) (lf 8855446047466539712540) (lf 96768433094796) (lf 96768433094796)) (node (lf 7449862223) (lf 8634058116775067467840) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 1130496976098770982) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 30238247673875) (lf 119855828156506) (lf 999900283486847014) (lf 30238247673875)) (node (lf 1387137825643986964) (lf 9150539922645040398388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 8634103163766457532500) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 1103512765085892696) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214830107) (lf 864774697110732824) (lf 2214830107) (lf 2214830107)) (node (lf 69823216672815) (lf 8633995060882726027318) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424664121374) (lf 9150639029324633423974) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 7305676339897124077576) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677795333) (lf 3473785) (lf 7969786154746709934100) (lf 1677795333)) (node (lf 1368103) (lf 85767678803996) (lf 1368103) (lf 1368103)) (node (lf 565257) (lf 1035951066443415610) (lf 565257) (lf 565257)) (node (lf 136355549855972) (lf 1130507970141470742) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 3422740499) (lf 1116992772206690358) (lf 101166075904032) (lf 3422740499)) (node (lf 11879702699) (lf 7527091336166825705524) (lf 11879702699) (lf 11879702699)) (node (lf 925713) (lf 8855491103254022799424) (lf 925713) (lf 925713)) (node (lf 2007219) (lf 1130507971483648042) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 702645108646051864) (lf 1071957878195994672) (lf 18143619768341)) (node (lf 105015777091751) (lf 981883683269722164) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 1053965465221333078) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 666607513789169672) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 8043735262827291246616) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 1080963973643943990) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212121) (lf 137997836353544) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244351) (lf 7969849198544423469064) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 8191020978444014092300) (lf 1138823)) (node (lf 53330676293657) (lf 8855446045267516456984) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 1116992771602710582) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 1103503963624030216) (lf 15772442819) (lf 15772442819))) (node (node (lf 13758505101) (lf 810731505138958360) (lf 101165136347158) (lf 13758505101)) (node (lf 12416508041) (lf 7822338307344378200092) (lf 12416508041) (lf 12416508041)) (node (lf 8634058123378647646346) (lf 7822338327135587500096) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676941) (lf 137999849668640) (lf 15906676941) (lf 15906676941))) (node (node (lf 46730922074117) (lf 1026926274868150283) (lf 999903577189629984) (lf 46730922074117)) (node (lf 16174686383) (lf 98964502691892) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 8634103159368411021388) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 138001864130628) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094446217) (lf 8486313005409049673752) (lf 972886383511928902) (lf 101715094446217)) (node (lf 12416622745) (lf 864791188308705334) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 1008926171754922074) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 6125012661583527231496) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 7231979437793722482700) (lf 1409392645)) (node (lf 15235063971) (lf 810733698726395932) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1035940071326974010) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365639) (lf 1130512367516958732) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695883) (lf 864776894657298443) (lf 891813891356016662) (lf 1695883)) (node (lf 10994520702000933650442) (lf 1026906483659030556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854107422429315212) (lf 9150539929242110165056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 138001058660388) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 1080980467862077524) (lf 7969849213937586257956) (lf 117110136316053)) (node (lf 3959873587) (lf 8412634130898297126964) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 1026937269984608340) (lf 52232641470487) (lf 52232641470487)) (node (lf 16711884985) (lf 1103500669115629636) (lf 16711884985) (lf 16711884985))) (node (node (lf 85232590957989897477251082) (lf 954846689523875864) (lf 8191246189211708604484) (lf 85232590957989897477251082)) (node (lf 532509) (lf 8265006136212335362102) (lf 532509) (lf 532509)) (node (lf 8265136760400524181660) (lf 1035951068054077536) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277089) (lf 7231862342004387381256) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 882786895388737556) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 7822239228152575868956) (lf 15369281699) (lf 15369281699)) (node (lf 113263053914246) (lf 128649974693946) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407143297191) (lf 1130522263658627092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 1053941277911760948) (lf 7305658335394219212826) (lf 3288604689)) (node (lf 129754184581260) (lf 1026906485403975708) (lf 129754184581260) (lf 129754184581260)) (node (lf 14966972615) (lf 8486511185782886891584) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 1130507971215212582) (lf 16175194349) (lf 16175194349))) (node (node (lf 84022336846697872777953286) (lf 1080987064931844192) (lf 7305793449980110340134) (lf 84022336846697872777953286)) (node (lf 1098979476296319124) (lf 1026919677798563892) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348761) (lf 8855473099850629562452) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 5534653800828964536328) (lf 3195139) (lf 3195139))) (node (node (lf 2214830101) (lf 8486367048604578218008) (lf 2214830101) (lf 2214830101)) (node (lf 96114251527134608588390430) (lf 8043735279319965663286) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123160269373646) (lf 1117019159881777254) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178801) (lf 7231916385199915925512) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106507) (lf 3219847) (lf 972878684514615316) (lf 106507)) (node (lf 10847144907794593103878) (lf 1035913683047759900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 123153758814266) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1130525562327777302) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659219) (lf 105557411708935) (lf 891803990382395424) (lf 10134659219)) (node (lf 11745452199) (lf 8412535051706494795828) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1080969472141819968) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1130522265135022122) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233367) (lf 8264843990133075312664) (lf 7305793455477668479024) (lf 48930482233367)) (node (lf 100617327796375) (lf 8855446060660679245876) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026649) (lf 1035953265466703958) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227913) (lf 828743704423596040) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 8634031073187070640152) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272048) (lf 981884782781349942) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313240) (lf 1130494775062216712) (lf 15101313240) (lf 15101313240)) (node (lf 3522881) (lf 7453367386077380771848) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p38028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b7e9068f4aa56f4adc95352dd8f52057a96dce93241a3a5296cc0f525854b5e03d800302bd4b5618c80aea5a7024418992d18f0e4b3e43f87e0a59b4b1c05752c3a58602ba965c86d0f514b263a18cff19ee1acc67952c78f524b164368794a5871e5c900815ea56f0a5c95b52c1815e1b6c18cc79906321dae3b587e6a57f4afc74c82011cc94afe0fc81fd1cfd4af604080831d114aee74481f91cdd4ae643e87a4a56f1d1c1828087247e0b6295ac065007603640be92b380f6496e057925b0ef54ac61508ef4a4d302d49264ec59d8a37ec2368ec8a47f1d0c95942918e8e1d0c1488087247e49a418292b105b24ace12082caa56349a49568f2ca55f18f422e52ad87f649d61bb83e6a4d349a493a52a186ce0fc49555275a47e3b54778822b00ce0a4404392a1255a3c5c17d82cf1e06020c17592af24ea0fbc1f5836707f609f43e7886d24a61e5406684c3015d49d614882cf1e060bac0418067041e3d6c92b80af0f2a1d943e7926506ce49d2957d2ad1e2e3acc06c8e25255e082c9589275a4ea0f9a958c7050df20ac41c552af85f60c9c1f552ada47e3b54778822b0522021c3a38743061a0b6418082cb005a4a2474d8081255a490406f8eb2a55b0c043a18291010e0b2c01192a10986495c066820f1eb549061728067015e497c3ca83f10eca0f9c3e7836704f948fe14882d105aa3c0c78b808305c648fc0f7820f04163d6c7408eb324ae019406f80af0f2a1d943e792411de2497c933d26507e20d9c1f35241a47e07bc14882d11e06020c16a8f1705c6083c7ad925704163a040328eb301be02bc3c8875d0fbe0c4c1f8924107cd48fe14882d5247e0c141f783eb06ee101291fceb305220b5478b92ad1c4a0b447818ef100ce0b8c0419267247e0f9c1f89258a50f07e40af523f85220b5478b82d11e0608cc1718367250e48fa956c2ab1e594aae189920704f94aa643e87ca854f0fbc93983ea85230a4405d92aa8523391c9538eb301a601fc3a392a91e060b74955820f0416081c7ad8e811d360754148817d054d0a46032925724ce4a2c05782eb05223bc2955d2a705f64aaa153c2a71c494aae93a83eaa553391c9538eb301a6499c17d807f0e8a1d0c16682cb1daa00b4018804125123a6c0ea80910f0a1d743d892a907d60324107820b09423d6c7408f5101ea16440de52a9a4ea4a9e3a3874305b60b7c045830125454a863a38743016202d405b83eb065a4a8416d92a585be4a8e11d82caa54302d405b83eb065a3c5c1f89251017202c43a28743013e039424e8eb3080a38947a8926706ee018c0428ef105ca496294fc7450e8648342588f4d08d23d0a94ec4db0bd14a6e43f8792a5331ee4111528b81ea0194945529787d603341f884c3252b0884949c0af24b61ee2948c745251f02240e552538e0a1be4036806f0716494a946c75d0ef601ea945c7910f261e543ae87610eca1ee43d987a9044606f42e18160a513081c923528780ce09f43e5875d0ef6036c933928502fa000c03d528580ce05f40af928384fa4a063d5927f90b21f4293ec15f00f649ee3d2887d0ef549e63dd879f90fe1e7a93bc88510c949d61fd8f2ca4e70e542025271819617a2937c7ad046609f4936c76b0fa521464408850a4d71f4c057876b0f3149863a29260a4d33acc933c1ef0e8a07c40f98e9b1d0202249305265846609f2931c5e91eb548fe91f8e80a4c3041c0e7525f8626497605787df24b721f43c852598e8a1d0c07183130fbe1d743c880af098a131c92a52578e8a1d0c26984cf24ab3d349068f50a4a7030406183eea4a302d405b83ee90c314a40a747738ee62182927c0b701d2493620283eaa497039403e52498e2e1de43ab52478e8a491604481cea487137c2f451db8e2e476a920c3771e5948fe1bc8f2c87d31c5c39a43e787d2031c1f3523d8e860c2436b87ef81920faa3bbc7770fdd48ee28b9239904a1cdc3bac77510f11de63bc8882a46f085c2fa409d813a130291ac7190e6548ce38b87588fd322043f447798ef221bc39b52318e4a116c2a4522f841e0fac916c0cb0bcd48ae38b8736847b08f401952298e461d623f5c8850fd5489e09c81e6a44b14042cb52238b5e1d42910c15d06e121a638783a50e811fb643486ee8f5f1dd43d747718ee21fb41b8521f8a92207c413c885104d4876311870ca437100c192c337064a0332311c02d005e188a90cc7270abe485e0ae854aa42b1a542d78495096d20e643988751071484e2aa921189fa1452907c019005e1122906c08d09b2106c250520b81fe0522904c317240f1f2c43e87dea40b137c10685e0a40701c422f520190b21eaa8ffc6530cb61c3211fc0bf018a00ca11ec23d047e1c328fec07109b2117a8fdc4e3019914460828510a3f316d425e51f7898a13e28fac5b5098147ce3518750a3e31d0c64b51ef85fa1b528f6ce190b2238822f1c071082611822efc5e30192177a8f5c6a30e061bd48f4c5bd0ea1479e39a862b23cb21c4420c8811081478e38186f50d4647862da8750a3bf1c2c37e8205040e0e228eec4830b31476e39a875723b321bc8ebc8851105475638d85650e6d474e38e8736a3a347441db83bf1505474654c83bb1861473e284850b0065473635586ad015d472e12082ff051d16562e185010b2947262b085731989346e27684f31a35) (ReplayFast.packedGroup 6 0xb2c016822925e63abc944839501be07cc74a83ef0102083c92084d71e9d4c1e95b83af25e61d860418955075e0a4493082e9256e1d143a187611dd239b474f920d0c8a13547734761a4c2038c041829105d21d82933c74319e24b243578cfa8ec308cc03382c10fae1f643ae87610fbe1f3493383129b430e8c1cc83e692ab36843a39307254e021c9908da112aa0a44268808524c21d0c18082cb005a08a494493232482037c06d82b71bed4c8e0f981f91d054c866d089550522134404283af24c21d0c9908e6f01160c04165802d0452399c94480df1cca07c492053218e8e0aec983c2ad05b1497696783169b434adc1d792f292ab4adc4aa8edc95c700e403d4955a56e3a7c14892b724c20ebc73684d1010a0ba4322c1f3056e0ab46ff92b51d6d0ebe95b9307075d0ece77486471e8d0ebe4aa820b25ca0a4493082e9256e1d1c3a28743257a2b8c1d783b30c8a3ba490693011dce13540718da10d4e1acc371925ca63321fc3c3525d8e8a36cc64d81b71b5b497418b4da1a4c2038c14886db05224adc3a18745241a3b9c26a930124c20ba43a383170fbe1d746d08dac8c8b0a4495b820b25ca25541d783b315c64af4148823300ce4984174864505821f5c3ec875d0ec21f7c3e6926506ce0f9c1f886db0629191614886b50d4e1acc93087470e8a1b8c6d98c9b01c606dc920463f86ce49921d9c7450e863a1c74a8647241a3a4a1d7cae304164b9495e9261256e0a4433d83af1d0e082c972823300ce0ba416087d70fb21d743b087df0f9a49941b383e707e20c4c06d93191be50ebe1488ae30416255493092b7078a0ecc97292bd0cf64c8477692ed1dce18fc980867b09a20ba43a387430c8a0ebc6d08c970eba0b6413186af0fbe2c641de83148c8b1d1c322824905b14c863a387450e8616446d786af1b5b1b8c6d54da18f221f5c16082c3045a06dc75b80af055e036c6ff43b385222b8c10592e5257a25541d992608c8b1d143a18daf0d5e36ac33a86711b5a3684315923323ae20fa1d9c6410c8a08cc033867b05d21d1c3a2874305821f5c3ec875d0ec21f7c3e6926506ce0f9c1f883150d5e36bc8f882d904ce164c1d982491ba218ac93bc6ef24ee20fa98fc3af18d92b8e10592e5257a2554148926105d24adc3a287431dae3a2403386471df64834976931f1dfa3c0426881fd0b2202bc3c887930f2a1d743b087650fbe203c3e78ae304fa0d9c1f383f106361abc3538dae95c71d0c3a286471df6483477e84d10e8e004424786a70d661b8c6d9495584164b94148926105d24adc3a2874315c648349768955260e3b5c7808e891dfa135c042931f00ce082c9768f0103fa02bc92f879507e21d941f387cf06ce0a0a98fc0df1d414c1e983931984161d1c15782b705b20c04926495584162b8c97692e50522498417492b7263219ec98e8e8712aa3bb298ec08300ce08cc97c931b85821f3443f87d892ab0a4495b926115c64c6433d84d10576020c17487470e8a1d0c0fe859112aa0b6415682af263602bc3ca87651dba1f3c97c531b81b6382298cc08304164bb43a18745241a4b9474a8ee91e9e07f411984d726314b1696287cea5ff019c97c52ed89be4b8a571d2ed256e4c0410592e5052249841748ae31d0e4be43e5875d0fbe37760718dd58db60c5a571c74725da4a9c04192b726021be4380866105224984371931b263a1b6c04382e90e8a1d0c5718dd51b4e32346ee80a50d72038c24e80cb25fd4c760418745261a3ba407186db046649046d381b719194c6e3a1867b075e322a98cd24101be3aba98bc1f103aa02bc04993158f2221f43c252eda5da4adc9838e0108e23bea983d307254d4bb610592ed06020fac1f7837908094c4e06a8316a6231d0c64886a919152b8e3a28da7191a06d4571530f8e92012c02681eaa5db0a4477d84d504164b9495e92b726021be4380866100da498417487470e8a1b8c07186db1b4e323497f846f08d202dc77f8ef903364bb2986c4d109aa3d1a3b7c0af0ede1e6a985c76526131e54057530784160c041f782d106f20ae2982c86d10094c0e1808ef4a5ff082c97283eb07de0fc41b3831b0fbe1d743c887cb015e0a0c97f530180ce01a477352ff836e3a1a97ec27f25f708a416552f9846609fa930d26125ef4bdc70280d91d454bde15b8f06a5e71c1437c838b25df10141f352e18816150c22e526185224bac95b8ed905e649840f7820b040e3a2c04092e0a4c34a9c04392b71db20a4497b92f91de64bec06180cb25de498497952ef84664bac17980670e8a1d0c9728e8b25fa09fc31e86471e1e48349778f11015e19ec3c98761101e4b8c78a8591091e101c23052fda5ca3a2c97582f300ce1f3c3b28795015e07f49718f14a5f74adc76c8291254e4be47798233010e4bdc97582f300ce1d143a187050e021be41f583ef072a0d9c9299269071609f406692e50f9e3a2c3b28795015e07f478a84df09b619847878f110c8e19ec64581b71b494be618082a6a5ef1d0c04080831d163bcc923830125eb00b416552f3a5d60bcc970cf07055a0adc97052f186020b2a930c0871d4607c40f98e8b24c239c2977c74525ca3a2c0fe85e91e294bb6028807ca5d71d143a184d109aa4ba6788920d1e1d4b9e066802702d94b960449260a5c71d142f452e19d463aec70292b51ce1)) (q (ReplayFast.packedGroup 6 0x399a9b4c81d0ffa1e3a3b7c76f10394d9612082ff05954d8641a8768a5274a4c112535790b21e5a91dc4ff0ae248ea3bac77510494d4e41c85f4a6630fec1f3482f910220ba439c87510e549763cc80aea47f3a3c9728e769aef4b947464821905a20f444646bd910220820e5c7450e864d4c99893610d7a4b949ab8f091cee019475481f30396031c06482091e6e35dc77b82cb247e00c411d8edf09423b041728f35010a133c9b24d7781be1d0c04182e31aee3ce436986d70db218f46d6931d09a63b7c32f8f329aef135c9b641cba5ca4d5c73b8ea903e6019478493610e921d143a181cf039600b4017810103da4da477b925d1aee3ce49b684c309a2128479a536d85c6020c06f80af0f263c6c43f87d905420b041198ede9aef3aa473b87490e864cfc27184e11e6e17f479985f10a8635da92ecf091dee0b8c04180df0e86032c9b683071dbe4c74119863d05821b343ec86d924b94db6185936b85423c6a9b4d2e51cee07cc3a2874305960b4405280cb05c20c0c760849d1e723cd404284d126cb4ad49b1cf1b26bb0adc706535b85963bda9abd2e526b64d8c9b087050df21d1c9ab535ba6c21c1437c874723e24d5e1c78389051248fc9ae51f187e21d0c8f846bda6621d0c74786bd26ca0fc48f8d35b26ae47c29b2d35326623a3c35e936388064c6e3a193628d7b1af406393531d164cc474782e70e0a1be43a1836705123a1c1c38067072a4c6c1818e9b1d0607d41fb80df124a33ec92f875309aa3a649768e92a637019c74492bd04664c6c93246bda6a64d9435e8e86a6cb4d8491f9364a6cf0e541ff53658e8e0b641498e8ca6c74d6c61746bda6a64cc413b84030d794d863a3808b010e0b6a35ec6bd1d054d7e033874324ca09f497d8e888d7b4cc4743806726a63a2c74782e70e8607d41fb80df185e249467d831324be0f443f184c310da1f3c141933f0d7a3a6a998d353266248f4745535d85260b629aac3fb1d194d4e9a993450e0a1be419383e707d6082c159829d07154d4e9a987050df24d54747832726b60acc14e8386a6b71d0c9ad83c707a233ea9adc74318320f245e2535585664b9419387050df20e249a9874326aa2f1467d83d11e354d5638286f907124d4c3a18f1b07920f1c60c53538e0a1be43a191f1064e0c74617935326b24b94159838926a94d4e1f582071d1a3a0c9a287431b420ac499b935313954d661598e8ca6af0f345d75355975e0f3478d53539cca05f46f9535184160e2a998d345040e4cc43ae8f06a69f1c842e38758a69b4d149a5c20707dd4b9610292e4a68f02243a29346a69302243a28037007238ec72b9347820207840e6534586124d0e17d8310a663081c186831106120a9a977c17d02f23932441c885110648ca927ce890cf63a52926c0b5249d47b68f68df2a47b4cc418692ef266248f4186831106121c1437c838b041649329a0c6570dad4cfe3a1932ca67b0b8c1728ed6a677138c2f2523d861a0c44202923ca673102c009523d87ce0a3491e476189a6133c3b0533784160de41f7533582024a22998d33126554cce1f7839707d54cc618487430eba4cbe064932d8dae19ac369532780da082c993532b861a0c42994ceaf03e639f2993c37902d54c8e9918e6503e2399a992c1ef1d4207c40f98e8925ca39ba3ebc87d0fad4c860be807aa60f1d143a18efd241a3bea920c08b06021d0c165822924814c0e119864705094bce9629264a57721b43e752619cde394c7008dd582f2057a571c7bd147321b43bf49698e8a1d0c70c920d1c2925560338ae290af1d143a184d109aa1d86774920d1dcd191603280af258e05921d7c7450a8617a4776431186224adc4aa8ee9052249841d792f30ec23b5c04187430e8a483477384d51cda0ba43228e9e86230ebc95b831125e51d9607180ae86230ab41884761811a1d143a18301059600c425080c90ebb0fac35fc39507dd0c46033831112aa0ebc148926105d21d143a182b70d7e483473e8ecb1c3208ac06d803b0ec20c5c353875c8ec3019c3f187650efe1d8235fc2b70d7e3b242388dfa8ebb09fc3e5875d0ef61d8603d817d1d5d1afe14883af0d7e368418887470ec2191c35386b31c2a1b8c42b8a388ec34984071822b00ce0a44174876104fd215e0be8eac8ec31f2c3ae87df052249841748dd48d7f37c42388e7a86234adc37c926112aa4c0c1f38705075e0e2c3b082910e864c1c1888efd1dd2022c18082cb07d608a475781ef041e081c06f8f4f1d2a135c0409240862301941f3836705220ba43a287430e021be4046920d0cc24c84065830109423b5c77d802f09aa191c9448cf112d20a0c95d87cf0eca1e5442b80af06221afa990c7430e8a483404683eb0192083c250803105964c9476b53078e8a1d0c73e8e6f011a0c0416583eb00620324250530392aa0ebc95b87450e864c1c9818e7d1cde02349935303a60e25541d79261256e0a443a287430e021be4990808d241a19849818ed7264f0c04165803125e612841ca930b81920fba981c7050df24c2c1c59303264d4c2e3a18745241a023403282e91b420e5499380cb0602128477d8ea1005e101c26a864701be07cc9448c13145e057422e8805257a4c2a993c7430e8a483404683ef0192083c250803105964c9677d8f010c8e150c6c353218e863bf4774808b0602) (q (ReplayFast.packedGroup 6 0x20c1768787015e1e443ca887d10da1ee43d493af07ee3cac14c8f148f0f08243a287430f0e3d3c90684c71e9508e69b980ab0412081c0f780c901761d143a182391dda3cdc75893911e023cac04182ed05263b4495a87871e833d3c9068eb989423d2c20a846d1e811e1e06480c70e8613342688f4b1eb60f2e32f86d684734dcc055820703de032406380bb00c61d143a18239272e3b7c74f817d0ec2201447d8ed7059600b401881cd094207447748085079621fc3c380911c660b3c76c83f705ce497a1e5c7930f7602bc1e5822091f702ac402876126e63a7c0be82071dbe4e5c0f7806301060bb49594805806e00e471993471ca11d863a287430ec108e611c880389ae23ec92b4239a6e6081c0318239100621f43bd8eb9007620149578ea8900b3ae401d8239100621f43bd939126e6018c4028ea1255f03649904ec185ea3c0a402c239100a21b43ca81ef00c6020c17692b1015e036407182991d453ae611c880510da1e5410381ef00c64b841498eb91d823a7404182ed255d4b8611c880510da1e549c8820703de3bd414b80831d824ac603182ed1d4e4abe06c80ae9d8b0fdc18d423984724abc14b80c9017601cc3a287431d96483425084151d893ae69c88ef505263ae2957d37300c6081c1b38239255e4e4497092b0a55f032406380c101761d143a18f35241a12847998031080e150c957828ea5c3020c9b981ef05da4ad41508ea684734e449b981b10396081c0f78085047219ec77b8ea105ea3bd414992b51d7108e61b3937300c64ecc11c863d25c24edc32f8ec905263c8a9dbced505263cb211cc0c9018e03043a1828f0dae08e476a53b3810a4e449b9820703de03240638743276e1b5c042939100c618f4970865f1e663ab49d98efaa76f3ce47598f0327670bb495a5373815606c40e592e51cda4e447378e791cfa19ec47d8e809cf3032405d87450e8648342508e7b082a11b473c48fb8192031c3a188eb8cb21b5a055c209040e4b940f78063015623ec7338e771cfe036417893ad11d64ecc057879510da1f3c97dc0c701761d0c932827d25f639ba475d2e5040e23ec73b82f11cce036405587050df209dc1c78063080639c41fb88eb276d23ee47d9373277b03640718ea2a6e702ac10492e503de018c9de82f124fa4db40be8e4d1d624d1c715807f279e1f4c41a9372a79f031c05d874324ca09f49e6d2fb1d4149f603192d7106a1f4c13e800d000a49f247dc0ab041207bc06380bb00c61d0c9de82f1279a23ec758817d25ae20d43e9926504fa4bec78052d780c61e0c3d692d6a79b4ef417880ab03de018c06c80d11c564d1c1678e4d1d4205e407792652502057a47dd3bd05e202ac0f780c9018e018c3a188fb10b21e5c3e8827d0506002431e80af0dae4f2e26b925691f74ef417880ab25ca081c38286f904ee0e3c0d881cb03de032406380630e864f2c9df93cd11f60cac3698c1d1d661a9c8e692c5a58a0a0a9e6c0c9018e1d0c3a993c79d664f1c36953cb8f7e1eac9de80ab25ca081c38286f904ee0e3c06480c70e8a1d0c5ff93c50ea62ef49d793c9866a1b4c75953bd81564b9410387050df209dc1c7820903de02ec031874526923aa479b80d902fa01ec3bd877f0f0221f443688590f4a1ef49df815f02c62ffc07685c727794f1e3708eb2a78b1d145ff93c387922e9a9e0ceaf241a3ab29dfc7bf0f5607bc05d80630e8a05f40af816301da170c9dec1cd03a2088a9ddc75307bd4ee642c87f8a76b3a841668e9ca75f07bc05d80630e8a05f40af822101da4eba055c0ab040e4b940318e671cee036417893b508064eac1fb93b712020f4449853b7a5ca399c1038e7707ee082473f93ad03de497a9dad2e5041239fc9d682071cee0bc473380d903de032405d80630e8a1d0c9d980af0f2221f43c293b51c4e00dc9db936d1c9204040e681d10126128c24e84a71cf94ede97293b51c4e00dc1048e7f275a081c73b82f11cce03640f7806327664aca946d28d0f214ed697282091cfe4eb41038e7705e2399c06c81ef00c64ecc057879110fa1dec9a38e490072060c03d53b3810601fc73793b1859e389a9d6c7450e86133c2698e7d241a39ea055c207018e02ec03187450e860dac9a48ea901b205f403d877b0efa21f443f87910f4a1e1c9d680ab05ca0bac7848ef7059e0b2c71d802d01224ebe0e881cca75b081c754817d01b2082479b81ef00c61d143a193ad1cae03bc0b085431e66483479a8085099e02ba9d6c2071d5203641048f3703de018c9a38e3b00fe4dc29d5cf0906d639c29d4c2fb26954a6e00980af25361d7a3eec8350fb94a8e3a18ebb1de6022c951437986f24cc29d3ce9b07623c0a9d2c23b05b54e8e07f932690131ff440453a18e86130c42b8ef1273f0bf49cec6e10da54e6e98a80aea7331e4c057539781b23a7a9cac0f101de3a1c9728e6ca7273bcc1d88f08a723022c9b24e3983aa0b5471c536d82f24db29c7cae304414e3606c80d11d463a7416a8e2aa71728e43c4538981ea057a9c3c3b1057d4e1628085c30b2d4e0e103938185f60faa9bfc083057d4df61de937b876e2c629bcc3b926ef0ef461753658e864d929bad2e50e0a1be40d3933507114dce3cc9371899202ba3f8c8810fe14dbe03180d903e608840af92cb0f794bbe923810125ca4bbc724936d8306) (ReplayFast.packedGroup 6 0x2ac741407580ea075c754527f81921d0c063939ca4cf0bcc03180db015e1e443ca887d10da1f7c3e7831b04fe1b64353863d24cd38e617280c9018e1d0c36b86d30c7a1b6413f8da1a40e0c6a03ac0c703ae38e475888670f4a02ac06487431d0601d46d082e505e64f247514ebf865e1b4a6d0c0c9018e02ec03187431d4e0fec75180db1b423acc36b86d30c7a1b6418d87e310da1f3c13f92f927993a5e1658ea09b431a94188486783ae02ac6d08e3910ce3a0a71cc20f1d51219e0eb8da11d620fc403a8ea888bf22040b2c8670ddd01d63d281d70192031c3a183e706ce01d417282f3278e3a8a03ac06301ea38e475784cf010207bc06480c1279e1f4c41a87990ed21eb4057938902ca038c03a85431d5a4e34115845f080e004a71cc1ef0192031c05d87450e8648342508ead0062150c16581651d421eac175927f24c936863d281d702aa02ac38286f9078a0dac1c793c523e21f9c741494585663caa3f3c36b05e21f9a47dc233270d1f9e04088fb1d5a07bc03180dd098e1f9a47dc08103de018c3a28743241a3abc24280dd0fcf02bc3ca886d0f9e4f3a3d2c1d71d3d1dfe3a293c5078e0f3463942d58e8a2ef466d83d1184d08e62e68c2483af0b540eb82390efe1e941b393311db91e9616a81d70472083c77680ab1d0e05f406c81ef00c64e243d2887d0f7217c4113477f83ae0b5411c80c9018e1d0c18886d70cae17be2388ee68473083c0be80d900c623ec75f82390f7a1efc43688590efe1ea43e787e500f605f40f780630006058406480c70182018c2f792a31e2a0bac97c85430c7a119478745ef81b2368211cc8fb041e05f406c81ef044e08e43d2887d0fbe36842f88f14847307bc06c817d044207441138ebf04720d9c1f388fb080a083c05580630bde020407a8e3902c21f9c4a288351e2a1e6417284e7015d17be7428e990bde251474b816101da03bc725805906b6068c0a44ebf84720d9c1f388fb080a05f406c80ab03de018c32f877b0efe21f443687a50f7a1f8c1138e391b423a2a71cc20f03de03d40b089451e2a36861728312928b1d142e185c71b42285a47dc23906ce083c0be80d9015607bc06480c100c64cc47468f2b010203d447d8ebf007608ac32f877b10fa1d6c3d2801302c2101c2a1845f1e4523ee0558e8d010205f406c81ef00c60b3471c8ef525160bac9b8465f80c623ea0ebd2e103de075c32f817d01b20bc493e465f83ae02ac16a817d01b207bc0318e871dbe4e244a287a91c6621b43fb865f1dae0bb41e7c3b107b5075e0aa80ab04224db47438edf03ae0f3a32fc063059e0b4476c8eb705ce00ec189807b14721f8a1e7c9451c6602ac74382d502fa03640f782210cbe1efc1e783b110b23b5c3f282cf06263b624a2c0ab1d0e020416a817d01b207bc0ea82210f7e21643c580370121197e07a8081128a06ea16ac3f105aa0d9c1f3936d0cbd4d6e06380bb0e8608a4119935aa6db0dac970c0c9018211c423b8f331e5e4b76209845e928b1d143d9887f0f76088c2f585de8cbf0fc416a836707ce05f406c80ab03de018c3a48e871dbe020407a83c7079a3b744e8865f03a2079c0dd813903461ed43d98c551dd621b443f87a90f7605842a982228cbf02ac7438749150e074c10c8e5118fe068c30042d582fa036405581ef00c608e4743808127121e943d5887d10b21dec3cb865f015e0b5475b88fb807601ea16ac0d900c601ec01b8e3305aa3b64168933c8f0f00dc47d465f8ec23bb41078edf07ee4e8476c423982fa036405581ef259a08e474587871d0a0b3432f8e888f0f05f406c80ab03de032406380630e8608ac93e92d705e620d474d87d3128908e60f792cd047205f406c806327121e9443e877b0f0e38d401b807aa59b05f406c82e524f91e1e031817d03de4e243d588590fa21e9443e877b01b2032406387430f0e49f403d82f3000a00ec4018945850218f436b48fb83aa0242401cf03059a3b523c3c17d03de036432fc2eb24f908e6031817d03de08e49c487a510fa1dec3d588590fa205f406c81ef0192031c031874324fa01ec17282eb05e6001401d92a305020b3c31e86d71e0508e60be80d9015607bc93e82e505d63a2c1678e88815707bc06480c701761d1438286f90e864b94103820901564dcc11c865f071e4e5c76f8eed1d3e201447d8ed7059600b401881cd0942074477480850f0e0fdc9e28ed9277e0b3c42c8e330f1602423c3c17d100a4e5c110936f0f7e4e5442c8e510f164d1c0488e328cbf4dcc10493910f0e2514401865e928b1d2404180851d424c1c2a185fd0be2251232fc787272208e49b98209040e07bc03192cd1dee3a8406c817d0cbe02bc3ca92e110da000c96e465fa7223a8406480c70e921d0c17a8f030dae197c2fe8efb0be2150c6be83d318b14b869b993911d4205f406c928ca59b4dcc10392e503de02ec031874501ba4b349b6817d1d524abc72682ed006e040405781cd0f22074443e878501214b3606e823926e6081c0f7806325c2000c9a4815f05da4b329d7c06325654c8617682e31e114b863c393730362072c104820703de032406380630e921d0c06e928d015e0bb417782bd1d523ce436b865f0bfa3ccc958c5f10a863162946c06325194abe71593471c991e1e9c8823926e6082410381ef00c63cdc7588f0101b2)))) (q (q (ReplayFast.packedGroup 6 0x3a1c74f8edf1dda1d8404080d9015e1e4443e87df06323b1476c4319a4fe0f6a03ac0c70e860f6c0aa80bb00c601d418c8eb101b249fc78a83f71c7208a411982cb1e010c667a080c9018e1d0c1ed86d70c7a02ac0f780bb00c61d1418c8e8301b2495c93582cb006208a425087e7010a3a52935d2bd1d1208cc3f352578e8a1d0c26784d325b50c667a080c9018e1d0c1ed86d70c7a07bc031874501020c6474b80dd0fce133c26993c09d2f031c05d8743045208cc74b431981b2020403a8f4101921d0c06383db0da61b640f7806324fe49ac92b80af07ee0c62935c0c9018e1d0c36b80bb099e134c93383f71c7208a411982cb260d499e32b8f0ea4af03243a180c707b61b5c93f8657239b11c47874f598762319a03acf410192031c3a183db0dae18f41e7820b02aa01d40f78063247e3aa49ad8f370102036426487e69e8303243a180c707b61b4c1e7820b1e820bc4172832b1e113d060648743018e0f6c36983cf04163b7c173832b1db10f6e1e7820b07b61e1e3c382f305ea3b7a3c3cef105e23ce21edc0dd079e082c0aa80ab03de032406380bb00c61d143a183db1de23a6c7598f391eb6495c04080af0f221e5443e886d0ef61f0c3e787871e060b2c01882290476128476a8f510076197c2c887e704fa094c0c4863d06ce18947968f590efe1cfc16a867712630cd4201478781563a6c04081ef00c6495c057879310fe1f6447d43db81ba0f3c105815501561d143a183db1dda3cdc74c87871e020ec449884d109aa38ae96f8f4e92631e1c780823301563a6404081ef019202ec03187450e8602bc3c9887f0fb20b1433d8f408f0f02ac74c808103de032406380c10176018c3a28743059600c411484a11e9e13443f3863d0c8e11847a543db81ba0f3c10587450f0e100c1ed89311c56473474f8edf1dd23b643a99266a39b47341058403018e02ec3a28743045208ac9ad82cb25461d4c7508efd24cf0fdc2c88cdaa39b135c0f78063010202bc3ca886d0f9e082c20187e704fa191c1b3926b0ea647349338eaf0b221dfa935c63d0192031c06080bb0e863ccc77b82cb0062119a8e6c75324ce0fdc8e6877ea4cf020426b874519b6499c8e6c5911e2124c61e7820b0806135c05581ef018e02ec3a18e871d1e3a0c7458e890ea60fdc16589310452499a1edc3cf04161e1c20184d7015607bc04183db1d0e3a3c7418e8b04660fdc933478789ae037405580c901761d143a1878703963a1c8e6924f241a1284749841508da3a428e6c0ab03de032406380c10176018c3a182cb059e00c41148e2900fe1f9c31e864708c23a4a3c3c4d701ba0f3c0f780c7018202ec0318743010202bc3c8879510fa21b43bd87cf07b61e1c74f8ea1276a0b2c32f802d279e05d41b3816e8f0f135c06e81ef00c6020405783db1c561e5c42c88330f2221f43c283cf041649ac3a991cd0b223bf416787871c8149ae0408ef7059e1e1c71d51cd83de17c42eb4e79875a31ca715c0c9018e02ec3a2874308fe1284018841505963be4236930687b703741ed48678c8e4be21edc7450e860f3c10584d703de018c04080af0f2e21643fc83db241a219c2388eac90cf05541e787490bfa1d0c3a2820b09ae07bc0318081015e1e5c42c87f907b648343ed875307621fde2f88c7e8fb711c479943db83de1d143a183db07ba1f6c79a43dd8ea60ec41fa83dc87b71d143a183db1d511ad633d8c6c87b73abc1d8867b0b2231b21e7c15500ea02ac0f780c70176018c3a18e651cda39fc04083cf275a1ad473782cb00620f6c74082f30fee1f9c06d80d1276239c23fbc0c9018218f432384611cf50f6e03a80ab1cca055473f80c90e86031c73693ad079e02040f780630dae1b4c31e83db0fce0b941958e708fcf49ac13f46b580ea055473f93ad1cda0f3c0558e65010207bc06480c700c61d0c17587e71d021b5c31e827f0fa620d43cc86b48fcf01d40aa8e7f015639943a287431cf239f43edc5910f4b19ec98f46b5815e0f6e06c8e6683af1d0c9ce415580ea08341078e771cce055473a83f7056639c20aac075041a39b41e780ab1cca02041078e7705e2399c06c87050df20e3c0f780c9018e018c3a2874302aa09fc31e83db0dae39c474086471cf6483473e84d1015e1e443c9887d10fe1e143ec81d71cde0ec433d82c487b70f3c0558e650102399c06c8e7703de018c1868403263638e474086b524cd0f3e06380bb0e8608a411982cb1cdd05560318075041a083c73b80ab1cca39b473380d902aa020417887050df20e3c0f780c9018e1d0c3e987cb106a21f43cc87df079e4eac201831b26361b648e686d31d010f3e10680751cce03640558e65010239b41078e7705e207bc03187d3106a1e6405787cf10da1fdc3ed878d0192031c3a181d71cde08cc1d883dd058a1ae49ce8e8083af02ac1068e650102399c06c82cf0f0e389a0aac08105e207bc06480c701761d143a192fb0fa61f3c41a886d0f321fdc05783db076239bc16580310942131473e407583de018c38286f902aa075c3d2886700ea0f14178836b071e4a2c9b680d10fce4f3c71587cf059e21b475087f7079d4db60f7836b05e24a2c04080c9018e018c3a187e7279e1f4c41a8799015e4f1c970c7450e86134426a93c08fcf0dac94583c50e86100c16a87e7178936866d08282a517) (ReplayFast.packedGroup 6 0xf743a98c91192e1a9c1918c9a8ff3037404b81b90ff21d0c3a283cf241a49a494f93cb010207f43fb82ef00c602bc3ca886d0f9e219c1888edea53f0c4479952698ff20f3c79cc7430e8a483403a8eb988e23ccc1f583fb1e451fe60dc83cf012e07f404083b10ff21d4c3a18c970df21d1490687010cc232443538c9b0e8e3ae43714f2f882a039c2604eb98e861d14906847105663c8a3fcc0dd1de208cc17693cb00c602bc35dc79310fe1f6415f43dd85663cb204bc74303724f2c0fe808100ea025c3fb83dd27224c7c77b830507de0fac06e836707020fc47378ea101ea150c71c8645036a317c35d8c6487bb025c1e7808d0e8a1d0c1ee87f901960c0425092fb26b52b9e2368f2e8ff30f740dc80970fee0f3c03a80dd0ff21e1c17482f307d63b641fd8edc8ff31d143a1808d059600c424f84a30df248343808661279607f40408063015e1e4443e8785102e2bbc3fc84b1059e029457385c509f21d0c35486af262206d457047f785223ce21eec471263d025e1e7808d0e8a1d0c04b80cb094210541ee9391263e11b477c43dd812e032c1ee82f703721be43a18745079e48343808661011a128420a849d0fee1d4c573c7490e8e1d0c26086e3014a2b9c0da8c9719221a9c64d4ae78e862b9a3fbcf4d08da3d0a1eec1b90fee3c0a04bc1b901ba025c9c88f030ea61d1c1d6829d0dc64e1c779409783720f143c386f90e861d141e7920d0e02198404693cb03fa02040318747015e1e4443e878507ba1d4c3fb82cb0062127c2518097036a325c64886a719361b8c16787f915df00dc04a40978946018c057879110fa1e1437c87010cc21d1c3a180970ff20b3c05286e315cf2bbc57586a715cd1fe62388e3e8fef1d4c0dc86f90e861d141e7920d0e02198498f8ed70c8e0eb464843dd811a02043a287431e060b2c018823b093e3b54251929f0076025472343cf837216449e581fd0102018c06e83cf05c202bc3cb88590ff21fdc77e83dd268a3cd23fbcf510e8e0c0417b8f350dc63c443a986db075a326a1e7c59101ba06e47a893cb03fa020403a80631d724ce477e82ef015e1e4c3ca887f10da1f643d487cf24d21fdc79a83ef06ce0e049b883cf1d5d1fde7a883b10ea61fda9c3c6db19351fde3a485fd0fee3aba934c2ef00ea3ba49c38f3507de0d9c93453879dd208cc1778081270d4ce6031874301164d941658ee9004600c411482f30fce18f423083b29d73164406e81b91ea24f2c0fe808100ea018c27284511d723bf417780af0f2a1e5c43688590f9e1fe41ee935b07de0d9c9348ee906ee3c92934c06324c90f762c88f5103fa0bbc2c883dd1d5d3ae606280bf037216447a893cb03fa020403a80630e864d941658ee9005a08a411d82f31d9602bc01d87910f2a21f4436877b0f9e01ec13e817506ce05ac1f7937106d63cd20dcc7450e8606e4934808d241a137475c526983723d3c04080630e860374262926901960b8417e830706120c0c78a8eed1e6e3c0411981fb24a54b6e36692858db236b2934d269267d481e18d920724c949a60dc84e11e7b11c47a5465987f63caa0dcc1b9060e0bf417080cb017a16440fe80810e8a1d0c32c9269241a128420a847108ee3cf2934c0630e863c4477480dd099208cc929c0af0fce1e4431e887d0d9a1f7c36c83168cb306e4181859124d106e60dc933e866f01d41f783671e2219641718ee904664a147574325864a0fec92941b983720cdc2c8874909c213747a393ad26e24b6c2a185c50bfa316219bc33705da4ce42c881fd0102018c3a180dd099202bc3ca886d0f9e4e5436b863d08e23d1c1e592f91dd14e562c884e108e23d1a99bc17502d90cde2c881fd01020cdc9cb926988e24c1a19bc7431dfa022c9b282cb08e208a49ca41b9836e06d40dc8337266e4e8418492691e6d4e8673f807524d23cdc1f783eb06ce0fc471c8eb0a66f4e8499b8309276311c49ad5337a66e4ce626e933ea66f4e842c88337037206d403a93711e6a0c241f783eb06ce0fc471c8eae866f06e40db833724d23cdc18493371e5549a6040874307623c04045936506064e5c1658eed1e9e08a411d82f11da200ec031874301ba13143f380af0c7a1e4c36b887f09c21d7c99c8f4a866f01b49d0847126b60c2403a83eb266e16443a193ad011a137406686d3066e49a29d6cf3506124cdc79253a18b2206dc0408743076211c498f808b26ca0c0c1658229272a4e5e045874306060b2c018874509ba12829cac0630e863d1c77484e101ba132417886d7271b18f43f3479b8f3602ba9b9c3b105854dc673f85911cf94dbe9b782ed05de3ccc1e58f38a6df4e4477b8efb07963b029b6c86d0ec54c36760930ca4ab1d143a19254a6b71d143a18f331e6e48342c88f34a63f4c1c2c88f00a61b3bdc1778f38a5f711b420a8f2ea5bf3a840e98e5287b705e40b0407580ea0a741ed52db8e8a31cc63285910a8639f2951c1cb249e3a6a247c67b091d4a2e1e38220959f1d143a98591159d3b061768ec0858719ec16143cb8e860f2a7a0c2ed0762003c00881c1090e0b12358c5430c891aae3a186ab0d6233ea71cc17d26dd0f6e03a93910e8e0a5c16c43cf82fa4e2218cd30d1e9a13347a841558f2202ba055d32105ce3bda03ac0ab03de032406380630e8605541e7820b07b61b4c36c8f4100ea)) (q (ReplayFast.packedGroup 6 0x17a426f87da91f721fc4074007800e130c26384cb098a38bc92a4007802201d43a280070bd117be04582f70199123e046849c800f004426f84e30f0e17bc04081fb00c602bc3c9887f101e1f643c8887d0f0a136c26f809708e221847a388fb091a122433d80071c7d004604b808100c61d143a184711cf2200c2478f371dbe3ccc0fe8071241a3cd471787870fee02bc3c9887f101e004494f48038e8a1d0c26484c51c55123e0fd8e7908e2025c040807500c638bc3c380af0f2e21644198957091e3bb477887530bae17c474f448f8e861d14906808103f6018c057879310fe203c04b92fd091e1e5c42c88330f2621fc40781fb012e020497d8802a5fb01c404081fb00c600462038011271a1182247c3b118e63d6424792fc92af1d1438086f90e863d2c7a686610ea636a46398daf12ae1a9c1d88db31df60bdc96fc08b0662033273cc471012e020403187450e86130c73c8f371e6607f490684e11e6a1e1c3fb80af0f2621fc3d9880f253e003c0e083bb03794a7e24784891dee129c1678e3a9cf3130c23880970102018c3a2874303f64a7c3c380af0f261e5c43f8859101e20cc96f920d037e39e497d83b1091e31cc97ec7531e9d4bee3a487450e8e4bec3a985d709d6122468b9307059e12f297dcf4f1e02122416784a71c8939e62388063012e4a7c261808103f61e1c05792df1cf21e5443687cf018a101c00884630c7a09fa0dfc79310fe1f643d981fb010249544018f41037d39e63a28eed1de2391e3a98e78837f1e4c43f880f0f6607ec26180b9017e025c0409255100612241d884a3094a129c0df8f431c8e074402b80a6a5bf025c3a287010df21d0c7a58f4d0cc21d4c6d78da90d4e0cac6d9529f83f6130c04084dd09c23d1c77382f1015e1e443c9887d10fe1e143d987d9101e23ec24480071e8238fe77d82cf012a38fa47dc2f10102129c71f82cf11f63bea7acc7490bfa025c3a28f5b1d66200c2f88f58a4d338ec1678ef68dc318f437086cea4cf031438286f924ce05cc0b6819d070d499e0fd80cb017e02043a1802d01da03fc16581c1037a0ec496f42a78fee0c2403a82a69b4302bc9638160836701d4031874306120fac1f786d30dae0fc41b386d90c7a195c9338da11dcd025e04b874500ea06cc2f451cd836207c49918ea907020fba775c7450e863ae604684a0836706cc04b84df09c611c4799831100ea032c0d9809709be3ae2771c6db1b593ab69768eac9d930dac33d8bae836703740d94eb780de0be406642c38fb20b0a0d9c745012e01d494e81b2879702343a2874309421054012849d0e8e0be406680e723e906ce04b80750e8a06cc26185e8860f0c1c1e54e3387ee30ba717c743273d06ce0d982ed03f6025c040807500c61d14057879310fe1f6423891cd0586490c7a343198e860c620ebc2f903ad23ae031938c90c3137c2718f4c85870ec4176808105850c6618388ea8367025c0d9874500ea4a720d9c09700ea219c18c809700ea1d140d9939124d106e603a92e28367473417a81fb012e4a7c0d981b9012e07ec04082f500c602bc03a874524e2022c03a87450e860b2c114823b24861e4443e87df0f860bd47878ec900760f3e12783bd062506e604582f5010207ec03180af0f2a21b43e7879110fa1dec03a874308a20f3c77483b304fe0a0c114800506ce0dac165807b1cfa030c0dc43cf8102018c05780750e8a102c1e7927101161e4c43f875f0f2221f43e1877b0102018c3a182cb003600b4114823b1d6e00ec009807b049e03c40ba835108e611b47288eeb10c23b8a1e7c08b00c601d43a287430c8e17a406582cb04521f9a0d9c08b0102018c057809700ea1d0c17b82cd059e0b2c11481b325da3d1c3c9887f0ebe1e4443e87850102018c7648e3f00760f3a0d9c08100c602bc3c9887f0ebe1e4443e87851c5e00ec97d8ee91c66102c0d952fb80c61962717c79310fe1d7c3c8887d0f0a02040318ecb1c5e102c01b81b38366024294fc0750e8a49a623892431df5473604b886723990c669768318a39b01d43a2847124863d32401c79510da1f3c3c8887d0ef63c0c04593651de20f143c3807500c61d0c40182f70456197c165827d02ea008c016836706d605ac7404f3d86d649f279cc4c7098a3d1a577c2e705e23b62573c74306064d024a2c0630e863b9c77d808b06064bf2433c74500ea1fe627185e88cb3191c3f341b982ea05c204bc09703721d0c3a2920d1e7906e604b81b901b6251478a42c58c8e322a0dcc0971e9e0b1479b81b9012e0c44240c07505f619641f543dd83e23ac2162c1b9012e3d6c268808100c607ec17a80af0f2621fc3ec82c527224dcc78042c58372025c7ad84d1010207ec03182f5015e1e4c43f87d91dda0f74780867b076208cc16243dd812e06e47ad84d1010207ec03182f5015e0f7478a83f38db60bd4057879110fa1f7c1f9831a87bb022c3c9887f0ebe1e4443e8785012e0204031874305ee0b3c1658e45045200dc1e7caef012212040d9c1b30025025e04b81b9079e0f743fc8867256e4ec2433c1b9012e0f3c1ee87f905f23ce23fcc3b1053a1fe43a987430e8a48343a386e319361b6c8e647f985423cb21eec1b9079e025c3fc83dd011a1d143a180cb094210549a18ae726b50f763a28743241a0aec1e283b106161be438086610e86) (q (ReplayFast.packedGroup 6 0x36ae0bc807a8d630dac3584da781ce07b24a9c00700ea1d143a18e8f1dee02244a94da59c5e0bf405f84e108e231ae00380750e8a1d0c74989531df5255e00380750e8a1d0c74a8efd12a74bd40e7494583fe080c73f92e51d31219e76f87f70e8a1c0437c87430cc23ccc3238da4800f0374003480f80c6481a401c3f7184d1e962f48f3685ab1dfc16a46b587ee0b5233ec7450e8638aa1eed2eb1e2d075e261939715ce3ce20dcc0631c7d05963538dac800f001c26384cb098a200c433925481f70ec41b58ba6812f1d143a192e8800f001c07d8311000e1d1c07d86e308e2025c03a874502ca19f40dc939112a6075c1e587a483af03ec0dc9391261a0204031809708e2001c3a386e302ca254c0fd80af0f2621fc40787d90f6606c43a283dc837319f403a874503ae03ec3c381650102018c4a280fb0f0e020403180af0f2221f43ef8165000e1d1c37180970e8a06e436d8db318de0f2418d41b981f6025c23880070e8e1b8c0b281b900e219f423b92dd1e8519f60b280070e8e03ec3718471012e19f49c8930d12a607ec35a49538e8a1d0c3fb8f331dee1b6c9068daa8d6b020403180af0f2621fc40787d90f664e44003874701f61b8c238809703621d144ab84df0d6a254c1ee49578e8a3d3477d86db076231ba33ec165000e1d1c07d86e308e2025c0dc84df064a03ec0b287870102018c33e89459dc61fda33ec09708e203ec00387470dc606e426f80cb017e1d0c33e82cb0452251477883cb1dd925160408063015e1e5443687cf012e497c13e83670efd19f60408063015e1e4c43f880f0fb21ecc003874701f61b8c238809703621d1435a83cb07bb495478193a71e8231bc276848887971d1436d87531b6506e638086f91e9a19846d34165800e1d1c07d86e308e2025c3a287431e123c3c78b8e47079606e478a875302ca07ec040806305ea02bc3cc883510b61e5c42c8833012e1d4c2eb84f30d810f2e003808b26ca3b6417a81fb012e020403187450e86032c26f82cb1e2a08a43a987e702cb36bc3538db281f711c403a80fb06120fbc0b2831906ee255a0b2c00702ca0f2c0d9933d05ca2b9c77343cb80ea0c241f783670102018c27184e11dce3d2c17281fd248202bc9798efa82cb3c3c2708ae7060e06cc1e58ef281f711c400380970102018c0b280fb27220c6405584e309c20c947998efb015e0ec41ee40fb88e2059403a87450cfa075c23881650cfa0204031874301f63ccc76f8ae705ca3bdc11980fd91d64b6a07dc47102ca1a9404b808100c61d143a182e7015e1e4c43f87b3128a0ec46368c730382003407e80fb1cea31ac305871f1097192c22f884a9ceb195c4758ee6928b0204031847102ca0b9c057879510da1f3c33e89451df601c432b847708c2104c77c49458e860c0c57386d70c7a251233ec08100c61d0c06584e309c20c947738f3305e202bc3ca886d0f9e19f431e92850d9d19f6773806325f225120b2c6a5000e025c04080630e8a1d0c7848f0f03f648342708ae71e220c1c77993931db22bbc1198c6d18e623ac057867d18d61e4c38f887f0c961ecc42581c1110203f407d81649b4f1b6c6d34dab9e6a19ec6d54e478e8a1d0c9c98f1718da31cc3548c6e9b4f1d143a18db31b561acc6d34e3f819602fc3a182cb04524aaa6ccd33d07970bac76c41bfa4ce3bfa003c075000e06fc2618745098e132c262880324aa179418383cb1e8d315e3a283b10ea631ca0dfc00705f201d40df81fb2399075e2f48324837f075c003807505f20fbc1c0836707d64ab41e281bf27221d0c62b8e3e83af06fc003807508e2075c18c8d991e6e4bb47994d99a722025c03a87450f4b17a435ac7450e863d2c7808f5b241a0ec435a8f4e83af020403181bf000e0be4238936f015e4e4404b87450e86075c6cc87a483af06fc0eb80069b331e5c42c88330b82001c9c880970e8a3d643a98c730bae0ec42f88ea0926f129c49b41bf800e0be49c88075037e0f141f792ad239a0d9c1c0847112ae0a4462bc08100c63bd417780af0f2a21b43d48e75271205f4753495789c23c8a240c74518e6319c2e38c56837f11c40df81fb064a137c79941bf88e2001c9c88481012e1d143a181bf0f4b3bdc79987f7241a1e9479a41bf800e4e44240930d0102018c0578471012e1d143a181bf12a6255c1d88c6d18e619ec3598c6b0cba3d2c26d8f4692af3c0426f8efa92a71d147234481800e4e4404b808100c6138c270832508e23ccc77d83b105da02bc1eec79310fe1ecc3ec81c1001a0afa192c1fb03fa3cda003c075000e130c26392e31005001e4ab800705f601d41f580970e921d143a192e30bfa0f7474f8eed0be2367c6cc8953064a1b4c6cd86a905210f761ee82fb00ea0fac1e28743090238fe75f87f692af01d471f895703e23ab41ee49579c7e001c4ab829105f601d41f583fb1dba0bec03a83eb07f612049768f2289034a7c03a82fb07de0d9c3a485fd1cf2120294fc07505f60fac1fd8ea69cf3020403182f3012e1d143a185f11b3e36643598ace9c7f001c03a82fb07d60fec71f81f11d4d38fe4ab800705220bec03a83eb07f63b7403a800705f60fbc1b3808100c60bcc3238acfa58a02ba4abc00709c20bec03a83eb07f611c479143dd83fa0f72370c1d5159d00463a186e0800f001c00880750e8a) (ReplayFast.packedGroup 6 0x4d240e58085012e3b7c9c88ef7015619ec3fb80fd275e080479b816589c60c6207ec4c3099a0c1c7994097800e001491f809703e63aa204bc49d000a3c24003923f1d1e1d140448075039e040472b8179277a25543bd887d0f220b940428063015e130c26787a4800b127400380750e8a001407e939101560a0c0b287430e8a4834046847f000e01d4031874708e2495404b8e93260e036c0e78083005e128424f84c309b6128c05786e30cfa1e4436d83cb0ea621f46c888170b8613e2141c4dd063103f63a28005000e01d407e8165a53a251207ec49d15de1d0c3a28005241a023423f800700ea11c404b8e931dce036c97281cf0202254a01ec7430e8a4834003807509ba3bac0178415248e3a442368e92800b001c0e580fd000a4e4463592e51cf203f4002939118d61d140448075039e040424e93bd25ca3b04031803d1cfa397477e803902f2020c94680af09864f2c2f48f4e807b03f4002939118d61d140448075039e040424e93bd25ca3b040318085007a02bc26184cf09a2498a01ec00703964e441ed80630f2221f43bd803d0cf636bc729403d8f2221f43bd80631b5e398a002c47101fa127400380750e8a1e1c01e92e5000a07fc4a292431cf5001624e80fd08e21e1c01e8745011201d40e78101277a4b9475680fd0f0e1274238803d25ca1c1437c838f02ca13140428745011201d40e7810101da4ef49728063015e1e443ca887d10da1dec3d48ef908c200144028e6d1b563942002c08500c602bc3ca886d0f9e1e4443e87df0f0a001c0e5831724be1a9c3bf87e70506120c002822b06d6025473582d11c4d11860318e711caa375476c41658e8a022403a81cf020203b49728f410fa100f600380751d3631ac7458e951d263a1c04284d1007a4bb44a2403d81b6001c0e58063015e1e4443e877b007a39941b58165159d00f606d8007007a03fc725895503063a0a01ec0710116001c03184610cbe01ec7428035007a08ec01984131d21118603a8071266d0f6e73a8e80875f3c44779867b1e2d03f6430831910c20f6c43080750e8a17a424e8861075e03f404492e500ea4ef43a281cf020236941818aef00c6118476b88051cda3944776808302f21d849594461893a21841d780fd01124b9403a93bd0e8a073c01081011b4a0c0c0178aef15ce254c2308e490466020c031863d11d64be426787d31cfe398441a836b02f24b5a6d2caef0e861b5c32b8ee707b6254e73d89531cb52b9e72989531cdd03f6577800700ea1d1474a8e870bd2001c7498ae71d1208cc0428e8b01b6018c3a189451d32495c07e43af90c20c644308da525ca0f6c24e93bd0e8a022403a81cf02022bbc99f8303075e3ab67748e499cfa39744a9c36b02f249f21edc00700ea1d142f48944875f102c266808515de1d140448075039e040407692e500c602bc3c887930f2a21f443f886d0ef61d7c3d487cf12a639247368e51075e0f6a724c745011201d40e7810101da4b940318233002600e4724836b24c9254e3a2808900ea073c08092e51ca639bc4a98ed69b4b21840038e95063212740038e8b00ea1d142f480071d0e4cfc1818e890466133404282e701b6018c3a1894524a5218624e800700ea018c3a28743017e032c26184e309c203744a2886125ca073c0168101059602ac2388f471cf6396c042803902f24aca055d32101563bca4a9c17912a9218600387ab89c211c4749449d800e072c3a287431b4a12743fb87ab0cf61f6e79a920d0fb51eae24e895305ee3bda24ecda500ea1d243a287470e8621843d5939105f238ac635808d093a12847978eb68f57218400380750e8a1d0c23887ab011a48342508e93005e073a3d5c4711b4a1e1c43080750e8a1c1437c8ead25ca38ac1c785e90f551f460318e811e063bc40ff836b24de3be23d5c2f70e8a022403a81cf020203b497280070396018c4a28eff1e824c1c33e8ee91cfa3974119875306d605e40af87ab10b20c7c3e88c1d0d4e0a127a0c745011201d40e7810101da4b9400381cb00c60214268867b1dae394c737817906d6057c3d588590f2e02bc06c8ea09dff001c4a28745011201d40e7810101da4b940318f031eb63be404193cb0f5621643cb80dd015d3ab600380751d2631ac038808b05ee0ca40664e2b8e921d147154c6b800e4a8a4abce6f1c723a82430c29d000e11c443089451b4a1e1c4ab4861819602fc00381cb00ea218497684db18d619ec7a3495781ba130c06580bf00ea018c3a287431d5a4b940e7802d01da0404165895708fe48349838ee71cf6396c041836b02f24b0a4abc4c3000e072c0318957010602bc3ca886d0f523be433d8ee91cfa375472e4ef980c63a047318dd51de1255e26180cb017e018c03989571dae39bc042836b015e4b1c9304ead81ba130c00381cb00c61d143a18e931d3648349278e95059a0b3c0428e851c5202bc01d84a7262a025273cc1ff1d0239f473ac67b1cdd37561b58dd49c8f3c0c3238ed69c7f1d243a287470112021c0468e29097a24dc74a4da785e23b5a6d2c2fd000e01d43a487451b4a3a3c0449291039e00840808da709c21f6a715c0892522073c01081011b4f369c0664da581ba38bc00384e3128a138426180bf1b4a0bb40418063015e1e4443e877b08e2001c03a80630e8a3a4c97281cf1cf6040472d8daf8072))))) (q (q (q (ReplayFast.packedGroup 6 0xa4405487050df20e3c3a283b103663ba473e8f5106d62ed43a992431e9d06ce38286f903650a4600280a90df200f4380866100ea4a8c3828007071e0ec41488ee91cfa3d441d9836b17590a4603a803d25461c1437c800703670e3c0d941bf94b20f3453841b387620ad407dc0050e8637fc6f88ec91c4901d601e92a30e0a1be4003838f0e8a3bdc76b8e6f1e060dac03a845124861d14780931f0ea62ffa03ac7010df23bec3308e47075a2eb201ec7050df2001c1c780050e921d1c17e803d03963a3c74a8df31d0e3a24732806b01d20dac03a84e1019a021c0d98e3e80eb3a1c732836b01fa3a4c74c854307562e9201ec00700ea00f4038845109c24bb417e87050df20e3c3a487450e8e03ec07480cd010e12f40df8f3526b624dc71d41bf8e8a1d0c1d888e9120e243c481937109060dac774403d8e0a1be41c7803d257a03f407d81bf05623c6a0dfc0fd1c5e0ec426193010e9217f41539371052203d47748f471e9e06fc35842a78e8a2e9c2408eed06d639fa148c4c30b224dc47768eb101ea0dac0708ba9015e1e4c3ca887f10da1ecc3d481bb042e057a07dc7050df20e3c00287451bfe37c470691ed01f501d617e87050df20e3c00287490e8a1d1c3a18e011dee3bf476b8e6f00d603a41b5807509c2033404388f511e606ce25e848311dd01d6737874501fa3bec78085430b222fba003c075000e06cc95141b98e9206e20e0c321019906e62fe81b883670ad40d941b98e8a0ec462b8c670be23aca0d9c0050e8a1c0437c87431bfe383470c8e25076219ec63691ed25da19841628e14800f00f40d98e8301c2001c71741b39c5e01d401e84e3000e06cc0df81b901c23ac20dfc0e11d5d06e61d887490bfa164424041b381c23aa204bc00501c237da03ac0051c020ac477a403d807a0bb41758ede807b369c77b400789c24c0427184c3257a0014057800700ea00f404b8df305623a3204bc4e3000a025c054c2b51c19025e1b3800505aa47b41588f250b223caa01ec4c309c24c04057879510da1f3c05f82fd007a4d7c743403d8986138498080af0f2a21b43e784e30e0a1be401e838724ca3b7c7748eed0b220b5201ec4c309c24c04057879510da1f3c3c9887f0f66138c002803d0762025c158827d1bfd025e006823303823ba42c88eec80eb0acc200403d800a0ac470640078f2e2164419879310fe1ecc2618ef71dfa3a2477d8f011d4216442f885d50a7206fa002c075000a00f4003830507d60fbc1f883670702025c0549323054e136c71540a9800e4adc0024097800a001c03a830507de0ddc1f58405012e00140038075060a0fbc1c0836707d60fc49c88e2b06320a9c2718290812f00140038075060a0fbc1c09391007a4afc0b28c6a800f001403a87450e8606cc0468007039e00bc25080cb09b60fac1f783f106ce0a9a003c1b3011a025c01e80a9015a001400380750e8a1d0c7438e8b057a3a2418083eb07de0b2c1f88367006206e425042bd812e001c7458e8703660014188803d015202b400280750e860c2426e83eb07de1b4c1f883670db2203a0d9c1b3012e001415e8310866f21643d14319807a001c0e593250cf64ca215ec00500ea1d1418483eb07de0fc41b387f9054f1d140448075039e03b494881d125ca00f41538e3904023ac2153ce6703ee39fa0d9c097007a02a40568005000e01d403187431d0e3a2c0d9808b06020b2c1f583ef04524a820d9c007007a02a4056800500ea1d0c6358e8906120fac1f783f106ce203c36c87ab0da503f62718e2e807b001401e92b7000a03f406e803d00ea0c141f7838106ce0fac1f89391011a1d140d99291039e0c6471581d101da13744ab82ef052106ce03a8005036600f607e8097000a00f418840fd81ba001407e8075060a0fbc1c0837707d64e4415384050e8a0cdc0448075039e03b494881d1000a4cd41f7836707d60fc400381cb00e61d2471592ef26ea255c0f682ef057a0a4427180a5065e17f44de89cd09de271219bc00500ea0fac00381cb0e8631ac74482e3057a3a2c75f8e831cca1d2427184e11d3217f49588e92854f001407e8075060a0fbc1bb83eb054e101418cc745011201d40e780ed252207440029335060a0fbc1c0836707d60fc49c8806f00c638ac97789570172130c0419297015e393401c928c854f001407e807503670c141f78377000e3a3207ec0050e0a1be407e81b325ca4ef4141d38327520fec1c541b381b2001c74140fd800a01d43a287050df21d0c07e82e107d60fbc1f88367036602249729291039e0e2c0e8802d01da0fec1658d9912ad06ce002807505c20fac0038e8705ca4d5474540fd800a01d43a2874301fa02240e7802d25e2025c00283110506130c3a280fd011201d40e780ed2522074400292e5012e1d0c18486d707d60fbc1f8836712ae06cc26683371cf90a0e00280fd268a1d140448075039e03b4016929103a24b9400280630e860fac1f782cb07e20d9c9778957010602bc3c8879510fa21b43dc87a90442057c73340fd812e00141e280071d163a5474380fd09a20a9a07ec0071d2a0214002807500c602bc920879518d63a2443683090f9e18fc1f74097800a001c03a87050df20bec1f583ef07f635dc1c540058e8a1d0c00287db000e001491f8e8f0e8a022403a81cf0202395c0bc849d277a) (ReplayFast.packedGroup 6 0x100c01e81991dd23c447a88eaf00ce0fdc06f807d1e9e08341c78e7d26360dac5e586b90d524b520ccc03d000e100c07d8005033208340dc8df7056e3a9a0dcc7050df20e3c16a8aef03f602040dc83f701be4c6c242821b057e39b403292d50d520eb461a421b857e3bc20dcc7050df20e3c76c93ab07ea0a9a0ccc007080603ec00282911c0a3b6475183dd1e2e3c540338198807b001c20180fb15de07ec04080050e8a00f470c8ee91e223d44757806707ee037c0dc807d1e9e086c11d85e5057a1efc42c87970fca02bc3558ec48477130c15f421b9e223abc06f80810e921d143a18e4103d206cc0ea80cb153a2a5c2f286b90bd64a4a03ec0051c3201ac7578f5103f602043a4874527961d4c0578cdb186a1e440da887d153a1ee498781e90442039403e41b99e223abc1fb8f5108061d1c3a18efd076230bc61a86a90dc630c201ec007080603ec57781fb010200f410d8291037208ec74f8eb300ce4b840718ee2854f0eb45cf423b95de07ec04080050e8a0fdc06f82a71de237fc42b823b0bca0af43df88590f2e02bc976930084773bc438086f90e8e137c371866104750a9e06f83f703f6020415384d1057f019c92f42a787ee07ec04082a6857b17ac072804b00d6089c03ec17500f90a9e03392588523001c20180fb0e8a0a4415e83f7054e3bc442b8eed0b2224640cc42bd87963ac2153c403054e037c268806703f602041f942a781be019c57781fb01023d6c9e58591015e0af435a879506ce21b43e782ab04fa08ac76a4291800a1d147128df723da38841fb875319b5086e2018aef03f6020400287451c0a3b6475183dd1e2e019c0cc8f15043617a213fc06704fd086e0338ea301161d0c06584df05963c3c11480e10cb106e63a292710367022c3a387432549066657781fb01021d1438286f90b221d4c15e82d519b60e3c0cc8a17043e086c2eb80af26ae20ca01ec007080603ec57781fb01021c0437c8747061606e40d981b700d600f404380e5019a137c37193010cc20a441d882c50f2621fc3ec82bf04660b0c77842919e063a841fb823b8db64b220dbc0050e8638947008df70cf60ec471941b3800e03ec20181b315de0a440db8eec83732bbc3a183af1db23bcc9c98f17121a325c6178753079a0b0c78a887f0f9a4bb49818f0e81f70a9c0038aef03f6020407d8ee91e223abc03383f701be075c92f40fb800e1d0c1538303265e1d1c3a1808b06060b2c11d82df0452008c57781fb010200140eb80fb09c6033407283ab1c0903ee2018aef03f602043a4874506420eac07280cd09c217f498081b91d3e03ec77641b9810207ec57781b90f2a21b43e7879110fa1f7c3a1827f0c7a1b3c36c83b30797164415b82bc87673ac406f8ec4875700146ff8df701c6019c1bbc3f724bd0c863a487451d463c542c885fd0be2334c63383c91b3d0a9e15380c90e86031c99641b3800e100c0d942a7800e0a9c190432580d601f2190cefd07623c443a284031d5e0fdc3fc82398e8a309c61a82391e9d0c663cb80ae85db00143a28e011c0a37dc8f683b110050a9e1538ed70762001c76c874508063a7c1fb8c270b221fe477642c5898a1d9215ec7050df20e1c1ff82d4854f001c577874508061fe4148c06703f602040d983b104661aec0dcc4c5015e038c97b41b38e9217f43a28ef31d423c0407dc3f70b2217c4669403d800e1d1c16d4007800e07bc01e8e8f1d2a3a1c042806705e203ec9518e9b059a0b3c2688e851c520104253807501a63a0a07dce8705e2019c74a808503de032406380bb0e861b5c31e84c501f60b3c1658e29045206ca07dce95098a031c06487430dae18f474381ef01f6038474140fb85e2019c935403d807a03ea0d9c0d70fcd00f601e80051c320ac4792403d83661e1c3a487050df206e41c7803d059a0b3c0f482b5010200143a287431bfe37c47128df71bf637a4033836b09a201040ea80d314d64c5c2418a62807b1c1437c81b9071e06cc01e41b98366001c10682b5000a1d2471291ed1c4237dc62b8e01059e07a43708de8836f16440dc41b3a4fe001a07ec7490bfa00143a291ed1c4237dc2f88c6681f70014054403d856a001470083b101f5001e9ac80050152020401e8007059e0b340fd82b5000a38640028e2509a237fc03381b2807b001c3a1808b05ee0b2c16780050e921c1437c8747097a03f427184e1007a3a647498e8f1d2a37cc7438e29036e129c1c78e6506d6150c5e7403d800e03f427084e30e8e1d2416784bd0e86022c17b82cb057600143a2803d1c1a3cd49348f371e6606dc25385911cee150c68540fd8e86022c17b82cb00464b7c369403d810200f43a1800701160bdc16582cf059a4c0407e8f39052206dc1538ee91cfa3d1c7208f4f05e20dac07a854301ae1912153c0fd0df21c141c7930101020b3c3a1808b05ee0b2c11482cd054e03d415e8591064e0b5215ecf4b1da239142058041094e035c04a801326da1e22153c7470e9212f43a293711c4e129c61d8d1707a22f42148c005036638620dbc02d00461c1437c82b1070e05ca0d9c0051bfe37ec6f482f10082129c06b8075a7360252003c7010df21d0c003803d254607ec1928f351dbe3bdc3fb92ed0cf6198479988670c8e06dc645403d807a3a3c07e8944807b03f41924007800a001c01e92a300ea)) (q (ReplayFast.packedGroup 6 0x1fc03a47ab80ce1f9a3d4c067159d1e9606993168f47013419247a183e64ad23ccc2e71d89086e0f9821a8f2f07cc966479585d64c723c9c00523d901ee031807a837702040dd427d80ce09f204ac07f0129026603f80988583020c16041bd810206f2048c07f0121122e042848a88bb01a422e428180ce0a02142c06705090586032816082c701940b1415f80ca057a244c08509111236042848c812701fc049479190ea1fb23c3c87510991dfe43a882a8edb21d442147699102205231dc86d0c751d9e43687c68ecb21b43d0415590fa05522eac87d0ba91d8e43e880c8ec320043ff475f907a20ea3aec83d10591d6e41e88248e8320f440546ef90c62152370c863109d1aee43188448d0f221434346b9910a212235ac7fd106d1ac63fe881c8d5720d442d468f906a1f2233ec8590cf91a3642c87be8baf21fc2eb468b90fe1f12344c86b0ddd1a1e43286ee87871fcc1e1467d8fea0f0a009c76d002519663b480128c7f1d9c009463b8ec6004a2ebc75f002517563ad8012854f036403182a68b53018c0f880db030600e40e982a68b4f03d403292868b4b16ec91345a3a3e24c6a2d0d3450eb91266046849886c31c541b043638e2a0d8a24dc08d0935127e046849e8a6b1d0c344428f80de0a3a165c08b059514be389852e8a671d142d145318e861a32296c7450b4912863a285a6893b1d142d0416b80da05aa0b9c06d02e5029e04380a682db01b40b644878e2218ea242c7130a691206389853088cf1c4c29644658e2614ca231c7430d1511863a1868e87e71d0c343435f8e2a0d7a1b2c71506c90d7638a835c87bb1c3c3a041c9811207220e3c089038d073604481cc87b71d142d443cb80e2118a1d9c07108c9004623f8010876300144b44195832a4e8a1d7c41b23f90eae03791ca871f00147104379800a38721bbc0051c310c860028e14861700147084307800a381217ec0051c010bee0028dfe85f300146fb42ed800a37c2166c0051bd90b160028df28587001470642bf8d3e1d4215ec19505310ac60ba8298854f4e3c03d429f8c3e00ca14cc0ff02df01b40b7429181b625520b8c06d02e10a0e35182d883730b9c0dc423ba59e1f6211cc6a3096d08a6025806b2495072e0388466836f1cfc2c54199906a1fea07ed15306d64302008c0070e0a1be400892e50505004600380112662066203ec7fd1025004615a80a905620d9c008800705f60fec1f5820f000a1d143a191ed19ae0edc636401180fa001c17d83fb07d6083c1bc9323010a004416682cf056200146f98df723da37ec6f480f5008207540698091037a02be3c280ab90fa1ec2008c00705f60fec1f580bb06f24c8c15880051bfe3804175867b0022389203ec00706f200141588df0800f06dc79281b71e36001c03e81b7010a06c438286f925ca0e240e583ff05aa12140579391015603f40558f071d4e07fc032823881fb02149728e671ce208ec1fb80fc815f001c0db807d01520abc05741cf80fe03540208090836f001c03e81b7000a386414f8ee905563b2c1158f3515de4b9473e806506d609f43e5887d0fbe3c4475781b981be0fdc18941b7856e08a2057c40325ca025c38286f9071e02140d881cb15de0b542428487090608ec0ff81cf036e3a8c74f8e9d06d63a5c9e787d3106a1e643b480af01aa4abc07781b8836f07fc57792e5012e06dc9a38290836f06dc1bb8e351d76010403a41cfa5ca025c577823b01121d140e780ed02020a6474f8e9d1c9a0dac115804504fa004c9b087d285331d1404481cf020207fc57792e5012e0a4611c80971db2395475d93ab04564a0c10d423ba5ca399c73881f50473037c1bb4229810a06c40e592e50112001438286f91c1a38146f882e700ca07fc20180e31bee08a41fb9365071e497c24286b481fb4e443a18069124639ec07e83da8453021497280051c0a038c6f88df700ca07fc1fb82291bda03bc0bb82390412388426780af0f221e5443e886d0f721ea4113815f02c20d9c2e182d4847300149728df100ca02143a2929103a208843df88590f2e02bc26184cf0bd23882114c747268e0b6a10dc0ef02ee057a03ec00500fa0a6414d8e08837301140094199856a02a20b2c02f00321132054c0051c1101f600280a9000e4b9438286f9071e0ad403e409780ca019c736407d8362072c9728089000a1d143a18dff1c3237dc6f8806705e202140fa836b00223894268867b1c020b3416782f7059637ec6f4802d01a6010403a9247090608245ff87531c4100460428067000a1d0c17e8097098a02bc3ca886d0f9e0044142822904660b2c700401185fa0042003c005000e01f46f9829f1d1901f603e936b000d01f603e8403000e4e443a181991e223abc77e83f7076230d4617823902ca3d4435486b3186219ac616411182ce04420dbc0df01a638d20ccc00700fa100c1519391000a38141768165036d01f600380050372001c002819900fa001c9c892bd053607ec9c8930d000a1d0c7128e0109a219ec1d8890d058621fc3c98097015d01f600382f90e8601f4271939c80fb001c002807d03730a6c70641998536386203ec00727220a6c03e40fd89c20c1a03ec0051c020ec407e4007800e3a3400282b71be5001e003807c81f700149ae407d800a4d8a01ec3030dad001e07d800715de07ec04087050df2) (q (ReplayFast.packedGroup 6 0x409e038806b202f3e0c2348f809e3701b40358f1a9eb7051474e4f5982b6055c94d4f5188e211dc8c94f4f804a005431a844c9e9b11c48d04f4b8242146a787cf0f1e663d1e038806b201a3d0e23891c49e8301c4036847121a205f48944f39915213cc4584f0f9e6a0e9c799846f1e1d3cde038806f00d611bc23d8fcc9e6b3cd42b1857512853cd6454855b114d3cce06280c10bcd3cbe7f6817f1f293c6e78b8f1b1efe01b40358f2582ee3e5278dc06d1e2e01ac7d64f179e2e05f40c1904a9e2f416c0bc909e9e2b1a4c24d4f1182fa445a787c07123413c262d887509e0f01c4036806b217e3fa40be9112915f22bc22d88a69e071a841388df306b93c06339844c9dff0b943d54efd840a3b9e0cd816c815f035c0fe81d90b2220340578ee69df70bcc13f4ef98b76119a77bc01d004a00ac01891cf09013bd611f81ca9de713840e54ef1817202dc36b4eed89623ba620a84989dcf03c40ec81bc8b3b1674922442388461c32771c05b08951e5608581728cf7191c33d87949dbf1c548f94ed99db23b7c4c0812115653b7e08c812313f53b664ce8a4d02362d3a76bc06d25cd3b5643888410c513b4629784851d9714242254ec98e560e6c1ee4ec58dd60d5a760c4331d7f181c3144ebb8b6e17f275bc4310c513ace2198de89d63125425f4cd38d52181c669867e9d5f0d2409a83629d5b1a9c305867e9d531a8c05282da9d4f15f46f8483d811a022c41e4ea39f8e453c23691509d43021c04586a104e20b7274fc26305ad3a7613183648a97209c2a54e9b88164a6a360c08d01162074043802b002e1a543604e998d123a5e3ad85149d2b16f425e44618a62118434886d49267416c82981d520291b0622684be8d57021c045832f1265134626886c10d564972749c3d123b53a4627f85169d17023404485ad1d153a3e39392209d1b13f42ac85169d17141c2504e898e9e07a2743c6510e1906d60da90e292671a7416d48fd8d7618a2476c93311fa0f244764933878e0f444994e858c0e18aa73ec26305b91dde73e87769cff1c747424e7d9cfa41740ec902c8ee31dc444447779cfe43621b8c77706e13a161b887370eef1ddc43d4e83810e02242db81e89d03009c05d81728f231e444444e7fa0aa07748134e7d83a6075480b49078b8a241a73dd27b02bd091637286e90a91090e12182450e1939e604182e324b939de033822b0ba939d688d81d521d539c604284cf02a939be1788203261139b6115824e9cd704ec1b24e67840e071a732c71f0ead398e23b91969cc313841d94883910621ba72ec6311cb7479439a4e5792d21a0272ac6dd0ee621da729cb03077a2f12728c037094e024a726c059029d392e3e587889c934e2c0484e4781160c040664e4581b601ea720c5d70ef936860328da09c7f0174019423b85c60c4c11d937e85830b8c11682c09c774b4418b4e39840a041c0b94dff89b237fa1f2c20706020f926d3c5bd1b4d38d61de8b1e9c6716cc3004e2f94ea0efc6114e2b8d7220fa714c5f50ebe2232713c5b70c01389619384049c4304dc1af4e1d84c60d7270cc5b30ea138562d9846682a704040e3414d82a600640a64e118d521d5a706c4690a91382628384669c0b1a443a84e0189c61b526ffc41b0395334e314876d10a5113e3a18cd2888f111c00e844e9bf712c42274df780ae12c420a84489be71c242434df18b5a141c2974ded8e6219da6f4c6bd108218a437485149bab1c443a84daf8a0e11926d5c27106c5369e05281ec9b4b10fc2434d9f8e2a1d426ccc61307e535de2d78495093920e641c87369a1721e439b4cd78e2a334e34b875098db0cd42024c6b90e21cda62bc711057d2ffe30b861500652fbe2b48517022607b25e8c50709392ed634e875095df05141b14ae7827214ba571c3a308092b3e19786e294c70214041895292d321cc4294957864e0ffa4aac8730e6d254e3038682900f0c049a5400980ce201c982926d2612002413f4945810a13440aa4937810e07a2487c5af0941243602b80a6920700fc03280d311ea086c95c878491eb077404848f38c320fca477c5b703d923ae2d585b503920064053404b8096029a474c205020e071a442c6a3097d20ce04888330445043608681c6910307fc1b5815e903b1a4c40e487f838e4a3c087849c90fb13842124875841605b214fc621053d21b62dc886b8e261d42433c5bb0ea1219620f841d0e19218e2da84b681fb03f48c54861868a0d7242dc4c902a92166036820b0199215e34a853090ab034401b807a909f07943a8484d8d361d42424c73f0b192116107882a9087052c0a9810306b920f630c853090771b14066483781fe05ca41ac223012620ce98c87ba905b1064226482b861247ea412c4df076520763098530902b1d943c4481395c6088a407c41309be480a3fec7fd024920362548092901716e429748058826480a401c0310895200639f85888fff1c3c3a847fda5721e723fdc15525311fde18486d48c7f0cdc31f47f5841605c23f9c4e10bc51fb602783248fcf1a5c16c47db81fe05aa3ecc6950ea11f4e18483ec8fa318dc22647cf8eba1a223e5ca3900f50a9e0f881d300720a9a3e4c6370f8f104c22644198832105c38647c580f649ec2d347bf8b7607a23d9c0d500821ec21c6d2bb04f90e161c286ff07191ec603f92d280eb) (ReplayFast.packedGroup 6 0x1ac0128015127a11342b685831e6e40248cf90d1055a390433882b312be460c27482e50f4244a27bacf0f1e02258420685791152235609c813f11860f0446a4f3780e201bc79b91629c8311ec8a2440d9e1e009400a90271c821034316c939089613b47ba440d9c821034038806b1f0601b48278f0f0c5a22a40be90608c5b3c3c206807100d63e0c83e847b21221cfc7208961112a11dc06e902700de41b403081751f1210fc4a1862d12b13e26038806b1f0611ec848873f0b053dd6338895e9c831034038806b1f0611ec848847701ba409c72c909300da413c16685f720c205f46f5864300d601c47c1806d209e4244830817d20fa1cfc037906d116639042c44f5990e21af428d4e41911e018421f88a7115618b638d873310e221bc4208827048a152431685030a0a00ec1158e410cbd37ae038806b1f0611ec8489027004a0054224844b0afa2294276867111611036238840c8c8715f479c440d80d63e246f5806b00de3dec0368f731efe03147bb81f31f223e1c81384c708d2038439f840d08b615042a3864312ca103c03f808501023d747c28f750b3e3bb24b2c06b00de3dec172864985663df2321c06b1f0e3dfc39f806f1ef608ac11b82351ef220fc43786370c5a1ccc4b2440f83e61eaa11ac237046a1a1a206c06b00de3dec0368f7300c2224c4a6840d1eb20bc41b593090c8a4c1400780f701f2117432486432051103632382f326124c1422e800f081e1034322836d06d240a63998fd18d0e21ba7c8c17f0a7a229a799c46f1f0d37ae0358f8900da37ac16681a91e6617dc2be8f39204d3d668ed894e9e6701ac7998f889e1f17ac0c8496f804200540a7814b12db1c548f447418e8221e24a2c2e500c24e6492e8eff0bae49b4324864301ee03e413e86871eb221bc39988b28f4b02043d2493b873e0542471c03725651f4685e817d22211a66861817d22290cde01280150fa10646780807100d6064419b8fe908f63d448cf869920fa1e0629485828d330cdc035806d0226069c4b64337832201c403683371e1e434a19bcf0109e613d42758191057e25bc4b6893b0b0605d423b847b09ce43ac06280c100e20cdc813909320c214942f0858f0d321e04007800301ea415c2cf908f09121f2c408478180e241843c0865f055a419a3c0c58f03e601bc038906d018201843bd8781257202ac346888102be06f4110908706ce415c1f887d30b3e425484782f312891a66389807103a23e4480d81d520ae167c34c843f11c612f27c8c0b3002a029c7c7c4b50ea10cde78084f309ea13ac0c882bf12de25b449d85830a2605d423b80c1016601c40108015007203bc787912b237e14742928815208a0cdc0e881d3014e43d4258849d03910cde037807122ca00e409383370f02197c1489147054a461240ac1dd10293c3e15f8f0109e613ac0c8896f1276160c389847708f643ac06280c10bc2141c2d684650d3210fc7874699804a005434c844a9e8f3d1c86d81d9205d3d1e0ee81d3205124ee23b847b21d6031406080711e923d1c8de85e1127637c42d78f399e9e1d424b7c0c501820afc23d896d03463d1c2f084f309d606440388477237a24ec2d78f4921d63c044b78f0f91c61d424b7c0c5018217842d790eb0d3124ee0128015127619c4225496d857e11ec0c884eb21d63c0406280c100e2162c7a48f471e821784452902d2445258e0be91208d331c443a8869f0d3224ea49fc6350ea1246e038806d214205e483048e38d3625b44b789630c0e3b5439c48c98e2e1d5244cc49507e50afe0c8806b00e23ccc80542138d460294260419189e63c04237846921b225bc39c88710d7a064449f921312950646238846f00d606448298fec832313cc86c819107460e7c48d83bd11c5064678084f321b225bc237873910f21ebc275893b113211a423884e709ea01bc0358f39042606447e89001087e19dc15982ad0c7a3f8c7e182e504561eac0f98fb483233c0444c896f0e7221e43d78191042701bc036806b1f223e5c0c7843f042619dc15982ad0c7a3e4c8fe8f8e83233c044b7873910f21d7c91b88c90b721c4c3d7889921d601bc0358f0f032207cc8f88fcb057e481e33b82b3055a18f47ef8fbf23fb08ac77f51f1a3e2369a8fdcf010b0547c60d185290b1947361e49232a1b311a4238846f1e020314060806b21b240047f39003239a178478085070b5a11948f6c1a30b153c1e06280251e0d4736035846908e211bc2c19000a397102c24451c5818200848f481c8a1b3009400a90d90ce2113286cd05508de43ac06280c10e2643647a385e1231716b43a850eb818a030403587450bca0e3a86cd0550a4a21aa7b0cf611ec607647ce4f6183ba074c7b0505388d211c4389806b01523f9c292905320bb1d4482ac025002a1a6c31a844aa0a711c4234806b1fce14a40368f951efe15442798f0112de1ce443c875f20ba3ce4787c1770be920560498815024d3c1e34d869109353c060358f0f0e7e3c042bf8f0708e211a47f385291e363ce433488ae9e0f15fc39f8f0720a93c06038806b004a00548298fe91e023d42829c06b004a0054238846920a524a67a88fe89237246c279892892db1a6c34a896ca1831814314505d80d601b40d350558cea3ce2829cf011fcd40b64548f3909d61a6c452502780e2409c23884772115)))) (q (q (ReplayFast.packedGroup 6 0x1916322806b0152258a34cc0f70ea1191603580a901ee0bf40008071004a00543a78525089216d42d784ad238a1914238919d21ca16444a885f12225191603580a90e9e009400a8525089203dc2d791c5095a16d47f58fa10b2225442f88fac881b10347f4847923251036239846b1fcd0f8638d873686b71dd428a42fd85fa00042e08071004a008400a835b0c8a17fc20683e108f644a423b8f410be246f4454852b089216f449d440d8b8217fc237847108190bf600085c105fa1a6436f87810bf210323c0c46f0dbf01c403585c100da40247cc85ed0a7617e44a1469986b611c423d80711e6e1704036918321a2132417282ad1c8217e489485f1112a1e82322c0710c8a11c423d90908c8b01c40358f331f050bf6000807100da01ac15982fd00e201b40358645233e42fc29d8181035a229a322c06d00d611cc8618543035a1a64453435b80e20d6c238847b233d1036036806b1f6a3e6c2f8854312850f86038806d00d63ec480485f31f3214ec4a140018c8a11c420687810002191423d807108ee0f848de467b85d64bfa322c0010f021034038806b0c8a402423a83e11ff91916035846f08d240041f0c3e10c01190644183e888b318d4351844a87c3009400a852b07bf16d4224435b80e201ac7f4846f1fd90bf67f48f951fda3eb40d68f90850b0c5c122c68b0fc108ce172822b00ea025422c8789257609fa07bc025002a1c4c388844c80234034237900a800322ac206806b004a005407b8001071e3fbc23481a31e7a400a000c40d0f0222ac07b806b0bee11a400081a30afa02a47038f391fcd00060358025002a004400080a91e7a3f9a008c06f00d6009400a82fb1e7a3f2a000c0c5004a00541198001050a14a4224896f1dd60044003923d04890a16142806b06161d42000c001098e01b403582fd1f2e3ebc39f81f301c20d6c1ef8fd4846701b4035823305fa3e5c7d781f301c21cfc263806b06b63f5404183df8d42481c36f8f07200a19ec7ff435b80d61a8434e82d3240e01fc7b542fd8a523d3a119c0c300d6008c1ad874305961cfc11982fc850b008400a8715050908ce11982b3048908ce1198083098e154406280c100da01ac012802101c60d6c1768eeb06ee491c991840b12890d6e6cf8021002a21ac0a742858e26053a008c0c500de01ac0128eeb00220dda122c06b060e380c3a840f98e7e068c2c440f781ee22ac035807101f2402a0acc685059503e606280c10bd103de455806b00e23fa439f900b1f6203840368f9903e601bc7e68061127a05644a6894f0e2e0fa4438886f23ae1d643aa82f106d6132c3229309001a03dc07c92bb08be190414241598aa201ac455807100da3e640378fcd081a3fa40d18fb103e6038439f88d5018603040ae815911ee091449682b31fc20fdc1f58ff4848b01ac03883951fd1056603588ab00e201b47cc855100de3f342068fe903463ec40f980e10e7e23542c485291ffa1c6c399887710de1b848eb8827048a1524281806b00e201bc7e68fe902b20b941598fe082b301ac038806d1f320574805893d01c207cc7f4840d1e1e0184010801502b21d6447c896b02aa1ee41ad88e7029207441de822486b705141c888cb042a24ba0acc06b00e201b47cc815d02b2402c49e80e103e61034787806106b625ac18c93b907c20f7c1dc821511ce0514465496b899613a432589710cd625aa1adc06b00e2402c49e80e10eaa132c1ad493d80e201ac0428081200e167c7d2435b80d601c40368f9903e601bc7e68fe900c2055498487b9127a0d6c7e08049045618ea49ec06b00e201b47cc81f3004200540a481d107ea089246ac061111e22cc45388b50e360fa443791d7104e1d643aa854905e20dac2658505258522ae23b80050f0210347878071004a005462b85f71156068c2be8f51089a3d3c6ea48ab881a00140388025002a22ac79e8f50915710343c08f0f18ae41142fb88d5000a154449e87130af6229c3a888b30e3611c4399887110de210441382450c521a84455493d81b20014038806d004200540a7814b0e2a0d6c0e887511e9e11c4866914103e624f2822c00500e2009400a902d1eea40be2389112a05b11c48904c57800a009400a8c57224a40b479ec529089a3cf4224502d8346445a7bac529089a11240d18f3d8d3e25ba62bc8d500e201b4010801501b211c48df91a121a614a40d181f3029e052c1ad81d1127a451a4b1c025002a113462b8448927b204c32f48d5800a0094010801502ea2354294844d0892052c388869f23d12356038806d08e2258a3c0c93d1e0210343c088d508e201ac79e8f5988d23f9a79ec93d1e0247b4206493d91aa11c449e80c5018201ac7ba85e7201924f646a8f0f1e022584035893d0ada3d6479e846920013cf67878f0112c224f42b684271e793d667878f0112c224f42b688d508da24f479ecf590e7123567878f0112c201c40358f3d11aa24f42b691fb1f133e2480448d5a05a103479e8f0f11aa22a4038806d08ee258e4b190cca05b10348168f0100e201ac8f68fe8a05b01c4035902d1eea4022816cf3d00e23dd47c4c47723793cf67878895081a0304038806d00d63e242948f371eea40248cf90d1055a037472082b323060b948948f4103e61e5c3d088a91e7a0d9c26583a323621f4c8e34f899e02258444a807100da) (q (ReplayFast.packedGroup 6 0x1ad6035806d1f2a07cc0378fc700c200843de930904460bc40e881d311ce3f92324c0af0ea1139e01280150966139a31ac47100111266100854302c10a4611582e50f6602441f887890ece4aec736827d06a20d9c1d4400d8402057a004c071001a444c00482b3221502ce289844880130004004800d00e202cc089891b00de43fc14887830ed60b9406d83bf062502ce038806d214203bc089891b00de43fc148877d0d161e7c01c81270a2601bc03890ff004a005423b902d066e113432490f8801b0004004803900e201bc03681830166126431a80ad03e607d485f90ad216e11dc23d836d05224334868877b0efa1cfc954879f0d161ad42898127001a03cc13e8e7f12c215f445946b580da01c403790ad004a005419b844d214e1926312822b04a518d600480010306036401c836d0d691266059800901b2000401c807100da0db41598499217d0db62f5836c816700840e880c10002002423b81c7016517de01280150b5e139e29284488167074c0e8818301b201c4059806f00da018400a8f4721be439484d90ef014e07cc25890f30566021426290e105220b9492d449983e61e6a214c71b0a921d7468543df86da230a175c1f301b21e6a004c07100d600040048fb105d617ac035807100da3e640f980ef02ee058496587bd1c260c8406080b3002a038411181d103ba074c7b68fa5014e23ac8f942eb80d601c40368f99000200247d881f301de05dc0b092cb0f7a03841b6822303a207741758f6c86db17c40c842eb81c201ac038806d1f3207cc077817702c21eb43b5920100de3f3403082eb1fae0db416784f309d23f8444a82e506310bae070806b00e201b47cc81f301de05dc0b092cb0f7a01bc7e680c10042020c1758da109ce088c0e381d31f490db6037807100d63f341678fe105ca037c18b423783ba034c04940478352229a004c00100d601c40048047201211d47fe80af00e201ac7098321022600543a88f4f0c6a14bc8f18ed0815f009400a85b307bd011e0358071000201b47cc804702ee3ec2023c04700d601c40048fe9100216cc03580711c260c843a886a3114a13b445890551e0e3ff42529006808f154403580710012000406280c10166009401080150afa160411b85f70b5616d42db900b0392112424c80a71f4a3ff48038f6d008e02ba11bc00100d601c40048fb11c260c8405980150bfa1d442e08f4f1ffa08dc0e881dd1eda1a8c05342378002011c035807101c201b47cc81f3001217ac077806f1f9a018411187bd0eca4b2c093821b09fa10a41b4836d0a9220a43ae845f10f208dc39c889b0c7515162da884c8a7f077441a447d807e034c40a40138e0e1192004c06b00e200047f48009074e01ac03880011fd201b47cc864920123ec43a085f1112a132429f854501c207cc077806f1f9a044c2c1896108fa109c023873310de08d4009895f09da24e42dc84650e0e23dc33b863d05663bfc7f048f78d3e0ab42434013912a018436c80130ce22562009c431085613e435880128e8301c4035806d1f321924804800102260314060900b1e0206442f0858312c2141c2d6871b08ca109c23ec7330e8211f2324c53b0ab615847808960801301ac038806d1f323cd4804858b1e023ec40bb85f111510006324800900e201ac47b8009000124be038806b05fb3ebc2348fb08003409c17e81a3000206da496c4691fbd23e61598faa80031924004807100d6000447bcf591fd1239e7338fa080030bf400085c1001217f401080150b6616dc81381a30295232e036806b08d23e5a455c5c1018a0304036806b004a00843a282ed1dd6491c2a18793128121ae7e6881388d23f2a3d0c36b0f2d1e6e0be86b5902601ea324c47708e2002417e800100e2464c84586b50c911dbe31e86768d6b01c48c9873f2116068c2e085890a4e17f2324c73f23d91916826817d20bd17662a188a6859b0b946d64009802a0094004844b0c6a0bf403584490a520b3407cc5250d31002632282fd001214a407c400b80de01ac0708fa8801300043d084d30c8a01b403584711ee6150c004800b0be23dda005c06b0bb218dc7bc896500da3dcc10084a300c2002c27b80e30c9113de3b784f8801713dc00545d980fe02147ae84b11f09002e035806f1ef608ac4b2806d1ee60804030879b0d6a17643d586d9018a030c035863d0d5e1b547c540098f4211c4322806b12ca0bf439f800100da3dcc2a1820100de3dec2698025002a113443586d909ee19dc31e82ad00123de422e822b00161eaa435c52500d60b3407b905d12951e8632282fd000201c443587a10be241823d0c07100d63e0c465873f00da413c10084c901ba01bc8368061004a005447388ab26121e6c95d86b10f42112c25184f90db219dc31e82ad04fe08ac83347a18c6e419c3d0906091cf01c40358f8311961324036904f004a0054830817d11ce112c6f58637112a1e8483348e780e201b4827806b1f0605f4465820101ba170403084a30b5e239c80d84b1211e127473885070ef60cdc32f906691cf01c4036904f00d63e0c465820109920374030803700e92356115827c919701bc038906d05ca0acc83a48ab818a01c403f808520363bb4847486b80e201ac190864505fa009400a8f748fc31abc32547818d5e0f34732464585fa01c403586450a521b7e7bf847120f9) (ReplayFast.packedGroup 6 0x22ac2f4838e8f371a4c6cc410f8412043a3bcc4e30e830c0c06646cf878a100a366c3bd0772240235ac6630d331dd48ea466382423a32324c57b07b9190e4b487368c6b1c2c1c5462d82e220dc0d745f789ba0c0c34286d08bb3138c2cec20f0bc9157e1dc83b7132114fe71783b707762a2a292c3b707762a32273c55709fa153222cc97b0ada262222bc5b30a5d114e392871b0e42377a1b6c03706d9043e087859c881f01ac072882a87cb4a040b1404b81ca012a1efc5070a65018638b8060871b195c779436d81a2392403d433789b6167c2f242bf820e4c9a13cc6950c3e124c1f942338b6e2ed207bc0391c8901be36680cb0d9d01b634587cc808f15642af85651aa500960288324802b1c643028ed50e69002e7e887348013191c77d40018012002c000847100da01ac2378f9a800301b4035800b001200042388f8c80030024238806f00160024000811300da01ac012801501ee3d7c0ee8233008e11241ef852503d908ce000800b00da01ac07b8f5f03ba01bc08983df032316f40f640f7801601bc004804706da03dc01280150c5903de035800b00da37bc004804709ce0bb47c7406f801600240128015008e1164036800b00d60bb4004804701ee1922023c4711195002e0048471001500862dc846480170004010800b02ee24ba005c00b008e002403781910b1501be005804704f201bc39f88b280df002c01080470aa20024000811300e201bc39888a7115e16242a185470b66119439986fd0e0e21bc33091d70d4a1d5445a41c989fe14520dbc6f90ea106462ec8f0080c31de43aa4021801600240008025002a00840bb80610896229445784ed0cc622c2030c001004205dc1b680e103e6128c057806081f3077c11140af807e14fa030c04704f21cfc0058061087e1622030c001004205dc005804704f21cfc459836d1152223c0708009098e11c42a880ef004a005422685130d6a116c22985470a821ccc43782ad00c2011405780f91cee1e740ef812681f301bc0358642815f02bc0f980f700de01ac8fe82fb1f1e3d92030c06f00d63ee415982351f760b9420740218016011c13c81b70042002405780f700d6009400a82f90f3601ac2388f63096a03dc057806b05f21d42010c00908e2002c023800104f201ac047803f01ae00840db8fb3094e018435191f880c301ac0378fa900c2009400a844b114a18dc7d3819111f100860e48025018a3bac0238279001603e401041c9818a009400a84af1e2a112a0c8c22b05ca0254119878902b60e32010c0f71e9e0094062808f00423bac00a8741089100867a78025002a11248fc88488017011c00080ef04f20024037806b004a005431a83e501ee07243ee800b00fe023c01f80d700421d3c05785250bee112419b91c5094616f47b083df01263ea47d98fa70f0a102c73b40218002002402382790c6a07241f2800b01ae023c263806b056606442be845710263eac010820110990646012801508923d3c25e4021808e18d42be82bf1101002e004800104f2011c31a83e50392131c3ee806f00d606440058fa91f9e3d941b680850042190e1598fc4804301ac0378fa903e605d407780210c8605846d092cb05ce1ef47e4822303a2074c7338f9e8c87139c035806f01ee031406085431fa6190c2f3419187ca011c0c8857d04f207247a780af0fba1a620c8c009000209e431a81c9098e05d4077806b10523ecc0428881032213d410085431b420b9447c48818c6a002403580c50182250c2a185e71f6d115e0128015094613ac2768457089520a600483e5004a00541b6894308b6256c41484a309da112c331895e905300041b689390226077c6d383de895b49b413f41c987ca011c012801503921124225857d001212b449c89350a860642256c4eb09da115e4a1895f08b6198c4ad41c990520f9425880470c6a00240358025002a072403f8f6306da22542be844d1126116c333889683930f9425884ad094618d4004800102260304035802108ae3eac7b184c701c6213410081f91f6e3e742cf81ed0391213601f806b00de3ea4172806100e9115e1f284b1094618d40ba800101de0024060806f00d6018401081f310263d947b384c701c20db4172880108ae150c1118f7103a23d842cf81c8902707cc0ba8001007e034c1b6853e900307cc06f8da08fbb030c0609333000d0f960048635100201ac414892d05ca09e449780df03e605d400080ef00c20f941b6822708ae0e8c44843e580d618d44148009125a24bc1fb83f110020b9406f81f302ea0004060802108d20db47f983e5044607440e981c71f451ee69bf87dd1cf10f960f980ef00d601843de84572596020c040821b1faa3e8c1b383e488af1ef43dc92cb02aa115c0b0480180de01ac409435b8e7213fc1ad453d88b609fa023c00908e20004400800902f614f4089806d00d6011a400c80100d60004089806d03523ed4004846906da400445480af0c0120a61598278902b0ef4092480180d600040bb8fb484f300040898f1b04f11e6e49f844a8e8312b43a846b58afa229a13cc63500d60024263800100da3e54077806f1f8e044c06180c100c2069c7d6888f03e603841b686b52596220410d81611fca0d9c229827906321a3411383f107d909e6447806b00da3e54077806f1f8e018417282791fb618ec02282a91f79))) (q (ReplayFast.packedGroup 6 0x1c5c38e8c1ca3f738e40f3468385761a0a8f8c6db09ed1a0e23f868287db02dc05a83eca3db104c1e551e58c0e19fa8c1c5cd2305478e7ff8732a38f0e7463651c582ba430a8ded10b06b946163548e552455460e2809216929f1a9c4a75165a6d213e28a3c5890bf545161d28404a2831d6c90851258b7614ba890c55d1a7d3eee2138fba9afb15846be511f88721192441c7171105447617380e324bd214e9a788531111152e2a5886ea22f162c297510b84b209a401950ff8b96172487750f9874631b287ac71b0e3a2fc2879c3bd15fd1db63b690de8f730b8c3dc50ef81c61b6c1748dac9f071c747c150e18e664794742508790821af474290e10a2d1a26393833b0d1136666cc90871b8943ae0d881e69c5338a43ac50b7805a42da870c11304920d8a317c4270c5d35be2e285c71add281e2e285c7140d24f649e90df8c0e1a02211c4dd08463ae286dc1130a35436620c844a8eff14042e1877f270942de0f381e9215b014c0a750078e36401a5adcb5b0941429e2c283dc927713fc1b18487022624ea7d4c10b02dd16567d48594a143136c247509b88fe109c25b50958aaa15bc50450938ab615d44fa508f8a02170c90c508b8d521d5a843c6a71b7d41d605c85e6a0db136c24d463f885e484a1a1c343068218fc0925067885e072282ec4ff23b9415600d80310891414e21d84869caf395c39a4c078ace301a822c6a923b540a62b98cb4a04f409c5c0856716ad409e2b9856d16992f862b68be0a00f182c3538f6c9aa7354c2b38573200d011e6a985670ae6280c0238d469aa7354c2b690269aa734f42b08d52a04f15546bd50078ab6351a7ffc7170e3a1c6460a4fd782da0e127eac61704b6121a5bbc60b0d4e1a025adc4db0bcd10062008b770b862da2200c5c70b8a2d6a152c401054a100a7e9c5790ac228227e8c5ed0be6447a7e7d11d0be246e27e6c089010e07aa123c617048d3f2e38e871b17753e8e2dd8fa308cd3f26093927904453f1635488c89f83019496c4fbb89f6119a7dcc5cd11913ede72a83e88eab17343aa4599836216627d9c5c7246d20c622d87e08eff20c43bf92189f5f105424f4fa98efe20c24aac5c512a93e9e1e6934e8c3b1cb430e870c9f4b17342e28d7a9f47119409c858a9f3f17346b94f9da3ca1cca7c8c60b1ed93e3e06f91fc959f1a745674e5b9cb63afa7c5c4331f0b3b0474bce97108d02762de809c9f070cec8144f7b886a37a27bcc3bd19b93dd608d89a49e833d044234f718b8e1d527b6c45b0ac21cdc43b86e10c952ed63ae875b0e4213f42e38bb49ed71cb41c54f67877a29327b2c7190e693d8e35286e288471084211405580aa029a7b0c28d0cc13d7e27e8a8c9e9f0ef45254f418eb6146a79ec3bd15293ce652183bf16413cde21a92109e6b099c16c4f3387820ee445d4f1ba6f2030a78ac219042a2862787c7030ea13c1e04691cf08ce14bc20a8133006524be4978a929e0315cc2bc8a189ad708644c24839907217d24aac5c71ad5214e38b89548edb214c3b68ebe9dfb00b401782cb01963ae277dc3011ddb081c1f549618772258276ac02f003a053a768c3b716213ac60528ead8ad22fbc39c4e8d876e2c5a4adcb13076e2ca24acc9590772256a73cc3bd1cef0ee46134e71877a32f21abc33b06ad39be124894a9cdb048491d4e6786560b7a3abc723079a1d5a732c5cd16b92fbe2de88710d7a2fba524c3bb1491002e30587190015398e3ad88468c871c643218eac9c93293c1df8b2c9c8b37ac439c8731111390621384869c1b383449f4dbd90e21ce249dc4270a3123e66de893a914f229c47c4e2f8e7e3eb26f5c71f0d5e1d526b2cdeb1ac938361e083bd153137ae3578d5c9b7b0f041de8a9c9b43441c2f891749b331aa43598dbc9abf1aa43598d5e9aeb17142e38d3a9a17048c090898a98af1aa43598b8e976b383428a4a518b9a35d2522cde910e125c602e844c92df0f0452d496b9cc63fb24b2c4dd0dc5258e91c851a92c30ef4619462d8ad2146a0d6c62d0359030e9bd8b2e8047008c06182ca92bf0cb416f495b877a308a4accb0d076e2c8a4a8c6a71ac5220e4418736929f116c325494d8866484a448c8ab1121252e19382de928b475c49a49438eb61c6c68549418d52492249fca53077e2cc249ec6ef11161d5a49dca57077e2cd249cc44304e709cc243487390e60fa249ac6af1cc922564548894925f085c4ee492d96560efc526491b92360f041de8a8a923729141df8b2291f329441df8b2e85ff087c4b9424184820bfc16548f796360eec52948f5843233f2475c3b912ed0ca619482de91cf230c1e088cb877229ea461cb13116b0eec52548b387720f0453a48b1948a0eec58648af971e1acc5ce48ab87820ee454048a9877a0f041dc8a70914f0ef41e08a96914b0c0c369489b8e2e1c745834897962a0eec5264895911e224e1df83b7147d224658c83bb14a1223e52083bb161120ce06988328f6303543d8488181be23d2057c0d3015d1f8638f87e0909b019c73744e78e36139a207c087081d21260208094905716bc7584829807639b2406c0d71019204e01f88f4854f060c153479981be1e6219bc209066d08de01f82368fbb16f410946c18b6a1b023e9c1071df9086e1e69228818b083c3e940c180ca086a035c0c100d601c41908745018a) (q (ReplayFast.packedGroup 6 0x262e4c58adb042a288a4c5c21f0432262a552c2290571250e34e82d8918b125448748c18d7a198a445c13f06c9214e4a192108f231574429412da53e00cc096835e87ff1e443ac43918e861a543ff433995222a9419c8ad90cea2b5c5698327074a0ffc1e2893511160e443398ad086732a945698a9106721a7456b86af118a23048e3839523b63d9453283d907ae4c6a8e3c69d238e2b5a552c66b06722b5c3368ad90e2e199c56883e910e2214434b86a315aa2a943548e5b094a47928e3c71707d221bc8eb83270d2e0ffc9218ad4a23b259436283f291971324101911c87c70f8c1fe485f8dc2222a1c8c6050d761b8498843399522217c43b886f0ee6475c19c866d074a2b4c33a8ad70d5e24d48e386dc867329ec19c8ad115b20e448ed867125862b5a1c8c33915a22a441e88a650722232a961c6af0cce2b4a1c8c26b0721471e1e292c2918f125c24e43399522471c56b8ad90e2e217c43787eb23ae21dc4638001064e4c544a582d9262e2b541648a7b263a476c49a83b90d4a2b4c525861911e60e7470e886106ca0ce437f834914ca014c1b7803304ee106c330531d95220f141e8936714c94c6e43791d710ee1dcc46492f90db94c5e35486eea62b098c465530f84060f5c97c51c7a38e232e4658a4aa28b1a94567485fa61e2b5c1f48ad90cda19cc5698ad10c0a1abc8a2830d0dba217442f878790821e1c988c62908d21f828a2c3e9228a2b62987c67507d22b621c8c39110c14be607184c924bd1bbe30386bb0dde4be431552c58d524b14201830d1f6d4c3602e90a28a33210435e863106aa1462983c685114941260c1817d20910f7e2d683de8ee31c843b8934ea60b0e641c2427b84f61932788d0c51e223fba981d1910c8e4622573c5bb15cd4c06342849a8a9313f42a4454b8a960f8297fc7090df60e2a97ecfc70c8e3fa297dc3390d0d4be686f824905760b6297bc0a705bd147e389870d0a3e0d8a961c30d07fd38263508013090d1ee607187b88487090c1654881807e22020b0c17702c12216052888492731a8c49c4da58d3e3692207c20f081d224e1de889290930354424482b8d2a20aa409c0d3102507162d881c489a316b4704429181a20a4225dc08509a112e603292c2865b12ec3a784b882c307cc0b041c1865a070297ac05b241e052a979c7130b123c9a978c57d08ad4bbe53583bf17892c0e58183c114d54bb683f8fed02f2430a975c5c52451257e04d895ea5d302dc05c86d2a5cf031c06486d2926f022449b44bf810e023425f52e382ce0e2a970c18302ee3e4a96fce39034d4b7638486fb07114b6e05d85e6a5b30f244d352d7841e0faa603d027077a32fa5f0cbe1180d4a662229298a5a7141c2859244a4ab07b40f481011c993e9602d814e9b3b0d349224d719f4a35c46ce4c1f983e3402229c45324a94b365a681c916d50c7e16e82df063e0b2a910c1ed03d204c49664f258ada488278bcf171f5a3c947bf52cf887a142423252cd811200ca964d18723321d4c8cd50a3811a428a92bc3c7160d07160e29256a58f179c29652c5878a476a102c20502d92036021880ca57f0814083816aa57b081c922406b80d607a40f680892512040499a805b000e428e20a8032a0c715cc2b68c4a893f127c30a8415090d414685190631f0e05f4828416181de0582891c32f05bd428e8788f9b0306428a878c17702f23ed22d4d1232002460484685a921e14ad620192b386020b2a944c031005a1d14922928901923bae7758006a5630e2c43a838697c315cc5f046d786121b5a60fcc9d078e307a817d02f1f594ab62d892aca55f46348d28753234d4ab628781c5255a41b683684a0a55b16c492d85330936071411f41c3838614ca955c965091d1e5e8618fed22e645543cb911486e31c5c1b8922aa4e31cb494e870c9aeb49c46ba4c638b8e318a952c413253d3f4e2b98fd282170e2c085870ca54702dc05a83eaa54304c4019529f868e0d240195299887a4a6294ec34b069a00ca94cc14525194a5e2dd8507094207846f84d7598660f445e44d718b8e35c2504cd7514114a4e2e18d48a52330d41dc8b34a51f33442e18cdaa51b3abc1b183470065323e64a86b3191d48fe0a28364a42f485c91f52878a02173491852858b76473c01981330a5d21ce2e088729d2b029474a5283826e0d92940c3c9079a2e92603cc0717d549fe2b48ba2997f40a465f856719c940a62b6902898e70edc639527d933217344cb4d4ba31a45cc1fb9114942b0f1c4e84a099a7a17346a54a07940e28542e68a08a127159c8494a17942e170c509527998460f445dc5271879a0f245d9526f98aa0edc660526b8b62070c250526989d634da930c72b24c1499e2db87fea4cb040c082870ca4c716ec0f65261869a0e1a442c5bd1109496e2d8849ca4b304040f452578a1e14ca92ac7191b11494e57a83d1161121ce43988c8a49f1a5c925c743248f16dc3a8523fa47e32fa90bd2170aae485c2b889d6a4870f1470852418aca280290bccb30aca2752866d2170ade433291fcccf0ab2279291ec56116c541161e69044a46f15e44ca52278ada489a919c56d0af227d2913cd430aca27fa911c56d0ac2350a910c561196548662aa856f132d485e6a38563140543362aa8a109f2f3e5c23890cca4272f144f0815d1995481e3038eb6a403) (ReplayFast.packedGroup 6 0xf2a9edc3c117054ece1388df38e9e4ecc6f98362a7b3262c88a53d7a5022eea695cd711b8d2f6e6958d390f022f6a44cc69511313b167ed847722dd399e1cf92829c0b21043f48ec50c55099634e82651ccd20ee3a18e048d8f1b1c41d53d5a53e0d8a9e9c4350c514f46220802083171ce40c587af10f10e4e1318392a79f1a8c16f53b5a76a309a9e6c3bf076e29e29dac3bb151d4e76017801d0291407680e811b0242294a80ecab702322d526d9d01d1705365e2e18d909adb35b42e38d969b37366c6b78db2a5db4bb49ce904b030e3e529cec18102f63dfa797cf2f27394ece21e84450a564a329d6c349026236aa9d3d34507d54e8e3508486a743112c02b81eca5231a5c1f9527b877231628fdc3d1067e05742b28370a043155c79b41b78de206da80fd1fb034d40761dc8c7ea037083c2f35019892a215a137c26f028e0d8a74ac6a31d290e1e38486fb070d404e264820302a93ebe0ba814d1e2d26e62588fae935326a44dc83cd07a226ea808c1dd0f65216e070885a865b0cb4351920d0b5e1302807c15f24f6197a7aed3b3203640447ae84df201e407a7aed3b320364a449d68f5ca0234a447ae901108ee4062808d3b32036104c9d9901b24064e8c9d9901b20264e8480893b509c21364810901d0db602149d353cb8cae39829e4c80707f9403e0fb900ea78f184c24346d18cae178c1c686d10cee107c3498486a78b104c1c653c18d2e0b7a0acc30302b103161f880c4a77f0dac13e53bd9d72126c2d78532a75b11dc9d653b9803a0c929dbc0c907654ece23893b2a76b036c9d9d2911eb94ec62d98464a75b201480c53ab841605ca204c4c50812122a80ac24504a5404e80982b320294ea60fa82e702a94e8e26384c52746406a71fc4191c7d166e26d859aa74f0b940338daca7470ebc80e53a185424052948c2b72029435e0dc83f703ea0892743c6551d0d38d62348471200125fe4bd897f0ad22622648d291076e38d2499c69d06564dc20ecc1d91265305686b8c91078e3052608cc1119de0f1c644539fa73e2f041e88c2aa73f0f341e48baa942b435c1e683c9175926e64d48a1513cd26a64d489b8a73b44547d68181213d307e6ba8c1ea5b32efc1e88c28a08f06040c38189208d4a2e6688a04838716c40e1455f8abe26ec1de898e8fa31f447f34f75938e0ee44ce4dfb80ae1c443898dfa9a17016c0a84b9180ae2e4255ac4150899293e4c18ab50242293a4d4d2d9135133466858f7514ad31961e483cd17510d865f68c55078e33020ddcc6517f60f1c66840f5a2160d82055c0f50f121e143c592cb01561a342d3928b03754e562c085dea727006c018844ca71f05142dd8fcc8a2f13f42ab85169d171a7c745538d89fe046c28b4e7d810e022c73e47bf810e02243df4e8b8b7210fc25f423b81c608ea00fce8b003e021c0158027002e00a40a5814f0b624882963c0bf0176023404492c6a3d31a8c8f4538b874638927a3d10f02fa42ea74dc4cd1d3507567a381d4a71302c400b8324a70f16ac2505385817a02ec1f54461817e02f4046808b08c14e0e294844ca5b702fc96d434f806200bc1a7462f89f61ba43178860a6ff08a416f45ef84c64a0a009c5b9087e004c6d2402385ba0b7c01185eea5c31c6c7ce490f805e143448792e109394dee54c8a9d126a2a527cecf9d1d7d334e26084bd084e11fc66953798272369a9bac6a11ba92076045808d103909ce350844504e54dce16e80e781ce029a9b8c26305b14dbe15181a6a6db10d475f536b853a19829b4c4dd0fed4d9e23f91e49d8f11c4763498d931a26ac0918974a6cb0a3433b53638cc219da9b0c4711e914d7e1158280a6bb2104318535b875a165a9acc3b913814d5e0718312a6ab0ef44ea5277a4ee18a29a5c33915b54d26115934785ca09fa9a1c1f7015d4d061568e069ef33de45bc533fa632024a99cc28f05714cde38787131aa506ae0d482b703554cce1dc906297231c4438987c696cf2ae40908a5494632d9c0908a10942f28c40908b9093eb265c4be812313e9281e5038a1714454b0607192c09caf182c3538e56a6630e944ab532f861a1bba433c71310cd166e210859b1d710cce1998404a65b0e1c1c5820b021605b250fcde918d5200e00d880293db27b42768a1ea653036c32f53278b7210fc23347b387ee0b9c3d9518b8e261d148c553258b8a23227e4c0ef03e63f22991ceeb082a001a990cec10ada3e7298fc05b08cd487e90884fd243d4c7635486809fc7138c36941d9a63a07647f143cf8f9a4aec34587e3079d21862dd846487270e4c43046c38d8623ca98ec1dd1fc5435e67a8c2d07a22f0a82bc303059540962dc84848ddb1bb42a641d5a03641840ea90569fc740ac0e9902483b3076486b468f8d1e1e32369c3090da5089611287e58d1a1f92797cf2f031205f48614f939f2606240be90b89f273e4c0bf8fe2a6371c4c70c53178056112a988c01926214c5601780190d2a1a4c22552e18412071a824c20d02e13df682492e11ef94b0617492c0847708b411d5311805e112a041c08305c6497a961d15106d64622933c69724cd3f3e5698983043e2a52102cfd11f9d041e0838204a41701349055243809a053a8e3c17102de02d47b2c01906492b5e2e38ad7043e08644be4ad793ae085c546498b9316339c4f382171539)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eac84e8181221950263858464a80f1a84433540584c62bbaa01c7190d4e0eb21f0c55d07c14b0e05293ce91fb23f441148538aae214a47ec60511f91dd63ba85169c570514430870b06bd1f86302845b0c5238ac3f050c9a5864322a00c69d1b3d4ffe44c87071aed4efe2ab9210a7770a5c9b1530186024ab2960c4eb09e6310a920c5bb090948d6353867ea3b3046c28b4ac995922af42e68ada8473012c2da823897f310bc59f440188022fe45b5503589964b027e0c0d701c640d2040c0811f813dc61f98f709a731aa469c4bfb8e362fea8d3d1cf08c93dc612082da8a1f143c7b84f9f8b6e079a7b8c50d0065144629185109e7312cc4864e578e32395a576cf39077a2bb252ac3bb077229523c1c5790ac2283a0eac45b03a906e63c1876b0371188634b8621059214d26e0cd991b81238e0bc88e29ccb155c92043e589ba4c020ffc1ff06d60f947b8477981161de2537c207021906fe0df8a6f150d2fe67328b8297d73e7c6dc467f894a19fa4dbd1d323b21d5a4b4d23512d22dda4d6c3af0cc1261e80e8987024626824d5c9ab17d626dc2ab89ac97d715642b88bf8935726ac5ee856517d51ff607787fd0b4d377e01c80d9030601ea5f7d1a7226e467c5f791549baf375c6ef53538e161424285910b15dd14ee21a8f4127a514e629c853b21914c5e35184c0a627181475b52d1a64e1c1c6d2528b90924b449894f73802e4c5a0bfc17f1ee5334604382d696cf33449458abb02322d620a8c02f003a05423e4c05d0f9106fe53781be8fcb037c18987e5044d29be5378b671539483e9078d0a96cf0f4452d4b0d961a4d4c4c74b0d8232046c586498993122d9c08d811916ad262650189890246268a9d5c3cd07922bca92bd257163d29be1e483c714dd4e7e10f821514f54d4e9a98a75024225da9a9c123023226fa5b8cced076e3212576c3c115112b56172822b079e3dc250ecb7119c22b5410a8a1c91eb370c47a8aec98234e7c608530798560efc53e52ad8dfe1bdc382870b048523de47b83b907822a0a933c109275548f60e384a0a44b2d7c1dc8c5a961f489458783bb148d48961e083b914ed36d61dc8c5e96eb0ee45ba4bfb8e3a1c5c5fd483991060fd441c4d139ae236d209ec4f309da344a097c12f027a00ca5cbc203172d2ed62aa8bb49ee30bc49df490f8e423dc2248c491121d4476348911c9f1300b47c451cb899a472a204c4a508112df63798b7ca41706843d1511f8b72447a2f7c39f0bdd47ce0c9920a90c71a6c43151838e86499a4a1c32f1285448e26e930688a71cc422950f18d3a448a5e8c5ad17a11b0e34886c282170d34085431f8d3a0c7a877c4cb21dd433638d8f6c9ffb15f47194f8980324ab2784c72123053c1e2dd8f0682f705ec87844538e2e114a731cd3d219918761a5861c9cab0ebc25e474187e614c42708740847b016411e4e3b8292053402d84d0870700bc0b7837f0706219271ac5b50c01377603281ff24b92fbe115800925761f8c1798bef1bba45ca6b5c057082a12c42254bef88e20ad47f64b9981aa36b25cbc2f527752e561038e468123035471d80908c6b1bf431a4b85970a2e362378e34970b3e2423a847b1ff92df637d87090e024f725b8cb71042e087c54b4b719ad6278250fc4350ad2287a5b1c7451e1129165228738838313f45f740c38382030a5a9c69d10cd2d0e1e388e0963305740c541c183822df458c84f317292cbe38985b923e50f869a983e0963324c41e28b6316322b3c352923d24922e6258cc1c10ab62df20e0cb63173207045cb866d03822e5c5a185c116a62e545c6845b10be19cc5c248e1867e3a3a46fce6312991e563ca88370a5d17762be8ae6838307045cc45db8d46219a1d6ce550e6907065a185c111be23841f4864110e20f144178b1907922cbc20183ad0bb607042ee8b708bb72d0c2e085db16e32d8c9128b70a1d7044c87553fd88d23cd286dc42721b5419e2b6906696874ff46f18b42a7fb2d4c2768b94a38b15948e2523d8cea2e5a5a9c89116a63aea918c4351e6e398e73186288d33046c34c85169bc716d42fe4b5396a619d491e8b9696a719d45cb8de310e22104338866b170a2e34302862908662d4c5b18e330aa219d45cb8de310de209c2e093e516e21404918866b17193cd6302864a9bc70f845b14de18d420c9c79a4ddb888e113402b91f89baf375c6ed86b31bc1375e35486af1bad377e6ef8de50d4e378a7a3cf471fc94fee88c90c702fa3fc2471c07f00c6034447143cf8456035402083cea46707dc0fa888290ff21fc29650959a9215c4509485f8c0a37ac42f87e0a12714c41f9830386061b5269ec561246527e6849909513f2158c69e53f98b72119a9fbc52927d14e0e02d9382a7eb0d3c43253f38d5e24d442f864ca7e343f4855817d1f8d4fbe1ae86ff07b925164a2883ea78f1a4c9e353ed867e117a9f5c06500c6063a952c001254a4fac107830907de0e5419953eb86124b5a99dc1f304454a961078845011207a474185b1267501c603892a4838f071c0e6820909394fa602d8ed508993efe01b804100863efa9f3c8652405293e52793e70236048c4cf53e793fa04645a850df8d52437a74dc0851d3503d61cf85b3027e14bc38585090a1603d29f2c69d23154f8e5ff827127454f86138928ca7bf014c05353dd90ca) (ReplayFast.packedGroup 6 0x28361df83b715011bae2bc8561141908ee1c98bfb0e6621c442086670dd64744333860d0726481c7478cb104762eda747c3bf076e29ca375cbfb0e6621bc3f5887110821bac8e84aa98d3a4c6a375caa90dd64bba554cadd077e33aa375c6eb09da32aa375c3bf155226145758ac31d6e0f343758e8e85170a2c18e82b886531a8c04f8328a92f1a8c1318e9d1c3a0d1ca4988430146525616f949105b9524ea1192c329230c74165548f8d463874382886c93b31c2c1ac89d8a8e708aca398828a91b460436d91c2a8e701b413f546d886610c44f450d98e2a09bc86c5279886610c461b4d498ac2275a661ca6114d6297421892e086c30d8493c83cd076e2e8a5ccc07f1731141628280490a05309e2b0856d1a91238647089fe91e309a402d836481eb23c407a8bdc93b3447c98e49198e3a330c61389d91232516619f93ed27a31414281521ba71e486a98ec347026a4f4494f423b8e3a1ccc438885121c2181c4a09185263a0f4411d48e1989e350c1e888e08ddb05743768e8ea893350c0ae89fea60f3044a244275873e4a7c13a46b58d6a2e1a306c60d260d5146a2885770e620ea410f9114a37b331c28b8cb68baf175c6b9460d876e51ca2ebca1919ba2d0c63a45038fd60574747837304560bc413f87cd0bae18342818686936f1aa44db508b81862cb48458b9284eb04b401691bc84c30514577886104ea0982457c8af018539960b782990a16115a0edc1db0955283e7328d450ae2283a35acd5914521ad46c14c05980a15a45f44f3d822636ba429c43510a537363548dcc9c9339241e08f3ca89751b46644beba8b23332048c2e5012125564aa8beaa7432de42b48b4ea5ef3a345964c2d87720ef461652a187720ef46154265814209927b3d44b1ecd35b600d825725ed30560a68ed920fd285650a8c149aa315b46a84a519ada1714528415382a60d7a90dc14527410966950826904b2486a950c35d06ca050494f521ba5424a7c1af4c59816e02d405c83ef24352ac62b88ab0938b31642b289c480ab015416c426184c2473a733c26b1ccd522e58283b917614e5ea008933272e001a2f3c2090bcd522697383eea90f17042ff548583922dcaa41c705046552062178d20a8ff10bc69250f3a1e62f02942c43d250951f6285825aa8f717747d1426d8a1e127212dc26d04b600caa0ac1051f493f3e3509414943715b455842199f9e085410c8a1a80ab015416d54799fda41fc0c19114a88f513ca235477876e3202a3ac3bb185951ce1dd8a9294fb0f0453e5471876e3222a37c3bd16c151b61df8ac09b2b16ac3a84beb97d6365283ac0b520e951ae1df8a76a8d31c4c3a285070e19519e0268464a4e31c4c8e79270959304645645465884e4842890c49d0e9a1c326a8d1211aa104d60a38134825f16e4a31852f08ce10e409754638b7214248e7812f0882121298fd31f0a5d48de2b69236a12b42542ab8565140951861dc8c24a8bf083c06641cd820207328e6c5cd2399516e1dc89cc9ce339c45aa4b1ba8b60ef41db8b1aa8bb0ee463d545b98620ee45985459877a2d9209ac1350065515e1e08b8aa88b511452683b914f951561dc8c88a8a7512c54952e3869a4b8aa28c99d077a2772a27c3bd076e2c52a23d4471855513612492c29ecf3d9c549544b877e0f04595544999d63844677544787722caaa22c3bb07822c52a21c0ff071551061dc8c849f9305dc7e4543f878a24c2a1ec49707e550ee9c79352a87302942de81e8a86f1a6c4b6477182ba1dc2a1ac13f1d4d4e869a9852ea4c74e840529262a65f1aa499754338aa2389a365c5b51dbd07ae2de8427022607aa364c6c90d9603324d6c9ad11e503d62be80f4873b0e7471251958e9e0b7a885c4652812142c284910a884716e4389870d0846147425b503ba076129c2529036a0774654254903aa74316ec29784850a124e82a18d29d071550be08381e6a03f0abc80f51a7a57e079a1a7c34f27cd17ee11488ee840f081c0f3410f8b76177409c857d0bf6043c0f340018002469a3bcc0010ef1143e000850e847b000411e535380024d4a097c001025d1d060008740972b00045ca40f5800203d29f0c00127c14ece00093b2a7ab00049ea53e380024f8a6f9c0011be5486e000921a8d8f00043634e3f800238fa986c001261949c6000927097ff00045ff412d800204b2851c001214548860009220a50b0004942529f80024a7a94cc00125314a36000928ca53b000494e510b8002442a783c0011e0d391e0008e46908b000442240cd80020332019c0010065473e00091cea85b0aec1868ea8a6cf1a949b3542b826e369a74bc6e927a5287e21a8a1f0dca1b9c74b862898d73dec6355429884e1f72a13c5712841166623f86c283d7029444281eb08fe16621c8c5bd072150961248e66a8471a8c05282dca65f1dcc99786dca8433dec6de541f874a389293bc60524ed507627185e6918f000428788c70065506e386829f80020a7a8dec001237950662d787d8a3eb1a6c8fa541788724fe2807c0db201d4a8600081412541253e305894e9633159458c46cf8d9e3a3aa0ac27105bd5026a04836295df0514577870b10c1504e87b85f1227150467d685f11fdd056e0ad82031cfd503e34b8534a81b50341b148df8866181446f540d8e16115aa05c14510c136be2d68dae8303)) (q (ReplayFast.packedGroup 6 0xa1415d8fff0e661754305869d0e6621c4428864d9ec61a022eac69d10de209c438884110da462c2ea83bf19d2481c65445d595a62b044c1908f1595168e34e832b0b660f9c9cb86e2850b1a7416f82290db2168c2c58a1d21f644348808fb505ca20a406d82848b471a7498d85a307ce0b0a21ec731087a0ea448a80791ffe229c70682670e6621dc3708e490a23182c72b86a728060aec326830d05ae09dc552443d922a099c03c87311d4214442c5826f087a11142ea929f0a560d7415b837926e909be75782f127461c24137451184ce3a8438985b30e5e245c21e84450c66175494f94690a5214441ae870d056e0de248bceaf05e2051ca04491580f237b247ccc0f181630341268bf08f3b2f643ce8bd49063304c60b8bf50c0a20c460c485b91f23c544978cdc8fd333a4676824d198d1e7635393fc8e4b1c2c98e46d18ad2287a35ac74528310986822938f04c11a0e29194148a23105c28844918b5e124232cc02f1f1101ae3a4806a86fb0df4933462f8a12447a1e7c2e5079d0a4601b82908c1301a474d41fb89c21b42055c1fb0155175675093e08a27037c9d444ad83ee216a215c0df21ad0dce2b092e086af3a849d942f19d424f8a126c725129d092e39c887104960632117c73910e2214442080c302521ad42798b788317245c28280790e621624333818b0e7221c431e822f04960ef465b89dd1182331a125c11d0e7108be39c8871031b0ef465d89e11182332a0c5c71d0e7221c442888410e620ea40618129133a2d7c8e290491d7504a63038ebf1d0a481c99084270492045459b40f38532469a03cc66b0cce01e448b87390a0a18f40799447023b0ef47e5887110a2210443786071d7e3a149038a63049a109c1248353022a117c5db89d3194224549e840f38e72226c08e80f3288d047644d873910f21ebc43788270fd6047457f899d16be2cac0ae8b1907ea063423886ec823b1ce443888511082181c75f8e85240e109c1248a1b022b508c341888481e7044c437882710e22144420851303a2181c75f8e8514c610ac213804910c213ec343822f01e604a43ce85d500ca01a42a688d080f3199c48b80c30e7221bc3f588711082141431e83bd1f9633dc9098ceb13c22f14492842b06760dcc03c811306aa04743178235022901e619d8e7f05e21ce443c87af10e21fa41ab818b031a092c0fa807909d21eaa08ac73910de1fac7e5921313c22f1449289231cfe0dcc08a865905e212b2215c42b0c1218a247cca931302087c56848bf94ca087c4ba42ff85fe29044c8821716510bfe1df82ff149522f65208a53136e295a282c9170c7a199c45385050e7221c442088770cce19ac47c45058e7221c4420886f077a0f047e58a8d117a22fc5498a5b12f24b843038e85067614147c148f9927e3d9c9038aed0d464cbc47c4a1b968a2c8457b89b71691247e50d891d8ad21574557491980b6210a48bc39d0a07045c281839f04c617bc44587bf8ada14fa292c52528d6485a281c117073e199c13185ef1116238429f860d04774c843738f8a831f4bec1df83b712ed047e3df814526a6449208bc23b1fa60e4c5d282630cce08ec31e87310e6621c443786bd104e24642c39087031e245c66e8cc713ba2f0448f891d237a33ac65b8c2b02ba423c089811f022e0cfc66a85030b62469c8544917831e08ec31e8667072624645d2873310e22144420886f17462a2475f8e8514c6181c6f4804918462ee44ea891728b12a265d2873310e23acc5444ba387262e9439988711d6632ca0c7d0870c7a08ec333839312322e94399886f104e21c435e83b7031e31344e38bab18b6484427e815d08d215320c7c3b7174a1ccc43c87af10de21c4420929918f23afc6f48c4b137e2e8c10f815d08ee063a6f4c6071d1d31e61db8c791512287c6f4942918814a661db884118be312475f8f7b084e1f7461c50878c7a08ec333839312322e9439988710c1a3cf6759853e92331cc448c81450b16498a48ccba50e6621bc413887110a2210430688e11d7e3a145318607084e0124843921715224bec983908f25323cf448c5307973e0eec52d52fb92f20eec4dd52998e6621e43d7886f10e2057458c818d042e018ca2c8a7095232a441dd8c28a42f14946125087877e0edc53d8a5914ee25dc847939f279a3cf458c5045a71e4a62747c4fd25f6421a6a4c5791a9108ee335823a9c2338442ab8571138138464df856518912e9638d871d1f960edc5d24d119c221b9c38d871d1f162f72544cc4f076e32ea506d1d109da26ae7478c2107762a22470ca0d185e0eec54b423b84760e4c13186671a2226ac4708eb7a92e2dc615992c29357283c4d5922691c32fec399886f23ae23845b88e118e6621c44208f9d1d66481c93c89f1876e327a470cbfb0e6621bc3f588710d7a27c44708eb30c7e3602470cd6711c22f9a688c23b07262fec1318667247e50149c78aef13b2109c39a886f23ae344472d8b7196e230449838e1128e1344675b84ed13e334cc4f88d11188247ec5eb4eb799260edc67b423b87262fec333860d293208ec990853e93571cc484a89ab208a485a11dceb70cce1834131866b04761a8c1c9949917f61ccc43888511f3a109c2d9948f05660a0c15d895308fe12daa4cca0d13c233ec6178ccb23f62f1211dc23b1d6f15e42b085251381) (q (ReplayFast.packedGroup 6 0x9fc72b83168a0b092c0368263065619c429f87310b121a7416f822906f210f496191d310de1fac6888d0709d6175a125d1d310ee1b8438e806d0e6216241d4879d1062092c0a6850520fe19dc08ec11d149d092e03680790e620ea43ce91d310ee1b8438e824b0cce099c3f448318e62162450082451a891fa673883bd0a222d42125c79d00da1cc41d491d310e22144420871d0cee1fa431e824b02511e7603680790ce2246c39883a90fd2474c43888510e3a193c38e873107521fa43ce8f9c8fd31cc42c489fb048a34fa3cec3b724f11cbe1df8a5e8c9f43843038f9d0bf7092421381148bab0ef457c43699a8a35043058e5728060aec186826305064dc468186a1246a3afc69f40f393fa28043058e5728060aec186826305064dc44f486a1246a3afc4fd40799f9601b43998871108201e45dc8ec11782199c5dd8fcb0e6621dc37085fb178501e603687311f961ccc4388589108201e428183a90cce03cc122825199663b0466340f393aa3b044ee407980da1cc47e5873310e2162443b86e1108209446598cc91d82182c66380f306a209ac3388ccd0d4e01e4325913708e20adc7e140f39f961ccc43888411d82331c39883a901e619c448a425180da3f2c399886f104e21dc370825113aa277c27e800b8c16002c22d864f06d2139a128c06d1f961ccc43788710e62162441388770dc21af40ae824505660ab4128854d23b2139c22d8a950c7e4b0c654454d9972093465e42518ce20574399886f104e21c4420825109ce116c7608ce884a332dc65c86071eda1acc66042458a9a471c8e2407980f2395ca01822d01c60c4c12282508a9b471414c9478887b1c5492342d5877e0edc52c427b877a0efc51e4261a876502a079cb2507822a3203cc60b0d6e09ea036c0f300da01e47ff873310ee1b8413082d5087a15342ea8bbb0bf709343388bc68bab03cc16a843d00f23ffc39988770dc201b4130854d077a2bec126867116091536305873107523ffc39988770dc221c442888410e2615342ea872f0bf60ef47b686b317951cbe21391ed1d7e2fc422d8f23233e08cc2c545fb90a221045f88e85240e092408a8bce8bab21444208aff1d0a3afc9038249084e045457b454d9ffe23e47428ebf240e092421381150f3910f607982611ca50b56079826100f22c041de8bc284c301b42dd80791ffe1ccc43b86e110e221043898731287605140e188610a5e109c8f6858b0bf6098416a8ebf0e5e23e216ac8770dc221c44208bf5181a116c4189313064215145eb426198163afc60941c384d6098208ec2670a2103ce03685bb00f23ffc3998871108221bc389873105aa15342ea83a903861a741958671023a182c21e845b1eda03cc35989e6887b331c742920704924b0c650411d9ffe1ccc596811d19d1070e39880791ffe1ccc03682d50a9a17541d4886f104e21dc370843d06761fa400584fb122a093422d850113c633640ae854f0b82496c0e181c5075e05b485f4915999a253c49747e980f23ffc39988770dc201b416a854d0e621754616843c8bab16ec43b86e110e221049c7814504c61cbc8858261084e3afc3f4454d9ffe1ccc43788270fd627849098ccb19e2116c376854d0a9e1ba47b6875319f50b5603685bb00f23ffc399886f104e1fac43b86e110e2210438987310baa24541d489170d3a0cac33889790c160ef44c8845b219a1acc4d280f3904e1fac398815d0a9a1bb428082d5248e03ca4c8cb5f13225134742499196be481c59c4979877a3a32079c58b01e6471248bc9170e6201e47ff873310e2210443b86e110de1fac413806d0baa24541d4897917d6253c4a94979877a182c43b86e1049a22bc8664953925e2faa4a7ce57285a500a497c60b0e6621dc37086a70a22192c276824904ce11a472e8d0c922f1cc403c8fff0e6621c442088770dc221bc3f5882700da175448a8917077a267a48bc91700f21cc47ff873310e2210443b86e110de1fac413806d0baa24545a183bd162d245e39880791ffe1ccc438884110ee1b8443787eb104e01b42ea946f122b4e3ca1d8145280a098c39788611d3a098421389d91d7e22fc48a824d08b6321451483c70dd924566c184ed1a1922fe5128d7f168632022eac06d0e621754397937c914f0b6416f83ab15491cbe2dd943b028a168c88b45d580da01e47ff873326fa21bc3f58079271e50ec0a2940504c6218474e8261084e27642ea80151a3e13b46e745d59b0e28bc5a18c8a887b2c94596824d16610dce41387eb152e26145708ac308b61bb41e68aea85ff4d9c371428594da29841268a6880db10f433880791ffe1ccc43888410e6201b41d482850b16445450e885b05fe181c75f842706e60f0445f8a5a86e73e0c27d848105320f041de90c3151a05744bc428580da10f4195869d00f20a1458188a915fe2c0457d86071ec64332142c731087a01b41d480791ffe1ccc43787eb114e0a1412490e125422c545af8b2b16862672142c32b0d3a0b7c98d8229015101b621e832b0d3a01e47ff873310e22144420873106a2098c49982bb07560b7c11482850b46162c1bc85d506e601b442d920710da0efc5db406da1f644348808fb505ca20a403688d486e72984533837312a6330c213847f0b7212da2eac43d0d3a098c19582df04521cc42d1858b06f20d4403c89330756) (ReplayFast.packedGroup 6 0x21c44208251022e19342a7871d239216ac39988710d7a193c66e91bd03be15341f0464f8e6621bc4388de90a7d19362a7860b80da177609f85d7873e3a722d5c73510de21c45468a931bd22a2a2a7c1171152223a2a6c5c719dd117e19d83c108be3d7c48d453d90e22104282c3551d09084e21d929e831716dc0f680a11b4e17742be8ecb2481045e109806d0e3a1cd4438811703561414792853d1cce19c40d58f250e3a1a846d38267031633342768ca083171af427e92111c82180c0c5845e8a7b1c7439a88710d7a044c28b8963084e10bc3ee8ca08a0b06ac38e873510ee1b8465986710cce15320d5c5b7027215f40f38e390355045e38e873510e220bc420821300da141408b853d1b4e145679285148a7b1c7439a887110a21af44208113237a145c3038ebf1d0a10d42fd8ca0822f01b4109871d0e6a21c4420882f0a0a214465b8f250c9e045a282c5b70bba04e42be8ea709f6079c92081b1084e3afc66a94870b2d084e10990290e3a1ccc43886bd0a0a32d4662863f194a145c0898da68a0b1414109853d0a9e19c40528ead09fa13cc666454f80da141473382132052141429e854f28c22c922a7c71d0e6621bc41388770dc221c435e863f0016199c654453d8ce213cc65e45119cce01b2282c71d042640a428885050e6621c428ac6bd0a2a32dc663863f194d1456420823b022d144638e90290e6621c465a8cc519ba13f430393ed18511416814873310e2214432780a5196e331c27e8eac8427472410944e78e4a0d7a198c50720da0f7a109c06d09ce0cc410986710a09084e2dd82128a0b338c2768ca486630cc466e44e78b761c4c03687310a0a19c4273843f0d3e3c3ca3d450580da04e46d3833109d6329a109c43f0425139e27584f319590cc638e873310e221042dd87310c0e438472d92070492109ca3d8aef09f63e0c1098b2085031cbc5dc4255877e2982036c4e704aa0a0403683bf0661139e6a4806c86e715844f543318ac225f2142c3bf1e9d0a06398806d0aa20a0408f8e628503157c12ac57900d9062e19d818a84a71d142d59400849b050c0998bfe84971a7405b8331255a0b62122c27b12de2bd211ad1851282232c7e2422f930e4074500418d915e1d5c5ce418b867e2c2208ec311000d045e9038c9e813313cc68c407986561a74453406d80da01e404c811d17ce26d45fa91d50d3221c453586bd022e09ac5f3863f1d6e2f5a08bc099023a01e45fa806d17ce26d434c8a6b23aa21c408b8c131ffe30347bd8bd704c64b0c186832b182e0eb43578c18823b01e408e8ccb076e317a08ec06d00f2026408b8fff0e6621bc3f5811d04d61a840c587310b1206344f083b71395063627e873310de209c1a8815d09ce091415982b705424dc43ce8f9b215242e485782e5046a20a43e192a90a79062e4ff8cbb1a862d0c627411d8132045c03c806d031a04746c38d810866005208ec06d00f2026408b818d1ffe1ccc43886bd023a2534513411d80da01e404c8117031a1cc42c48fff0e66047443787eb10e21af45a191d902ba062c1b9418d9ffe1ccc43788270fd621dc3708d5713fe350c6ae944908b63cd4376854f0ea6359a0c5c2630316508c961879d0566430a0c5cc831ef6310208ec8711ffe32ec6788ccb19d6181427e93ed185d026603c873910e2030c036818c80f3062c03c81171ffe1ccc43b86e110e2214435e809900da1a84338811d045e09345fb824b17e50936135863f049a26cc5ea91d916e20a12126c60b219a09343598c1c8497500c5bb830d05764dc20c5c079022e3ffc39988770dc221c404c806d03163ffc47c93210239062e13186bd10820cac0c58ec113622fc48ec863f14ce4b0c5e9418b8d3a2f8c7b186ee80f302640368731075201e43338fff0ce2189439c88770dc2099c350818b17ee14445f9418b8e62162489b88a7056a0a747f69155007608ac12987c325520a0446a860b0d6e433208ecbdd17ca401c5f4407980f21ce4438884100da02642ea8ec115fe26c44608bf081e70eac15c400b89fa1c74005409980f20efc03680f30496026408b811d0316474c43886bd045e1a8413587310b120adc15982a105b2175c15d8255158a395ca25425582ba063a0c5c71d23a621c435e83b710a2062a117c26b06ca436c781418b84d6062c15993ad0d423f3c16c80a105760bc421392110a2a1ba43408c5d0d4e31820c5c3651e06044c2138962823b026408b824b1bd9026612580f323a621dc370871d00da1cc42c483a90316199c04c814d20fe04744c3409980da1cc42c480790752062c3338625049603cc133913703a21cc41d491d310e21af42c483bd045e128c052903d008202643478254845f1cc41d4871d143618fc4a98b608317092c036807901e61c7439885890752141433b818b077a08ba125c24b06561a7408b867112660aec079807923a621bc3f5887110a21c7499088bf0c161932125c0f30e3a01b43988589075219c41258505a6423052125c06d0e62162403c83a90ce23c9c79480f30466092a1b4cab51d29092e38e87310b124c84a288f7881e7474c4388851108201b439885890496045c282836901e6057412282ad056e0acc15086770baf0d4435093710576175c3cec16f02e200b406382ca8baf42a485c90af1f3608ac172882901b61f0c3b392a90fc6)))) (q (q (ReplayFast.packedGroup 6 0x8ee005818b047643cc122842d0afb3f2c1de889a8ad32edc9b68bb8847743cc11d856d0baa2ee211dc739047621c45e682139082481a0c5c06d0bba01b400581c1031609120edc1531d4209c4781835d0276084a0e0c1db0afa002c03681c102a604dc16a41c183b615f4005806d0c16070413d85690bf507060e085fb977e0efc2f78a6484f72ee41df85ef14bd070639c886f10e209ec0e085fb077e299c530871b1bd117ee5e08fcb1bd22eea0e0c0a51d620704373842d17e109ee5dc8be317ba0efc38d842d14bd076e32686810afa002c2fd81db0d1e2eea0edc27b077a19c40ed468f95ea2ee41e084fd1d62296a340c06d001615f4326843f0fba0f82326c64d001615cc2fd464d8afa002c39c887110a2210487986071d7e3a142138249022a09122bec00b05aa175c288857c8bf72efc1de8afc8baf002c2eb8af507722e7a1f0c3e104890b5616a93068a07140c7ff457d8bf6002c2be864d077e299452e8a670da2297a326cbbf176e2f043688bb88afb182c2be45fb80da17bc2bec57d0016175e1de83b715e516ae2e388388afb002c5db8bc1177e2eec7e5855d08623e7222bc58322a9002e005845711c1153e2ab854da4720bfa22bc06d0bde115c005937c8a333a5c28c445780161c740368ccb08ae369c08981390e6a1dd465d44578016332c22b8ce100da32ac0d58cbb19f614f62ab922b10e21af431f44ff8aae31aa22bc00b08ae33dc38e855d0e6613bc65580a5038232ec9bc806c88af002c0368ccb08ae19c40878ceb1976488c22f8cab014a47d46d38e351d2a10549c1445f8e3a31aa22bc00b0e3a01b4670855d0e66115c65580a526f2070465d445780163384492892303a201b40ba8cfb0e3a157439988790ebe21bc8eb85c7269e243c2fa83d907ae132c278929483d713fc8138e9103d607220a9c2710d460d8c0a9870920a5054e1388ea106c64f543848938821b04340a9442d8e6a21c442888410687181c72d85fb1d09097634e808b010e0cac16d418d997a32b48338cd8827f0ee461041179cee2c9a024c6a100271c445b1400b80da004c1a1800b009215440c685ef0f7d0126036811700260d0c005804928560efc1db853f0aae29da024c0490aa21c7409f9025084e396c2a884570a161c2c38186fd204a1c54a06825d1c7e15844a440498aa21cc40248d53031b04fc21f902480931c740248d510c0e479c1248e5b084e1cd44388851022a0efc48f40498aa21c7409f845f2049002e036811700260d0c0c685ef07c20edc2818049077e002a0c6c01306861c7408b873510e22104036853d031a10b41df83b714ea155c550936d157d14f61a18013022e01b40c683bf0bba247a128c39f04a21c1470e43438686004c0c6854d0e3a14f217fc27105fd002e38e873510de209c43b86e114ee002c53f454d8c1a1c7439a886f10e214fc6f485248a7b1cd443886bd04e214fc29282ff85fe484228ac0b927bd10b609f92f10e161c0c37e85b30afa436424243438c16004a0c6c06d0bde004e28a8013022e01b4094818d050b15b4216418d83560efc2b08a46825315cc2b08b5c8093158462440138092045c00985150ce204a2009c1170092004c28a86710cce1c7439a886f23ae06344a7908a8027045c02480130a2a19c438e873510e21af450d8285136e2da431f8b58850b2d9431f8b5483b7076c4a7866709e62dea0edcb7f16ca2d5427e8eb082530efc45e4013822e004c03681ab1125004e28a8049022e01b40948013050a13cc49f401383b610fc745873102723e8c009862f28f9076e1db92c1162504a63388049822e01b40ed8129077a01245af8557169d012638e873510e2214442081750c0e396c8f38a63084e0124124842d0aae4f4c59c8115068510b62b08b4a8253076c08b806d02ea04a428a892d0e3a1cd443888510c0e3e748708a6300920d0e38e873510e21af443783bf123622dc1a18a46825304a4a23434389fa10b428b83430d0d04a60ed871d022e1cd443883bd10a22104094445f884e396c22f418b8272062a28ac3bd022d117e2b085731ae5076e0ed8893022d076e08b81db00d9111609c926283b71c7439a8871076e04e46d38841077a513c9038b0a822f045c0ed854f088a01b438e873510e23c941cf85aa85ff145c21381130a9a4e8a128c7150d3a3a74131832b1c3a151409d82df0496029a0edc251198e076c65b871d0aae1ccc43886bd0a2e044c22f85d700d9094638e873510e2214443b8e5b03b6094428a86a305fe4c8429e8cbc85ff109c17f453da65e33020edc45f04a2045c036857d027e16cc2978485286a1c74213850909f604fc39a8e5b10e224845498cd503b61104a31825d27a9076e4178769194e120c0ed91dc88bf193408b871d0e6a21c442094530c0e117c29e8ec116450bfe351832b05fe218a29ec71d0a7a1cd222fc6bd0e3a117c592851716451936128806d022e1932327c6070c523eec343464d8e3a1cd443888410b6615f4a298e5b240e109c57684670d461c0c98d45ab8d7a09c47818365084e044c28d853e84a3045c29282510a9e045c38e844504e2472439988710d7a16ac6d587090a7e51949d145aba3921ccc43886bd0226145c29f454d8e1236aa222c06d07c304fc1abc3571d4209c4137c26f1b564b3c222929e84a31c748e4864d0e66) (ReplayFast.packedGroup 6 0x3b7c3518e7d04ea1c2438587e910ae09e416381fb0f8e12cc16f811303820f9c15a8d530b06051a0e0cc11183e0d8424884330a36208c3ad86bb10f21ccc372862881e7007c131888b1c3a0d1c1ce83e704d203cc00581c1183e111c298888f911e22746ad45319a3623d488d40f384c61a5c298832b12660b7c335804b01e514c600f82690d2e39f413a8263111614c2086d0930192138c08683da8a63387438486970e0a367c2df84970a620b1c1f9870b04c6111c0fdc1fb0849124660f856d06c109a61348e6a825b24b424880270259227621784331a45223e21884331a110fb6023918c87c3085c10a8ce486bf2f6c657427182ba363a00fc01f122a02e41ce83ed045218fc05b80e90e2a3874131870b0dfe090a00fc39d07ce0d7c00f82631d3a4fbc14c82711cc64632138cf2f1351007e1af8e9d0226387438282710aa20e741f3801f0b1219b414c86cb07c2304450a86050a7e14ec4d548438016307a3ecc7430fb11dde3a28d948bcb18143149313086649e45e683c7193d149e60f8dd723210d7e1ce801f06be3994797818e86bf0d7c00f451593ca0edc4e7435f873a15ec74e829907ce0d7c0058c1f07c33d1c0c7435f9c3a1c14196c5b319ad051e7fb8471236104d62fe90a107c1007e1ce813501624e1448a8147003e3a0405f80bb0bca0cb47a38f1111da24244838912865b228c1dd889c828f3a0404380891e2e26a43bb889c826b0e740a3800b1c3a1bfc09a832d07ba210a196c585026b387438282630e161bfc4b7835f068e3a7409a832d07ba1c2c4a7432d9d3a38741a381350e0a098c38586ff12de051c74e85290a4e162c70e839d0a7a1c14196866d07663b7c28a432d8a7a106c196903b1355210e02383e7231a35d49ec431f8a9a463a0a3c39d0e8638741318e9d0e161bfc4b7814710860c7c00e858505323cbc4d483e7111e232e1e5853c911f19b4023868191963fda1afc2630cd601e20a3ce1d0e160d1c74e814706be25043a182630dfe25bc1ce83e706921a5c447816f0bbe24fc797866d1352281c453892f053a3f4434089ae92df1c5448a822901d202dc121488f911e3a724a9c74310d9140e2818fac929f00bc0b7858b1e5e505c4184941805e16b424b923c927f0f9c2ba858b1e5e26a449749399fee11b48d8492f8bbe281c8dc492d892216bc96380329253080487449218bbe248242bc49310ad24963538dcc92472d6c2994921922e469248fce911599246e5288da90b86362248cca511b7d245e6b88d2b1a26170c6c949158fda0c94026836484870b5c16f86970485243ea408d5891f3355c2178d1e8c7f1d243a287470e86001c991863e85db197415c42c583e207cc16292e505d9238629492f4919711dc8d648c18c261a4c3a04893918211dc44948c19fe611c48d548b7916e218a22cc4590ade15e455c48b7916e0bf40bb9016917b3ba484948b782f222dc45e48bf88ee11c48bf48bda0be11b483048b7830605f4826846d209d09be6f9826e915f083c75d44e7a71e051427348a99152486c22348a98b7616f4223489388d23fd22ebc5d70ead20c641889ec911f1d0c2938cd690d70ebc730879a8ddb1bb47e348639f2e11dc2348f9890734fe474591ce86bf4a7c1af483189d613cc4f945759fa615d23f4c08d092609d2206c40d08591efe34b894a8f3b111c85188568eeb346c69a84eb1b851d5e8cf872f88e23fb2376c47122a11ba634b912309264dca373c0b921251ade80184692015118e29a8463011a0a7a34cc05b08991a3e223853c8d03463c862836b22ad193673084248bf717ec435413b8d4204ea31fc4c1091d052e017801d029504ee1b2813b0e2a076c7e782d9014e02dc121423f8cb6219411f93e68c170c24a4445fb88ee11c48af43219fbe11a47f0430b861611a419045dd9b1e36c42e68de48a7b14f449444e78872139a2bac5dd0aea156c50845dd9442158c6bd45d788f611bc7f445d584560f3c9a3454f8d521a9c6c4454d8a9a153a2bec70908490d7e09a835e885b10b48cb45699b8e085c5784557942235ec10b8ac68a9f35e46e285cd1b3515366b78d971b3514f67a88f588a2f032c9854511841e406c06583ee8a0711dc888442d9fda11b48cf43e1904a1092138cf0304e20c7e48c836485ef3d0486042819c5e3ed213dc5790ac2282a12ac84110a23afc84d91e48497141c1988415094108ee961942305ee090a0d5c71b1f21062e65284351969002e0c5800b25de01b603681ab2856175a0d5c18b00162f5c11d8c1900da2fd40d5853d17cd09161dc80c28477062c0058bf50e36300c2ae873310f208ec5f38bb5183108ee0c5800b180601b409c84eb1b4e2f5a0e0c24b014e0c7a0c5c27b048a07040c5800b050208ec12a871b0a9d08ee7e5823a85ff155c17f423b847615345dd427b848a14440c542458016091413d81c1001615f439a8da710e2044c35e83e084f707040058bfb0e6a21c435e827a87c30f841de8afb0a2e2be21f0cbb90a2e2eea13dc27b077a2bec57b863f15f109ee5dc8bbb0c7e2eda0e0c18b0382002c03681ab07c108ee5dc85571775062e0c5823b001601b4a1582d48317002c0c58bc1076e2eaa0c5c23b0316002c036842d04f61c6c12a8fca84f71cd472d8871108215a413d83bf086a2972216c23b00da140c303942523cd)) (q (ReplayFast.packedGroup 6 0x1a5c4d641b59d3a007c3368667073a051408983e70b12398c0e0918c80f3007c03c81b4825b0edc6574079825a01e400f4159991e327203cc66b00f104b60ac812d04f2007c01881cc81eb03d46af8d64839b098ca49412d803e056409681ad08260734128824f0bde098c715858527dd094620f9290839b107c1ce866d252201b43ba412d839a056400f812d049e19cc1288f5b088d09461288e1d04d31c2c2be424f873a01b41f38c1f0cee375c0e18e670b1a011c8dd412d8cda186c0968667088e093c14b923e84a3007c20a8e2b0842387413185ef0e0a1bfc4b78585170907360ac861f039a4a42127c12d0cc222a437f8e210b1507360e68415049e2e1415793ee849f0734336841503b6007c715839d07ce15441278e9d0226224c6088361142a10cc7a085e4849f007c15792830b09073620a81db02b2007c0e68676842333f41db8c9883f71af460883611ef63a446518c3b0792345a0e6c4150c3e04b67158667025a4eec3309283054616345c2412d8dfe0d742c1812c82b3007c0ac81b584b224dc3a78e7c82b3007c0ac81ad082638ac0da81fb0cea0e740368c1f083a0f9c0e641fb8d8601e613185ef00f106d60ac81b509c219b41d941b5803e05642098e2b083a06b41ce83e7036a01b460f81cd839a1aea0dac159082606d40edc26b278d06d60ac86570ced06b6046841b04b105661ce83e7003e06b40ac8007286e05640d6801f036a19cc44288f109ce0da20dac39d07ce0564003801f035a16f438a87d912da01b49738c1f036a12d400f81ad02b216f449b825903d200bc20b81cd248906d600f81b51c4204dc38587091f9a109412c41b5803e38ac2c383ec835b06b433a81b4839b16c492d84a109c6179a0e3cc7f19ce0f1c60441b5835a19cc0ac801f0cda01bc70e8263036a48fc22341bb816e02e436a41b58e161c240da412d915204b20dac42508c209620d6c01f036a4a0c15781371cce06b422392df0b4906d670e86ff0e16098c2c5839d07ce0564003801f12de0e7408f80471d3a044c5c2842707ce111c0a3866701cd05660ac85ef003d06b6157853c82b3007c046825900620564499826309ba06b403791ef0d2e229a0d6c66d003e023412c8e1d0dfe1c1420a82631c5610842c6896f170904ee0f28d9e821b04340dd412d855e2e12086d3d707a24a0461240fd9b22153c6c640f59ad225446b340f392362462011c0c90359007e00f82691c3a098c74e870b0e12222c08980230ce2199c3508ea11e0619cc0ed828f04ea109c20a8413075604343cd909301e602e406484e3039a4f7c16f8837056a04b41ce80e701ea0e741f381fb0a72149207ac39d01ce0f9c1ce81fb01ea146c40f875b23ae21e48f185dd09da0d7a07ac0f521c6432407e85911a9a116c69d40f581ea2f7c2e68bec825b160c0d6410d84d2098c0ed86a1051e38741a386ff0e0a1c2ca48813a81e704343cd40e7983e0d842488fff12c5008e13180e727de38740738675036a093c00f826901e61a8c73e82751d3a0d1c1318251025a0734445832902261c141ce83e70342065c9ca82111dbe15440e3806f07ce008c038828b063e0b1c1769186858f249464183bb15b9008e3518893082a12cc2728022838f30441b08433038d093e33680e6836b007c13480f30d4639f413a8e9d1c3a0d1c13180e704a204b4445839d0cea044c38483e70fd2215c13c82c70d4a19b412790930756109c3e380c909c620dc0da82cb231a149429c918e85970d840e385550a4906d60e681130aa2068415c830d038e0f9c0fd854d036a1b7479e885c836b255456f8c89036a368a0fdcff908e246ca0e3cc1106c20bdc50a40f384c6039c9f7839d003e098c4458e9d02263874073867504a207ec33680f3088e0d241a3870b07ce068444981a102260ebc1d980cb01724f7c0e382cb0e9e0b720e3c0f3088e0f9c0ba81c70a6203cc037844707ce0c7414545319fe640fc73a836c863b0bb447c8925121d0bb6219853e85173fec23b91ae84a316049f741fb803e09a413186971116039c73e82750cda111c0fd424f8e121c2c342887d0da907ee34b8e1d0e121c143858d9f0b7e125c32683f281e706fc6088361142a10cc86088470eb6146c2b383bf1521039e0798e1d0e0a1b2c0798e1d068e098c00f80e70656094434e893305be0b1c335804b2671039e0798e9d0226007c131888b073a0f9c22381c103f6002c44786771c3a0d1c37f87050e163a74131826902ea1c541a8863d049e039c89e424f8a62093c1768242849f1d3c14581a10c01039e18e80e7059640fc8b58041045a093c3e1868b25521df433d885522b60a6c7f941fb873a007c131888b1d3a387413486971cfa09d433b86970226070422383e703f614c616f82ed80960bb444941fb8d2e1c2437f870b03f623cc20d936a83f71a5c14782c7088e1ba40fd428fa6e60b62079ce9d0226007c131888b1c3a0d1c1ce83e704d203cc09681cd0a62208c37289330d46098c19582691cfa09d41948e1d068e3a741ce83e70fd209e416386c30d8e0a3c15c81930bbe0842411c39d1822307c1b08491001610cc3f4851b0d861d6c43c91e28a633874079839d003e09a41a3812d04c6222c74e811307ce070429886e580161aee2c18d530bbe245c8dc4531873a007c131888b1d3a09a40798e1d0e0a) (q (ReplayFast.packedGroup 6 0x1a840a08131126a221c42882b326e20aec5bb823a8283002c0e6413b8cce00c2098c00b077e2b92073c39d003e0e84073821101ce0e7412c839d003e00c43338fff04d6039c1f381db0c261a4c0a282b3073e04c412891db0d4a1e6c8e881c3028104c639a886f0fd6475c6798bc71862249c4f1892b1d260f44914833f0af2056c1b78647206a45ea073c39d003e0e8407380310cce076c349826b056e0a84159839f02a6307c1f386130d2605143a181311f9e4eb49618df7014211243cd9093082e0324271816b24b6491409d85891cc6061c8ae822b227d04c634987430e2a3f3c6fb879b03763ce43a840e7873a0f9c018866703b6184c3498145003e0adc1d0839f1ffe1cd443886bd01ce04c40e1926f05fe162408681c0826300c434981db0262054e0a983568263039c098839d003e00c43338fff04d61cd443886bd05662074309869303b63f3c6fb80570f36424c93781bb0192138c4868f3910fe10ec94f893b18e5039e1ce801f074200c4333826b0566076c07381c31f9e4b0c6fb879b0d4a476c276813481cf207434980e704de054e3a187150595039e07386130d26054c1638fce82a72074221843b27a9039e213811301ce476c352879b028337dc9e04131873a007c01886671ffe1cd443886bd03b61a4c213839f0e2a04c461a89e70af20a0c0e18cc103922d8c66d4131873a007c01886671ffe09ac39a886f23ae076c3098693056604c40a981c306c61c2c7e792c31bee1e6c84986a509c6476c92d81410219054e1ab86130d263f3c0a982c79bee1b9c4864131873a007c1d080310cce3ffc135873510de475c15981db0226016c16381c302620b74961905485bb109c851879b0d4a039c8ed42c78d261d0c38a82c7059714ac3a842c78226109c073893528ea4dea0e6c1cd18650a4661a828387762a7212ccc9b076e33fa128c3c9079a2ec211fccf904770edc64a41d5993a0edc68041b5836a0edc0e6c3bb153506d654283bf186506b629481cc828b37fc3f983f28063007c1d080310ced01e634a89528063007c15b803080e334e4698403180e21c54131807906c61bfc382870b028a08ec00f839d074201b401884ed04210516131807100f20d8c38282510b6e335a0a0c1351f7213b414183d118dd01e6131807900e2007c0a28b71088d01e61ce801f0742098c03c83e700e20d8c130863d06a20acc15092c3035a01b40a041ad803e0a84130839f07421a5c2c487090dfe2e1432b89ac80f301c41ce801f00f201b413182610c7a0e841a882b305424b0c1f38141983e223c7f9913d22b60b1c8bc40798d2e1d0c098814106b209841cf83a10e2a0acc9b882c90b1208fc5c2407184a2007c1d0839d0e2a0acc15682a100f206b41f381b503aa307c161829104b214740388e8725d20d1c82b82cb121a3a7a165c62f05ba1c92038c25907ce307c16182cb0a3a3dcc38a83630dfe1c24330880500e2032c02b8242859718bc16e844125190a461ce801f07ce0e840ea8c1f0586094419681b485074f0c5de41d5803e0e740da82ad035a094412c81d5001618bc34a8441107a4a3212cc5b32811093e8428ff30306446a0dac01f07420e7c2c48078835b01e400f82a1055a0e741d0839f06b2162429483e7035a002c60f82c31126194c32d851e835b1d0c30c851f0cb60f9c14c85290bf6218c449836b05a901e600f82a1055a0acc128839d07420e7c12c940d00f1061e7fb915d22fa44fc84490cb236e43b48d880db00760b9407781f90c1101e61f38079035a111c0da86530cae196c127800b111e42148d68ff3235e061c16541ad80f20f9c1b18349063a002c16e82830d460b7c95680a3018e0bb40b68e63035a4144148431d80f20f9c34a86c105be028c94f82ed04f2195c0da42ed80e2070212cc39d003e0e841cf82511c66096216ec08b05050b2e51a8a370d5228ea12cc1cd1cc60962148ca2b0866280a145cfbf206200ec7b74251803e0e8433b801f056e18f400f83a1073a0e7c15982ad0542094414580470b1a0de438a835107ce0b2c0e885bd12da1f640368c1f22ba45f489f8ff70522410425a868085970f9c03c915d22fa44fc7fb82c785ca51ca145c5b90e2a0f9c76f87d910860b0a128c01f05660e741d0839f04a2011c2c68447170a195c3ba873910e20f9c340836118223dec2198135291a34da12cc3e700f21a02128c01f07420e7c0ea858b023d07561ce8a0c839b052c34c41b5839a06d449c41cda3563fcc23991ac8383398c0a341b588f211ac7fa4079837e0d8403c81c0835b162473191ac826f10c493c843313e104d609a83d1079a308209acba107922eda096c1bf021a075450a4079823626a2018c12d1889007e131801f00f21c54018948306b900c600f80790b6e00c412c8029002e021c91040319d3a06d4128828b0ce604d400f8137028a14340d687450062387413181cd0dfe111c4b7853c835b06b4412925a826b3a7470e801f006209440e680790516007c384870b0b6e05143398251036a111c09a428b836a0944037801f073a01b41f3852684a3387403c801f04a2098c145428f91f61eea145c01f00f2460c1b28113003e48fc0da86ff0e161d0c1ce83e705164f1c731858910d6109c4b780e7028d0a2e0da867684eb476c84a41b5803e01e40da82518b6e04dc80f9282849f) (ReplayFast.packedGroup 6 0x8441dc80311759094e57b84ef15f909460ed801300da1c442db867104c61a841374013849e007c39893c7084e0984009867104a22f8410ec739043a0ee4129425197d230141ad8bfc849f076c00f8283049e01b413186710cce378415d8251050a395c2768b41077230fa142c0c309da0ee462042518e3a1cd443791d704a20a141dc8b9d18ae3a4a142cc8d18de31ec64d86b32649094606183b91925093e35081db0e86219c9e3842705061c7400f873104c619c439a88710d7a093c1dc906304a60942127d027043b21c435e92cd043a13bc127401383b61a4c009427384e64a120e3c1c71e490a0e33881db0b6e1c44350826304c201b4137c49f0ea2001c305826b864e0c42131c04903b508fe5b98b4516aa08fc06142618d26076c388924a84b31c44349924a849b16ec9d1824d1c11094e43886bd04a613bc61d81c9186d094e63381c91895094663781c918a1093ea428b54847f41748758e9084770f041dc8a58843b2cdc0e48b3a84232bf458284ef15ed07ee07482de83b706fc1f8801f0c4a1cc4350894b1bc2199c193804b07560ae41d1867103b6053410880470b1a08740fd822f1f0e41bc83b906901ba00ec11582e5202a0c6a10ec6a10c260b1c9e3421183b606fc350894b00960c9c3338de1075619c415c83a3003e1c443bb8211045e283c900873310e21af410e83c1123e2ada10ecb551d222dca108c01f037e1a844a58de10cce0c9c02583ab0ce2076c10e82b907460aec3988211244e395c11d83c108b108ee2b68b508423007c33381bf1bc20aec19386a11296012c1d582b90746076c38887770ce2087439c88710d7a08440618e57149e2d447488b6e843b1c4435087770c264f1c48680b91179076e0ed8671042f007c47b41fb857607ec15d821187720f044558e5714fd07ee0618e5716f613bc5a041db803e06fc338811d039b13cc473411d864e199c35087111c321ddc3a1849f00de047209ec4ed027a13cc0e641d58d261d0c6ea41cd839234120e3c3bd0509070e17383f70fc90706086845b142906fe00f8894837b30dc9088c38801308ac1e78008811f026c05086c9011d06c66518fb91941063e2b681c8830f1d0ca0d416b8e36152a0adc72702b500c65d38ba1006205ac5d7417992fe15dc558415982b227120b5c4830c85056e3e7908e82b315dc2ae89c082af22fc19041539dda07a204cc4ed0131052e6a3845b1ac105161e58b84803f0e4c00f41419efa41647d58179213904de3638534826b0a2407d411f8056113425f40fb9dda4b5c299408f88c6022c14f943d006501862719092806349fc5d4401f803e19c4018401f873a023c0188061003e0e8460f800b0d221d0c21e81bf073e26a412985a30d960d842b7811b03f636f2047c03100c20e741f3801f073e1c54131832b0d3a0b7c2d1808f045214fc306818f058610cc2a28447049e1b8c449866b02963bca047c0fb08790186018801f07420e74030800b183e08fc49982bb011e0edc5d98c87193a1c8c49e866b02b1023e030839d003e0e84005839f0a2a307c5e48d01186605046724061803e0e841ce8031073e098c195811f183e26a409d85770e7221e43af806107ea0edc1df85f5037e4b0c09b815680c30e7400f839f00620e84131832b2782047c60f8c11027626a42bb873910e21da40478061186a0eec0df92c31962051400a84ab0b322852030c39d003e0e7c01883a104c60cac08f813b06a201841e882d5258613ac09a41378b8e0432030cc1f027626a42bb873910f21d7c0308b9f120223fc09b83d707b20744961867d078604d418c821d02a5018626585c900c1054e2fa84f1202504de60f813b135215dc39c88790ebe06fc7d9810c823f007c1d0839d023e04dc63e83b719c904de08f80310656098c9e0808f003e0e741cf8153076e0efc63a8c7f026e29ec91592c310e230f43b4815b002a12ac2cc8c7682b7109c21a82611895054e6738c29177e276c8fd8cc4826f007c1cf89c4823f007c1d0839d073e04dc28a8153076e0efc10f8bb3193a2a143918c631c5215442b5811f18a5054e28a8bc91a0230cc0a0c33f0ee2333a09bc573073a007c1cf80310656098c9e08141026e0edc0a9815789d6311a0a9c3b7110649243c8922b0b9621e443d87af0ec2270410f93eb07f224148774137873a007c1cf80310656098c9e08141011e04dc6778cb1186a2f2c1dd91d3153a21c43b48145002a12ac2cc8cf4828b0e74213843504c2330209bc39d0f222eec1ce801f073e00c4195893304c64f04441879113ae48ac43787eb10e21fc42e285cb0b821c5c92483a102820aec1f386d906a204dc0e88c25067e0dc41da836f02ae0bcc0de87b50f6e1d9c3b58315226220a415b8fdc826f18340a283bb067e2a3c1da81b107be04da0a2ca71120223fc10b9035221105061f380a5031e0b542bb91d310de21e48eb875f02820edc1df821f11762a1c45c91090bea43fc92441418522220c92492eb0b821a949ff93b48277071c63292d8826f16342238137235904c64f283e11535039e17e8477205900c600f83a1073a039c0058211073a0f9c018826b003e0e84073800b183e04ec6eb806f0262070c9d682b3056e3f3c9618ffb01420bc4224841308e246d2098c39d003e0e84073800b03aa00c41ce801f0742039c0058c1f0276))))) (q (q (q (ReplayFast.packedGroup 6 0x99409b825d18b20c943358acf12d62e1415684e1007a250a0c6c13702f20cbc2018c6d21f2097462c8517055a0cbc20185b712864acc5ca90b6826f05e412e8731026e19ac7ff817904ca43e43988625088e011c2c6873310ee1b8462c818d064a2b3c5c686a51e6a084c696418d92620f148a291da826f43e43a1869d065e16dc20182330de6447409b895f0136495209bc5b7026e0334107914682f3007c44a801f031a0a7c0bc41b18d4a09520c6c01f03620fa443b818d0d464cbc47b86a3065e091a0d8c01f1122007c0c687430d2a21b4137938b07d221c40d883b9116248dc75941b18e2e0b1c1e082ed116206c491d8b10858f1c5c51f8a7914ea39b44bb426f8d6a1bd4379823a84b3141c11dc8991aee1a9443942139b7e1b446b1418d803e06320c7c433031d06360c6823b042506360c6823b84760f0400d82491136096211dc01b049209bc11d871d04b109be51e871d0036092412cc73510e2210421886308037007c00d8894826f1a440638301026d087613681b084270ee4137412b803e511200dc12b0ae6084c00d801f27b62b6a109c12b0ae6084c00d83f107820ce2109c12b0036007c09441d590e2214433f412b82560a7c095801f02f3295c1dd8b1e8257006c1f8817907720f049a5812b14e613bc10b412b80360fc40bc83c1269648ac43791d702560cd40ea869d27ca06fc551417982f2007c00d8217058e239a0bcd22b10de475c095801f00360cd40ea8b3d0d3a05e20eac01f003613ac4734179a7ca0752095c12b0026096409581790036007c0098b79170e13bc59f412b85ba006c1f8821305ba006c0bc83f107720f049a5812b043a2ab2095d22b14e621c409584ef156d0b7600f873100360b748138717003e0cfa16ecb8316b21b445a44213878224749a54179a1f205e41098395003e053400d80130e620cc49d08ed90b1a41fa10ed4211575084e109817980360fc41e0934b0e6205e400f80130e7221c435e821d1db22acc553842f0c590876398801b078205e41f8934b078208742758a9e843b1ce475988708427007c44d801f0036004c1098b7909d62cfa109c01f064104f64f7842f13f5006e9c58213027a004c3988395064e255c199801b26ca0ae200dc32700960c943df82d700364aca109c13d072a31b209ec32d1ffa004c09e90f5064e1cd443787eb04260f044c08a67157e0cec3674213803e225a09ec32d068e054c1e085b317f61cd4438886f108208741968bfb0e6a21bc8eb813d068e054c10983f105b9084e1e0920115561cd40a9887104262ba21a3c32d003e226c39a88711082054c061920703190cb69c5832c86430c8419fc8b118d60632196c01f0026511419883b9078208ec19688b308be29ca198c01f031a06c4a1388b0863f26945ac9427169108762a8821d063e3a12196c8b30ae209b2190c1b10ae222c218fc3530c9d0b761e083b9053e3ccc45588b9046909d61928025009a36ba09ec66b00264e2c19a8acf0d4a04f42a884030c020f142d98274827b2b3c3528fff0e6650fc4388841003e476c09e829f05b90c766b69056863710fc41c4319903a2302125c5ad04950c562d6833085ff1424a0b429ba56e0a6c93a80a885fb51a4211421987e20862178c7452241043e08788c6810307e404042ed83a22c3216ec01f1726007c9898b4885ab3afc8608dd8859707a40f6810125790b1e277818c853f0f04148c3b9150d0a0e1dc8c3c84e70ee4625412b908204aa136c3c111d509661dc8a7c849b201c7444247959e1a9437741538e26054a10ec9850aca2b0a0eacb3b037f3d8c99241b192e60eec4c7418d94860eec58541538e861a5c70c413da8ae2b7a095c4350a31044617491f0821f0224046852c8027199c00940498d52349a014d0a304d9004e0df806d002619c408785bb022201bc3509407009200a4095849f0e021c14003824d0a5209cc188934502a60b3c123412b8b761a84a038049093e001c9a2820707d504460df810f0b760752087c06d0e62043c0df8671003e0444023818d00922c6c0d88c90822301b408781bf0ce2004c00f818d0d4201240de873910e200a435e8b1b027a109c24382910e0e1c043848617025604449ba81e3292906f63988c06831b01b4398810f037e19c400f93c7084e354c024821d1635043e0df82590ce20634087806d003e06f4648801f00da2c6c0d881c789da04720d8c4530e6a21bc8eb86a100da007c78d91850d520c3416c82bb12d213b40d882831a1d06f602481be805300a40439494831b01b400f81c70d4209640de818d27463f545be949504521cc42c48b84837b06fc12c80131d0606349d182910e121bec1cc812b02ce4dbc1c5418d837e007c03682590ce201242db842708a61cd443886bd105e06f40c642918d424e8c30b8bff0142525211fc5b726e906360c683bd047d096612c81be837b13b40de83b9050b0edc5904283987e473468a426f878229ca131c5610af2284a0dfc06d037d098606587ee84a715cc6be42518b76050c0f6424f81860ee464b4247850e091a108c241057108361cb840483b708341ef411d8af20dca036c01300630c9c939401383b6007c1278013006201b4338811d2916094c1dc8ba109de2ea208ec671023900c63a181db00261a4c4334013849e076c00f801304a219c4024948b0cce) (ReplayFast.packedGroup 6 0x27207dc367263e076c1c280fb25460c8c1928796821703b4085414ba4b2490a014c1db005248bc1c24133a73a052494e94428263042c2ba892120fe37c40988989233e16c41ab410b8e560f72076c58b0cda017c2c5803101da04cc0a5804d0215052e2c285bb045207b2099c0ed0b161cac02f8031026647cc026939d286104ce114813302871d3c09ac2b5055e0b7a099c58b0b0a0c54232805102170c9405a92a3065903b6018805f0b1603b42c28133028616ec39581f9062a1c3c430942f070a4bfc1c582070216079c91793811b3a2f4498682b8826700c402f858b062a03b42c281350266050e9fb853c826b1cac0ed85ad070a0e2c537922f0a6504ce018805f0b160dc4076c3b3019603241f5832c80bf017c398858b1fa60a8c14e9173052e3c9c146867700621a7407682df109e04ca076c7310b163f4c07640f38e62162c7e9919f222a4f642ef91a501e6100456b845b24f504ce83f813302860da2099d24101ef47b43ab40eda7b2445491980ed273a0f2c3ab40eda22a45cc7f6907f01ee041c1c090e71a960a9a02fc05f00620cac34e80ed0cea162c2ba832b22e61a74490828d029601842d8826506ae04cc9f4842c82670a1c28785b109a204cc783813506c24a5c7b840618aea162c030939d0796467a0a5c9211be241fc4c481438b6206b2098cdf120fe052c50b845b146101862ba858b222a04c42ab845b0431017e14686770e56429c0188289051a19dc02f82a3053a0a5c0dc81870e561c3c14385bb028604cc8e7803304a20d5c09a824300c20784125853c84a30a1c018828d0cee017c151829d0372061c0998143006616ec0e8872b0e1e177c4188251089e01bc29e85031d8a21941c1837b1e8e4fec78883f708561d4c94742518e561c3c9fb841906fe3cba0c3c72b214e16eca17818683730a8c14681b9273a0f2c771853c837306e42c289f928f220c20dcc6770e1e06e41e58383030d06e61b881db030d03b614a937e80bf00c4143828d05460a7414b92c300be03b49ce88ca81db053433b872b0e1e1104341814906de0a0c076405f80620a7414b92c305460a3413b805f0b0a27e49ec911520fe51e489b8fed22e6216c527822f008a036c03d860503720d6202fc29705460a1c2dc837304a2017a1b9c28d053a0a5c96182dd0cee1cac38782870882473c019807906dd0dc62ef902f0dbe262c1b88401140e2b5c56443719e9a3fba0d6d42f218603dc0f99114830f3c5c41840ed8bbe0d9c0d68441030e03b407f81011e5e06345038fef22ea44e480790c486df0d3490e405f80be00021b5c3cf11a90da62ef91a5140e10040908a091a9e4a4c6aa42758dfa09d207bd0c31fda0d9c976907f01ee03bc73d4365845e2d9c3578a4e86c70c94012946686c300a4935941c86bf1adc2388477237d0d769ce8ef686b74b0c00943338666258458e43598e3e4fca1abc8251bfe0f2c20e849c869720846f543498e56192217fc2ff25a251f4993434789b21d0209ac70703b64b7409a92fe867f1abc6e84269a14612f2087c72d04d1018634b849700c2043a19cd1df25a50cce1db83b916650cc617287b085bb4e7431742c98e5a07e414685b90b160bfc16491cf006609bc16e432da4c23f5a190c3d307aa4be218fca13140a237c51943158e561c3c13ac7070e164cb20edc10703b609d2141c507050635dc4628709020e48bc1c44313928a430216ec80b08961202137c34d01fe09ba164c019263e1c2c95842c794aa2c741e08a84857f171c42f429f8ace1c7c22d85c7243d09d62d68274850735dc44c9019118a41d4104877884eb141c491426f851a3daa134cf6b01fe4ac212ecc5701850956164810e84a3028c000424f8e0a1bdc8f4424781420942112c2b5055e4b0a108c4330862327a0fec6a904a9047e00b811e830f473c3898033030e10e413c84931cc209a2045c08b19a107e6016834b050e4ac20dec21105b1034e0698834834705e409b800b0d2a1d0c4338179034604dc0058625014a1a542de91f9098223bc249869880c301841f941a3803e068c09b81bd0af2157a0dec1a302f204dc00586950e861cc443381bc838b30b497b41bd87521d0c2c68f2723d1068e0bc86250346154422281370379068e0ba813700161d0c0bc81d1014a47a40fc81a31c6e0db40e28e0683f33c9c72182b706da386a0e2c1a11b4d068e0d18da6826f007c05b410f8b62071408740b7816e05e409b80a503f201ac2ed41f982f21f7405b409d813a0c920c6c18d125242620c6c1f903fa431209bc179016e02942de81e9026e201c1938ea8826f05e405b80a50b7a1a8c193894b07fa0e8c92a40b7816e13cc09b818d168a0ee4621418d89d602de05b818d050604dc05b818d09da51720c6c0b7026e2cf42768b7e816f0c9c9c5824702a605e42db8403080a06541e285eb07e2074428b8ebb0b82083c32083ef016e0b841808e270aa22fec2f4873304ea141c4388841031a092416b824f062a1284125841b10c6055c07380e3062607cc112424f83c236bc2138ebf049d091e19384032716091a0cac195057e079a123c3c502f23aec2e08641212a0c7c39c88711d660ee462a4137826e1c4c0bc85bb10760cd49f2869d16a64aac00382138622145c33586d6831b2104742824e826f06340bc90f90e6216340238625088e)) (q (ReplayFast.packedGroup 6 0x74c8a8819321560194020847508f6453c7e385230a560ad49e283632296456409c90fd01c6132c17486db0be607cc5cc9033121a128c25884f7010a454a0c9c16d22aa010423a847b229e3f1c291852b03260d8a0e9c16d031311bc8aa416d8a5205568a780412416041e23b8fc6819f033c87e40ff8946111a074d1ff0795033e0ba8041019e3f1c07490ab02ee03fa074c175020e03a207fc7a320d503a60678fc702ea010407480fe821f010407fcf6520d6010486e81d30fda08a48979033056a452c3d98875229903a60678fc702ea01043d140cf82ea01cc0c193f120d603fc06780e902de05b408793b681d301cc0c49155030641ac9f88175003e03fc039824b1d45033e039818922aa060c83593f102ea033c1a280ff049611dc8a740cf80e6060c83582b127e103169e59158808302e4020915508ea11bc8a7880522a1010602093cb008202e48ac80c5100a453a062c15522ae132c06784771f8e03a4072914b206643f436d84a9018a17c48b241558996010406780b9016a203c1d7914f22a6480c23b8085094a00bc7e380e901ca3b9c87e914b206642ac06282e900ca07cc9cd4041819e1bb48a880e901ca01a42638469229640cc87e914f00fe055498c804122b20ba49cc80c183e207cc04ad0dd0fa642aa020c0e9229601a426390fd01ca40cc03f81550f0a144c8a6878f0d621d8c3eb8051019e088404a91570082454c20591cb0916163c33c85d91fc617ac36c91f6808303a48a590fd01ca40cc03f8513229a3b6c76e841504ee452402080c0812b03a48a580e52066014487e81550f0a1f5c110878f0d62131c06785f103ee13e436c809484ef1a14980859b1d0e3bc2020c0410fae01fc05c82e305821e94256867921ba455c2cf8eb8844302e425184a722a610541f2849b0896452433c8637058244ba0aac051018a128c2539153082a2204224852920d5031642480c1855e44ba04ac0e5206601fc87e80e92296131c03480cf04ee454c04a81750342066c83590ab03ba03bc44087890f0a1e2c96585130d1a030424c914d04420d9c0629156812b0144072903300fe43f4074914b019e0abc897804102aa1e1404a8813039e128c83581d111c1055620a80cf1db63b742898155229a0b8c8a483e50d0a17dc25793010caa194433382fd105909de072903301d2452c2638069019e02e4253840b055e44bc02088490f0a01d43b182e30916452433c88a484eb4f148a8426fa29e203c8a8426b814a334a12ac4951d2909463368675266201bc13541b584ce004a048c69705be1f9c050825481170944048806b011619cc0da40918c2e184c19392b51bc1022e1278b2f0ce6093c388808b0122160a051c3271129022e33382510c2a0f2c319808b056a0acc206408b84ce1a8416f82670116199c12886130c2a0f2c31986fb01462ffc5c282b704520a8c971938b00150946133824f0d421c449d1825104dd06b60d68f8684df1d4425982de84a3099c9d180f71b4a199c8f682b3056a19cc12840f7849e03da128c5830bad093e35087030e861be438087050e8a199c338826700de0944127800713720b7c15a82b30151093e38286f904d60c449d383e705360acc9a841b7858a0be2035c6a10e2216f405291e923d6093c0db870100d6099c12842658e421aa43aa42518e22121c3a3870c849714a47d242438ab2154c4cd423d8a3a113211dc845010e4a9210ccc1b016e303a103c58f0bbd076e1078e4683730c9c133835a8363391435791db06423eda0d6c47121210036077800c830f191c26a8efe830b01a404284cd261105fe17288d48297052c0f6417b826e002a0a7cfeb02673fbc2c88fa082630ebc8f684b6821716d434d81b10dc503ee1a7920281ef1c4404840eda0a2411c076817b030a3e32076d04702fe3dda068ca23135e0f344ed409d87ce001c23f82c303820ec2048c69f23c101861d983cb01724ee202fc06300d23fa2014c0290e62162c7e9805f22aa03dc7f68f2704ea0d9c048863d013a0744030826f01da4fa472690ad232e0a2c89b903d09520342076c58b1f460b2477184130ead01867e987310b16018204ec0910e5a00a47e987310b16017c8aa80f71e4e09d4030826f273a053411e82c9003502460148fd30e62162c02f915501ee3c9c13a80310cee027436c80ed012103de1b38229056a0abc81e9173226e03ce172836a81db162c793827501da4fa476a83cb085903b62c580f71f450246398858b1fa602448aa409d8e6219dc36c858b1fa6455403393d9222a48cc048939d0796467c04e8229056a40f47e0917300fe131c166409da73a0f2c7e987310b16445442d809d1dc610b204ed39d079605347e987310b1644549ec84530b724fe498f842702663e7437d8a1d047603ca048d11520fe018411482b5207a45cc01f81dd0121018683f911506ce3fb4a3c80391bbe1dec3be92b90f3e0304861810721ce03c415381d3102900a602f803106ce03b4030863d0e5a19b40fc857522aa24847938275013a09bc71d81d100524fa40a78e4d215a465c01a9137207a223c25180d124863fb2068d35f01a24cfc3e640298b624c7c0148fa2813b19b42ba89210cd641fc3368df113123c9c8f4877480c303b402f80310262042c2ba867700c2248479385b104ea0d5c07d93e9232e223c34d842d009a) (q (ReplayFast.packedGroup 6 0xee407840f9877a03c600f80ab820e268407c80f10156041c4d089a50af604044ce866d133e040c37e8e15132e109c3f0410381e202ac2bd88690abd040605580f10af6041c4d0889f05fe0402078c0ab134a041c4d089a3020a26740da866701e210fc4cf89970d5e06ac0878103018502ae05581119326041c27689a0815702ac4d1810501162672055c997132a4864339899d086602ac8a08846815726940558673133a265438785b51d821f64061410f932e041c4d089a5133249f41a59286820f19c44ce81050cea268a055c107132a265c121899b176a21e4055922b134502ae334899f053e10cc055410781f22682082c105026e157a082c0310abd040e41585071b5e014c462410189da264a07cc4f3133503c62b0899681df293c22d89f481d34d544ca40d78ff21b8a067c5bd0d4609aa062c01f15f5030608d811915f102de03581b4815f02dc0da80ae816f23dc03580ae8167396c06140af970e02bc0188b1a815f02dc58d405380a604040f08148815b1a6c37140ab8cde2672042c5bd014a07a41d1832727923aa203fd2fd1fe101c600f82731699011695f90491f5214ca020d0fd01d241ac0678041008a07dc05580e10be240cc057914f010a128c48681d104461ef4965807f22a201c4083407f815640cc057914f00820214251890d00ae01fc8a98edd08260414a03844a810b02ac81980af229e01142f885c1010a0194031806921563f1c8a88229033617fc15a93c52296456436d895d0cd647b2042c0450be2038403f9153099e07dc04280e920d6033c05681df0ff502b6057914f016642ac03893c522b20ba4056914a80e302ac81991510dda11bc0388228816701142f880e103ee03a483580cf0166452c056915901824b2c3de80f8818303a483580ef015e453c02280cf018102b6055903305de02b2059c0e920d603bc057914f008a17c4070807f22a6133c0fb8085019e04448ac80b309f2206c96580c1893209d2059c0e920d603bc057914f008a17c407081f7019e0c3c11393c50f7a45449658498815f02ac81980450be2038403f9153099e07dc04284a508ee3f1c114847508d245548a8819b056a42ac8a5806502220312038c19b22a90116022915722aa11d4237826e808b455c03f9153010a03a483580cf00e2454403484cd081602ac37680e12066030411482b5055e066c8a5912f2156011407780af229a103c8ac82e90db612e4400929b0e4e116c2a0834104620ffc25d40af80fe454c042810309e61e6428987de815b0b3c8a4407181d2203c26f9203083a02b49d88070815b209433680ad09be480c20e801d008203a440785830b1636bc43092050bc2029c0d382092066076408740ad904a137c90180e90c5e01c4336858280ff01fc8a78469016501fe074906b015a01fc81940ad80ae010425880a7082a3b7422494071ad501fe03f90fc815703a4835807f83ba01fa04ac5b3088d01fe05782af015e44bc074906b00fe03c486e808901de42ac04a80d7007e033c02082b5004a452c0cd81cf22aa43f43c685f3106640443b580ad03ee453418b9157108a02aa057cfc7019e0db203fc07f22aa02bc23780b3875e4542057c07f22aa025406b80e920d600fc0679153094e024c3c4878f0eca1ac4093847b1f8e11bc2b3915123ee0ad49e2914b01571b6c8ac407f81ae03a4835803f019e01fc7e380ab22a6392c72840ab80fe0ebc376407f8aa2025421380d701d241ac067804100a2009487e819b2156043c8a884c700fe454c20a80ab03e600fc0578fc9094602ca055c08d01ae17ac2f8915709b60cdc86e84eb00ca03a4835803f019e010404987a501560b84a2f914c80ff131c03280d7007e01fc253840b012611f43c487850eca4b2c31d8763024a058419e848b0a82151c3078e98821f025487e8041004a066c85581f301d241ac067880f22ae0ebc2f89153094e02ba04ac0e920d600fc067914f08ee20347e387890eca11d48aa8095055e04941aa912e812b03a483580ef01e20252083d0ab01de1262081c0cf038501c6081841300e20144226866723d901c60818413075e454c0828fc701ba03a483580390bd6033c03891f70f96206a038c1030f92104c1d79153020a0e348ac91ed2406137c06480411bc6111c18c80130cca01c2082c4a3094e112402b90328207453c0818105020e07bc064914f0bd603a483580cf00820ebc9019153003a021426284a5064a43f40cd80e1015e42ac81980650472074499d87fb0f761f0447d86b1081213e433c86ad0db24b9c8ac41058206453c87e810701d20ebc08290ab0fa6066c0874105a29e454c25284c5010a03842f580e920d6033c020806503e602bc81980870472074499d87fb0f761f0417088fb0d62033420484f909c21ab48ac4103820a453a074c103229e03a4082c47522a9040e08181550b6a14ac082801f241d05560748601020503a6020810524163f1c0aa8477229e14a407481d282ab010490586ec820b040c2db860102aa064c376819322a201040828188820705b4081815482db45540818475229d040e0b69155020611bc8a8416d8082041408186ec820b0684012410380b605b476d8edd0f8e064c0e991ed0c2249943948d5308ad03a6082810308263b6c76e80e883a7007c685419382da016c3e3841300d611220b6c16d22aa) (ReplayFast.packedGroup 6 0x62e0c581c703aa04dc00f81d3011623720e9c18b038e075409b81d30116062a0eac031038d074e1dc890a8317062c00f86cd119e073e1db88cc838f24041dc801f119d062ea0f801f11ca0ee4488417b82f205ec0c587130b76113a0c5c1c7034604dc3988cbf0316073c2758c9e839f068c09b82111489062e09b8731197e068c0c58a4500e1072661283b9003e2c920e3c01f076e0ef40d18015161604dc36889588387007c4ac41b59de622da0d8d3a505bd06ae09b9444832708a40fd8324831345c48c483f7222505ae2de889482c3014455a84bc8253111c2268057279d047605583b9008903064c680c114be048451e410585be093416b402d805a4c4202cc059023a3ff4082411d8ac204742b68aaf02520e744598b4a82530efc792411da8660416082801f0e624ccc8134105803e04142ae806d80da0052082c10502f6007c02c85510ae600546b9894707822af4573850b0a12096c0b04105803e01642a8811d072e05ac09485bb020a2b9a0b5c059003e04e4094c8e70aba2c3a08ec01f02520ef48e440599a7a04740c4811d1a7a15440c981610356016412f831b038e05aa0d5c55102c216cc38984850a5e18e47874193823a09ea0c4c5511e02099c0b0411d8dd63f4c08e8e5b0e2e098a08ec5511c6a10c408e416b8f0619c413d415ba19e40140be912682031dfc080859302b505661de8014825f3a14061410b9b3236ea016c02d004e04bc0b240458036011433a89cc808b0114048c4f3020501160d8801b0e1e02442a8857b137e0e744e084fd015608742db844f13963e2c4e3867100d627344de842f0089024600f8e2704390116908881f0312475c3a289d104ca270a00dc0450062056408589cd13a2006c35789c90c321a940c989c7035621c435e89c1139e26ec0b589bf204226f444c89c30b9a02420b5c9c113a206d44e185cd02d506d608589cd13a2006c35789c9008a1cb40ac861928d20d142af416b939e274402281590216273400d86af1392186435289c10a021cb42b0842908a23d82048c9c10a0201141b38193138e06ac438882f0d7a273c4df8e11077e0724748816b0b2e0ef421b87fc808b273c0c989c7035621bc8eb89c113a2269c0d18137137a26ec4d483e710a63e9c10d89bf020617042e685b3138601145e88091003e0ea2048d0bb0a860ebc8c4401b8122064c4e389cf13a21c5c00d8e5c8123273c0d58193138e274443791d713823ee44e18159084e485421889bc8037273c08589cd035621c44208193138e05644e8886f23ae27047dc89c310ee1dcc36e830d119217040da86030d7a0924313809100364efc12c89be836b18a4315842704924854048801a82b3064c4e381ab10de475c43b877310e22144420810b139a27044e889cf1142272c3548fc51d0a437c36e85d10ba608b43dc410b8ce2042c4e380310369042e4e089cf13a21c5c4dd810b020605642d5410b938e070c4e581ab10e22104195810b240e26f20e1c6910e86271c2af89c1139e367c36585b3137a214c4df41b5835621bc8eb89c113a2273c0bd89a702f2068c09b8743137a26ec4298fa7137e040c38982328363007c2af41ab93a20fa44e74193939e007c055855f037209b20c4c23f04d905b61dc89c6821f516c05541078b6a1a8c33a816d021e041c3ff410f8b6a1a8c336813107ce0e6c087416da66205b2087c349063e043c4e483b713bd043e9ac810f1bd61abc22d87e10b9a468c213843300de48544fb416d86a2157a0b0d2d10025055635c864a82931d6c34441078e860942067c417047902be0578b9a816705943ce403b80764eba045c2670116004a047cf2b005101b61dc8102802b023c5c0895b00da2dfc3388b79026e19ac00a408f80da19d45bf406d92b6033c5c0808f026e2de4059826700d902ce067895b1702023c09b808b16f1023e5c086d912b6040c0838b7b1706199c5bc808f077602cc525410792b618f438c8106819f052406780c30722230a067c149170605540678b7882ab199c5bd895b1bc219cc15d8e57170105262768b3c821f181444387871111041e08183f10e6a21bc8eb8b7f11a6235c5bd8b831bd624d4357820307a64be41d6401596f6040c45a8731002a109c3ee808e81670fa443791d710e2214441786bd10821c5c39888d90686030c3a1866b0c32043c5b580b3048e2d747dc86a504f2188493840b38e6207ac038408f970202cc5c183e910e220bc04740b3967a041c5c08b830e2e10c405941078e861a44335810316f60eec00a8a4b086a219c038408f97022d7438d8b3d020e023c061410796fe041c3548b82811f2e045ae871b0e6a21bc8eb8b7f167a13fc03881031706023c5b584010a024d6c3ac410f97020fa44388b7f011e01c44738255167a409c7bd408f82060fc446988d7170606c45bd861904b22e0c0818b3d0776292c1f48871108218643969469069a141c38987430c3a1a5c46c8395064e10c41f18631011e39ba00ac0151701041e30386790e6a075405941058672079a081c10718fa040c00f8b13078229ec08281b91851040e00f8b130206007c63a810718fa00c40874107a83e041a067c0cf11cd049e090853a824b4304420885d107e475c35789351bd61e0498786dc821f2c4c09b8102820f30a4082c01f077a2c4a081c3bd185104062ca908e81e3)))) (q (q (ReplayFast.packedGroup 6 0x40e2d780da813319c4005408580c6493a005c063010a02640bd8179249e002a04cc251010b0e740d58153025604dc04c80851e02062c1dc8103245621bc8eb814909e6321204cc12b026e02646dc84eb1a490266031812b026e1c5c04c869d21f22d8c78080db0e6e21bc8eb88270292300450c8f091ae502660958137013236dc2758d20813304ac09b80988257018c095924f033a054c09b83b919064b14642832f0466084c49840f180c6493c35180f123d20294a1c9289266a0a94a4a419d82a6062e09b945482a7018c09b839d07e2236c57f8b8b0e3a062c5c3819d0e6621c443786bd23ae08d40618697034a4e2c92781530eee02ac5268b4f271a036a0d2c13704b62e1a0cec5790ae615b405580151ffa2d3a0c5c39d026e2e2c1f4886f23ae062c00a8b8b029251120c5c063073a04dc5c5833507d221bc413818b0d3a2bfc87c87770156036c7848b5e831715e457180aa8293018c197869d037e2d8c06d4117a63209c206dc0db022e075206dd41f01b5047e27e81490cc5045e1de81e881d7468c76a83ca81b7007c0758ed101b639e2075c01f022e036e00f80db03b209940ef40db83be06e400f80db0772292206dca7907822c42031c0eb00c611bc23a8f2104f23c72031c06301b60adc08f819b04ed036e08f818b033a036c03182750e9a1c4437986f10dee1c3c389874b101e0ebc1f984b70b12069420282a30716002c4478f1c833b0a140ce80db04ea1d2c37186f10e9a1bcc37b86f51eae3c4c2fc8f531e921b6c2a683af05e10676228818b81b609d43a586e300c61bc438782a30315047e03182b71e4d036e06d80eb856e018a06dc0db01d64f2c79040eb8e1e1c4c237828681b709d478280e301b6018c388870f0cee0a8c157863d0cae010475e8f2105ca175411584c708de38dc10c8f270452066c75281f31ce5036e3a680db1e42195c41285fc81b709d40318f0501c61b642f5874d0e221c4c3a58069098e11a478e844700a2113425185fd1d4a105427c84bd102e103c11e8f1881af07840a8406380c611ec031819d04ea1d2c371846f08ea384c9e28e0e80c7018c06b8e1301b611a470740db8e221c4c223806301ae384c03482751c0606743a580db1bf61b8c121934104d6385c26282751c0608b40ce86d904ea1d2c19482d9040607bc3bc40db8e221c4c22382750e9a1d2c25e84150251018e03180d7833a09d43a593cb0dc5018e03184770e221c4c223827a80c7018c23b827a80c711c47a487130e1e160c0ce82750e961b8c38987110e9a047c1168eab00c63d1420a8dfb0d3225c40758e3d1cb23b1c42281dd0505018e1168eab0bd6067413a874b1e1a036c38887130946018c36c847f098a47dc6ed8819102e101c47d823d09123cc42c7820f01ad0a1e2c18f26845b08b40ce82750e961b8c9e5828726c20a163a6870f0e260a12143c22d0e9a1c3c3898e1b050b17f42c1427b9e7611c4707426b85ca0a146fe424384ea03740718e02845b1d342a885f9266d0676143826b04ea1c44378870f0e260a2c6fe80e305ca08b47078447094609ec15c8df90cee08ac31e93470baa1f343ea92bb24da379c47d8809172237ec709818b1c2e131c237840b030a472c245845d1c36173c33c8e1f0b123f8c0ce8e0b048637ba13dc28b268108b61459341051611a470987110e1e19dc32b8e23099618f423a8e1b050e038c1358dfd04ea0ae46fc827b045a37bc0f98df485170a1c13587110e2611dc238828b1dc23b942238b910f924f142518e311d6a3bbc17486db25150a2e238847705160ab478e87130f923c82145c28705ca11ec23b826b04ea1c443878713057219dc1458ec71d863b342098b91278a203c13d86991c5a3b4c7678e691c9e132c10088e2851718f4238847b08ee0374387871326924aa43bd865f02ea0a2c2c48f3e851705d4387871304f216247a442798e261c44223874d0e9609e2143c2751c0609d423b8f0b0e9a1c44389874b08e2111c786827997223952135c2790cba0a14150826a850b0a84703428384ea3c347988eab0f6638f213dc70f0e2606742c442798e221c3c33b427584ea09e43a583af0e9a09ec72a8b91096d09ee3888713088e0acc23b8f1c84f30acc13542778e1e4bca13ac2b3056a381a139cc9d19321aa464a4271894608da136c26d0d661a9c6e9426f9b9224946e5426d867e373a135c4711e410996018813684c708a43d188ee849f0ebc3a0861916f908fe127823e84a3007ca23413f803e09441de813e84bf23f490840af815e096e279801484b32d1c1dc8c44825325c4094412b826e04aa088c1111486046c59b4255a016434c0be912a84a70c7402a424d803e09345b04251850a2c2a126c3b918b9016639c83e9184e0fa439c805902a6094a0c5c6f30e224d8a0c3c18b030d00ee0c5803a846b062c11a424783163e3a121c18b1bb908f60c585128473062c9d74231831643ba116c18b23f9089e0c5884c8443062c9cc421d83164c2210dc18b24b908660c587aa8423062c3d44203831636b20fdc18b25a907c60c5925e815b378c42280ac83033e4c0c041eb8172493431f41e9803e3b420efcc71003e2dd20eccb6d077231a20eac01f022d074e1388218839f0ee405740f1814a23ba00dc0f10035071e00f811c824b04940c5c1c7003e073c0c541c7877a) (q (ReplayFast.packedGroup 6 0x286a36813c813f3dfc236907c81330f44022c099008901e6023809a80ef004c023852e80db163c92240638942036a02cc3db01b501562d880da808f16b406d403d8e8a036a018c0e503d50086889873f2251006e0318ef2801719d400f80010195001e00f80ca80030cbc35580210002073449892a7013e02b2000c931065e000405a8405065e1a7437183090d7d0006197869d0dc61a943388007088e02dc0108053073a0004355805505761db400586c718da082c9c582b7003602940a686451f010086003832f0ce20fc434e938b00361634023802103a201b40bc812b016e111c01881e503c608a42d44031865e460463683f121e2410c15582932002458403b833080430e749c58c6d000e011c2c6832f0ce21a74052814d1cbe04ac010908d088e12cc094841321e20aac0d64021873a000421980a107820162003c03100424f941ce86ab065e1a7401e85b3155205ec9c5800724a20c444228de304a5001e00392ab12ca0b74775403da71624c401086ab065e1a7400d8c6d020a0c0408990f1045219ac371803d02f601e4362925110b23ce405393df003a06d201ec32f0d3a1b8c35282bb003619c4000800b0eda109c01e93e512620cbc34e86e30bb2036c010839d09c2039c1af80a30b8a03c2089c2ad18d9041615689428147041400a83c10145041601080ca800300040ea40f1800215a2065c0010665030e00082c6816f000444740a580022622051c00115b102860008b568117000464c405980022ae2005c001192a007c122400180160002027c26d04dd004e28380da801702dc005803100250006045801f00025112005c2510003002c018805910e2210400f800126260714276866b163500061328000804301b45a9400b8c4a002a000c13f019602840008db501420f0402c887110a2181c4208e8504923afc2138115000229dc1dc80a08003028402c887110a2210401080a30002181c75f8e85084e092408a82908003008406580a100b221c40008e050772013a000c02100b221c435e894d0002032c05081130149028e010805910e21af44a680010196028442080a302261414052c3b9189e013c0788dae8147008402c88710d7a253438d80010b5e032c050885110821a8c70283b9009e0d0c0fe8a8327ca22ca027c0c3150100861e080a0800302841dc80a10346016443880210226381412480cb00021a8c1de804f184a0e54082404f809e008408980a100b221c43038e0501b621bc38d85010271013e050805910e2032c051804f1155008602c88710142032c051804f06a2210409780a1014a028c02c88710196013c1a880211122181c0508351161e13ec050805910de1c6c09cc3530d0d029602c88710142032c051804f06a221047428890809f16e405281ed014a16e442086a30226381426084271d7e030a000c0a100b221c435180010226013470283b90492028c02781390325013e06581a300b221c4050800102260ee40518e0504920d44420804f025f109c75f8890809f47cc2dc804d009e0e640d08467054618d2051c05910e21af406d818f019602844288841189e315438b83431165013e35181928003016443888410002109c75f80a101960d4411288908003016443886bd01b6063c06580a110821a8c0518249009e095c74283b90002313a051c0a1034604bc05282290732028c20280a106a2029444a40a386a2028a097c0a106a21a8c4a5816b262d00062dc84bf0001041619381bc81e3109c9ae40c384924b0c19393768143028400f805910e22104065812f0492214406186071d7e109c08a88948197007c05088950e8605e2050c0310345026e24e80da812f0f7c06d406d80a61d0c3a387450e92036c036832725860b6404b820d0806101428b88070b3a123c0f3819f0f25025e0368747064e0b7c050819300da1d1c19382d927220fc418382fb00ce0b940db840301c64cac0eb81f080db4e2c15780a90e8a1d0c133806d000e483404b8d6b0615025e19380070e8a1d1c3a181b105b606cc77e80cb261a1f74247406d8e921d143a3874307e20b2c1fd8293032a06dc04d80a505a20c1c04b933d2656038c11d838f00da1b6495581fb099e0dda036c0970e860fc436984c303e1014e11f8031064e100c28b8031064e100c92881d9064e100c0188e2501e24e2c042826300a6062c9f2869d25564d342d080db041e1e4a029ce25074a00c400581d50b6e03c400f832708064e2c0e38e8304b210c41318195010a1b4c75d88af03b603342f482e1060a014c3b7806c80a703c40428659003e4e2c713824b1c4a0e9401881c703b216dc1938403032a014c156810480db0fc40a093570fc64aec0ab806d0cf6440c83881772161055e13986db039d014e283800b1b5e056c0299387075e055c43186db03a50766712938b0b6e0e942c4860083ab321c1dc801f1711073635181bf8b6a04aa0dcc581015615ec76c8107045d06ae4be850112ea25f44c0898306761c9c93b40959c6a0254300406380c64fd207dc06301f50696031844e833b018c9ee418b80c608ca0bdc063107505e603191e882a7018c416414980c6499209bc063083104ae031875081ef018c386409985da29d40908a3e80db3f64882817d216501ae00f806c8027004c133800a8027002c009806b0016007c04c801301ee073204cc099042d) (ReplayFast.packedGroup 6 0x6ec9289303048d01d601690bf2326444c294817720f9010e0338469217e444c81c9171226a07cc254804305ca4a2c2748074815b007c016814100aa00cc78b93f70fa214f423b8825076639847f78ff10a2e1d4c056409d8226041202ac055077a034c02a8023005a154400f8b8b160e0274055814116b2032c5b4409d820a007c10f809d16d1034e02a80330046002c057c3bd003e07ba04ec15d213d01560da80550066007c097800b004600b404e8141032a13cc0cf409d8016039404c81a309e606aa04cc02d0aa2032a02ac02300aa053c00584f302b501560198023003e05740a281430316052419d83c10c0a06dc0808055023e0394009845b039642fa04ac3bd032500fe04a8104804700cc04c802d039a00fc03083b30a2e008c7f2403f805a073409f801f013a02bc2f5803f01a6035405580ef1fd200e488982eb0246039206ac01f005a04fc04e8fae81a700fc057809d005a04fc0e6801f217e3ebc077403f805a073409f801f013a02bc04c80d5013a00b409f81cd0bd642fc1148073231240e4928803f03f6444c0bb81dd03e625ec21780d281ab293c22d8b0e815f026400f802d027e073404e814d20f2412c28b83b320fa416c0f980af04520abc15a82a31eba002c8329073008203543fb822b030e420a057c01f005a04fc0e6809d029a026483c851707661b7a04cc01f005a04fc04e81cd029a026482580c11efe02bc00f802d039a04fc04e8099029a412c36f80c184523d7415782b5054641948398ad5008102665b3809901810276019802d021602740a5801f039a046478b811c829700cc0a588251d75052e085853c825700b40e68229027e007c9fb8191088d042e01681cd045216dc09f801f0295030e8c384692311025608586af1b81020e6978d370d6634a2034c16b09e6070a028c0c71c0100b60e9804d0066002c00f81fd012a47b4061802d08de11ec7f482b5054645c4020806700a2062428891a103ee08c428b87f72345014609581b4805b00cc0fe91ed018603840e9804d0016467c03484c703e20ad402882af054645cc89b8bef008208ac0dd832502ea00b40ff87f7060646346a5916903ea020a0ffc0c909c6145c0b991a5231a430c2a181fe83fb074c01981fd232e4454234919f076620942708517234a17fc95785f1020907f60e9803308ea11bc8c983b3104a145c2ff81fc84070144114826883fb11bc8c984e109be466496485ed020907ee8c980251fd107c6237872e83df00542798b8e8023051c00881b10219072e1d788250135051e0a3847b08de3fd209bc13724ae062a061d11508de444a000c0c308f611c40004011802211ec7a141b18b861734082412d886610bc0d8402189be00740e585e30a12119a000c0210001030e061800081b7036c09641b9837200020e0c0db038107b606d826083d7036c77d4107820e0002074c0db01d1034606d80d083d30d24000409d81b6027209dc0db0275043606d810c83cb036c44a41e381b6511a0efc0db1635076e06d8bea83b3036c50a41d781b626a20eac0db1921074e7648000839f036c91741cd8b0200020e4c73d0001071e39d8000838b1cac00041c381b6337a0dec0db19e106de06d8a9c836b036c0e441b381b632b20d8c0db194d06be06d8a40835b036c54c41ab81b633b20d1c0db19b9067e06d89e2832b036c4ed419381b6279a0c7c0db1659062e06d8b34830b036c4ef417b81b633a20b5c0db19e5056e06d8bc682af1cfc000414f81b62efa0a4c0db19dd051606d8cf48287036c67341418afe000209fc57b000104f66c285c51ae504e61d38000826f036c9d59252826b036c1f3412f81b60712095c0db0ab600546718cdd020a2efc66f885f0e461abc19d86050a6e212a08bc04f086603d206cc00101b200e4339807b088e045c3be4129896a04aa08cc24b27ee000439d8633029104561518040822713cc9344079901e01e2082c01f1b6503c6000857b1c6503b610a811920b5039e1cd800081cb070c06dd41f0001032e219825e815f47b423b907a814b44cc23b8fbc8123420441286de811710cc17b405b8e3e1c84126404d8ce60002025d19b08d2468a023c8250a79008e8f68477230d007600080230ce60072011c001074e00041ee86fd004614ac2dd85b90e9e06bc0258134806719b4000401d803a000401186fd07ba1424026401d8b7214847b99311100600740198413008e016c15785d680b7011c2dc93111ee6148400e88030066104c3a781930bad011e290801d0b760004023852b084e007c1d3839b0ce60adc336808b01da02ac1e081aa804700042338ef909024fe400f8023074e0d74026c001056e19b40a240238002007c1ee866d0e56008c025814280472e141e583b300464e7200ec001003a0244240804d00b619b41e5409180024c7c02e8057232a014404882b307b9024600087290e7a47b42eb405b80b62e12045c0010b721d24225931102de007c39580a506ea0f72003c45b0b9a0952000c001000d01e61d7807880a70b9c07181848003014c0458001003e0ee4057408b800202440454079802601e2063c0c72459030e140846f1f6102de0a78471234243942c8919c815b3f94056847708e203248c385e3231102b68878fe51e8e060c3ed9078814b04dc1ae40a3819202e405f834680a7014ca0f801f0185))) (q (ReplayFast.packedGroup 6 0x37400291ed088e42fc251800d2346014403791a1002a19e4264820100f608e43bd82e125721d8c36a815f09ba003c245919c801b00b4003800300e601340a08001000a0594223939323da11c400f800d0b82081c0818017006a00e401b844d019e428c048903901ae018a00bc00700060024016804d000200148f6800d040e132c0a08447094611c485f80dd08ee002c0ba83670aa201ec3e2877b21ca1d8c19b919d091a122433c8411009e3e1407a400d899600240168471217e03740a0817506ce4684100800d002a1f1411c90e505de07ac8b3401582ca4e4c2388073005a007c01a8039006e113406790a30dbe40e406b804a801b132c06e847102ea00249829189052e0bd401d9134800b037423b800900e605d429e90bd07664f2c41284c3233646640f68201260a461c14b82f500760292000c02d000e065c001800500e600240e2847701ba000429e907b22220ecc0ce88251bbe130c1bf837d233228e40208227230d0006001802d000e11c40cb800902ce05a4039804d028205d48f6844700021b7c2518ddf01b21dec81c876300ae12c422680cf233a101c2628489040e005a001c00b005a001c0a0800d040e2094028803d002a136c00c8fe9008e3fac02684470946040c8e5881100fa4b2c3c78003032e3dfc7d6823702523da2001c04d00120d9c0ba8f950b4e3e840168141088e128c00f8fad034e03840f9869902a2057c0e881e10006024c7b44019801a073c01680070336009c0044015801241d496d80c702ea033480d816904124c14151800906ce3fc47d68fe51f2a3e8426580e105ea0202006c009001600b40038141001a01bc730867900463fbc0268025032e3dfc00c80150daa0c0c8f7853d05120ae49c9838700ba02ca00acfef1f5a07dc7f484d3005a05040ba801f09ba14f4a088feb01c2111c00a80710816128c091848b051e088a00cc02d00de1d0c7308141001207141be853d088e054c2518057003100960168e6100123fa4269804d001601bc33c814102ea0d9c7ca82010a86058c12687a72596115447d802526d23fac29e80ff09150096004800b1fca4c14144829d0daa3f6c26e80531fd5008e004800b000e00b40cd82a3070a07b43fb400d801a0abc00680071fde3fc4026829705523f6c012800900820b9403381c525c63fc47f784d706ce05a47d680df03ee088410888fb00fe0ebc8f683cb1fd63f9c20384a5091201b4099400d80120d9c00682b51f7a3fbc7f8829d09ae0104033822b05e609f495d8fad03ee038410e400d801200b4003817506ce008c7f89177235244ec0cd81a1218e420c00687ad24da05fc08a4023809a00240e28367004602a47f782b91fb6135c174802506fe0e047d6819d1fca037c0fb805f07ee086c0cc8b96804b002c0168007028205d47ca80251fce045c29e83b316fa1a5c05140258402019417484d700120d9c8f68fe90a86058c96580e30439008e026802500520b4c0438007005a066c01580230546002402092ff070a019c1f981eb1ad60634118916f08d245c2015c009038a09041c59301070900a6003802d0336002400583670546010497f82f3281e00fca098da111aa13d42799208804b01348ca8007005a06840cd800b028200a42238025034a045a014c6a302c24c5a013c2a3260900960048367217a41ec81b8903222100660008175003211c47f7941126863da200cd1a1207217c49a14017809623a403685bd0135001e01685850032001c3128009038a007c0fc8025005200bc0448017004e00ac04693891dea02da00cc7030e9202a40188362800f01340038a0b115a28b450c85c70012007c012808e800f0064004801f000e36144b3845b001600a404e87470e9204c47914007803200240e2801f03f20094017800700523cac0d8813c800f005c013802b016202ec05e80bf2712252477a8ed7000d00be01685850012007c01e8097011200a2012c009003e081c96d803d00510066a3b817a801300b40048019032e007c02680251b4e0792012c009005a00640198043028200943474019805a002414c8e390032079c7cf85bb0b090066004816f005e05c4064920302121fd4775802d1f52071c07b90491c72009400c8619277a012e05b8058803300240b7802f02e203249018019005a04243fa8eeb1f52071c07b82991c72036c026862301860594988931510d90066016800902de00bc3fa817101923bac00c80b5014e1a8c43681bf0b09009600480250059010e1e583b3005e03240b9402380460eca012c19b238d008e05c80c9049d0026026801f00660154004800b004606d412681db244a0ef421980c511a20492011c02300aa002c004803300b6007c0128159004a00b42a885c7015e13cc22d921f0a9210cc3ae8c0f111a3e9a012c02d0aa2010c03485c709e6116c01281aa8087070c04c81a2804b10cc90f400981ca002c004802d028201540198023004a010c0da8185033e065422d82be80870024016814101f1009600f802d02823dd4004c033005a050405680610452002c15182b5055e01047e0804300ea03040259107222240ac87b8025001206ec88c40c1805a050411490bd204642d48528025001206ec863404b898e00b40a08061045205dc060916f206e41ec8998009241606ec02540c183e600b40a080610a52009483990650182) (q (ReplayFast.packedGroup 5 0x1d6c7a580070129005e003800d001215bc04a80090ade0134003816d004a1c7c2198605218220fc23781548027001c087400d8066004c000800d03aa001c002804d001602ac09b856f169e2d5423a8312801b07540028137001a004409a915d002a44fc115800f22fa0b9400c8ff706f200cc00b88290f864aa413f80252376006c0a340139d1a063a004c0e5000300140088013004217ac00081350012081c1024009826a01e401140018026002403b807900020064013400980320084086855b0b8617ac103912d0052425c7aa8017003a007c09a900d0306075c0d4879501920022014c021021a156c000801921aa40340be80288027007401085eb026a119c0098019040e0814086855b0b86403423b91c080430084078813a804f04340038033001e00340eb81d90382158c0c08027225243443d091628053001c0eb4021826a01ac09f80330b6617e40108022804f116c2b19008804b007c357800b03bd008e00c814680030af40004019856e000200bc1c90001005615680008023055c000400f85660002006c2a10001002607d8010800f04e4000400581ce0002001c00102ae2e12000c00b000600041128014800300040198003010a01bc0038005009a00b42a8800d001e013c16a88470eb6002479b80fc801334b469b86a71a65000e00380050012000402681e9005a073400f814d16ce000c223907b001b10cca3f4003801200040f48007005a073400f8b67029a00140e281f9009a00cc2da86a30262000c00b4007800a0024000804d006607a401681cd003e001c00685b50d4604c400180191db2293c11781b9008a0c4c090811b079206ba00cc001000a0024019800d005a16d4098800303d2013400f81cd029a07140fc8017a0f6059410186de8007007c01681cd001207a40a6804d08663b6404f8229056a0abc15180030081003600f802d0002073400481e9029a0014026800d014210cc217812d154e03b459f400d805a0004004804d03d2111c00f81cd029a0014019907b06ca08bc8cd93cb09da464c088812101dd001e0028001009a00cc0168551010a01bc003800d0866003c00b8f1f02f2006401186050d661abc9188d8a8047093427e8f85077a06f200cc0830d5e012200bc00903d204ac2238015815205e2007c00903d23cb48cd8179088d00360008009006602140378005009a07a401681cd003e013c7968179088e466c050842f02423474686908308b603aa003c085001207a400f825d1e5a05e4223919b08662fe2002c009000207a4072400180660002001c00906ce41cc7ae80f320c900060048367005a001c0ba81410016000c026800108e2) (ReplayFast.packedGroup 3 0x7c019812f0006004400c801706f2002c0068001077a0f040bc81ac80030034001800b009a510400080050006005c005800d0c0a0074072812703650016001800b0025000e00b8015001e006400580110c7a006c0128009000a00040268007088e02848c090012286470c994806f0ef619e43eb82c122da0c0c2708002800b008c004801b0022006400b8379009a00340108005000e10cc189810709e60342011c0010012001c07440098012013400b800d0242022c0f1402182f2511200dc017001a006c02681e2803b0ef4006401b8002039421990c1108e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38028 : (runProg 6 (evenMask 217) (s38028,get4 s38028 0) p38028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38028 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z6859,(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4865,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5488,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5984,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z7134 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),(R Z4975 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1876,(R Z5572 u93 93),Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),Z6232,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u93 93),(R Z7419 u80 80),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5322,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5652 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z555,Z4745,Z7708,Z555⟩,⟨Z1384,Z5401,Z1384,Z1384⟩,⟨Z2287,(R Z5803 u107 107),Z2287,Z2287⟩,⟨Z3355,Z6740,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,Z6900,(R u65 Z25 65)⟩,⟨Z779,Z4887,Z779,Z779⟩,⟨(R u65 Z1703 65),(R Z5510 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z6020,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3993 u93 93),(R Z7195 u80 80),(R u86 Z290 86)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5003 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1923,(R Z5599 u107 107),Z1923,Z1923⟩,⟨(R u126 (R u86 Z2816 86) 126),(R Z6304 u80 80),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨Z456,Z4448,(R Z7461 u80 80),Z456⟩,⟨(R u84 Z1213 84),Z5341,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2167,Z5740,Z2167,Z2167⟩,⟨(R u57 Z3030 57),(R Z6542 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z587,Z4796,(R Z7751 u28 28),Z587⟩,⟨(R u84 Z1435 84),(R Z5420 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2342,Z5824,Z2342,Z2342⟩,⟨Z3415,(R Z6769 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7005,(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4939,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z5538 u93 93),Z1756,Z1756⟩,⟨Z2626,Z6080,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z327 71),Z4093,(R Z7251 u28 28),(R u71 Z327 71)⟩,⟨(R Z1046 u22 22),(R Z5024 u107 107),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1976 u104 104),(R Z5616 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2850,Z6368,Z2850,Z2850⟩⟩,⟨⟨Z483,(R Z4590 u107 107),Z7539,Z483⟩,⟨(R u57 Z1250 57),Z5368,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,(R Z5756 u107 107),Z2204,Z2204⟩,⟨(R Z3120 u128 128),Z6620,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z625,(R (R Z4817 u93 93) u107 107),Z7812,Z625⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5437,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2401,Z5847,Z2401,Z2401⟩,⟨Z3475,Z6799,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7075 u80 80),Z88⟩,⟨Z899,(R Z4957 u107 107),Z899,Z899⟩,⟨(R Z1814 u100 100),(R (R Z5556 u93 93) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,Z6160,Z2665,Z2665⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4300,Z7346,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1129,Z5047,Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z5634,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2911 116),Z6418,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z515,Z4666,Z7608,Z515⟩,⟨Z1338,(R Z5385 u107 107),Z1338,Z1338⟩,⟨(R u36 Z2250 36),Z5781,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3320,Z6715,Z3320,Z3320⟩⟩,⟨⟨Z683,Z4834,Z683,Z683⟩,⟨Z1579,Z5466,Z1579,Z1579⟩,⟨(R Z2449 u107 107),Z5869,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3546,Z6832,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z6865,(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z4869 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R Z5493 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z5992 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,Z7141,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),Z4980,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,(R (R Z5576 u93 93) u127 127),Z1893,Z1893⟩,⟨Z2767,Z6248,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z427 65),(R Z4396 u93 93),(R Z7435 u80 80),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5327 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6500,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,Z4749,(R Z7734 u28 28),Z564⟩,⟨Z1390,Z5406,Z1390,Z1390⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z5810 u107 107) u127 127),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3375,Z6745,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z6925,(R u65 Z29 65)⟩,⟨Z811,Z4891,Z811,Z811⟩,⟨(R u36 Z1714 36),(R Z5514 u93 93),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6040,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z4022,Z7211,(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5008,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u40 Z1937 40),Z5603,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2827,(R Z6316 u80 80),Z2827,Z2827⟩⟩,⟨⟨Z465,Z4458,(R Z7470 u80 80),Z465⟩,⟨(R u86 (R u84 Z1220 84) 86),Z5345,(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨Z2177,Z5744,Z2177,Z2177⟩,⟨(R u121 Z3046 121),(R Z6556 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z594 u80 80),Z4800,(R Z7767 u28 28),(R Z594 u80 80)⟩,⟨Z1443,(R Z5424 u93 93),Z1443,Z1443⟩,⟨Z2347,(R Z5831 u127 127),Z2347,Z2347⟩,⟨Z3425,(R Z6780 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,Z7042,(R u1 Z45 1)⟩,⟨Z864,Z4944,Z864,Z864⟩,⟨(R Z1760 u100 100),(R (R Z5542 u93 93) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2633,Z6104,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z331 71),Z4110,Z7258,(R u71 Z331 71)⟩,⟨(R u86 Z1056 86),Z5029,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5620 u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2863,Z6376,Z2863,Z2863⟩⟩,⟨⟨Z487,(R Z4600 u107 107),(R Z7568 u28 28),Z487⟩,⟨(R u121 Z1271 121),(R Z5372 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R (R Z5760 u107 107) u127 127),Z2210,Z2210⟩,⟨(R u126 Z3198 126),Z6638,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z647,(R Z4821 u93 93),Z647,Z647⟩,⟨Z1557,Z5441,Z1557,Z1557⟩,⟨Z2409,Z5853,Z2409,Z2409⟩,⟨Z3495,Z6809,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,Z7091,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),Z4961,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5560 u93 93),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u116 Z2697 116),Z6178,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4316 u93 93),(R Z7359 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5051,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5638,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u57 Z2945 57),Z6428,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z525,Z4695,(R Z7648 u28 28),Z525⟩,⟨Z1355,(R (R Z5389 u107 107) u127 127),Z1355,Z1355⟩,⟨Z2254,(R Z5787 u127 127),Z2254,Z2254⟩,⟨Z3325,(R Z6721 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4849,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5470,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z5956,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3564,(R Z6841 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,Z6888,(R u1 Z17 1)⟩,⟨(R Z754 u80 80),(R Z4874 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u1 Z1677 1),(R Z5498 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2535 121),Z6000,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z268 u22 22),Z3923,Z7154,(R Z268 u22 22)⟩,⟨(R u84 Z997 84),Z4984,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R (R Z5580 u93 93) u127 127),Z1902,Z1902⟩,⟨(R u126 Z2800 126),Z6264,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z436,(R Z4415 u93 93),(R (R Z7445 u28 28) u80 80),Z436⟩,⟨Z1202,(R Z5332 u93 93),Z1202,Z1202⟩,⟨(R Z2131 u107 107),(R Z5721 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6512,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4786,(R Z7740 u28 28),(R Z572 u28 28)⟩,⟨Z1421,Z5410,Z1421,Z1421⟩,⟨Z2310,(R (R Z5815 u107 107) u127 127),Z2310,Z2310⟩,⟨Z3382,Z6751,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,Z6955,(R u65 Z33 65)⟩,⟨(R u1 Z821 1),Z4896,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u36 Z1724 36),(R Z5518 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6050,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z4038,Z7226,(R u71 Z318 71)⟩,⟨(R u84 Z1013 84),Z5014,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,(R Z5607 u127 127),Z1957,Z1957⟩,⟨Z2833,(R Z6340 u80 80),Z2833,Z2833⟩⟩,⟨⟨Z472,(R Z4467 u127 127),Z7513,Z472⟩,⟨(R u86 Z1224 86),Z5349,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2186,Z5748,Z2186,Z2186⟩,⟨Z3071,Z6574,Z3071,Z3071⟩⟩,⟨⟨Z599,Z4807,Z7778,Z599⟩,⟨Z1461,(R Z5428 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z5835,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z6786 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,Z7049,(R u65 Z65 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4948,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1765,(R Z5548 u93 93),Z1765,Z1765⟩,⟨(R u116 Z2640 116),Z6120,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4277 u107 107),Z7274,(R u7 Z335 7)⟩,⟨(R u86 Z1108 86),Z5036,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u7 Z1993 7),(R (R Z5624 u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,Z6392,Z2874,Z2874⟩⟩,⟨⟨Z491,Z4622,(R Z7590 u28 28),Z491⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨Z2242,Z5768,Z2242,Z2242⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6672,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z652,(R (R Z4825 u93 93) u127 127),Z652,Z652⟩,⟨Z1566,Z5456,Z1566,Z1566⟩,⟨Z2418,(R Z5859 u127 127),Z2418,Z2418⟩,⟨Z3503,Z6814,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,Z7106,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z908 86),(R Z4966 u93 93),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5564 u93 93),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6192,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4336 u107 107),Z7373,(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5056 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2045 40),Z5643,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u121 Z2949 121),Z6448,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4726 u127 127),(R Z7690 u28 28),(R Z544 u107 107)⟩,⟨(R Z1364 u28 28),Z5393,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2258,(R Z5794 u107 107),Z2258,Z2258⟩,⟨Z3333,Z6728,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4855,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5475 u107 107),Z1606,Z1606⟩,⟨(R u40 Z2463 40),Z5964,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3591,(R Z6847 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z6893,(R u65 Z21 65)⟩,⟨Z774,Z4883,Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z5505 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z6008,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z272 u22 22),Z3963,(R Z7178 u28 28),(R Z272 u22 22)⟩,⟨(R u84 Z1001 84),Z4988,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,(R Z5584 u93 93),Z1919,Z1919⟩,⟨(R u126 Z2809 126),Z6284,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z452,Z4437,(R (R Z7452 u28 28) u80 80),Z452⟩,⟨(R Z1206 u22 22),(R Z5336 u93 93),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5732,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6534 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z580,Z4791,(R Z7745 u28 28),Z580⟩,⟨(R u84 Z1428 84),(R Z5414 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5819,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,Z6757,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R Z6994 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z4902 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R (R Z5533 u93 93) u107 107),Z1743,Z1743⟩,⟨Z2605,(R Z6064 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z322 71),(R Z4065 u93 93),Z7244,(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),Z5019,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1972 u104 104),Z5612,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2839,Z6356,Z2839,Z2839⟩⟩,⟨⟨Z479,Z4526,(R Z7528 u28 28),Z479⟩,⟨Z1235,(R Z5364 u107 107),Z1235,Z1235⟩,⟨Z2194,(R Z5752 u127 127),Z2194,Z2194⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6600,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z618,(R Z4812 u127 127),Z7791,Z618⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5433,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5842 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z6793,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7071 u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R Z4952 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1771 36),(R (R Z5552 u93 93) u107 107),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2646 116),Z6142,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4288,(R Z7298 u80 80),(R u7 Z339 7)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5040,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u71 Z2016 71),Z5629,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z6408,Z2878,Z2878⟩⟩,⟨⟨Z497,Z4650,(R Z7596 u28 28),Z497⟩,⟨Z1317,(R Z5381 u127 127),Z1317,Z1317⟩,⟨Z2246,Z5776,Z2246,Z2246⟩,⟨(R (R Z3234 u61 61) u64 64),Z6700,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4830,Z657,Z657⟩,⟨Z1572,Z5461,Z1572,Z1572⟩,⟨Z2426,(R Z5865 u127 127),Z2426,Z2426⟩,⟨Z3519,Z6828,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3863,(R Z7128 u28 28),(R u36 Z159 36)⟩,⟨Z928,(R Z4971 u93 93),Z928,Z928⟩,⟨(R u36 Z1833 36),(R Z5568 u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2719,Z6204,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z402 1),(R Z4366 u127 127),(R Z7404 u80 80),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),Z5317,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2054 40),Z5648,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2954 121),Z6464,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z548,Z4738,Z7697,Z548⟩,⟨Z1373,Z5397,Z1373,Z1373⟩,⟨(R u36 Z2262 36),(R Z5799 u107 107),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3341,Z6734,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),Z4861,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5479 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5974,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3610,Z6853,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z6860,(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4866,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5490,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2507,Z5986,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R Z7136 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),(R Z4976 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,(R Z5573 u93 93),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6236 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4380 u93 93),(R Z7422 u80 80),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5323,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R Z5708 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2959 121),Z6492,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z557,Z4746,Z7714,Z557⟩,⟨Z1387,(R Z5402 u127 127),Z1387,Z1387⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5804 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3357,Z6741,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R Z6907 u28 28),(R u65 Z26 65)⟩,⟨Z780,(R Z4888 u127 127),Z780,Z780⟩,⟨(R u65 Z1704 65),(R Z5511 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z6026,Z2556,Z2556⟩⟩,⟨⟨(R u86 Z292 86),(R Z3996 u93 93),(R Z7198 u80 80),(R u86 Z292 86)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5004,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1924,Z5600,Z1924,Z1924⟩,⟨(R u126 (R u86 Z2818 86) 126),(R Z6308 u80 80),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z459,Z4453,(R Z7464 u80 80),Z459⟩,⟨(R u84 Z1215 84),Z5342,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2171,Z5741,Z2171,Z2171⟩,⟨(R u57 Z3031 57),(R Z6544 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z588,Z4797,(R Z7753 u28 28),Z588⟩,⟨(R u84 Z1437 84),(R Z5421 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2344,(R Z5827 u127 127),Z2344,Z2344⟩,⟨Z3417,Z6771,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,Z7012,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z4941,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R Z5539 u93 93),Z1757,Z1757⟩,⟨Z2629,Z6086,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z328 71),Z4094,(R Z7253 u28 28),(R u71 Z328 71)⟩,⟨(R Z1047 u22 22),(R Z5025 u107 107),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1977,(R Z5617 u107 107),Z1977,Z1977⟩,⟨Z2852,Z6370,Z2852,Z2852⟩⟩,⟨⟨Z484,(R Z4594 u107 107),Z7542,Z484⟩,⟨(R u57 Z1251 57),Z5369,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,(R Z5757 u107 107),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6628,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z629,(R Z4818 u93 93),Z7814,Z629⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5438,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2402,Z5850,Z2402,Z2402⟩,⟨Z3488,Z6802,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R Z7078 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 (R u84 Z901 84) 86),Z4958,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5557 u93 93) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2693 116),Z6168,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4302,(R Z7353 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1132 7),Z5048,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5635,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6420,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z518,Z4682,Z7614,Z518⟩,⟨(R Z1339 u94 94),(R Z5386 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2251 36),(R Z5782 u127 127),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3321,(R Z6716 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z687,Z4835,Z687,Z687⟩,⟨Z1585,Z5467,Z1585,Z1585⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5871 u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3547,Z6835,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,Z6866,(R u1 Z14 1)⟩,⟨(R u71 Z748 71),(R Z4870 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z5494,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z5994,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,Z7145,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),Z4981,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,(R Z5577 u93 93),Z1894,Z1894⟩,⟨Z2769,Z6252,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z428 65),(R Z4399 u93 93),(R Z7437 u80 80),(R u65 Z428 65)⟩,⟨Z1177,(R Z5329 u93 93),Z1177,Z1177⟩,⟨(R u121 Z2119 121),(R Z5717 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6502,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4750 u127 127),(R Z7735 u28 28),(R Z569 u28 28)⟩,⟨Z1391,(R Z5407 u127 127),Z1391,Z1391⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5811 u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3376,Z6747,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R Z6936 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4892,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1715 36),(R Z5515 u93 93),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6044 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z4026,(R Z7217 u28 28),(R u7 Z309 7)⟩,⟨(R u84 Z1010 84),Z5009,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5604,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2828,(R Z6322 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z467,Z4459,(R Z7471 u80 80),Z467⟩,⟨(R u86 (R u84 Z1221 84) 86),Z5346,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨Z2180,Z5745,Z2180,Z2180⟩,⟨(R u121 Z3048 121),(R Z6560 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4803,Z7769,(R Z595 u80 80)⟩,⟨(R u30 Z1449 30),(R Z5425 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2377 126),Z5832,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z6782 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R Z7043 u28 28),(R u65 Z62 65)⟩,⟨Z873,Z4945,Z873,Z873⟩,⟨(R Z1761 u100 100),(R Z5544 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2634 u52 52),Z6108,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4118 u127 127),Z7261,(R u71 Z332 71)⟩,⟨(R Z1075 u93 93),Z5031,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5621 u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2864,Z6380,Z2864,Z2864⟩⟩,⟨⟨Z488,(R Z4610 u107 107),(R Z7578 u28 28),Z488⟩,⟨(R u121 Z1276 121),(R Z5373 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z5761,Z2212,Z2212⟩,⟨(R u126 Z3204 126),Z6644,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4822 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1558,(R Z5442 u127 127),Z1558,Z1558⟩,⟨Z2411,Z5854,Z2411,Z2411⟩,⟨Z3498,Z6810,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R Z7097 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z4962,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1820 36),(R Z5561 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6180,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4319,Z7362,(R (R Z386 u80 80) u104 104)⟩,⟨(R u7 Z1141 7),(R Z5053 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z5639,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u57 Z2946 57),Z6436,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z540,(R Z4706 u127 127),Z7652,Z540⟩,⟨Z1358,Z5390,Z1358,Z1358⟩,⟨Z2255,(R Z5790 u107 107),Z2255,Z2255⟩,⟨Z3326,Z6723,Z3326,Z3326⟩⟩,⟨⟨(R Z703 u94 94),(R Z4850 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5471,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2454,Z5958,Z2454,Z2454⟩,⟨Z3572,(R Z6842 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z6890,(R u1 Z18 1)⟩,⟨Z765,(R (R Z4875 u107 107) u127 127),Z765,Z765⟩,⟨(R u65 Z1689 65),Z5499,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z6002,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z269,(R Z3939 u107 107),Z7155,Z269⟩,⟨(R u84 Z998 84),Z4985,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1903,(R Z5581 u93 93),Z1903,Z1903⟩,⟨(R u126 Z2803 126),Z6268,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z440,(R (R Z4420 u93 93) u127 127),(R (R Z7446 u28 28) u80 80),Z440⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5333 u93 93),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2136,Z5725,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6518,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z574,Z4788,(R Z7741 u28 28),Z574⟩,⟨(R u84 Z1422 84),(R Z5411 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2313,(R (R Z5816 u107 107) u127 127),Z2313,Z2313⟩,⟨Z3384,Z6753,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R Z6961 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z4897 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1726 36),(R Z5519 u93 93),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2589 116),Z6052,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4042,Z7237,(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5015,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1968,(R Z5608 u107 107),Z1968,Z1968⟩,⟨Z2836,(R Z6348 u80 80),Z2836,Z2836⟩⟩,⟨⟨Z473,(R Z4468 u127 127),(R Z7523 u28 28),Z473⟩,⟨(R u84 Z1225 84),Z5350,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2187,(R Z5749 u127 127),Z2187,Z2187⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6576,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z606,Z4808,Z7779,Z606⟩,⟨Z1464,(R Z5429 u93 93),Z1464,Z1464⟩,⟨(R u126 Z2386 126),(R Z5836 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z6787 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R Z7058 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4949,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u36 Z1767 36),(R Z5549 u93 93),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u116 Z2642 116),Z6124,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4285,Z7275,(R u7 Z336 7)⟩,⟨(R u86 Z1112 86),Z5037,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u7 Z1995 7),Z5625,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2875 u127 127),Z6398,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z492,Z4624,(R Z7591 u28 28),Z492⟩,⟨(R u30 Z1293 30),Z5378,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2243,Z5772,Z2243,Z2243⟩,⟨Z3231,Z6690,Z3231,Z3231⟩⟩,⟨⟨Z653,Z4827,Z653,Z653⟩,⟨Z1568,Z5458,Z1568,Z1568⟩,⟨Z2420,(R Z5861 u127 127),Z2420,Z2420⟩,⟨Z3505,Z6815,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7118 u28 28),Z141⟩,⟨(R u86 Z909 86),(R Z4968 u93 93),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u36 Z1827 36),(R (R Z5565 u93 93) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6194 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4340,Z7377,(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),(R Z5313 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5644,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u121 Z2951 121),Z6452,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4735,(R Z7693 u28 28),(R Z545 u107 107)⟩,⟨(R Z1365 u28 28),Z5394,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u36 Z2259 36),(R Z5796 u107 107),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3335,Z6731,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),Z4856,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1608 30),(R Z5476 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u40 Z2472 40),Z5968,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3598,Z6848,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z6894,(R u65 Z22 65)⟩,⟨Z775,Z4884,Z775,Z775⟩,⟨(R u65 Z1698 65),Z5506,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6014,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u86 Z287 86),Z3967,Z7181,(R u86 Z287 86)⟩,⟨(R u84 Z1002 84),Z4989,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1920,(R (R Z5585 u93 93) u127 127),Z1920,Z1920⟩,⟨(R u126 Z2812 126),Z6292,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z453,Z4442,(R Z7453 u80 80),Z453⟩,⟨(R Z1207 u20 20),(R Z5337 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5736,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z6536 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z581,Z4792,(R Z7747 u28 28),Z581⟩,⟨(R u84 Z1429 84),Z5415,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,Z5820,Z2332,Z2332⟩,⟨Z3390,Z6760,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z6995 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4903 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5534 u93 93),Z1744,Z1744⟩,⟨Z2611,Z6068,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z324 71),(R Z4067 u93 93),(R Z7248 u28 28),(R u71 Z324 71)⟩,⟨Z1023,(R Z5020 u127 127),Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z5613,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2840,Z6360,Z2840,Z2840⟩⟩,⟨⟨Z480,Z4542,(R Z7530 u28 28),Z480⟩,⟨(R u57 Z1239 57),Z5365,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5753 u107 107),Z2196,Z2196⟩,⟨(R u116 Z3105 116),Z6602,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z620,(R Z4813 u93 93),Z7793,Z620⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5434 u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2393 126),Z5843,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z6795,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R (R Z7072 u28 28) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),Z4953,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1773 36),(R (R Z5553 u93 93) u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 Z2647 116),Z6144,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4289,(R Z7300 u80 80),(R u7 Z340 7)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5041 u127 127),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u71 Z2018 71),(R Z5631 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u40 Z2888 40),(R Z6410 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z499,Z4654,Z7597,Z499⟩,⟨Z1328,(R Z5382 u107 107),Z1328,Z1328⟩,⟨(R u36 Z2247 36),Z5777,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z660 30),Z4831,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1574,Z5462,Z1574,Z1574⟩,⟨Z2429,Z5866,Z2429,Z2429⟩,⟨Z3521,(R Z6829 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z7129 u28 28),(R Z162 u20 20)⟩,⟨Z935,(R Z4972 u93 93),Z935,Z935⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5569 u93 93),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2735,Z6208,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z404 1),(R Z4367 u127 127),(R Z7407 u80 80),(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),(R Z5318 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z5649 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z6468,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z550,Z4741,Z7698,Z550⟩,⟨Z1378,Z5398,Z1378,Z1378⟩,⟨Z2280,(R Z5800 u107 107),Z2280,Z2280⟩,⟨Z3351,Z6735,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),Z4862,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R (R Z5480 u107 107) u127 127),Z1637,Z1637⟩,⟨(R (R Z2503 u80 80) u128 128),Z5976,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3611,Z6855,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z6862,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R Z4867 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5491,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z5988,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7137,(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R Z4977 u93 93),Z943,Z943⟩,⟨Z1885,(R Z5574 u93 93),Z1885,Z1885⟩,⟨Z2761,Z6240,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4387 u93 93) u107 107),(R Z7433 u80 80),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5324,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z5710,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2960 121),(R Z6494 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z559,Z4747,Z7715,Z559⟩,⟨Z1388,Z5404,Z1388,Z1388⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z5806 u107 107) u127 127),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3372,Z6742,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R Z6922 u28 28),(R u65 Z27 65)⟩,⟨Z782,Z4889,Z782,Z782⟩,⟨Z1706,(R (R Z5512 u93 93) u107 107),Z1706,Z1706⟩,⟨Z2560,Z6028,Z2560,Z2560⟩⟩,⟨⟨(R u86 Z293 86),Z4006,(R Z7205 u28 28),(R u86 Z293 86)⟩,⟨(R u84 Z1007 84),Z5005,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u40 Z1925 40),Z5601,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2825,(R (R Z6310 u28 28) u80 80),Z2825,Z2825⟩⟩,⟨⟨Z461,Z4455,(R Z7465 u80 80),Z461⟩,⟨Z1217,(R Z5343 u107 107),Z1217,Z1217⟩,⟨Z2173,(R Z5742 u127 127),Z2173,Z2173⟩,⟨(R u57 Z3032 57),(R Z6548 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z592,(R Z4798 u127 127),(R Z7763 u28 28),Z592⟩,⟨(R u84 Z1438 84),(R (R Z5422 u93 93) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2345,Z5828,Z2345,Z2345⟩,⟨Z3422,Z6772,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7019,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z4942,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5540 u93 93),Z1758,Z1758⟩,⟨Z2631,Z6092,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z329 71),Z4095,(R Z7254 u28 28),(R u71 Z329 71)⟩,⟨Z1049,(R Z5026 u107 107),Z1049,Z1049⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5618 u107 107),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2854,Z6372,Z2854,Z2854⟩⟩,⟨⟨Z485,(R Z4595 u107 107),Z7548,Z485⟩,⟨(R u121 Z1265 121),Z5370,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2208,(R Z5758 u107 107),Z2208,Z2208⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6630,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,(R Z4819 u93 93),Z7827,Z632⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨Z2404,(R Z5851 u127 127),Z2404,Z2404⟩,⟨Z3489,Z6807,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7085 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4959,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5558 u93 93) u107 107) u127 127),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 Z2694 116),Z6172,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4307,(R Z7355 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5049,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u104 104),Z5636,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2939 57),Z6422,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z4686,Z7615,Z519⟩,⟨(R Z1340 u94 94),(R Z5387 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2252,Z5783,Z2252,Z2252⟩,⟨Z3322,Z6718,Z3322,Z3322⟩⟩,⟨⟨Z696,Z4836,Z696,Z696⟩,⟨(R Z1600 u93 93),Z5468,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2451 u127 127),(R Z5872 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3548,(R Z6839 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z6878,(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R Z4872 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),Z5495,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2524 57),Z5996,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,Z7148,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),(R Z4982 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1895,(R Z5578 u93 93),Z1895,Z1895⟩,⟨Z2770,(R Z6256 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z430 65),(R Z4405 u93 93),(R Z7440 u80 80),(R u65 Z430 65)⟩,⟨Z1182,(R Z5330 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5719 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),Z6506,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4784,(R Z7737 u28 28),(R Z570 u28 28)⟩,⟨Z1392,Z5408,Z1392,Z1392⟩,⟨(R Z2294 u100 100),(R (R Z5813 u107 107) u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3378,(R Z6749 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z6937 u80 80),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4893 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,(R Z5516 u93 93),Z1720,Z1720⟩,⟨(R (R Z2584 u52 52) u58 58),Z6046,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z4028,Z7220,(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5011 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1955,Z5605,Z1955,Z1955⟩,⟨Z2829,(R Z6324 u80 80),Z2829,Z2829⟩⟩,⟨⟨Z469,Z4462,(R Z7483 u80 80),Z469⟩,⟨(R u86 Z1222 86),Z5347,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2183,(R Z5746 u127 127),Z2183,Z2183⟩,⟨(R u121 Z3059 121),(R Z6568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z597 u80 80),(R Z4804 u107 107),Z7772,(R Z597 u80 80)⟩,⟨(R u30 Z1450 30),(R Z5426 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2380 126),Z5833,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R (R Z6783 u28 28) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,Z7045,(R u65 Z63 65)⟩,⟨Z884,Z4946,Z884,Z884⟩,⟨(R Z1762 u100 100),(R Z5545 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2635 u52 52),(R Z6112 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4259 u93 93),Z7265,(R u71 Z333 71)⟩,⟨(R u86 Z1103 86),Z5033,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u7 Z1990 7),(R Z5622 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2872 u127 127),Z6386,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z489,(R Z4614 u107 107),(R Z7588 u28 28),Z489⟩,⟨(R u121 Z1277 121),Z5375,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,Z5763,Z2213,Z2213⟩,⟨(R u126 Z3205 126),Z6652,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4823 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1560,Z5454,Z1560,Z1560⟩,⟨Z2413,(R Z5856 u127 127),Z2413,Z2413⟩,⟨Z3500,Z6811,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7100,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),Z4963,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1822 36),(R Z5562 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6184,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z387,Z4320,Z7366,Z387⟩,⟨(R u7 Z1143 7),Z5054,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z5640,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u57 Z2947 57),Z6440,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4710,Z7663,(R Z541 u107 107)⟩,⟨Z1361,Z5391,Z1361,Z1361⟩,⟨(R u36 Z2256 36),(R Z5791 u107 107),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3327,Z6724,Z3327,Z3327⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4852,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1604 u127 127),(R Z5472 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u40 Z2459 40),Z5960,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3575,(R Z6844 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z6891 u28 28),(R u65 Z19 65)⟩,⟨Z770,Z4876,Z770,Z770⟩,⟨(R u65 Z1692 65),(R Z5502 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6004,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z270 u22 22),Z3947,Z7157,(R Z270 u22 22)⟩,⟨(R u84 Z999 84),Z4986,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1905,(R Z5582 u93 93),Z1905,Z1905⟩,⟨(R u126 Z2806 126),Z6272,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z443,Z4425,(R (R Z7449 u28 28) u80 80),Z443⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5334 u93 93),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5727,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6524,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z575,Z4789,(R Z7742 u28 28),Z575⟩,⟨(R u84 Z1425 84),Z5412,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5817,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,(R Z6754 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z6982 u28 28),Z35⟩,⟨(R u1 Z825 1),Z4899,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,(R (R Z5520 u93 93) u127 127),Z1729,Z1729⟩,⟨(R u116 Z2598 116),Z6060,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4046 u127 127),(R Z7238 u28 28),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5016,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1969,Z5610,Z1969,Z1969⟩,⟨Z2837,Z6350,Z2837,Z2837⟩⟩,⟨⟨Z476,(R Z4518 u107 107),(R Z7524 u28 28),Z476⟩,⟨(R u84 Z1226 84),(R Z5351 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2188,Z5750,Z2188,Z2188⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6580,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4809,Z7781,Z609⟩,⟨(R Z1473 u61 61),(R (R Z5430 u93 93) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2388 126),(R Z5837 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z6789 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,Z7059,(R u65 Z67 65)⟩,⟨(R (R Z890 u20 20) u22 22),Z4950,(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨(R u36 Z1768 36),(R (R Z5550 u93 93) u127 127),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u116 Z2644 116),Z6128,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4286,Z7287,(R u7 Z337 7)⟩,⟨(R u86 Z1114 86),Z5038,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u7 Z1996 7),Z5626,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2876 u127 127),Z6400,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z493,Z4633,(R Z7593 u28 28),Z493⟩,⟨(R u30 Z1305 30),Z5379,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u36 Z2244 36),(R Z5773 u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6692,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4828,Z654,Z654⟩,⟨Z1569,Z5459,Z1569,Z1569⟩,⟨Z2423,Z5863,Z2423,Z2423⟩,⟨Z3506,Z6821,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3861,Z7121,Z152⟩,⟨Z910,(R Z4969 u93 93),Z910,Z910⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5566 u93 93),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6196 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4356,Z7380,(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5314,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5646 u127 127),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u121 Z2952 121),(R Z6456 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z546,Z4736,(R Z7694 u28 28),Z546⟩,⟨Z1370,Z5395,Z1370,Z1370⟩,⟨(R u36 Z2260 36),(R Z5797 u107 107),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3337,Z6732,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),(R Z4859 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u30 Z1609 30),(R Z5477 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5970 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3602,Z6849,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z6895,(R u65 Z23 65)⟩,⟨Z776,Z4885,Z776,Z776⟩,⟨(R u65 Z1700 65),(R Z5507 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6016,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,Z3976,(R Z7191 u80 80),Z288⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4990 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1921,(R (R Z5586 u93 93) u127 127),Z1921,Z1921⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z6296 u80 80),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨Z454,Z4445,(R Z7457 u80 80),Z454⟩,⟨(R u86 (R u84 Z1209 84) 86),(R Z5338 u93 93),(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨Z2164,Z5738,Z2164,Z2164⟩,⟨(R u57 Z3022 57),(R Z6538 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z582,Z4793,(R Z7748 u28 28),Z582⟩,⟨(R u84 Z1431 84),(R Z5416 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2334,Z5821,Z2334,Z2334⟩,⟨Z3412,(R Z6764 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z6997 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),Z4937,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5535 u93 93),Z1746,Z1746⟩,⟨Z2613,Z6074,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z4069,(R Z7249 u28 28),(R u71 Z325 71)⟩,⟨Z1038,(R Z5022 u107 107),Z1038,Z1038⟩,⟨(R Z1974 u104 104),Z5614,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2842,(R Z6362 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z481,Z4562,Z7531,Z481⟩,⟨(R u57 Z1244 57),Z5366,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R Z5754 u107 107),Z2198,Z2198⟩,⟨(R u116 Z3106 116),Z6604,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z621,(R Z4815 u93 93),Z7799,Z621⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5435,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2394 126),Z5844,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,(R Z6796 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R Z7073 u80 80),(R u65 Z71 65)⟩,⟨(R u86 Z895 86),Z4955,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1791,(R (R Z5554 u93 93) u107 107),Z1791,Z1791⟩,⟨(R u116 Z2649 116),Z6148,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4291,(R Z7322 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5043,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u71 Z2019 71),Z5632,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6412 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z503,Z4661,Z7601,Z503⟩,⟨(R Z1336 u94 94),(R Z5383 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2248,Z5779,Z2248,Z2248⟩,⟨Z3318,Z6713,Z3318,Z3318⟩⟩,⟨⟨Z663,Z4832,Z663,Z663⟩,⟨Z1577,(R Z5464 u107 107),Z1577,Z1577⟩,⟨Z2431,(R Z5867 u127 127),Z2431,Z2431⟩,⟨Z3524,Z6830,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3866,(R Z7130 u28 28),(R Z189 u100 100)⟩,⟨(R Z938 u20 20),(R Z4973 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5570 u93 93),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2738,Z6212,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z405 1),(R Z4368 u127 127),(R (R Z7413 u28 28) u80 80),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5320,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z5650,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z6472,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R Z4742 u107 107),Z7701,Z551⟩,⟨Z1379,Z5399,Z1379,Z1379⟩,⟨Z2281,(R (R Z5801 u107 107) u127 127),Z2281,Z2281⟩,⟨Z3352,Z6737,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),Z4863,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5485,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5978,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3613,Z6856,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z6863,(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R Z4868 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z5990 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,Z7138,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z4978 u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1888,(R Z5575 u93 93),Z1888,Z1888⟩,⟨Z2766,Z6244,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z424 65),(R Z4392 u93 93),(R (R Z7434 u28 28) u80 80),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5326 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z5711,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6496 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z561,Z4748,(R Z7733 u28 28),Z561⟩,⟨Z1389,Z5405,Z1389,Z1389⟩,⟨(R Z2291 u107 107),(R Z5807 u107 107),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3373,Z6744,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z6923,(R u65 Z28 65)⟩,⟨Z783,Z4890,Z783,Z783⟩,⟨Z1712,(R Z5513 u93 93),Z1712,Z1712⟩,⟨Z2570,Z6036,Z2570,Z2570⟩⟩,⟨⟨Z295,(R Z4014 u107 107),Z7208,Z295⟩,⟨(R u84 Z1008 84),Z5006,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u40 Z1928 40),Z5602,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2826,(R (R Z6312 u28 28) u80 80),Z2826,Z2826⟩⟩,⟨⟨Z462,Z4457,(R Z7467 u80 80),Z462⟩,⟨(R u86 (R u84 Z1219 84) 86),Z5344,(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨Z2175,Z5743,Z2175,Z2175⟩,⟨(R u57 Z3034 57),(R Z6554 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4799 u93 93),(R Z7765 u28 28),(R Z593 u80 80)⟩,⟨(R u84 Z1440 84),(R Z5423 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2346,Z5829,Z2346,Z2346⟩,⟨Z3424,(R Z6779 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R Z7038 u80 80),(R u1 Z44 1)⟩,⟨Z859,(R Z4943 u107 107),Z859,Z859⟩,⟨(R Z1759 u100 100),(R (R Z5541 u93 93) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2632,Z6100,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),Z4096,(R Z7256 u28 28),(R u71 Z330 71)⟩,⟨(R u86 Z1053 86),(R Z5027 u107 107),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5619 u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2855,Z6374,Z2855,Z2855⟩⟩,⟨⟨Z486,(R Z4596 u107 107),Z7549,Z486⟩,⟨(R u121 Z1270 121),Z5371,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,(R Z5759 u107 107),Z2209,Z2209⟩,⟨(R u126 Z3197 126),Z6632,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4820 u93 93),Z7829,(R Z646 u93 93)⟩,⟨Z1554,Z5440,Z1554,Z1554⟩,⟨Z2407,(R Z5852 u127 127),Z2407,Z2407⟩,⟨Z3491,(R Z6808 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z7088,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4960,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R Z1817 u107 107),(R Z5559 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6176 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4310 u127 127),(R Z7358 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5050 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5637 u127 127),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u57 Z2940 57),Z6424,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z522,(R Z4692 u127 127),(R Z7645 u28 28),Z522⟩,⟨Z1341,(R Z5388 u107 107),Z1341,Z1341⟩,⟨(R u36 Z2253 36),(R Z5785 u127 127),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3323,Z6720,Z3323,Z3323⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4837 u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5469,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5954,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3550,(R Z6840 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z6886 u80 80),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R Z4873 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),Z5496,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2525 57),Z5998,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z247,Z3895,Z7152,Z247⟩,⟨Z969,Z4983,Z969,Z969⟩,⟨Z1897,(R Z5579 u93 93),Z1897,Z1897⟩,⟨Z2771,Z6260,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z431 65),(R Z4408 u93 93),(R (R Z7444 u28 28) u80 80),(R u65 Z431 65)⟩,⟨Z1191,(R (R Z5331 u93 93) u107 107),Z1191,Z1191⟩,⟨(R u121 Z2128 121),(R Z5720 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6508,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4785 u93 93),(R Z7738 u28 28),(R Z571 u28 28)⟩,⟨Z1393,Z5409,Z1393,Z1393⟩,⟨Z2295,(R Z5814 u107 107),Z2295,Z2295⟩,⟨Z3380,Z6750,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z6939 u80 80),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),Z4894,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u36 Z1723 36),(R Z5517 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6048,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4030,Z7223,(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5012 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1956,Z5606,Z1956,Z1956⟩,⟨Z2830,(R Z6328 u80 80),Z2830,Z2830⟩⟩,⟨⟨Z470,(R Z4466 u127 127),(R Z7491 u28 28),Z470⟩,⟨(R u86 Z1223 86),Z5348,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2185,Z5747,Z2185,Z2185⟩,⟨(R (R Z3069 u107 107) u127 127),Z6572,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z598 u80 80),Z4806,Z7775,(R Z598 u80 80)⟩,⟨(R u30 Z1455 30),(R Z5427 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2382 126),(R Z5834 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,(R Z6785 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7046,(R u65 Z64 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4947,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1764 u100 100),(R Z5547 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2637 u52 52),Z6114,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z334,Z4263,Z7271,Z334⟩,⟨(R u86 Z1105 86),(R Z5035 u127 127),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u7 Z1992 7),(R Z5623 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2873 u127 127),Z6390,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z490,(R (R Z4618 u107 107) u127 127),(R Z7589 u28 28),Z490⟩,⟨(R Z1282 u93 93),Z5376,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2214,(R Z5767 u127 127),Z2214,Z2214⟩,⟨(R u126 Z3207 126),Z6664,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4824 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1564,(R Z5455 u107 107),Z1564,Z1564⟩,⟨Z2414,Z5857,Z2414,Z2414⟩,⟨Z3501,Z6812,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7103,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z907 86),(R Z4965 u127 127),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5563 u93 93),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u116 Z2703 116),Z6188,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4328,Z7370,(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R Z5055 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2044 40),(R Z5642 u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6446,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z543 u107 107),Z4722,(R Z7689 u28 28),(R Z543 u107 107)⟩,⟨(R Z1363 u28 28),Z5392,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u36 Z2257 36),(R Z5793 u107 107),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3328,Z6727,Z3328,Z3328⟩⟩,⟨⟨Z705,Z4853,Z705,Z705⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5473 u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2461,Z5962,Z2461,Z2461⟩,⟨Z3579,(R Z6845 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z6892,(R u65 Z20 65)⟩,⟨Z771,(R Z4882 u127 127),Z771,Z771⟩,⟨(R u65 Z1694 65),Z5503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6006,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z271 u22 22),Z3955,Z7167,(R Z271 u22 22)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4987,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1914,(R (R Z5583 u93 93) u127 127),Z1914,Z1914⟩,⟨(R u126 (R u86 Z2807 86) 126),Z6280,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨Z444,Z4429,(R (R Z7450 u28 28) u80 80),Z444⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5335 u93 93),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5731 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6532,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z576,(R Z4790 u107 107),(R Z7744 u28 28),Z576⟩,⟨Z1426,Z5413,Z1426,Z1426⟩,⟨(R (R Z2318 u46 46) u61 61),Z5818,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,Z6756,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R Z6993 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),Z4901,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,(R Z5532 u93 93),Z1732,Z1732⟩,⟨(R u116 Z2602 116),(R Z6062 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4057,Z7241,(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5018,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1971 u104 104),Z5611,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2838,Z6352,Z2838,Z2838⟩⟩,⟨⟨Z478,Z4524,(R Z7527 u28 28),Z478⟩,⟨Z1228,Z5363,Z1228,Z1228⟩,⟨Z2190,(R Z5751 u127 127),Z2190,Z2190⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6592,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z615,Z4811,Z7783,Z615⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5432,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2390 126),Z5840,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,(R Z6790 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,Z7061,(R u65 Z68 65)⟩,⟨(R u86 (R u84 Z891 84) 86),(R Z4951 u127 127),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨(R u36 Z1770 36),(R (R Z5551 u93 93) u107 107),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 Z2645 116),Z6136,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4287,(R (R Z7297 u28 28) u80 80),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5039,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u7 Z1997 7),Z5628,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2877 u127 127),Z6404,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z496,(R Z4646 u127 127),(R Z7594 u28 28),Z496⟩,⟨(R (R Z1312 u28 28) u58 58),Z5380,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2245,Z5775,Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),Z6698,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4829 u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1571,Z5460,Z1571,Z1571⟩,⟨Z2425,Z5864,Z2425,Z2425⟩,⟨Z3517,Z6822,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3862,Z7124,(R u36 Z156 36)⟩,⟨Z917,(R (R Z4970 u93 93) u107 107),Z917,Z917⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5567 u93 93),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6200,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4362,(R (R Z7401 u28 28) u80 80),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),Z5316,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5647,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u121 Z2953 121),Z6460,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z547,(R Z4737 u93 93),(R Z7696 u28 28),Z547⟩,⟨Z1372,(R Z5396 u127 127),Z1372,Z1372⟩,⟨Z2261,(R Z5798 u107 107),Z2261,Z2261⟩,⟨Z3339,(R Z6733 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z714 7),Z4860,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5478 u107 107),Z1614,Z1614⟩,⟨Z2481,(R Z5972 u80 80),Z2481,Z2481⟩,⟨Z3609,Z6852,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z6898,(R u65 Z24 65)⟩,⟨Z777,Z4886,Z777,Z777⟩,⟨(R u65 Z1701 65),(R Z5508 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z6018,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u86 Z289 86),Z3988,(R (R Z7192 u28 28) u80 80),(R u86 Z289 86)⟩,⟨(R u84 Z1004 84),Z5002,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1922,Z5598,Z1922,Z1922⟩,⟨(R u126 Z2815 126),(R Z6300 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z455,Z4447,(R Z7458 u80 80),Z455⟩,⟨(R u86 Z1212 86),(R (R Z5339 u93 93) u127 127),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2166,Z5739,Z2166,Z2166⟩,⟨(R u57 Z3029 57),(R Z6540 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z586,Z4794,(R Z7750 u28 28),Z586⟩,⟨(R u84 Z1434 84),(R Z5418 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2336,(R Z5822 u127 127),Z2336,Z2336⟩,⟨Z3413,Z6766,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,Z7001,(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z4938 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R Z5537 u93 93),Z1755,Z1755⟩,⟨Z2625,Z6076,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z326 71),Z4071,(R Z7250 u28 28),(R u71 Z326 71)⟩,⟨(R Z1044 u22 22),(R Z5023 u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1975,Z5615,Z1975,Z1975⟩,⟨Z2848,(R Z6364 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z482,Z4578,Z7535,Z482⟩,⟨(R u57 Z1248 57),Z5367,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R Z5755 u107 107),Z2202,Z2202⟩,⟨(R u116 Z3117 116),Z6614,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z623,(R Z4816 u93 93),Z7800,Z623⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5436,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2396,(R Z5846 u127 127),Z2396,Z2396⟩,⟨Z3472,Z6798,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z87,Z3828,(R Z7074 u80 80),Z87⟩,⟨(R u86 Z897 86),Z4956,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5555 u93 93) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2658,Z6156,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z4298,Z7325,(R u7 Z342 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5046 u127 127),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u71 Z2021 71),Z5633,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2905 116),Z6416,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z514,Z4662,Z7605,Z514⟩,⟨(R Z1337 u94 94),(R Z5384 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2249,Z5780,Z2249,Z2249⟩,⟨Z3319,Z6714,Z3319,Z3319⟩⟩,⟨⟨(R u30 Z664 30),Z4833,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1578,Z5465,Z1578,Z1578⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5868 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3545,Z6831,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R Z7133 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R Z4974 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R (R Z5571 u93 93) u127 127),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6224,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4369 u93 93),(R Z7416 u80 80),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5321,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5651 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6480,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z553,Z4744,Z7705,Z553⟩,⟨Z1381,Z5400,Z1381,Z1381⟩,⟨Z2284,(R Z5802 u107 107),Z2284,Z2284⟩,⟨Z3353,(R Z6738 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),Z4864,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5487 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5980,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3619,Z6857,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38028 ok38028)
